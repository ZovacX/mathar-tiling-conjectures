import Research.Representatives
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-! Coefficientwise enumeration of reversal representatives as formal series in
x, where a power of x counts six columns. `none` selects every crossing count. -/
namespace Mathar
open PowerSeries

abbrev Selection := Option ℤ
abbrev Series := PowerSeries ℚ

def shift (p : Selection) (d : ℕ) := p.map (· - (d : ℤ))

def score : Selection → ℕ → ℚ
  | none, _ => 1
  | some t, k => if (k : ℤ) = t then 1 else 0

def mass (p : Selection) : List (List Bool) → ℚ
  | [] => 0
  | w :: rest => score p (w.count true) + mass p rest

/-- This rational-valued sum really counts the selected list entries. -/
theorem mass_is_count (p : Selection) (ws : List (List Bool)) : mass p ws =
    (ws.countP (fun w => match p with | none => true | some t => decide ((w.count true : ℤ) = t)) : ℕ) := by
  induction ws with
  | nil => simp [mass]
  | cons w ws ih =>
    cases p with
    | none => simp_all [mass, score, List.countP_cons, add_comm]
    | some t => by_cases h : (w.count true : ℤ) = t <;> simp_all [mass, score, List.countP_cons, add_comm]

private theorem score_add (p : Selection) (k d : ℕ) : score p (k+d) = score (shift p d) k := by
  cases p with
  | none => rfl
  | some t =>
    have h : (k : ℤ) + d = t ↔ (k : ℤ) = t - d := by omega
    simp [score, shift, h]

private theorem mass_append (p : Selection) (xs ys : List (List Bool)) :
    mass p (xs ++ ys) = mass p xs + mass p ys := by induction xs <;> simp_all [mass, add_assoc]

private theorem mass_map (p : Selection) (f : List Bool → List Bool) (d : ℕ)
    (h : ∀ w, (f w).count true = w.count true + d) (xs : List (List Bool)) :
    mass p (xs.map f) = mass (shift p d) xs := by
  induction xs with
  | nil => rfl
  | cons w xs ih => simp [mass, h, score_add, ih]

private theorem mass_cons (p : Selection) (b : Bool) (xs : List (List Bool)) :
    mass p (xs.map (b :: ·)) = mass (shift p b.toNat) xs := by
  apply mass_map; intro w; cases b <;> simp [List.count_cons]

private theorem mass_wrap (p : Selection) (a b : Bool) (xs : List (List Bool)) :
    mass p (xs.map (wrap a b)) = mass (shift p (a.toNat+b.toNat)) xs := by
  apply mass_map; intro w; cases a <;> cases b <;> simp [wrap, List.count_cons, List.count_append]

@[simp] private theorem shift_zero (p : Selection) : shift p 0 = p := by cases p <;> simp [shift]

private theorem plain_step (p : Selection) (n : ℕ) : mass p (words (n+1)) =
    mass p (words n) + mass (shift p 1) (words n) := by
  simp [words, mass_append, mass_cons]

private theorem repr_step (p : Selection) (n : ℕ) : mass p (representatives (n+2)) =
    mass p (representatives n) + mass (shift p 2) (representatives n) + mass (shift p 1) (words n) := by
  simp [representatives, mass_append, mass_wrap, add_assoc]

def ordinary (p : Selection) : Series := mk fun n => mass p (words n)
def reversalSeries (p : Selection) : Series := mk fun n => mass p (representatives n)

/-- Coefficients count board congruence classes. Degree m represents a board
of length 6m. `board_orbit`, `draw_sound` and `representatives_nodup` establish
the geometric meaning of the positive-degree coefficients. -/
noncomputable def boardSeries (p : Selection) : Series := C ℚ (score p 0) + X * reversalSeries p

theorem board_coeff_zero (p : Selection) : coeff ℚ 0 (boardSeries p) = score p 0 := by
  simp [boardSeries, coeff_zero_X_mul]

theorem board_coeff_succ (p : Selection) (m : ℕ) : coeff ℚ (m+1) (boardSeries p) =
    mass p (representatives m) := by simp [boardSeries, coeff_C, coeff_succ_X_mul, reversalSeries]

theorem ordinary_eq (p : Selection) : ordinary p = C ℚ (score p 0) + X*(ordinary p + ordinary (shift p 1)) := by
  apply PowerSeries.ext
  intro n; cases n with
  | zero => simp [ordinary, coeff_zero_X_mul, words, mass]
  | succ n => simp [ordinary, coeff_C, coeff_succ_X_mul, plain_step]

theorem reversal_eq (p : Selection) : reversalSeries p = C ℚ (score p 0) +
    X * (C ℚ (score p 0 + score p 1) + X * (reversalSeries p + reversalSeries (shift p 2) + ordinary (shift p 1))) := by
  apply PowerSeries.ext
  intro n
  match n with
  | 0 => simp [reversalSeries, representatives, mass, coeff_zero_X_mul]
  | 1 => simp [reversalSeries, representatives, mass, coeff_C, coeff_succ_X_mul, coeff_zero_X_mul]
  | n+2 => simp [reversalSeries, ordinary, coeff_C, coeff_succ_X_mul, repr_step]

private theorem mass_negative {t : ℤ} (ht : t < 0) (ws : List (List Bool)) : mass (some t) ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => have h : (w.count true : ℤ) ≠ t := by omega
                    simp [mass, ih, score, h]

theorem ordinary_negative {t : ℤ} (ht : t < 0) : ordinary (some t) = 0 := by
  apply PowerSeries.ext; intro n; simp [ordinary, mass_negative ht]

theorem reversal_negative {t : ℤ} (ht : t < 0) : reversalSeries (some t) = 0 := by
  apply PowerSeries.ext; intro n; simp [reversalSeries, mass_negative ht]

/-- Substitute the board-length variable z⁶ for the slab variable x, by coefficients. -/
noncomputable def sixfold (f : Series) : Series :=
  mk fun n => if n % 6 = 0 then coeff ℚ (n/6) f else 0

@[simp] theorem sixfold_add (f g : Series) : sixfold (f+g) = sixfold f + sixfold g := by
  apply PowerSeries.ext; intro n; by_cases h : n % 6 = 0 <;> simp [sixfold, h]

@[simp] theorem sixfold_C (a : ℚ) : sixfold (C ℚ a) = C ℚ a := by
  apply PowerSeries.ext; intro n
  by_cases h : n = 0
  · subst n; simp [sixfold]
  · by_cases hm : n % 6 = 0
    · have hq : n/6 ≠ 0 := by omega
      simp only [sixfold, coeff_mk, if_pos hm, coeff_C, if_neg hq, if_neg h]
    · simp [sixfold, coeff_C, h, hm]

@[simp] theorem sixfold_X_mul (f : Series) : sixfold (X*f) = X^6 * sixfold f := by
  apply PowerSeries.ext; intro n
  rw [coeff_X_pow_mul']; simp only [sixfold, coeff_mk]
  by_cases hn : 6 ≤ n
  · rw [if_pos hn, show (n-6)%6 = n%6 by omega]
    by_cases hm : n%6 = 0
    · simp only [if_pos hm]; rw [show n/6 = (n-6)/6 + 1 by omega, coeff_succ_X_mul]
    · simp [hm]
  · rw [if_neg hn]; by_cases hm : n%6 = 0
    · have : n=0 := by omega
      subst n; simp [coeff_zero_X_mul]
    · simp [hm]

@[simp] theorem sixfold_zero : sixfold 0 = 0 := by
  simpa only [map_zero] using sixfold_C 0

noncomputable def byLength (p : Selection) : Series := sixfold (boardSeries p)

theorem byLength_coeff (p : Selection) (n : ℕ) : coeff ℚ n (byLength p) =
    if n%6=0 then (match n/6 with | 0 => score p 0 | m+1 => mass p (representatives m)) else 0 := by
  simp only [byLength, sixfold, coeff_mk]
  cases h : n/6 <;> simp [board_coeff_zero, board_coeff_succ]

end Mathar
