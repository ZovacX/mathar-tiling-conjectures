import Research.Series
import Mathlib.Data.Finset.Card

/-! Count the physical objects first: select covers by geometric junctions,
form the set of their rectangular-symmetry orbits, and take its cardinality.
The comparison to binary-string enumeration is an explicit theorem. -/
namespace Mathar
open PowerSeries

def orbit (c : List Column) : Finset (List Column) :=
  {c, upDown c, endForEnd c, upDown (endForEnd c)}

private theorem up_up (c : List Column) : upDown (upDown c) = c := by
  simp [upDown, List.map_map, Function.comp_def]

private theorem end_end (c : List Column) : endForEnd (endForEnd c) = c := by
  have phase : ∀ j : Fin 6, 5 - (5-j) = j := by decide
  simp [endForEnd, List.map_map, Function.comp_def, phase]

private theorem end_up (c : List Column) : endForEnd (upDown c) = upDown (endForEnd c) := by
  simp [endForEnd, upDown, List.map_map, Function.comp_def]

private theorem orbit_up (c : List Column) : orbit (upDown c) = orbit c := by
  ext w; simp [orbit, end_up, up_up, or_comm, or_left_comm, or_assoc]

private theorem orbit_end (c : List Column) : orbit (endForEnd c) = orbit c := by
  ext w; simp [orbit, end_end, or_comm, or_left_comm, or_assoc]

private theorem orbit_eq_iff {u v : List Column} : orbit u = orbit v ↔ Congruent u v := by
  constructor
  · intro h
    have hv : v ∈ orbit u := h ▸ (by simp [orbit] : v ∈ orbit v)
    simpa [orbit, Congruent] using hv
  · rintro (rfl | rfl | rfl | rfl)
    · rfl
    · exact (orbit_up _).symm
    · exact (orbit_end _).symm
    · rw [orbit_up, orbit_end]

def accepts : Selection → ℕ → Bool
  | none, _ => true
  | some t, k => decide ((k : ℤ) = t)

/-- This definition uses grid coverings, four-tile crossings and physical symmetries only. -/
def classes (n : ℕ) (p : Selection) : Finset (Finset (List Column)) :=
  ((boards n).filter (fun c => accepts p (junctions none c))).toFinset.image orbit

def gridSeries (p : Selection) : Series := mk fun n => ((classes n p).card : ℚ)

private theorem equal_crossings {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (e : Congruent (expand u) (expand v)) : junctions none (expand u) = junctions none (expand v) := by
  rw [junctions_expand, junctions_expand]
  rcases (congruent_iff hu hv).mp e with h | h <;> simp [h]

private def selectedReps (m : ℕ) (p : Selection) :=
  (representatives m).filter fun d => accepts p (d.count true)

private theorem image_representatives (m : ℕ) (p : Selection) : classes (6*(m+1)) p =
    (selectedReps m p).toFinset.image (fun d => orbit (draw d)) := by
  ext s
  simp only [classes, selectedReps, Finset.mem_image, List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨c, ⟨hc,hp⟩, rfl⟩
    obtain ⟨d, ⟨hd,he⟩, _⟩ := board_orbit hc
    have heq : junctions none c = d.count true := by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (boards_multiple _ ▸ hc)
      have hw' : w ≠ [] := by intro e; subst w; simp [mem_words] at hw
      exact (equal_crossings hw' (by simp : false :: decodeTail false d ≠ []) he).trans (draw_sound hd).2
    exact ⟨d, ⟨hd,heq ▸ hp⟩, (orbit_eq_iff.mpr he).symm⟩
  · rintro ⟨d, ⟨hd,hp⟩, rfl⟩
    obtain ⟨hb,hc⟩ := draw_sound hd
    exact ⟨draw d, ⟨hb, hc ▸ hp⟩, rfl⟩

private theorem class_count (m : ℕ) (p : Selection) :
    ((classes (6*(m+1)) p).card : ℚ) = mass p (representatives m) := by
  rw [image_representatives, Finset.card_image_of_injOn]
  · unfold selectedReps
    rw [List.toFinset_card_of_nodup ((representatives_nodup m).filter _), mass_is_count,
      List.countP_eq_length_filter]
    cases p <;> rfl
  · intro d hd e he eq
    obtain ⟨hd,_⟩ := List.mem_filter.mp (List.mem_toFinset.mp hd)
    obtain ⟨he,_⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    obtain ⟨_, _, h⟩ := board_orbit (draw_sound hd).1
    exact (h d ⟨hd, Or.inl rfl⟩).trans (h e ⟨he, orbit_eq_iff.mp eq⟩).symm

private theorem empty_count (p : Selection) : ((classes 0 p).card : ℚ) = score p 0 := by
  have hb : boards 0 = [[]] := rfl
  cases p with
  | none => simp [classes, hb, junctions, accepts, score]
  | some t => by_cases h : 0 = t <;> simp [classes, hb, junctions, accepts, score, h]

/-- The series assembled from coordinates and rectangle isometries equals the
one obtained by the structural enumeration, at every integer board length. -/
theorem gridSeries_eq (p : Selection) : gridSeries p = byLength p := by
  apply PowerSeries.ext; intro n; rw [gridSeries, coeff_mk, byLength_coeff]
  by_cases hm : n % 6 = 0
  · rw [if_pos hm]
    cases hq : n/6 with
    | zero => have hn : n = 0 := by omega
              subst n; exact empty_count p
    | succ m => have hn : n = 6*(m+1) := by omega
                rw [hn]; exact class_count m p
  · rw [if_neg hm]
    let r : Fin 6 := ⟨n%6, Nat.mod_lt _ (by decide)⟩
    have hr : r ≠ 0 := fun e => hm (congrArg Fin.val e)
    have h := boards_other (n/6) r hr
    have hn : 6*(n/6)+r.val = n := by dsimp [r]; omega
    rw [hn] at h; simp [classes, h]

end Mathar
