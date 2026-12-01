import Std

/-! Local cell geometry for tilings of a five-row grid by 2 × 3 rectangles.
The vertical partition of a column and two independent horizontal offsets
are stored without any assumption on the number or width of slabs. -/
namespace Mathar

abbrev Column := Bool × Fin 6

/-- All ordered stacks of heights 2 and 3 in the five cells of a column. -/
def stacks : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => []
  | 2 => [[2]]
  | n + 3 => (stacks (n+1)).map (2 :: ·) ++ (stacks n).map (3 :: ·)

theorem five_rows : stacks 5 = [[2, 3], [3, 2]] := by decide

/-- An arbitrary ordered stack of legal tile heights filling five rows. -/
theorem height_stack {xs : List Nat} (hs : xs.sum=5) (h : ∀ a ∈ xs, a=2 ∨ a=3) :
    xs=[2,3] ∨ xs=[3,2] := by
  have bound (ys : List Nat) (v : ∀ a ∈ ys, 2≤a) : 2*ys.length ≤ ys.sum := by
    induction ys with
    | nil => decide
    | cons a ys ih =>
      have ha := v a (by simp)
      have ht := ih (fun b hb => v b (by simp [hb]))
      simp only [List.length_cons, List.sum_cons]; omega
  have hb := bound xs (fun a ha => by rcases h a ha with rfl | rfl <;> decide)
  cases xs with
  | nil => simp at hs
  | cons a xs =>
    have ha := h a (by simp)
    cases xs with
    | nil => simp at hs; omega
    | cons b xs =>
      have hb' := h b (by simp)
      cases xs with
      | nil => rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
      | cons c xs => simp only [List.length_cons] at hb; omega

private def phase (a : Fin 3) (b : Fin 2) : Fin 6 :=
  ⟨(if a.val % 2 = b.val then a.val else a.val + 3) % 6, Nat.mod_lt _ (by decide)⟩

/-- The six phase labels encode *all* offset pairs, including at an arbitrary cut. -/
theorem phase_complete (a : Fin 3) (b : Fin 2) :
    ∃ j : Fin 6, j.val % 3 = a.val ∧ j.val % 2 = b.val := by
  have check : ∀ (u : Fin 3) (v : Fin 2), (phase u v).val % 3 = u.val ∧
      (phase u v).val % 2 = v.val := by decide
  exact ⟨phase a b, check a b⟩

theorem phase_unique : ∀ (i j : Fin 6), i.val % 3 = j.val % 3 →
    i.val % 2 = j.val % 2 → i = j := by decide

structure Cell where
  base : Nat -- bottom row of this rectangle
  width : Nat
  offset : Nat -- cell's horizontal offset in the rectangle
  deriving DecidableEq

def cell (c : Column) (y : Nat) : Cell :=
  let seam := if c.1 then 2 else 3
  let below := y < seam
  let width := if (decide below == c.1) then 3 else 2
  ⟨if below then 0 else seam, width, c.2.val % width⟩

theorem vertical_cell_reflection : ∀ (b : Bool) (j : Fin 6) (y : Fin 5),
    let a := cell (b,j) y.val
    let d := cell (!b,j) (4-y.val)
    a.width = d.width ∧ a.offset = d.offset ∧ d.base + (5-a.width) + a.base = 5 := by decide

theorem horizontal_cell_reflection : ∀ (b : Bool) (j : Fin 6) (y : Fin 5),
    let a := cell (b,j) y.val
    let d := cell (b,5-j) y.val
    a.width = d.width ∧ a.base = d.base ∧ a.offset+d.offset+1 = a.width := by decide

def atEnd (s : Cell) := s.offset + 1 == s.width

def adjacent (a b : Cell) : Bool :=
  if atEnd a then b.offset == 0
  else a.base == b.base && a.width == b.width && b.offset == a.offset + 1

def joins (c d : Column) := (List.finRange 5).all fun y => adjacent (cell c y) (cell d y)

def startOK (c : Column) := (List.finRange 5).all fun y => (cell c y).offset == 0

def stopOK : Option Column → Bool
  | none => true
  | some c => (List.finRange 5).all fun y => atEnd (cell c y)

def choices (prev : Option Column) : List Column :=
  let all := (List.finRange 6).map (false, ·) ++ (List.finRange 6).map (true, ·)
  all.filter fun c => match prev with | none => startOK c | some p => joins p c

private theorem first_choices : choices none = [(false, 0), (true, 0)] := by decide
private theorem next_choices : ∀ (b : Bool) (j : Fin 6), choices (some (b, j)) =
    if j = 5 then [(false, 0), (true, 0)] else [(b, j + 1)] := by decide
private theorem last_column : ∀ (b : Bool) (j : Fin 6), stopOK (some (b, j)) = (j == 5) := by decide

/-- Enumerate every locally compatible rectangle covering with closed left and right edges. -/
def paths : Nat → Option Column → List (List Column)
  | 0, prev => if stopOK prev then [[]] else []
  | n + 1, prev => (choices prev).flatMap fun c => (paths n (some c)).map (c :: ·)

def boards (n : Nat) := paths n none

def slab (b : Bool) : List Column := [(b, 0), (b, 1), (b, 2), (b, 3), (b, 4), (b, 5)]

def expand : List Bool → List Column
  | [] => []
  | b :: w => slab b ++ expand w

def words : Nat → List (List Bool)
  | 0 => [[]]
  | m+1 => (words m).map (false :: ·) ++ (words m).map (true :: ·)

private theorem restart (n : Nat) (b : Bool) : paths n (some (b, 5)) = paths n none := by
  have empty : stopOK none = true := rfl
  cases n <;> simp [paths, first_choices, next_choices, last_column, empty]

private theorem six (n : Nat) : boards (n + 6) =
    (boards n).map (slab false ++ ·) ++ (boards n).map (slab true ++ ·) := by
  simp [boards, paths, first_choices, next_choices, restart, List.map_map, Function.comp_def, slab]

/-- Exact oriented tilings, for arbitrarily many six-column blocks. -/
theorem boards_multiple (m : Nat) : boards (6*m) = (words m).map expand := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Nat.mul_succ, six, ih, words, expand, List.map_map, Function.comp_def]

/-- Nonmultiples of six yield an empty list, from the same local covering rules. -/
theorem boards_other (m : Nat) (r : Fin 6) (hr : r ≠ 0) : boards (6*m+r.val) = [] := by
  induction m with
  | zero =>
    have small : ∀ k : Fin 6, k ≠ 0 → boards k.val = [] := by decide
    simpa using small r hr
  | succ m ih =>
    rw [show 6*(m+1)+r.val = (6*m+r.val)+6 by omega, six, ih]
    rfl

theorem expand_injective {u v : List Bool} (h : expand u = expand v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [expand, slab]
  | cons a u ih =>
    cases v with
    | nil => simp [expand, slab] at h
    | cons b v =>
      obtain ⟨hab, ht⟩ : a = b ∧ expand u = expand v := by simpa [expand, slab] using h
      cases hab
      exact congrArg (a :: ·) (ih ht)

/-- A four-way meeting has a horizontal seam on both sides and both adjacent
rectangles on the left end at the shared vertical cut. -/
def crossings (c d : Column) := (List.finRange 4).countP fun i =>
  let y := i.val
  (cell c y).base != (cell c (y+1)).base && (cell d y).base != (cell d (y+1)).base &&
    atEnd (cell c y) && atEnd (cell c (y+1))

def junctions : Option Column → List Column → Nat
  | _, [] => 0
  | prev, c :: cs => (match prev with | none => 0 | some a => crossings a c) + junctions (some c) cs

private theorem internal_cross : ∀ (b : Bool) (j : Fin 6), j ≠ 5 →
    crossings (b, j) (b, j + 1) = 0 := by decide
private theorem seam_cross : ∀ a b : Bool,
    crossings (a, 5) (b, 0) = (a == b).toNat := by decide

/-- Mark unchanged consecutive orientations. -/
def marksFrom (a : Bool) : List Bool → List Bool
  | [] => []
  | b :: rest => (a == b) :: marksFrom b rest

def marks : List Bool → List Bool
  | [] => []
  | a :: rest => marksFrom a rest

private theorem internal_junctions (b : Bool) (cs : List Column) :
    junctions (some (b,0)) ([(b,1),(b,2),(b,3),(b,4),(b,5)] ++ cs) = junctions (some (b,5)) cs := by
  have h0 : crossings (b,0) (b,1) = 0 := internal_cross b 0 (by decide)
  have h1 : crossings (b,1) (b,2) = 0 := internal_cross b 1 (by decide)
  have h2 : crossings (b,2) (b,3) = 0 := internal_cross b 2 (by decide)
  have h3 : crossings (b,3) (b,4) = 0 := internal_cross b 3 (by decide)
  have h4 : crossings (b,4) (b,5) = 0 := internal_cross b 4 (by decide)
  simp [junctions, h0, h1, h2, h3, h4]

private theorem junctions_slab (a b : Bool) (cs : List Column) :
    junctions (some (a,5)) (slab b ++ cs) = (a == b).toNat + junctions (some (b,5)) cs := by
  change crossings (a,5) (b,0) + _ = _
  rw [seam_cross, ← internal_junctions b cs]
  rfl

private theorem junctions_tail (a : Bool) (w : List Bool) :
    junctions (some (a,5)) (expand w) = (marksFrom a w).count true := by
  induction w generalizing a with
  | nil => rfl
  | cons b rest ih =>
    rw [expand, junctions_slab, ih, marksFrom, List.count_cons]
    cases a <;> cases b <;> simp [Nat.add_comm]

/-- Four-tile crossings calculated from the cells equal the number of marks. -/
theorem junctions_expand (w : List Bool) : junctions none (expand w) = (marks w).count true := by
  cases w with
  | nil => rfl
  | cons b rest =>
    have h : ∀ b : Bool, ∀ cs : List Column, junctions none (slab b ++ cs) = junctions (some (b,5)) cs := by
      intro c cs
      change 0 + _ = _
      rw [Nat.zero_add]; exact internal_junctions c cs
    exact (h b (expand rest)).trans (junctions_tail b rest)

/-- Reflections of the two board axes, in cell-offset coordinates. -/
def upDown (cs : List Column) := cs.map fun c => (!c.1, c.2)
def endForEnd (cs : List Column) := cs.reverse.map fun c => (c.1, 5 - c.2)

private theorem up_slab (b : Bool) : upDown (slab b) = slab (!b) := by cases b <;> rfl
private theorem end_slab (b : Bool) : endForEnd (slab b) = slab b := by cases b <;> rfl

theorem expand_append (u v : List Bool) : expand (u ++ v) = expand u ++ expand v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [expand, ih, List.append_assoc]

theorem upDown_expand (w : List Bool) : upDown (expand w) = expand (w.map Bool.not) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change upDown (slab a ++ expand w) = slab (!a) ++ expand (w.map Bool.not)
    calc upDown (slab a ++ expand w) = upDown (slab a) ++ upDown (expand w) := List.map_append ..
         _ = _ := by rw [up_slab, ih]

theorem endForEnd_expand (w : List Bool) : endForEnd (expand w) = expand w.reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, expand_append]
    change ((slab a ++ expand w).reverse.map _) = _
    rw [List.reverse_append, List.map_append]
    change endForEnd (expand w) ++ endForEnd (slab a) = expand w.reverse ++ expand [a]
    rw [ih, end_slab]; simp [expand]

end Mathar
