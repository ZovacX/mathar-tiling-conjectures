import Research.Geometry

namespace Mathar

def decodeTail (a : Bool) : List Bool → List Bool
  | [] => []
  | d :: ds => let b := if d then a else !a; b :: decodeTail b ds

theorem decode_marks (a : Bool) (w : List Bool) : decodeTail a (marksFrom a w) = w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => cases a <;> cases b <;> simp [marksFrom, decodeTail, ih]

theorem marks_decode (a : Bool) (d : List Bool) : marksFrom a (decodeTail a d) = d := by
  induction d generalizing a with
  | nil => rfl
  | cons b d ih => cases b <;> cases a <;> simp [marksFrom, decodeTail, ih]

theorem length_decode (a : Bool) (d : List Bool) : (decodeTail a d).length = d.length := by
  induction d generalizing a with
  | nil => rfl
  | cons b d ih => simp [decodeTail, ih]

theorem length_marksFrom (a : Bool) (w : List Bool) : (marksFrom a w).length = w.length := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => simp [marksFrom, ih]

private theorem complement_marks (a : Bool) (w : List Bool) :
    marksFrom (!a) (w.map Bool.not) = marksFrom a w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    have tail := ih b
    cases a <;> cases b <;> simp_all [marksFrom]

theorem marks_complement (w : List Bool) : marks (w.map Bool.not) = marks w := by
  cases w with
  | nil => rfl
  | cons b w => exact complement_marks b w

private theorem marksFrom_end (p : List Bool) (s a b : Bool) :
    marksFrom s (p ++ [a,b]) = marksFrom s (p ++ [a]) ++ [a == b] := by
  induction p generalizing s with
  | nil => rfl
  | cons h p ih => simp [marksFrom, ih]

private theorem marks_end (p : List Bool) (a b : Bool) :
    marks (p ++ [a,b]) = marks (p ++ [a]) ++ [a == b] := by
  cases p with
  | nil => rfl
  | cons h p => exact marksFrom_end p h a b

theorem marks_reverse : ∀ w : List Bool, marks w.reverse = (marks w).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    have ih := marks_reverse (b :: w)
    rw [List.reverse_cons] at ih
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
    have h := marks_end w.reverse b a
    change marks (w.reverse ++ [b,a]) = _
    rw [h, ih]
    change _ = ((a == b) :: marksFrom b w).reverse
    rw [List.reverse_cons]; cases a <;> cases b <;> rfl

private theorem unmark {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (h : marks u = marks v) : v = u ∨ v = u.map Bool.not := by
  cases u with
  | nil => contradiction
  | cons a u =>
    cases v with
    | nil => contradiction
    | cons b v =>
      change marksFrom a u = marksFrom b v at h
      by_cases e : b = a
      · subst b; left; exact congrArg (a :: ·) (by simpa [decode_marks] using congrArg (decodeTail a) h.symm)
      · have eb : b = !a := by cases a <;> cases b <;> simp_all
        subst b; right
        have h' : marksFrom (!a) v = marksFrom (!a) (u.map Bool.not) := h.symm.trans (complement_marks a u).symm
        exact congrArg ((!a) :: ·) (by simpa [decode_marks] using congrArg (decodeTail (!a)) h')

/-- The four actual isometries of a nonempty tileable five-row board. -/
def Congruent (u v : List Column) : Prop :=
  v = u ∨ v = upDown u ∨ v = endForEnd u ∨ v = upDown (endForEnd u)

def Reversal (u v : List Bool) : Prop := v = u ∨ v = u.reverse

/-- Complete classification of physical tilings at every positive tileable length. -/
theorem congruent_iff {u v : List Bool} (hu : u ≠ []) (hv : v ≠ []) :
    Congruent (expand u) (expand v) ↔ Reversal (marks u) (marks v) := by
  unfold Congruent Reversal
  rw [upDown_expand, endForEnd_expand, upDown_expand]
  constructor
  · intro h
    rcases h with e | e | e | e
    · exact Or.inl (congrArg marks (expand_injective e))
    · exact Or.inl ((congrArg marks (expand_injective e)).trans (marks_complement u))
    · exact Or.inr ((congrArg marks (expand_injective e)).trans (marks_reverse u))
    · exact Or.inr (((congrArg marks (expand_injective e)).trans (marks_complement u.reverse)).trans (marks_reverse u))
  · intro h
    rcases h with e | e
    · rcases unmark hu hv e.symm with h | h
      · exact Or.inl (congrArg expand h)
      · exact Or.inr (Or.inl (congrArg expand h))
    · have hrev : u.reverse ≠ [] := by simpa using hu
      rcases unmark hrev hv ((marks_reverse u).trans e.symm) with h | h
      · exact Or.inr (Or.inr (Or.inl (congrArg expand h)))
      · exact Or.inr (Or.inr (Or.inr (congrArg expand h)))

theorem mem_words {w : List Bool} {n : Nat} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih => cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

/-- Every proposed mark string is realized by an actual covering, with the stated crossing count. -/
theorem realizes (d : List Bool) : ∃ w : List Bool, expand w ∈ boards (6*(d.length+1)) ∧
    w ≠ [] ∧ marks w = d ∧ junctions none (expand w) = d.count true := by
  refine ⟨false :: decodeTail false d, ?_, by simp, marks_decode false d, ?_⟩
  · rw [boards_multiple, List.mem_map]; exact ⟨_, mem_words.mpr (by simp [length_decode]), rfl⟩
  · rw [junctions_expand]; exact congrArg (List.count true) (marks_decode false d)

end Mathar
