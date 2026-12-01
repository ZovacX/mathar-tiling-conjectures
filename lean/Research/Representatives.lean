import Research.Words
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup

/-! An independent enumeration peels the two outer marks. Equal ends reduce to
another reversal class. Unequal ends have a unique orientation with false first. -/
namespace Mathar

def wrap (a b : Bool) (w : List Bool) := a :: (w ++ [b])

@[simp] theorem wrap_reverse (a b : Bool) (w : List Bool) :
    (wrap a b w).reverse = wrap b a w.reverse := by simp [wrap]

@[simp] theorem wrap_inj {a b c d : Bool} {u v : List Bool} :
    wrap a b u = wrap c d v ↔ a = c ∧ b = d ∧ u = v := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    exact ⟨h₁, by simpa using List.append_inj_right' h₂ rfl, List.append_inj_left' h₂ rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

@[simp] theorem wrap_length (a b : Bool) (w : List Bool) : (wrap a b w).length = w.length+2 := by simp [wrap]

def canonical : List Bool → List Bool :=
  List.bidirectionalRec [] (fun a => [a]) fun a w b inner =>
    if a = b then wrap a b inner else if a then wrap false true w.reverse else wrap false true w

@[simp] theorem canonical_empty : canonical [] = [] := by simp [canonical]
@[simp] theorem canonical_single (a : Bool) : canonical [a] = [a] := by simp [canonical]
@[simp] theorem canonical_wrap (a b : Bool) (w : List Bool) : canonical (wrap a b w) =
    if a = b then wrap a b (canonical w) else if a then wrap false true w.reverse else wrap false true w := by
  simp [canonical, wrap]

theorem canonical_spec (w : List Bool) : Reversal w (canonical w) := by
  induction w using List.bidirectionalRec with
  | nil => exact Or.inl canonical_empty
  | singleton a => exact Or.inl (canonical_single a)
  | cons_append a w b ih =>
    change Reversal (wrap a b w) (canonical (wrap a b w))
    rcases ih with h | h <;> cases a <;> cases b <;> simp [Reversal, h]

theorem canonical_reverse (w : List Bool) : canonical w.reverse = canonical w := by
  induction w using List.bidirectionalRec with
  | nil => rfl
  | singleton a => rfl
  | cons_append a w b ih =>
    change canonical (wrap a b w).reverse = canonical (wrap a b w)
    cases a <;> cases b <;> simp [ih]

def representatives : Nat → List (List Bool)
  | 0 => [[]]
  | 1 => [[false], [true]]
  | n+2 => (representatives n).map (wrap false false) ++
           (representatives n).map (wrap true true) ++ (words n).map (wrap false true)

@[simp] private theorem in_wrapped {a b c d : Bool} {u : List Bool} {xs : List (List Bool)} :
    wrap a b u ∈ xs.map (wrap c d) ↔ c=a ∧ d=b ∧ u ∈ xs := by
  constructor
  · intro h; obtain ⟨v, hv, e⟩ := List.mem_map.mp h
    obtain ⟨h₁,h₂,rfl⟩ := wrap_inj.mp e
    exact ⟨h₁,h₂,hv⟩
  · rintro ⟨rfl,rfl,h⟩; exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem canonical_mem (w : List Bool) : canonical w ∈ representatives w.length := by
  induction w using List.bidirectionalRec with
  | nil => simp [representatives]
  | singleton a => cases a <;> simp [representatives]
  | cons_append a w b ih =>
    change canonical (wrap a b w) ∈ representatives (wrap a b w).length
    cases a <;> cases b <;> simp [representatives, ih, mem_words]

theorem representatives_sound : ∀ n w, w ∈ representatives n → canonical w = w ∧ w.length = n
  | 0, _, h => by simp [representatives] at h; subst_vars; simp
  | 1, _, h => by simp [representatives] at h; rcases h with rfl | rfl <;> simp
  | n+2, _, h => by
    simp only [representatives, List.mem_append, List.mem_map] at h
    rcases h with ((⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩)
    · obtain ⟨hc,hl⟩ := representatives_sound n w hw; simp [hc,hl]
    · obtain ⟨hc,hl⟩ := representatives_sound n w hw; simp [hc,hl]
    · simp [mem_words.mp hw]

private theorem words_nodup : ∀ n, (words n).Nodup
  | 0 => by decide
  | n+1 => by
    apply List.nodup_append.mpr
    refine ⟨(words_nodup n).map (by intro a b h; exact (List.cons.inj h).2),
      (words_nodup n).map (by intro a b h; exact (List.cons.inj h).2), ?_⟩
    intro w hw hw'; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
    simp at hw'

private theorem wrapped_nodup (a b : Bool) {xs : List (List Bool)} (h : xs.Nodup) :
    (xs.map (wrap a b)).Nodup := h.map (fun _ _ e => (wrap_inj.mp e).2.2)

private theorem different_ends {a b c d : Bool} (h : ¬(c=a ∧ d=b)) (xs ys : List (List Bool)) :
    (xs.map (wrap a b)).Disjoint (ys.map (wrap c d)) := by
  intro w hw hw'; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
  obtain ⟨h₁,h₂,_⟩ := in_wrapped.mp hw'; exact h ⟨h₁,h₂⟩

theorem representatives_nodup : ∀ n, (representatives n).Nodup
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨wrapped_nodup _ _ (representatives_nodup n),
      wrapped_nodup _ _ (representatives_nodup n), different_ends (by decide) _ _⟩,
      wrapped_nodup _ _ (words_nodup n), ?_⟩
    intro w hw h'; rcases List.mem_append.mp hw with h | h
    · exact different_ends (a:=false) (b:=false) (c:=false) (d:=true) (by decide) _ _ h h'
    · exact different_ends (a:=true) (b:=true) (c:=false) (d:=true) (by decide) _ _ h h'

/-- The list contains exactly one member of every reversal class. -/
theorem unique_representative (w : List Bool) :
    ∃! v, v ∈ representatives w.length ∧ Reversal w v := by
  refine ⟨canonical w, ⟨canonical_mem w, canonical_spec w⟩, ?_⟩
  rintro v ⟨hv, e⟩
  have h := (representatives_sound _ v hv).1
  rcases e with rfl | rfl
  · exact h.symm
  · exact h.symm.trans (canonical_reverse w)

/-- Draw a specific representative of a mark string, choosing the first slab false. -/
def draw (d : List Bool) := expand (false :: decodeTail false d)

theorem draw_sound {n : Nat} {d : List Bool} (h : d ∈ representatives n) :
    draw d ∈ boards (6*(n+1)) ∧ junctions none (draw d) = d.count true := by
  obtain ⟨_, hl⟩ := representatives_sound n d h
  constructor
  · rw [boards_multiple]; apply List.mem_map.mpr
    exact ⟨_, mem_words.mpr (by simp [length_decode, hl]), rfl⟩
  · rw [draw, junctions_expand]; exact congrArg (List.count true) (marks_decode false d)

/-- Every physical tiling has exactly one representative index, at every positive tileable length. -/
theorem board_orbit {n : Nat} {c : List Column} (hc : c ∈ boards (6*(n+1))) :
    ∃! d, d ∈ representatives n ∧ Congruent c (draw d) := by
  rw [boards_multiple] at hc
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
  have hl := mem_words.mp hw
  cases w with
  | nil => simp at hl
  | cons b w =>
    have hl' : (marks (b :: w)).length = n := (length_marksFrom b w).trans (by simpa using hl)
    have equiv (d : List Bool) : Congruent (expand (b :: w)) (draw d) ↔ Reversal (marks (b :: w)) d := by
      change Congruent _ (expand (false :: decodeTail false d)) ↔ _
      rw [congruent_iff (by simp) (by simp)]
      change Reversal _ (marksFrom false (decodeTail false d)) ↔ _
      rw [marks_decode]
    obtain ⟨v, ⟨hv, he⟩, only⟩ := unique_representative (marks (b :: w))
    rw [hl'] at hv only
    exact ⟨v, ⟨hv, (equiv v).mpr he⟩, fun d h => only d ⟨h.1, (equiv d).mp h.2⟩⟩

end Mathar
