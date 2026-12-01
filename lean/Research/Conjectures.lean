import Research.BoardCount
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-! Mathar's exact rational identities, in the fraction field of the ring of
formal power series over ℚ. Its embedding is injective. There is no analytic
convergence assumption. The exponent of z is the original board length. -/
namespace Mathar
noncomputable section
open PowerSeries

abbrev SeriesField := FractionRing Series
private abbrev embed := algebraMap Series SeriesField

def z : SeriesField := embed (X : Series)
private abbrev x := z^6

def generating (p : Selection) : SeriesField := embed (gridSeries p)
private def A (p : Selection) : SeriesField := embed (sixfold (ordinary p))
private def R (p : Selection) : SeriesField := embed (sixfold (reversalSeries p))
private def K (q : ℚ) : SeriesField := embed (C ℚ q)

theorem series_embedding_injective : Function.Injective (algebraMap Series SeriesField) :=
  IsFractionRing.injective Series SeriesField

private theorem g_eq (p : Selection) : generating p = K (score p 0) + x*R p := by
  simp only [generating, gridSeries_eq, byLength, boardSeries, sixfold_add, sixfold_C, sixfold_X_mul,
    map_add, map_mul, map_pow, K, x, z, R]

private theorem a_eq (p : Selection) : A p = K (score p 0) + x * (A p + A (shift p 1)) := by
  have h := congrArg (fun f => embed (sixfold f)) (ordinary_eq p)
  simpa only [sixfold_add, sixfold_C, sixfold_X_mul, map_add, map_mul, map_pow, K, z, A] using h

private theorem r_eq (p : Selection) : R p = K (score p 0) +
    x * (K (score p 0 + score p 1) + x*(R p + R (shift p 2) + A (shift p 1))) := by
  have h := congrArg (fun f => embed (sixfold f)) (reversal_eq p)
  simpa only [sixfold_add, sixfold_C, sixfold_X_mul, map_add, map_mul, map_pow, K, z, R, A] using h

private theorem denominators : 1-x ≠ 0 ∧ 1+x ≠ 0 ∧ 1-x^2 ≠ 0 ∧ 1-2*x ≠ 0 ∧ 1-2*x^2 ≠ 0 := by
  have nonzero (s : Series) (h : constantCoeff ℚ s = 1) : embed s ≠ 0 := by
    intro e
    have hs : s = 0 := series_embedding_injective (e.trans (map_zero embed).symm)
    simp [hs] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := nonzero (1-(X:Series)^6) (by simp)
    simp only [map_sub embed, map_add embed, map_mul embed, map_pow embed, map_one embed, map_ofNat embed] at h
    exact h
  · have h := nonzero (1+(X:Series)^6) (by simp)
    simp only [map_sub embed, map_add embed, map_mul embed, map_pow embed, map_one embed, map_ofNat embed] at h
    exact h
  · have h := nonzero (1-((X:Series)^6)^2) (by simp)
    simp only [map_sub embed, map_add embed, map_mul embed, map_pow embed, map_one embed, map_ofNat embed] at h
    exact h
  · have h := nonzero (1-2*(X:Series)^6) (by simp)
    simp only [map_sub embed, map_add embed, map_mul embed, map_pow embed, map_one embed, map_ofNat embed] at h
    exact h
  · have h := nonzero (1-2*((X:Series)^6)^2) (by simp)
    simp only [map_sub embed, map_add embed, map_mul embed, map_pow embed, map_one embed, map_ofNat embed] at h
    exact h

/-- Equation (51), the unrefined series, including the empty board. -/
theorem conjecture25 : generating none = (1+1/(1-2*z^6))/4 + (1+z^6)/(2*(1-2*z^12)) := by
  obtain ⟨_, _, _, d, e⟩ := denominators
  have ha := a_eq none
  have hr := r_eq none
  norm_num [score, shift, K, map_ofNat] at ha hr
  have sa : A none * (1-2*x) = 1 := by linear_combination ha
  have sr : R none * (1-2*x^2) = 1+2*x+x^2*A none := by linear_combination hr
  let D := 1-2*x
  let E := 1-2*x^2
  let i : ℚ →+* SeriesField := embed.comp (C ℚ)
  have lift (k : ℕ) (hk : (k:ℚ) ≠ 0) : (k:SeriesField) ≠ 0 := by
    intro h; apply hk; apply i.injective; simpa only [map_natCast, map_zero] using h
  have four : (4:SeriesField) ≠ 0 := lift 4 (by decide)
  have two : (2:SeriesField) ≠ 0 := lift 2 (by decide)
  have hf := div_mul_cancel₀ (1+1/D) four
  have hb := div_mul_cancel₀ (1+x) (mul_ne_zero two e)
  have hi := div_mul_cancel₀ (1:SeriesField) d
  rw [show z^12 = x^2 by ring, g_eq]
  rw [show K (score none 0) = 1 by simp [K, score]]
  change 1+x*R none = (1+1/D)/4 + (1+x)/(2*E)
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero four d) e)
  dsimp only [D, E] at hf ⊢
  linear_combination (4*x*(1-2*x))*sr + (4*x^3)*sa -
    ((1-2*x)*(1-2*x^2))*hf - (2*(1-2*x))*hb - (1-2*x^2)*hi

private theorem a_next (t : ℤ) (ht : 0 < t) : A (some t)*(1-x) = x*A (some (t-1)) := by
  have h := a_eq (some t)
  have ne : (0:ℤ) ≠ t := by omega
  simp [score, shift, K, ne] at h
  linear_combination h

private theorem r_column (t : ℤ) : R (some t)*(1-x^2) =
    K (score (some t) 0) + x*K (score (some t) 0 + score (some t) 1) +
      x^2*(R (some (t-2)) + A (some (t-1))) := by
  have h := r_eq (some t)
  simp [shift] at h
  linear_combination h

private theorem columns :
    generating (some 0) = 1/(1-x) ∧
    generating (some 1) = x^2/((1+x)*(1-x)^2) ∧
    generating (some 2) = x^3/((1+x)*(1-x)^3) ∧
    generating (some 3) = x^4*(1+x^2)/((1+x)^2*(1-x)^4) ∧
    generating (some 4) = x^5*(1+x^2)/((1+x)^2*(1-x)^5) := by
  obtain ⟨dm, dp, _, _, _⟩ := denominators
  have an : A (some (-1)) = 0 := by simp [A, ordinary_negative (t:=-1) (by decide)]
  have rn : R (some (-1)) = 0 := by simp [R, reversal_negative (t:=-1) (by decide)]
  have rn₂ : R (some (-2)) = 0 := by simp [R, reversal_negative (t:=-2) (by decide)]
  have a₀ : A (some 0)*(1-x) = 1 := by
    have h := a_eq (some 0); norm_num [score, shift, K, an] at h
    linear_combination h
  have u₁ := a_next 1 (by decide); norm_num at u₁
  have u₂ := a_next 2 (by decide); norm_num at u₂
  have u₃ := a_next 3 (by decide); norm_num at u₃
  have a₁ : A (some 1)*(1-x)^2 = x := by linear_combination (1-x)*u₁ + x*a₀
  have a₂ : A (some 2)*(1-x)^3 = x^2 := by linear_combination (1-x)^2*u₂ + x*a₁
  have a₃ : A (some 3)*(1-x)^4 = x^3 := by linear_combination (1-x)^3*u₃ + x*a₂
  have v₀ := r_column 0; have v₁ := r_column 1; have v₂ := r_column 2
  have v₃ := r_column 3; have v₄ := r_column 4
  norm_num [score, K, an, rn, rn₂] at v₀ v₁ v₂ v₃ v₄
  have r₀ : R (some 0)*(1-x) = 1 := by
    apply mul_right_cancel₀ dp; linear_combination v₀
  have r₁ : R (some 1)*(1+x)*(1-x)^2 = x := by
    linear_combination (1-x)*v₁ + x^2*a₀
  have r₂ : R (some 2)*(1+x)*(1-x)^3 = x^2 := by
    linear_combination (1-x)^2*v₂ + x^2*(1-x)*r₀ + x^2*a₁
  have r₃ : R (some 3)*(1+x)^2*(1-x)^4 = x^3*(1+x^2) := by
    linear_combination (1+x)*(1-x)^3*v₃ + x^2*(1-x)*r₁ + x^2*(1+x)*a₂
  have r₄ : R (some 4)*(1+x)^2*(1-x)^5 = x^4*(1+x^2) := by
    linear_combination (1+x)*(1-x)^4*v₄ + x^2*(1-x)*r₂ + x^2*(1+x)*a₃
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (eq_div_iff dm).mpr; rw [g_eq]; norm_num [score, K]; linear_combination x*r₀
  · apply (eq_div_iff (mul_ne_zero dp (pow_ne_zero _ dm))).mpr
    rw [g_eq]; norm_num [score, K]; linear_combination x*r₁
  · apply (eq_div_iff (mul_ne_zero dp (pow_ne_zero _ dm))).mpr
    rw [g_eq]; norm_num [score, K]; linear_combination x*r₂
  · apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ dp) (pow_ne_zero _ dm))).mpr
    rw [g_eq]; norm_num [score, K]; linear_combination x*r₃
  · apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ dp) (pow_ne_zero _ dm))).mpr
    rw [g_eq]; norm_num [score, K]; linear_combination x*r₄

/-- Equation (52), the tatami case. -/
theorem conjecture26 : generating (some 0) = 1/(1-z^6) := columns.1

/-- Equation (53), exactly one four-tile crossing. -/
theorem conjecture27 : generating (some 1) = z^12/((1+z^6)*(1-z^6)^2) := by
  simpa only [show z^12 = x^2 by ring] using columns.2.1

/-- Equation (54), exactly two four-tile crossings. -/
theorem conjecture28 : generating (some 2) = z^18/((1+z^6)*(1-z^6)^3) := by
  simpa only [show z^18 = x^3 by ring] using columns.2.2.1

/-- Equation (55), exactly three four-tile crossings. -/
theorem conjecture29 : generating (some 3) = z^24*(1+z^12)/((1+z^6)^2*(1-z^6)^4) := by
  simpa only [show z^24 = x^4 by ring, show z^12 = x^2 by ring] using columns.2.2.2.1

/-- Equation (56), exactly four four-tile crossings. -/
theorem conjecture30 : generating (some 4) = z^30*(1+z^12)/((1+z^6)^2*(1-z^6)^5) := by
  simpa only [show z^30 = x^5 by ring, show z^12 = x^2 by ring] using columns.2.2.2.2

end
end Mathar
