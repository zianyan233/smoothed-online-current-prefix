module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

open scoped BigOperators

namespace SmoothedPool

variable {ι : Type*} [Fintype ι]

noncomputable def total (f : ι → ℝ) : ℝ := ∑ j, f j

noncomputable def spot (f : ι → ℝ) (j : ι) : ℝ :=
  if total f = 0 then 1 / (Fintype.card ι : ℝ) else f j / total f

theorem weightedSpotSum [Nonempty ι] (f : ι → ℝ) : (∑ j, spot f j) = 1 := by
  classical
  have hcard : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases h : total f = 0
  · simp only [spot, if_pos h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_div_assoc, mul_one, div_self hcard]
  · calc
      (∑ j, spot f j) = (∑ j, f j) / total f := by
        simp only [spot, if_neg h, Finset.sum_div]
      _ = 1 := div_self h

theorem densityZeroEach (f : ι → ℝ) (hf : ∀ j, 0 ≤ f j)
    (h : total f = 0) (j : ι) : f j = 0 := by
  classical
  have hle : f j ≤ total f := by
    unfold total
    exact Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ j)
  rw [h] at hle
  exact le_antisymm hle (hf j)

/-- Planting puts density f_j/q on slot j; relative to the normalized
reference spot law this is the pool-average density times its spot mass. -/
theorem likelihoodIdentity (f : ι → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ι) :
    f j / (Fintype.card ι : ℝ) =
      (total f / (Fintype.card ι : ℝ)) * spot f j := by
  classical
  by_cases h : total f = 0
  · simp [h, densityZeroEach f hf h j]
  · rw [spot, if_neg h]
    simp only [div_eq_mul_inv]
    calc
      f j * (Fintype.card ι : ℝ)⁻¹ =
          (f j * (Fintype.card ι : ℝ)⁻¹) * (total f * (total f)⁻¹) := by
        rw [mul_inv_cancel₀ h, mul_one]
      _ = (total f * (Fintype.card ι : ℝ)⁻¹) * (f j * (total f)⁻¹) := by ac_rfl

/-- For a common label probability at the selected slot, and a common
base-pool mass, the one-step joint density has the same likelihood factor.
No conditional independence of the labels over time is asserted by this
algebraic statement. -/
theorem jointLikelihood (f : ι → ℝ) (hf : ∀ j, 0 ≤ f j) (j : ι)
    (baseMass labelMass : ℝ) :
    baseMass * (f j / (Fintype.card ι : ℝ)) * labelMass =
      (total f / (Fintype.card ι : ℝ)) * (baseMass * spot f j * labelMass) := by
  rw [likelihoodIdentity f hf j]
  ac_rfl

end SmoothedPool

#print axioms SmoothedPool.weightedSpotSum
#print axioms SmoothedPool.densityZeroEach
#print axioms SmoothedPool.likelihoodIdentity
#print axioms SmoothedPool.jointLikelihood
