module

public import Mathlib.Data.Real.Basic

@[expose] public section

namespace SmoothedLedger

/-- A nonnegative initial covered mass and a per-append lower increment
force a lower bound on the final covered mass. Only the first n steps
are assumed to satisfy the increment test. -/
theorem cumulativeCharge (F : ℕ → ℝ) (charge : ℝ) (n : ℕ)
    (hzero : 0 ≤ F 0)
    (hstep : ∀ j : ℕ, j < n → F j + charge ≤ F (j + 1)) :
    (n : ℝ) * charge ≤ F n := by
  induction n with
  | zero =>
      simpa using hzero
  | succ n ih =>
      have hle : (n : ℝ) * charge ≤ F n :=
        ih (fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self n)))
      have hlast : F n + charge ≤ F (n + 1) :=
        hstep n (Nat.lt_succ_self n)
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add hle (le_refl charge)).trans hlast

/-- Under the manuscript's validated per-checkpoint mass bound, n
successful appends require n·(2eβ) units of normalized horizon mass. -/
theorem normalizedAppendCharge (F : ℕ → ℝ) (s : ℕ → ℝ)
    (e beta T : ℝ) (n : ℕ)
    (he : 0 ≤ e) (hT : 0 < T) (hzero : 0 ≤ F 0) (hMass : F n ≤ T)
    (hCheck : ∀ j : ℕ, j < n → beta * T ≤ s j)
    (hPay : ∀ j : ℕ, j < n → F j + 2 * e * s j ≤ F (j + 1)) :
    (n : ℝ) * (2 * e * beta) ≤ 1 := by
  have hstep : ∀ j : ℕ, j < n → F j + (2 * e * beta) * T ≤ F (j + 1) := by
    intro j hj
    have he2 : 0 ≤ 2 * e := mul_nonneg zero_le_two he
    have hcost : (2 * e) * (beta * T) ≤ (2 * e) * s j :=
      mul_le_mul_of_nonneg_left (hCheck j hj) he2
    rw [← mul_assoc] at hcost
    exact (add_le_add (le_refl (F j)) hcost).trans (hPay j hj)
  have hsum : (n : ℝ) * ((2 * e * beta) * T) ≤ T :=
    (cumulativeCharge F ((2 * e * beta) * T) n hzero hstep).trans hMass
  rw [← mul_assoc] at hsum
  have hscaled : ((n : ℝ) * (2 * e * beta)) * T ≤ (1 : ℝ) * T := by
    simpa only [one_mul] using hsum
  exact le_of_not_gt (fun hh => not_le_of_gt (mul_lt_mul_of_pos_right hh hT) hscaled)

/-- An integer cap whose first prohibited append would exceed all mass
cannot be exceeded. -/
theorem appendCap (F : ℕ → ℝ) (s : ℕ → ℝ)
    (e beta T : ℝ) (n K : ℕ)
    (he : 0 ≤ e) (hBeta : 0 ≤ beta) (hT : 0 < T)
    (hzero : 0 ≤ F 0) (hMass : F n ≤ T)
    (hCheck : ∀ j : ℕ, j < n → beta * T ≤ s j)
    (hPay : ∀ j : ℕ, j < n → F j + 2 * e * s j ≤ F (j + 1))
    (hCap : 1 < ((K + 1 : ℕ) : ℝ) * (2 * e * beta)) : n ≤ K := by
  have hsum := normalizedAppendCharge F s e beta T n he hT hzero hMass hCheck hPay
  by_contra hNK
  have hn : K + 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_not_ge hNK)
  have hnR : ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hc : 0 ≤ 2 * e * beta := mul_nonneg (mul_nonneg zero_le_two he) hBeta
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hnR hc).trans hsum)) hCap

end SmoothedLedger

#print axioms SmoothedLedger.cumulativeCharge
#print axioms SmoothedLedger.normalizedAppendCharge
#print axioms SmoothedLedger.appendCap
