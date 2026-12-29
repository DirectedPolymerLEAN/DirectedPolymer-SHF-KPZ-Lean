module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedGibbsFactor
public import DirectedPolymer.Foundations.PointToPlanePartitionFunction
public import Mathlib.Basic.ENNReal.BigOperators

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem pathWeight_normalization {d : ℕ+}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) (a : PathIncrements d (n - m)) :
    (pathWeight (normalizedGibbsFactor ν β hExp ω) m n hmn x a).val =
      Real.exp (-((n - m : ℕ) : ℝ) * cgf id ν β) *
        (pathWeight (gibbsFactor β ω) m n hmn x a).val := by
  unfold pathWeight normalizedGibbsFactor normalizedDisorderWeight gibbsFactor
  dsimp only
  simp_rw [Real.exp_sub]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    neg_mul, Real.exp_neg, Real.exp_nat_mul]
  exact div_eq_inv_mul _ _

theorem unnormalizedPolymerWeight_normalization {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) (a : PathIncrements d (n - m)) :
    unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp ω) m n hmn x a =
      ENNReal.ofReal (Real.exp (-((n - m : ℕ) : ℝ) * cgf id ν β)) *
        unnormalizedPolymerWeight p (gibbsFactor β ω) m n hmn x a := by
  unfold unnormalizedPolymerWeight
  rw [pathWeight_normalization, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl

theorem normalized_pointToPoint_eq {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (x y : LatticeSite d) :
    normalizedPointToPointPartitionFunction p ν β hExp ω m n hmn x y =
      pointToPointPartitionFunction p (normalizedGibbsFactor ν β hExp ω) m n hmn x y := by
  classical
  unfold normalizedPointToPointPartitionFunction pointToPointPartitionFunction
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  split_ifs
  · exact (unnormalizedPolymerWeight_normalization p ν β hExp ω m n hmn x a).symm
  · exact mul_zero _

theorem normalized_pointToPlane_eq {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) :
    normalizedPointToPlanePartitionFunction p ν β hExp ω m n hmn x =
      pointToPlanePartitionFunction p (normalizedGibbsFactor ν β hExp ω) m n hmn x := by
  unfold normalizedPointToPlanePartitionFunction pointToPlanePartitionFunction
  apply tsum_congr
  intro y
  exact normalized_pointToPoint_eq p ν β hExp ω m n hmn x y

end
end DirectedPolymer.Internal
