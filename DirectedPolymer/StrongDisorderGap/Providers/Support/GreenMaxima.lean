module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.GreenPaths
import Mathlib.Tactic
public import DirectedPolymer.StrongDisorderGap.NormalizedPointToPointPartitionFunctionSupremum
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/-- At a fixed horizon L, multiply every term by the same power a^L.
The remaining L-j factors tend upwards to one. This argument works also
for unbounded sums and does not require the supremum to be attained. -/
theorem green_maxima {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {d : ℕ+}
    {p : PMF (LatticeSite d)} {a : ι → ℝ≥0∞} {q : ι → PMF (LatticeSite d)}
    (ha : Monotone a ∧ iSup a = 1)
    (hq : ∀ z, Monotone (fun i => a i * q i z) ∧ (⨆ i, a i * q i z) = p z)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m L : ℕ) (x : LatticeSite d) :
    let M (r : PMF (LatticeSite d)) :=
      normalizedPointToPlanePartitionFunctionSupremum r ν β hExp ω m L x
    let Mpt (r : PMF (LatticeSite d)) :=
      normalizedPointToPointPartitionFunctionSupremum r ν β hExp ω m L x
    (Monotone (fun i => a i ^ L * M (q i)) ∧ (⨆ i, a i ^ L * M (q i)) = M p) ∧
    (Monotone (fun i => a i ^ L * Mpt (q i)) ∧ (⨆ i, a i ^ L * Mpt (q i)) = Mpt p) := by
  intro M Mpt
  let W (r : PMF (LatticeSite d)) (j : Fin (L+1)) (y : LatticeSite d) :=
    normalizedPointToPointPartitionFunction r ν β hExp ω m (m+j.val) (Nat.le_add_right _ _) x y
  have h (j : Fin (L+1)) (y : LatticeSite d) :
      Monotone (fun i => a i ^ L * W (q i) j y) ∧
        (⨆ i, a i ^ L * W (q i) j y) = W p j y := by
    have hj := green_mul (green_pow ha (L-j.val)) (green_point hq ν β hExp ω m j.val x y)
    simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt),
      one_pow, one_mul, W] using hj
  constructor
  · have ht := green_sup (fun j => green_tsum (h j))
    simpa only [M, normalizedPointToPlanePartitionFunctionSupremum,
      normalizedPointToPlanePartitionFunction, ← ENNReal.tsum_mul_left, ENNReal.mul_iSup, W]
      using ht
  · have ht := green_sup (fun j => green_sup (h j))
    simpa only [Mpt, normalizedPointToPointPartitionFunctionSupremum, ENNReal.mul_iSup, W]
      using ht

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
