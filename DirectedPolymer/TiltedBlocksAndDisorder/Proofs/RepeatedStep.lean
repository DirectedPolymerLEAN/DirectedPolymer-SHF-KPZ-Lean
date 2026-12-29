module

public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
public section

/-- Retain the trajectory with one repeated step in the partition function.
The selected path has positive probability for every duration. -/
theorem log_lower_of_repeated_step {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (x z : LatticeSite d) (hz : z ∈ p.support)
    (n : ℕ)
    (hfin : normalizedPointToPlanePartitionFunction p ν β hExp ω 0 n (Nat.zero_le n) x < ⊤) :
    -(∑ j : Fin n, (cgf id ν β - Real.log (p z).toReal -
      β * ω (pathArrival 0 n (Nat.zero_le n) x (fun _ => z) j))) ≤
        Real.log (normalizedPointToPlanePartitionFunction p ν β hExp ω
          0 n (Nat.zero_le n) x).toReal := by
  let a : PathIncrements d (n - 0) := fun _ => z
  let w := pathWeight (normalizedGibbsFactor ν β hExp ω) 0 n (Nat.zero_le n) x a
  have hp : 0 < (p z).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff z).mp hz) (p.apply_ne_top z)
  have hle : (p z) ^ n * ENNReal.ofReal w.val ≤
      normalizedPointToPlanePartitionFunction p ν β hExp ω 0 n (Nat.zero_le n) x := by
    have he : referencePathProbability p a = (p z) ^ n := by
      simp only [referencePathProbability, a, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.sub_zero]
    rw [← he, normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum]
    exact ENNReal.le_tsum (f := unnormalizedPolymerWeight p
      (normalizedGibbsFactor ν β hExp ω) 0 n (Nat.zero_le n) x) a
  have h := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal w.property.le] at h
  refine le_trans ?_ (Real.log_le_log (mul_pos (pow_pos hp n) w.property) h)
  rw [Real.log_mul (pow_pos hp n).ne' w.property.ne', Real.log_pow]
  have hw : Real.log w.val =
      ∑ j : Fin n, (β * ω (pathArrival 0 n (Nat.zero_le n) x a j) - cgf id ν β) :=
    FreeEnergy.log_normalized_pathWeight ν β hExp ω n x a
  rw [hw]
  simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
