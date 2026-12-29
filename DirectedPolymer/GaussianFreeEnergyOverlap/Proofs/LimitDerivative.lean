module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Visits
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
open DirectedPolymer.Internal.FreeEnergy
public section

/-- The logarithm of the path moment generating function is differentiable
throughout the interior of its finite moment domain. Here the domain is all
of the real line. The derivative averages the energy under the polymer law. -/
theorem log_deriv {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (n : ℕ) (z : ℕ+ × LatticeSite d → ℝ)
    (hf : ∀ t, partition p x n t z ≠ ∞) (t : ℝ) :
    HasDerivAt (fun s => Real.log (partition p x n s z).toReal)
      (∑' a, prob p x n t z a * pathEnergy z x n a) t := by
  let q := referenceIncrementDistribution p n
  let H := pathEnergy z x n
  have hset : integrableExpSet H q.toMeasure = Set.univ :=
    Set.eq_univ_of_forall fun s => (partition_mgf p z x n s (hf s)).1
  have ht : t ∈ interior (integrableExpSet H q.toMeasure) := by
    rw [hset, interior_univ]
    exact Set.mem_univ _
  have hd := (analyticAt_cgf ht).differentiableAt.hasDerivAt
  have hi : Integrable (fun a => H a * Real.exp (t * H a)) q.toMeasure := by
    simpa only [pow_one] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1
  have he : (fun s => Real.log (partition p x n s z).toReal) = cgf H q.toMeasure :=
    funext fun s => congrArg Real.log (partition_mgf p z x n s (hf s)).2
  rw [he]
  suffices hsum : deriv (cgf H q.toMeasure) t =
      ∑' a, prob p x n t z a * pathEnergy z x n a by
    rw [← hsum]
    exact hd
  rw [deriv_cgf ht, q.integral_eq_tsum _ hi, ← tsum_div_const]
  have hz : (partition p x n t z).toReal = mgf H q.toMeasure t :=
    (partition_mgf p z x n t (hf t)).2
  refine tsum_congr fun a => ?_
  rw [prob, hz, smul_eq_mul]
  change (q a).toReal * (H a * Real.exp (t * H a)) / mgf H q.toMeasure t =
    (q a).toReal * Real.exp (t * H a) / mgf H q.toMeasure t * H a
  ring

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
