module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.Convolution
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.AverageInterval
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open GibbsOverlap OverlapAndLayerRemoval.Proofs

theorem predictiveEndpointOverlap_comparison_with_endpointOverlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (h : pointToPlanePartitionFunction p w m n hmn x ≠ ∞),
  let q := ∑' z : LatticeSite d, (p z).toReal ^ 2
  let R := expectedIntervalOverlap p w m n hmn x h n n hmn le_rfl le_rfl
  let I := predictiveEndpointOverlap p w m (n + 1) (Nat.lt_succ_of_le hmn) x h
  0 < q ∧ q * R ≤ I ∧ I ≤ R
) := by
  intro d p w m n hmn x h q R I
  let r := polymerVisitProbability p w m n hmn x h ⟨n, hmn, le_rfl⟩
  let f := fun z => (p z).toReal
  obtain ⟨hr, _, hb⟩ := polymerVisitProbability_normalization_and_bounds
    p w m n hmn x h ⟨n, hmn, le_rfl⟩
  have sr : Summable (fun z => r z ^ 2) := by
    apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ hr
    intro i
    rw [sq]
    exact mul_le_of_le_one_right (hb i).1 (hb i).2
  have sf : HasSum f 1 := (pmf_real_summable p).hasSum_iff.mpr (pmf_real_sum p)
  have sqf : Summable (fun z => f z ^ 2) := pmf_square_summable p
  obtain ⟨z, hz⟩ := p.support_nonempty
  have hp : 0 < f z := ENNReal.toReal_pos ((p.mem_support_iff z).mp hz) (p.apply_ne_top z)
  refine ⟨sqf.tsum_pos (fun i => sq_nonneg _) z (pow_pos hp 2), ?_⟩
  have e : R = ∑' z, r z ^ 2 :=
    singleton_interval_overlap_eq p w m n hmn x h n hmn le_rfl
  rw [e]
  have hd := endpoint_convolution_sum (fun z => r z ^ 2) (fun z => f z ^ 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) sr sqf
  have hu := endpoint_convolution_sum (fun z => r z ^ 2) f
    (fun _ => sq_nonneg _) (fun _ => ENNReal.toReal_nonneg) sr sf.summable
  have hs := (predictiveEndpointProbability_normalization_and_overlap_bounds
    p w m (n + 1) (Nat.lt_succ_of_le hmn) x h).2.2.1
  have hs' : Summable (fun y => (∑' z, r z * f (y-z)) ^ 2) := hs
  have hbound (y) := endpoint_convolution_square r f hb (pmf_real_bounds p) sf y
  constructor
  · rw [mul_comm, ← hd.tsum_eq]
    exact hd.summable.tsum_le_tsum (fun y => (hbound y).1) hs'
  · exact (hs'.tsum_le_tsum (fun y => (hbound y).2) hu.summable).trans_eq
      (hu.tsum_eq.trans (by rw [sf.tsum_eq, mul_one]))

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
