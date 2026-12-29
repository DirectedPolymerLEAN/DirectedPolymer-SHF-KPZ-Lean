module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.PlaneLaw
public import DirectedPolymer.PolymerComparisons.Providers.Support.WalkConvTranslation
public import DirectedPolymer.PolymerComparisons.Providers.Support.WalkConvMin
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem B4 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (q : PMF (LatticeSite d)) (N : ℕ),
  ConvexOrder (normalizedPointToPlanePartitionFunctionLaw
    (p.bind (fun x => q.map (fun y => x + y))) ν β hExp N)
    (normalizedPointToPlanePartitionFunctionLaw p ν β hExp N)
) := by
  intro d p ν hν β e q N
  let r := p.bind (fun x => q.map (fun y => x + y))
  obtain ⟨hr, hpos, hi, hmean⟩ := plane_law_facts r ν β e N
  obtain ⟨hp, hpos', hi', hmean'⟩ := plane_law_facts p ν β e N
  apply (A2 _ _ hi hi' (hpos.mono fun _ h => h.le) (hpos'.mono fun _ h => h.le)).mpr
  refine ⟨hmean.trans hmean'.symm, ?_⟩
  intro a ha
  rw [integral_min_plane_law p ν β e N a ha, integral_min_plane_law r ν β e N a ha]
  apply ENNReal.toReal_mono (cap_lintegral_finite _ _ a)
  let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let W := fun η => normalizedPointToPlanePartitionFunction p ν β e η 0 N (Nat.zero_le N) 0
  have hm : Measurable W := (normalized_partitionFunctions_measurable p ν β e
    (fun j (η : ℕ+ × LatticeSite d → ℝ) => η j) 0 N (Nat.zero_le N)
    (fun j _ _ => measurable_pi_apply j) 0).2
  unfold r
  simp_rw [walk_convolution_partition p q]
  exact walk_convolution_min P W hm (referencePathProbability q)
    (referencePathProbability_total q N)
    (fun b η k => η (k.1, k.2 + incrementPrefixSum b k.1.val))
    (fun b => walk_convolution_translation ν (fun t => incrementPrefixSum b t.val))
    (ENNReal.ofReal a)

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
