module

public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.TiltedBlocksAndDisorder.NegativeFreeEnergyStrongDisorder
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A1
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.TransitionConcatenation
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPointPartitionFunctionConcatenation
public import DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedPointToPlaneFirstMoment


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def truncatedCollisionGreenFunction {d : ℕ+}
    (p : PMF (LatticeSite d)) (n₀ : ℕ) (x y : LatticeSite d) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range n₀, referenceWalkCollisionProbabilityFromSites p x y (j + 1)

end
end DirectedPolymer
