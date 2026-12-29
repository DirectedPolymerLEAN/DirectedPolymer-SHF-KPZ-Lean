module

public import DirectedPolymer.WeightedCollisionSummability
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import DirectedPolymer.Frozen.Spine.PathTiltedDisorderMeasureSpec

public import DirectedPolymer.RecurrentCollisions.DisorderTiltTotalVariationDistance
public import DirectedPolymer.Frozen.StrongDisorderGap.B1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def referenceWalkCollisionLocalTimeLaplaceTransform {d : ℕ+}
    (p : PMF (LatticeSite d)) (n : ℕ) (b : ℝ) : ℝ :=
  ∑' z : PathIncrements d n × PathIncrements d n,
    (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
      Real.exp (-b * (pathCollisionLocalTime n z.1 z.2 : ℝ))

end
end DirectedPolymer
