module

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
public section

@[expose] noncomputable def differenceStepDistribution {d : ℕ+}
    (p : PMF (LatticeSite d)) : PMF (LatticeSite d) :=
  p.bind (fun x => p.map (fun y => x - y))
end
end DirectedPolymer
