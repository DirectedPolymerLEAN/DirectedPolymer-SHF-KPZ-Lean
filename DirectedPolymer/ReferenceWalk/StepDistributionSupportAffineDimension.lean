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

@[expose] noncomputable def stepDistributionSupportAffineDimension {d : ℕ+}
    (p : PMF (LatticeSite d)) : ℕ :=
  Module.finrank ℝ
    (affineSpan ℝ
      ((fun x : LatticeSite d => (fun i : Fin (d : ℕ) => (x i : ℝ))) ''
        p.support)).direction
end
end DirectedPolymer
