module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.StoppedMoments.FirstCrossingTime
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.PolymerComparisons.ConvexOrder
public import DirectedPolymer.PolymerComparisons.NormalizedPointToPlanePartitionFunctionLaw
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal BigOperators Topology
universe u v
namespace DirectedPolymer
@[expose] public section

noncomputable def valueAtFirstCrossing {Ω : Type u} (W : ℕ → Ω → ℝ≥0∞)
    (A : ℝ≥0∞) : Ω → ℝ≥0∞ :=
  let τ := firstCrossingTime W A
  {ζ | τ ζ ≠ ⊤}.indicator (stoppedValue W τ)

end
end DirectedPolymer
