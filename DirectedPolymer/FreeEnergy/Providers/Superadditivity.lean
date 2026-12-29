module

public import DirectedPolymer.RandomEnvironment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Order.Filter.AtTopBot.Basic

public import DirectedPolymer.FreeEnergy.NormalizedFiniteFreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedPointToPointPartitionFunctionMomentSum

public import DirectedPolymer.FreeEnergy.Proofs.Superadditivity

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergy
public section


theorem expected_log_normalizedPointToPlanePartitionFunction_superadditive : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  ∀ (x : LatticeSite d) (m n : ℕ+),
    (m : ℝ) * normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x m +
      (n : ℝ) * normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x n ≤
      ((m + n : ℕ+) : ℝ) * normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x (m + n)
) := by
  exact finite_free_energy_superadditive

end
end DirectedPolymer.Internal.FreeEnergy
