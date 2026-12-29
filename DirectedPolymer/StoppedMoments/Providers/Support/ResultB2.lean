module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j))
  (x : LatticeSite d) (A : ℝ≥0∞),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  IsStoppingTime (disorderFiltration ω hMeas) (firstCrossingTime W A)
) := by
  intro d p ν _ β hExp Ω _ ω hMeas x A W
  have ha : Adapted (disorderFiltration ω hMeas) W :=
    fun n => (partitionFunctions_measurable_past p ν β hExp ω hMeas 0 n (Nat.zero_le n) x).2
  exact ha.isStoppingTime_hittingAfter measurableSet_Ici

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
