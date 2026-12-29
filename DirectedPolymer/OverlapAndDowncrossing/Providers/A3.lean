module

public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.ResultA3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal BigOperators Topology
universe u
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Providers
@[expose] public section

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1),
  ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (u : ℝ) (hu : 0 ≤ u),
    let w := fun η => gibbsFactor β (fun j => ω j η)
    let R := fun (N : ℕ+) η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
          (Nat.zero_le _) N.property le_rfl
      else 0
    P {η | ENNReal.ofReal u ≤ (⨆ N : ℕ+, ENNReal.ofReal ((N : ℝ) * R N η))} ≤
      ENNReal.ofReal (K * Real.exp (-b * u))
) := @DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs.A3

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Providers
