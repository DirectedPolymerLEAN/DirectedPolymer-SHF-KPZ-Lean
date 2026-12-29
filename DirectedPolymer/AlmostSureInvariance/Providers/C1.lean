module

public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultC1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Providers
@[expose] public section

theorem C1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν),
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1 →
  ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (x : LatticeSite d),
      let W := fun (n : ℕ) η =>
        (normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
      let Wlim := fun η =>
        (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
      ∀ m : ℕ+, (∫⁻ η, ENNReal.ofReal |W (m : ℕ) η - Wlim η| ∂P) ≤
          ENNReal.ofReal (C * Real.rpow (m : ℝ) (-(1 / 4 : ℝ)))
) := @DirectedPolymer.Internal.AlmostSureInvariance.Proofs.C1

end
end DirectedPolymer.Internal.AlmostSureInvariance.Providers
