module

public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultB1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Providers
@[expose] public section

theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let R := referenceWalkIncrementLaw p
  let W := fun (n : ℕ) η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
  let Wlim := fun η =>
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
  ∀ (F : ℕ → (ℕ → LatticeSite d) → ℝ) (hF : ∀ n, Measurable (F n))
    (hBound : ∃ C : ℝ, ∀ n b, |F n b| ≤ C) (m : ℕ → ℕ)
    (hW : (∑' n, ∫⁻ η, ENNReal.ofReal |W (m n) η - Wlim η| ∂P) < ∞)
    (hReplace : (∑' n, ∫⁻ z, ENNReal.ofReal
      |F n z.1 - F n (fun i => if i < m n then z.2 i else z.1 i)| ∂(R.prod R)) < ∞),
    ∀ᵐ η ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ,
      |polymerExpectation p (w η) x N (F n) - (∫ b, F n b ∂R)| < ε
) := @DirectedPolymer.Internal.AlmostSureInvariance.Proofs.B1

end
end DirectedPolymer.Internal.AlmostSureInvariance.Providers
