module

public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultA4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.InvariancePrinciple.Providers
@[expose] public section

theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  ∀ᵐ η ∂P,
    let ξ := fun j => ω j η
    let w := fun j => (normalizedGibbsFactor ν β hExp ξ j).val
    ∀ (N : ℕ),
      0 < weightedPathExpectation p w x N (fun _ => 1) ∧
      ENNReal.ofReal (weightedPathExpectation p w x N (fun _ => 1)) =
        normalizedPointToPlanePartitionFunction p ν β hExp ξ 0 N (Nat.zero_le _) x ∧
      ∀ (n : ℕ) (hnN : n ≤ N) (a : PathIncrements d (n - 0)),
        ∃ hf : pointToPlanePartitionFunction p (gibbsFactor β ξ)
          0 N ((Nat.zero_le n).trans hnN) x ≠ ∞,
        ENNReal.ofReal (polymerExpectation p w x N
          ({b | ∀ i : Fin (n - 0), b i.val = a i}.indicator (fun _ => 1))) =
          polymerPrefixProbability p (gibbsFactor β ξ) 0 n N (Nat.zero_le _) hnN x hf a
) := @DirectedPolymer.Internal.InvariancePrinciple.Proofs.A4

end
end DirectedPolymer.Internal.InvariancePrinciple.Providers
