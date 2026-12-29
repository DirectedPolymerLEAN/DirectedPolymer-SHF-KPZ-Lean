module

public import DirectedPolymer.Donsker.Providers.Support.ResultA1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.Donsker.Providers
@[expose] public section

theorem A1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure),
  (referenceWalkCovariance p h₂).PosSemidef ∧
  ∀ a : Fin d.val → ℝ,
    variance (fun z : LatticeSite d => ∑ i, a i * (z i : ℝ)) p.toMeasure =
      ∑ i, ∑ j, a i * referenceWalkCovariance p h₂ i j * a j
) := @DirectedPolymer.Internal.Donsker.Proofs.A1

end
end DirectedPolymer.Internal.Donsker.Providers
