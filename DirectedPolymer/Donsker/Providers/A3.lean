module

public import DirectedPolymer.Donsker.Providers.Support.ResultA3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.Donsker.Providers
@[expose] public section

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure),
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  IsTightMeasureSet (Set.range fun n => (referenceWalkIncrementLaw p).map
    (rescaledWalkPath c (fun j => Real.sqrt j) n))
) := @DirectedPolymer.Internal.Donsker.Proofs.A3

end
end DirectedPolymer.Internal.Donsker.Providers
