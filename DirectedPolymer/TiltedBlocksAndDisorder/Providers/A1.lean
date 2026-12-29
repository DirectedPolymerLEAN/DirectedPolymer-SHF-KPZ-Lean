module

public import DirectedPolymer.TiltedBlocksAndDisorder.Proofs.Restriction

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.TiltedBlocksAndDisorder.Providers
public section

theorem identDistrib_restrict_finite_environment_tilt : (
∀ {ι : Type u} {κ : Type v} [Countable κ] {Ω : Type w} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun r : ℝ => Real.exp (t j * r)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j))
  (f : κ → ι) (hf : Function.Injective f),
  let X := fun η j => ω (f j) η
  IdentDistrib X X
    (P.tilted (fun η => ∑ j ∈ A, t j * ω j η))
    (P.tilted (fun η => ∑ j ∈ A.preimage f hf.injOn, t (f j) * ω (f j) η))
) := by
  exact @DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs.identDistrib_restrict_finite_environment_tilt

end
end DirectedPolymer.Internal.TiltedBlocksAndDisorder.Providers
