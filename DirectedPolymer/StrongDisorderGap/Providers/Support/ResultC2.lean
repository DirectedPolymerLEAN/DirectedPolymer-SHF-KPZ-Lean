module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultC1
import Mathlib.Tactic
public import DirectedPolymer.Frozen.ShortBlockTails.NegativeFreeEnergy
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

theorem C2 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (_hStep : ∃ δ : ℝ, 0 < δ ∧
    Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure)
  (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  normalizedFreeEnergy p ν β hExp hAbs < 0
) := by
  intro d Ω _ p ν _ β e P _ ω hi hl hAbs hStep x hSD hStrict
  apply normalizedFreeEnergy_neg_of_logarithmic_short_block_tail p ν β e P ω hi hl hStep _ hAbs
  have h0 := (disorderPhases_iff_canonical p ν β e P ω hi hl 0).2.mpr
    ((disorderPhases_iff_canonical p ν β e P ω hi hl x).2.mp hSD)
  intro loss hLoss
  obtain ⟨C, hC, V, hV, h⟩ := C1.{u} p ν β e hStrict loss hLoss
  refine ⟨C,hC,V,hV,?_⟩
  intro v hv
  obtain ⟨s, hs, ht⟩ := h v hv
  exact ⟨s,hs,by simpa only [Nat.zero_add] using ht Ω P ω hi hl 0 0 h0⟩

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
