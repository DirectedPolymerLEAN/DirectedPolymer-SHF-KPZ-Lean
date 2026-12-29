module

public import DirectedPolymer.EnvironmentTilts
public import Mathlib.Data.Finset.Preimage
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
public section

/-- Two independent realizations of the same countably indexed family of
marginals have equal joint laws. The measures live on the same space. -/
theorem identDistrib_of_coordinate_laws {κ : Type v} [Countable κ]
    {Ω : Type w} [MeasurableSpace Ω] {P Q : Measure Ω} {Y : κ → Ω → ℝ}
    (hp : iIndepFun Y P) (hq : iIndepFun Y Q)
    (hl : ∀ j, IdentDistrib (Y j) (Y j) P Q) :
    IdentDistrib (fun η j => Y j η) (fun η j => Y j η) P Q := by
  have mp (j) := (hl j).aemeasurable_fst
  have mq (j) := (hl j).aemeasurable_snd
  refine ⟨aemeasurable_pi_iff.mpr mp, aemeasurable_pi_iff.mpr mq, ?_⟩
  rw [hp.map_fun_eq_infinitePi_map₀' mp, hq.map_fun_eq_infinitePi_map₀' mq]
  exact congrArg Measure.infinitePi (funext fun j => (hl j).map_eq)

/-- Under the two tilts, each observed site receives the same parameter.
The preimage indexes the intersection in the coordinates of the observation. -/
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
  intro ι κ _ Ω _ ν _ A t hExp P _ ω hi hl f hf X
  obtain ⟨ind, law⟩ := iIndepFun_and_identDistrib_finite_environment_tilt
    ν A t hExp P ω hi hl
  obtain ⟨subInd, subLaw⟩ := iIndepFun_and_identDistrib_finite_environment_tilt
    (fun j => ν (f j)) (A.preimage f hf.injOn) (fun j => t (f j))
    (fun j hj => hExp (f j) (Finset.mem_preimage.mp hj))
    P (fun j => ω (f j)) (hi.precomp hf) (fun j => hl (f j))
  refine identDistrib_of_coordinate_laws (ind.precomp hf) subInd (fun j => ?_)
  apply (law (f j)).trans
  have h := subLaw j
  simp only [Finset.mem_preimage] at h
  exact h.symm

end
end DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
