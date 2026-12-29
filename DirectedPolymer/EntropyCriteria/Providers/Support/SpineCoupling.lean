module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import DirectedPolymer.EntropyCriteria.Providers.Support.SpineRestriction
public import DirectedPolymer.Spine
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

/-- The finite-horizon spine law on one fixed product of sequences.
The coordinate measurability argument follows the library's
`Spine.Proofs.spine_draw_aemeasurable`. -/
lemma spine_field_law {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (N : ℕ) :
    let Q := (Measure.infinitePi (fun _ : ℕ => p.toMeasure)).prod
      (P.prod (Measure.infinitePi (fun _ : ℕ+ => ν.tilted (fun r => β * r))))
    IdentDistrib (fun z : (ℕ → LatticeSite d) × Ω × (ℕ+ → ℝ) =>
        spineEnvironment 0 N (Nat.zero_le _) x (fun i => z.1 i.val)
          (fun j => ω j z.2.1) z.2.2)
      (fun η j => ω j η) Q (sizeBiasedDisorderMeasure p ν β e P ω 0 N (Nat.zero_le _) x) := by
  intro Q
  let μ := ν.tilted (fun r => β * r)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (f := fun r => β * r) e
  let R := P.prod (Measure.infinitePi (fun _ : ℕ+ => μ))
  let B := Measure.pi (fun _ : Fin (N - 0) => p.toMeasure)
  let Y := fun z : PathIncrements d (N - 0) × Ω × (ℕ+ → ℝ) =>
    spineEnvironment 0 N (Nat.zero_le _) x z.1 (fun j => ω j z.2.1) z.2.2
  have hY : AEMeasurable Y (B.prod R) := by
    apply aemeasurable_pi_iff.mpr
    intro j
    have hs : MeasurableSet {a : PathIncrements d (N - 0) |
        j ∈ spineSites 0 N (Nat.zero_le _) x a} := (Set.to_countable _).measurableSet
    have hw : AEMeasurable (fun z => ω j z.2.1) (B.prod R) :=
      ((hl j).aemeasurable_fst.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    obtain ⟨v, hv, hv'⟩ := hw
    refine ⟨fun z => if j ∈ spineSites 0 N (Nat.zero_le _) x z.1 then z.2.2 j.1 else v z,
      Measurable.ite (measurable_fst hs)
        ((measurable_pi_apply j.1).comp (measurable_snd.comp measurable_snd)) hv, ?_⟩
    filter_upwards [hv'] with z hz
    exact congrArg (fun r => if j ∈ spineSites 0 N (Nat.zero_le _) x z.1
      then z.2.2 j.1 else r) hz
  have hω : AEMeasurable (fun η j => ω j η) P :=
    aemeasurable_pi_iff.mpr fun j => (hl j).aemeasurable_fst
  refine spine_restrict_law p R (N - 0) _ Y _ ?_
  refine ⟨hY, hω.mono_ac (withDensity_absolutelyContinuous _ _), ?_⟩
  exact sizeBiasedDisorderMeasure_spine_representation p ν β e P ω hi hl 0 N (Nat.zero_le _) x

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
