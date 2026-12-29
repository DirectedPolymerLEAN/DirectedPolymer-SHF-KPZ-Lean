module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.LimitRecursion
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


variable {Ω α γ : Type*} {F G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → γ}

/-- The past and the incoming layer have the same joint law if the layer
is read on an independent copy of the space. -/
theorem fresh_pair (hF : F ≤ mΩ) (hG : G ≤ mΩ) (hi : Indep F G P)
    (hx : Measurable[F] X) (hy : Measurable[G] Y) :
    IdentDistrib (fun η => (X η, Y η)) (fun z : Ω × Ω => (X z.1, Y z.2)) P (P.prod P) := by
  have h := hx.mono hF le_rfl
  have k := hy.mono hG le_rfl
  have hind : IndepFun X Y P := indep_of_indep_of_le hi hx.comap_le hy.comap_le
  exact ⟨(h.prodMk k).aemeasurable, ((h.comp measurable_fst).prodMk
    (k.comp measurable_snd)).aemeasurable, (hind.map_prod_eq_prod_map_map
      h.aemeasurable k.aemeasurable).trans (Measure.map_prod_map P P h k)⟩

/-- Fubini's theorem with the first variable fixed gives a version of the
conditional expectation. The event in the defining set integral is attached
to the past before using independence. -/
theorem fresh_cond (hF : F ≤ mΩ) (hG : G ≤ mΩ) (hi : Indep F G P)
    (hx : Measurable[F] X) (hy : Measurable[G] Y)
    (f : α × γ → ℝ) (hf : Measurable f)
    (hint : Integrable (fun z : Ω × Ω => f (X z.1,Y z.2)) (P.prod P)) :
    Integrable (fun η => f (X η,Y η)) P ∧
      P[fun η => f (X η,Y η) | F] =ᵐ[P] fun η => ∫ ξ, f (X η,Y ξ) ∂P := by
  have he := (fresh_pair hF hG hi hx hy).comp hf
  have h₁ : Integrable (fun η => f (X η,Y η)) P := he.integrable_iff.mpr hint
  have h₂ : Integrable (fun η => ∫ ξ, f (X η,Y ξ) ∂P) P := hint.integral_prod_left
  have hmeas : StronglyMeasurable (fun a => ∫ ξ, f (a,Y ξ) ∂P) :=
    (hf.comp (measurable_fst.prodMk ((hy.mono hG le_rfl).comp
      measurable_snd))).stronglyMeasurable.integral_prod_right'
  refine ⟨h₁,(ae_eq_condExp_of_forall_setIntegral_eq hF h₁ (fun _ _ _ => h₂.integrableOn)
    ?_ (hmeas.comp_measurable hx).aestronglyMeasurable).symm⟩
  intro s hs _
  have hs' : MeasurableSet s := hF s hs
  let U := s.indicator (fun _ => (1:ℝ))
  have hu : Measurable[F] U := measurable_const.indicator hs
  have he' : IdentDistrib (fun η => U η * f (X η,Y η))
      (fun z : Ω × Ω => U z.1 * f (X z.1,Y z.2)) P (P.prod P) :=
    (fresh_pair hF hG hi (hu.prodMk hx) hy).comp (u := fun a : (ℝ × α) × γ => a.1.1 * f (a.1.2,a.2))
      ((measurable_fst.comp measurable_fst).mul
        (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hi' : Integrable (fun η => U η * f (X η,Y η)) P := by
    apply h₁.bdd_mul (hu.mono hF le_rfl).aestronglyMeasurable (c := 1)
    exact Eventually.of_forall fun η => by by_cases hη : η ∈ s <;> simp [U,hη]
  rw [← integral_indicator hs', ← integral_indicator hs']
  have hh := he'.integral_eq.trans (integral_prod _ (he'.integrable_iff.mp hi'))
  have heq (η : Ω) (g : Ω → ℝ) : U η * g η = s.indicator g η := by
    by_cases hη : η ∈ s <;> simp [U,hη]
  simp only [integral_const_mul] at hh
  simp_rw [← heq]
  exact hh.symm


theorem fresh_square (hF : F ≤ mΩ) (hG : G ≤ mΩ) (hi : Indep F G P)
    (hx : Measurable[F] X) (hy : Measurable[G] Y)
    (f : α × γ → ℝ) (hf : Measurable f) {B : ℝ}
    (h : ∀ᵐ η ∂P, Integrable (fun ξ => f (X η,Y ξ)^2) P ∧
        (∫ ξ, f (X η,Y ξ)^2 ∂P) ≤ B) :
    MemLp (fun η => f (X η,Y η)) 2 P ∧
    (P[fun η => f (X η,Y η) | F] =ᵐ[P] fun η => ∫ ξ, f (X η,Y ξ) ∂P) ∧
    (P[fun η => f (X η,Y η)^2 | F] =ᵐ[P] fun η => ∫ ξ, f (X η,Y ξ)^2 ∂P) := by
  let T := fun z : Ω × Ω => f (X z.1, Y z.2)
  have ht : Measurable T := hf.comp (((hx.mono hF le_rfl).comp measurable_fst).prodMk
    ((hy.mono hG le_rfl).comp measurable_snd))
  have hsq : Integrable (fun z => T z ^ 2) (P.prod P) := by
    refine (integrable_prod_iff (ht.pow_const 2).aestronglyMeasurable).mpr
      ⟨h.mono fun _ a => a.1, ?_⟩
    apply (integrable_const B).mono' (ht.pow_const 2).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [h] with η hη
    simp only [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
      (integral_nonneg (fun ξ => sq_nonneg (T (η,ξ))))]
    exact hη.2
  have hM := (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr hsq
  have hl := fresh_cond hF hG hi hx hy f hf (hM.integrable (by norm_num))
  have hu := fresh_cond hF hG hi hx hy _ (hf.pow_const 2) hsq
  exact ⟨(memLp_two_iff_integrable_sq hl.1.1).mpr hu.1, hl.2, hu.2⟩

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
