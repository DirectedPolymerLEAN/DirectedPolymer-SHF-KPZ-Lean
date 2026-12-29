module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open TopologicalSpace

/- Adapted from the open and closed set arguments in
Mathlib/MeasureTheory/Measure/Portmanteau.lean at 56a005855ea17e0b0958f73ec801ae140b0a1679.
Copyright (c) 2021 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä

This version tests complements of finite unions of basic opens using a
countable family of Lipschitz functions on a common event. -/
lemma meshTests {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (q : Ω → ℕ → ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (h : ∀ F : X → ℝ, (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) →
      (∃ L, LipschitzWith L F) →
      ∀ᵐ η ∂P, ∀ j N : ℕ → ℕ, Tendsto j atTop atTop →
        Tendsto (fun n => ∫ y, F y ∂(q η (j n) (N n) : Measure X)) atTop
          (𝓝 (∫ y, F y ∂(μ : Measure X)))) :
    ∀ᵐ η ∂P, ∀ j N : ℕ → ℕ, Tendsto j atTop atTop →
      Tendsto (fun n => q η (j n) (N n)) atTop (𝓝 μ) := by
  let S := countableBasis X
  let U := {T : Set (Set X) | T.Finite ∧ T ⊆ S}
  have : Countable U := (Set.countable_ofPred_finite_subset
    (countable_countableBasis X)).to_subtype
  let F (s : Set X) (i : ℕ) (x : X) : ℝ :=
    thickenedIndicator (δ := 1 / (i + 1 : ℝ)) (by positivity) sᶜ x
  have hF : ∀ᵐ η ∂P, ∀ T : U, ∀ i : ℕ, ∀ j N : ℕ → ℕ, Tendsto j atTop atTop →
      Tendsto (fun n => ∫ y, F (⋃₀ T.val) i y ∂(q η (j n) (N n) : Measure X)) atTop
          (𝓝 (∫ y, F (⋃₀ T.val) i y ∂(μ : Measure X))) := by
    refine ae_all_iff.mpr fun T => ae_all_iff.mpr fun i => h _ ?_ ?_
    · exact fun x => ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (thickenedIndicator_le_one _ _ _)⟩
    · exact ⟨_, lipschitzWith_thickenedIndicator (δ := 1 / (i + 1 : ℝ))
        (by positivity) (⋃₀ T.val)ᶜ⟩
  filter_upwards [hF] with η hη
  intro j N hj
  let ν := fun n => q η (j n) (N n)
  apply tendsto_of_forall_isOpen_le_liminf_nat
  intro G hG
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) atTop (by simp))
    (by isBoundedDefault)).2 fun r hr => ?_
  obtain ⟨T, hT, hrT, hTG⟩ := μ.exists_lt_measure_biUnion_of_isOpen (S := S)
    (fun u hu x hx => by
      obtain ⟨v,hv,hxv,hvu⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp (hu.mem_nhds hx)
      exact ⟨v,hv,(isOpen_of_mem_countableBasis hv).mem_nhds hxv,hvu⟩) hG hr
  let V : Set X := ⋃ t ∈ T, t
  have hv : IsOpen V := isOpen_biUnion fun t ht => isOpen_of_mem_countableBasis (hT t ht)
  have ht : Tendsto (fun i => ∫ y, F V i y ∂(μ : Measure X)) atTop
      (𝓝 ((μ : Measure X).real Vᶜ)) :=
    tendsto_integral_thickenedIndicator_of_isClosed _ hv.isClosed_compl
      (δs := fun i => 1 / (i + 1 : ℝ))
      (fun _ => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : (μ : Measure X).real Vᶜ < 1 - (r : ℝ) := by
    rw [measureReal_compl hv.measurableSet,probReal_univ]
    exact sub_lt_sub_left (NNReal.coe_lt_coe.mpr hrT) 1
  obtain ⟨i, hi⟩ := (ht.eventually_lt_const hl).exists
  have hvT : ⋃₀ (T : Set (Set X)) = V := by ext; simp [V]
  have ht' := hη ⟨T,T.finite_toSet,fun _ ht => hT _ ht⟩ i j N hj
  simp only [hvT] at ht'
  filter_upwards [ht'.eventually_lt_const hi] with n hn
  refine lt_of_lt_of_le ?_ (ProbabilityMeasure.apply_mono _ hTG)
  have hbound : (ν n : Measure X).real Vᶜ ≤ ∫ y, F V i y ∂(ν n : Measure X) := by
    rw [← integral_indicator_one hv.isClosed_compl.measurableSet]
    refine integral_mono ?_ (integrable_thickenedIndicator _ _) ?_
    · exact (integrable_const _).indicator hv.isClosed_compl.measurableSet
    · have he : _ ≤ F V i :=
        indicator_le_thickenedIndicator (δ := 1 / (i + 1 : ℝ)) (by positivity) Vᶜ
      simpa using! he
  have lt := lt_of_le_of_lt hbound hn
  rw [measureReal_compl hv.measurableSet,probReal_univ] at lt
  have e : (r : ℝ) < (ν n : Measure X).real V := by linarith
  exact NNReal.coe_lt_coe.mp e

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
