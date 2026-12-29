module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The finite-horizon maximal inequality extends to the event of
crossing a fixed threshold at some time. Only terminal means are used. -/
theorem visit_maximal {J : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} (hj : Submartingale J ℱ P)
    (hn : 0 ≤ J) {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b)
    (hint : ∀ n, (∫ η, J n η ∂P) ≤ ε * b) :
    P.real (⋃ n : ℕ, {η | ε ≤ J n η}) ≤ b := by
  let A := fun n => {η | ε ≤ J n η}
  have ht : Tendsto (fun n => P.real (Set.accumulate A n)) atTop (𝓝 (P.real (⋃ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P (⋃ n, A n))).comp tendsto_measure_iUnion_accumulate
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  let B := {η : Ω | ε ≤ (Finset.range (n+1)).sup' Finset.nonempty_range_add_one fun i => J i η}
  have hs : Set.accumulate A n ⊆ B := by
    intro η hη
    obtain ⟨i,hi,h⟩ := Set.mem_accumulate.mp hη
    exact (show ε ≤ J i η from h).trans
      (Finset.le_sup' (fun t => J t η) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine (measureReal_mono hs).trans ((mul_le_mul_iff_right₀ hε).mp ?_)
  let δ : ℝ≥0 := ⟨ε,hε.le⟩
  have h : (δ : ℝ≥0∞) * P B ≤ ENNReal.ofReal (ε * b) := by
    refine (maximal_ineq hj hn (ε := δ) n).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (setIntegral_le_integral (hj.integrable n) (Eventually.of_forall (hn n))).trans (hint n)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_pos hε hb).le, ENNReal.coe_toReal] at h'
  exact h'

/-- A random variable between zero and one is small in mean as soon as its
probability of exceeding a small positive threshold is small. -/
theorem visit_bounded_integral {f : Ω → ℝ} (hm : Measurable f)
    (hf : ∀ η, f η ∈ Set.Icc (0:ℝ) 1) {t : ℝ} (ht : 0 < t) :
    Integrable f P ∧ (∫ η, f η ∂P) ≤ t + P.real {η | t < f η} := by
  have hi : Integrable f P := by
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun η => by
      rw [Real.norm_of_nonneg (hf η).1]; exact (hf η).2
  let A := {η | t < f η}
  have ha : MeasurableSet A := measurableSet_lt measurable_const hm
  have ha' : Integrable (A.indicator (fun _ => (1:ℝ))) P :=
    (integrable_const _).indicator ha
  have h : (∫ η, f η ∂P) ≤ ∫ η, t + A.indicator (fun _ => (1:ℝ)) η ∂P := by
    refine integral_mono hi ((integrable_const _).add ha') ?_
    intro η
    change f η ≤ t + A.indicator (fun _ => (1:ℝ)) η
    by_cases hη : η ∈ A
    · rw [Set.indicator_of_mem hη]
      exact (hf η).2.trans (le_add_of_nonneg_left ht.le)
    · rw [Set.indicator_of_notMem hη,add_zero]
      exact le_of_not_gt hη
  rw [integral_add (integrable_const _) ha',integral_const,probReal_univ,one_smul,
    integral_indicator_const _ ha,smul_eq_mul,mul_one] at h
  exact ⟨hi,h⟩

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
