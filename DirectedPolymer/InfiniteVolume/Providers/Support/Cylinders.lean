module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.Prefixes
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open Finset Preorder

variable {E : Type} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]

omit [Countable E] in
lemma steps_singleton (l : ℕ) (ρ : Measure (ℕ → E)) (a : Fin l → E) :
    ρ.map (firstSteps l) {a} = ρ {b | ∀ i : Fin l, b i.val = a i} := by
  rw [Measure.map_apply (measurable_firstSteps _) (measurableSet_singleton _)]
  congr 1
  ext b
  change firstSteps l b = a ↔ _
  exact funext_iff

lemma path_unique (m : ℕ) (ρ τ : Measure (ℕ → E)) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure τ]
    (h : ∀ (n : ℕ), m ≤ n → ∀ a : Fin (n-m) → E,
      ρ {b | ∀ i : Fin (n-m), b i.val = a i} = τ {b | ∀ i : Fin (n-m), b i.val = a i}) :
    ρ = τ := by
  have hr (n : ℕ) : ρ.map (frestrictLe (π := fun _ => E) n) =
      τ.map (frestrictLe (π := fun _ => E) n) := by
    apply restrict_of_steps
    have hl (k : ℕ) (hk : m ≤ k) :
        ρ.map (firstSteps (k-m)) = τ.map (firstSteps (k-m)) := by
      apply Measure.ext_of_singleton
      intro a
      rw [steps_singleton, steps_singleton, h k hk]
    have he := hl (m+(n+1)) (Nat.le_add_right _ _)
    rw [show m+(n+1)-m = n+1 by omega] at he
    exact he
  refine Measure.ext fun s hs => ?_
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => ρ t = τ t)
    (s := measurableCylinders (fun _ : ℕ => E)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) (fun t ht => ?_) (fun t mt ht => ?_)
    (fun f dis mf hf => ?_) _ hs
  · obtain ⟨n, S, mS, rfl⟩ : ∃ n S, MeasurableSet S ∧ t = cylinder (Iic n) S := by
      simpa [measurableCylinders_nat] using ht
    have hz := congrArg (fun μ : Measure (Iic n → E) => μ S) (hr n)
    simp only [Measure.map_apply (measurable_frestrictLe (X := fun _ : ℕ => E) n) mS] at hz
    exact hz
  · rw [measure_compl mt (measure_ne_top _ _), measure_compl mt (measure_ne_top _ _),
      ht, measure_univ, measure_univ]
  · rw [measure_iUnion dis mf, measure_iUnion dis mf]
    exact tsum_congr hf

/-- Adapt the measurable-cylinder induction from Mathlib's
ProbabilityTheory.Kernel.measurable_trajFun to countable increments. -/
lemma path_measurable {Ω : Type u} [MeasurableSpace Ω] (m : ℕ)
    (ρ : Ω → Measure (ℕ → E)) [∀ η, IsProbabilityMeasure (ρ η)]
    (h : ∀ (n : ℕ), m ≤ n → ∀ a : Fin (n-m) → E,
      Measurable (fun η => ρ η {b | ∀ i : Fin (n-m), b i.val = a i})) :
    Measurable ρ := by
  have hm (n : ℕ) (hn : m ≤ n) :
      Measurable (fun η => (ρ η).map (firstSteps (n-m))) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [← Measure.tsum_indicator_apply_singleton _ s hs]
    refine Measurable.tsum fun a => ?_
    by_cases ha : a ∈ s
    · simpa only [Set.indicator_of_mem ha, steps_singleton] using h n hn a
    · simp only [Set.indicator_of_notMem ha]
      exact measurable_const
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => Measurable (fun η => ρ η t))
    (s := measurableCylinders (fun _ : ℕ => E)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) (fun t ht => ?_) (fun t mt ht => ?_)
    (fun f dis mf hf => ?_)
  · obtain ⟨n, S, mS, rfl⟩ : ∃ n S, MeasurableSet S ∧ t = cylinder (Iic n) S := by
      simpa [measurableCylinders_nat] using ht
    have he := hm (m+(n+1)) (Nat.le_add_right _ _)
    rw [show m+(n+1)-m = n+1 by omega] at he
    let f (a : Fin (n+1) → E) (i : Iic n) := a ⟨i.val,Nat.lt_succ_of_le (mem_Iic.mp i.property)⟩
    have hf : Measurable f := measurable_of_countable _
    have hj := Measure.measurable_measure.1 he _ (hf mS)
    simp only [Measure.map_apply (measurable_firstSteps _) (hf mS)] at hj
    exact hj
  · simpa [measure_compl mt (measure_ne_top _ _)] using Measurable.const_sub ht _
  · simpa [measure_iUnion dis mf] using Measurable.tsum hf

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
