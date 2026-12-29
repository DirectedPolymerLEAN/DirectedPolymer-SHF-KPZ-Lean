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
public import DirectedPolymer.InfiniteVolume.Providers.Support.Cylinders
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

variable {E : Type} [MeasurableSpace E] [Countable E] [DecidableEq E] [StandardBorelSpace E] [Nonempty E]

lemma path_kernel {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (m : ℕ)
    (q : Ω → ∀ n : ℕ, m ≤ n → (Fin (n-m) → E) → ℝ≥0∞)
    (hq : ∀ n h a, Measurable (fun η => q η n h a))
    (hc : ∀ᵐ η ∂P, ∀ (n : ℕ) (h : m ≤ n), (∑' a, q η n h a) = 1 ∧
       ∀ (N : ℕ) (hn : n ≤ N) (a : Fin (n-m) → E),
         q η n h a = ∑' b : Fin (N-m) → E,
          if (fun i => b (Fin.castLE (Nat.sub_le_sub_right hn m) i)) = a
          then q η N (h.trans hn) b else 0) :
    ∃ κ : Kernel Ω (ℕ → E), IsMarkovKernel κ ∧ ∀ᵐ η ∂P, ∀ n h a,
      κ η {b | ∀ i : Fin (n-m), b i.val = a i} = q η n h a := by
  let law (η : Ω) (ρ : Measure (ℕ → E)) := ∀ n h a,
    ρ {b | ∀ i : Fin (n-m), b i.val = a i} = q η n h a
  let good (η : Ω) := ∃ ρ, IsProbabilityMeasure ρ ∧ law η ρ
  have hg : ∀ᵐ η ∂P, good η := by
    filter_upwards [hc] with η he
    let μ (n : ℕ) (h : m ≤ n) : PMF (Fin (n-m) → E) :=
      ⟨q η n h, (he n h).1 ▸ ENNReal.summable.hasSum⟩
    have hp (n : ℕ) (h : m ≤ n) (N : ℕ) (hn : n ≤ N) :
        (μ N (h.trans hn)).map (fun b => fun i => b (Fin.castLE (Nat.sub_le_sub_right hn m) i)) =
          μ n h := by
      ext a
      rw [PMF.map_apply]
      exact (tsum_congr fun b => by simp only [μ, eq_comm]; rfl).trans ((he n h).2 N hn a).symm
    obtain ⟨ρ, hi, hρ⟩ := realisePMF m μ hp
    refine ⟨ρ, hi, fun n h a => ?_⟩
    rw [← steps_singleton, hρ n h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  let s := toMeasurable P {η | ¬ good η}
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hz : P s = 0 := (measure_toMeasurable _).trans (ae_iff.mp hg)
  let τ := Measure.dirac (fun _ : ℕ => Classical.arbitrary E)
  have hall (η : Ω) : ∃ ρ, IsProbabilityMeasure ρ ∧
      (η ∈ s → ρ = τ) ∧ (η ∉ s → law η ρ) := by
    by_cases h : η ∈ s
    · exact ⟨τ, by unfold τ; infer_instance, fun _ => rfl, fun hn => (hn h).elim⟩
    · have hh : good η := by
        by_contra hn
        exact h (subset_toMeasurable P {η | ¬ good η} hn)
      obtain ⟨ρ, hi, hy⟩ := hh
      exact ⟨ρ, hi, fun hn => (h hn).elim, fun _ => hy⟩
  choose ρ hi hy using hall
  have hm : Measurable ρ := by
    apply path_measurable m
    intro n hn a
    let c := {b : ℕ → E | ∀ i : Fin (n-m), b i.val = a i}
    have e : (fun η => ρ η c) = fun η => if η ∈ s then τ c else q η n hn a := by
      funext η
      by_cases h : η ∈ s
      · simp only [h, ite_true, (hy η).1 h]
      · simp only [h, ite_false]
        exact (hy η).2 h n hn a
    rw [e]
    exact Measurable.ite hs measurable_const (hq n hn a)
  refine ⟨⟨ρ,hm⟩, ⟨hi⟩, ?_⟩
  filter_upwards [show ∀ᵐ η ∂P, η ∉ s from ae_iff.mpr (by simpa using hz)] with η h
  exact (hy η).2 h

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
