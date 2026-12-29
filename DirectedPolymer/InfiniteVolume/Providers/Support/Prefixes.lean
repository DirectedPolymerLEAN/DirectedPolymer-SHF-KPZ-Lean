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
public import DirectedPolymer.InfiniteVolume.Providers.Support.Trajectories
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

variable {E : Type} [MeasurableSpace E]

@[expose] def firstSteps (l : ℕ) (b : ℕ → E) : Fin l → E := fun i => b i.val

@[fun_prop] lemma measurable_firstSteps (l : ℕ) :
    Measurable (firstSteps (E := E) l) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply _

lemma restrict_of_steps (n : ℕ) (μ ν : Measure (ℕ → E))
    (h : μ.map (firstSteps (n+1)) = ν.map (firstSteps (n+1))) :
    μ.map (frestrictLe (π := fun _ => E) n) = ν.map (frestrictLe (π := fun _ => E) n) := by
  let f (a : Fin (n+1) → E) (i : Iic n) := a ⟨i.val, Nat.lt_succ_of_le (mem_Iic.mp i.property)⟩
  have hf : Measurable f := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have z := congrArg (Measure.map f) h
  rw [Measure.map_map hf (measurable_firstSteps _),
    Measure.map_map hf (measurable_firstSteps _)] at z
  exact z

lemma steps_of_restrict (l : ℕ) (μ ν : Measure (ℕ → E))
    (h : μ.map (frestrictLe (π := fun _ => E) l) = ν.map (frestrictLe (π := fun _ => E) l)) :
    μ.map (firstSteps l) = ν.map (firstSteps l) := by
  let f (a : Iic l → E) (i : Fin l) := a ⟨i.val, mem_Iic.mpr i.isLt.le⟩
  have hf : Measurable f := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have z := congrArg (Measure.map f) h
  rw [Measure.map_map hf (measurable_frestrictLe _),
    Measure.map_map hf (measurable_frestrictLe _)] at z
  exact z

variable [StandardBorelSpace E] [Countable E] [Nonempty E]

lemma realisePMF (m : ℕ) (μ : ∀ n : ℕ, m ≤ n → PMF (Fin (n-m) → E))
    (hc : ∀ n h N (hn : n ≤ N),
      (μ N (h.trans hn)).map (fun b => fun i => b (Fin.castLE (Nat.sub_le_sub_right hn m) i)) =
        μ n h) :
    ∃ ρ : Measure (ℕ → E), IsProbabilityMeasure ρ ∧
      ∀ n h, ρ.map (firstSteps (n-m)) = (μ n h).toMeasure := by
  let pad (l : ℕ) (a : Fin l → E) (i : ℕ) : E :=
    if h : i < l then a ⟨i,h⟩ else Classical.arbitrary E
  let ν (j : ℕ) := (μ (m+(j+1)) (Nat.le_add_right m _)).toMeasure.map (pad (m+(j+1)-m))
  have hp (n : ℕ) (h : m ≤ n) (j : ℕ) (hj : n ≤ m+(j+1)) :
      (ν j).map (firstSteps (n-m)) = (μ n h).toMeasure := by
    have f : firstSteps (E := E) (n-m) ∘ pad (m+(j+1)-m) =
        (fun b => fun i => b (Fin.castLE (Nat.sub_le_sub_right hj m) i)) := by
      funext b i
      have hi := lt_of_lt_of_le i.isLt (Nat.sub_le_sub_right hj m)
      simp only [Function.comp_apply, firstSteps, pad, hi, dite_true, Fin.castLE]
    unfold ν
    rw [Measure.map_map (measurable_firstSteps _) (measurable_of_countable _),
      f, PMF.toMeasure_map _ _ (measurable_of_countable _), hc n h _ hj]
  have hv (j : ℕ) : IsProbabilityMeasure (ν j) := by unfold ν; infer_instance
  have he (j : ℕ) : (ν (j+1)).map (frestrictLe (π := fun _ => E) j) =
      (ν j).map (frestrictLe (π := fun _ => E) j) := by
    apply restrict_of_steps
    have h := (hp (m+(j+1)) (Nat.le_add_right m _) (j+1) (by omega)).trans
      (hp (m+(j+1)) (Nat.le_add_right m _) j le_rfl).symm
    rw [show m+(j+1)-m = j+1 by omega] at h
    exact h
  obtain ⟨ρ, hi, hρ⟩ := extendFinitePaths ν he
  exact ⟨ρ, hi, fun n h => (steps_of_restrict _ _ _ (hρ (n-m))).trans (hp n h (n-m) (by omega))⟩

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
