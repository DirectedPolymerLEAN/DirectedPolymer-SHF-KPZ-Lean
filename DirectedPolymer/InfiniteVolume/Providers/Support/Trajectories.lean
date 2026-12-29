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
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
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
open scoped ProbabilityTheory

variable {E : Type} [MeasurableSpace E]

private lemma initialMarginal (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ]
    (κ : (n : ℕ) → Kernel (Iic n → E) E) [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ => E) (μ.map (fun b => b 0)) κ).map
      (frestrictLe (π := fun _ => E) 0) = μ.map (frestrictLe (π := fun _ => E) 0) := by
  rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe_of_le le_rfl, Measure.deterministic_comp_eq_map,
    Measure.map_map (measurable_frestrictLe₂ (X := fun _ : ℕ => E) (le_refl (0 : ℕ))) (by fun_prop),
    Measure.map_map ((measurable_frestrictLe₂ (X := fun _ : ℕ => E) (le_refl (0 : ℕ))).comp (MeasurableEquiv.piUnique (fun _ : Iic (0 : ℕ) => E)).symm.measurable) (by fun_prop)]
  congr 1
  funext b j
  have h : j.val = 0 := Nat.eq_zero_of_le_zero (mem_Iic.mp j.property)
  simp [Function.comp_def, frestrictLe, frestrictLe₂, MeasurableEquiv.piUnique_symm_apply, h]

private lemma stepMarginal (n : ℕ) (μ ν : Measure (ℕ → E))
    (he : μ.map (fun b => (frestrictLe (π := fun _ => E) n b, b (n+1))) =
      ν.map (fun b => (frestrictLe (π := fun _ => E) n b, b (n+1)))) :
    μ.map (frestrictLe (π := fun _ => E) (n+1)) =
      ν.map (frestrictLe (π := fun _ => E) (n+1)) := by
  let append (q : (Iic n → E) × E) (j : Iic (n+1)) :=
    if h : j.val ≤ n then q.1 ⟨j.val,mem_Iic.mpr h⟩ else q.2
  have hm : Measurable append := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases h : j.val ≤ n
    · simpa only [append, h, dite_true, Function.comp_def] using
        (measurable_pi_apply (X := fun _ : Iic n => E) ⟨j.val,mem_Iic.mpr h⟩).comp
          (measurable_fst (β := E))
    · simpa only [append, h, dite_false] using (measurable_snd (α := Iic n → E) (β := E))
  have eq : append ∘ (fun b : ℕ → E => (frestrictLe (π := fun _ => E) n b, b (n+1))) =
      frestrictLe (π := fun _ => E) (n+1) := by
    funext b j
    have hj := mem_Iic.mp j.property
    simp only [Function.comp_apply, append]
    split
    · rfl
    · exact congrArg b (by omega : n+1 = j.val)
  have h := congrArg (Measure.map append) he
  rwa [Measure.map_map hm (by fun_prop), Measure.map_map hm (by fun_prop), eq] at h

variable [StandardBorelSpace E] [Nonempty E]

/-- Realize compatible finite prefixes on the infinite sequence space. The
conditional kernel at each step is only needed on the support of the past. -/
lemma extendFinitePaths (μ : ℕ → Measure (ℕ → E)) [∀ n, IsProbabilityMeasure (μ n)]
    (hp : ∀ n, (μ (n+1)).map (frestrictLe (π := fun _ => E) n) =
      (μ n).map (frestrictLe (π := fun _ => E) n)) :
    ∃ ρ : Measure (ℕ → E), IsProbabilityMeasure ρ ∧ ∀ n,
      ρ.map (frestrictLe (π := fun _ => E) n) =
        (μ n).map (frestrictLe (π := fun _ => E) n) := by
  let init := (μ 0).map (fun b => b 0)
  have : IsProbabilityMeasure init := (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).mpr inferInstance
  let pair (n : ℕ) (b : ℕ → E) := (frestrictLe (π := fun _ => E) n b, b (n+1))
  have hm (n : ℕ) : Measurable (pair n) :=
    (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
  let joint n := (μ (n+1)).map (pair n)
  have hj (n : ℕ) : IsProbabilityMeasure (joint n) := (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).mpr inferInstance
  let κ (n : ℕ) : Kernel (Iic n → E) E := (joint n).condKernel
  have hk (n : ℕ) : IsMarkovKernel (κ n) := by unfold κ; infer_instance
  let ρ := Kernel.trajMeasure (X := fun _ => E) init κ
  refine ⟨ρ, inferInstance, ?_⟩
  intro n
  induction n with
  | zero => exact initialMarginal (μ 0) κ
  | succ n ih =>
    apply stepMarginal
    have he : (joint n).fst = (μ (n+1)).map (frestrictLe (π := fun _ => E) n) := by
      unfold joint Measure.fst
      rw [Measure.map_map measurable_fst (hm n)]
      rfl
    change ρ.map (pair n) = joint n
    calc
      _ = ρ.map (frestrictLe (π := fun _ => E) n) ⊗ₘ κ n :=
        (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (X := fun _ => E) (μ₀ := init) (κ := κ) (a := n)).symm
      _ = (joint n).fst ⊗ₘ κ n := by rw [he, hp, ih]
      _ = joint n := Measure.disintegrate _ _

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
