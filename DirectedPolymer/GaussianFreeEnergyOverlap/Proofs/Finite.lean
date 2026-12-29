module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitPath
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.OverlapProofs.Bounds
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Visits
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
open DirectedPolymer.Internal.FreeEnergy DirectedPolymer.Internal.GibbsOverlap
@[expose] public section
noncomputable section

variable {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d) (n : ℕ)
local notation "Env" => ℕ+ × LatticeSite d → ℝ
local notation "Path" => PathIncrements d (n - 0)
local notation "Step" => Fin (n - 0)

def absEnv (z : Env) : Env := fun j => |z j|

theorem energy_abs (z : Env) (a : Path) :
    |pathEnergy z x n a| ≤ pathEnergy (absEnv z) x n a :=
  Finset.abs_sum_le_sum_abs _ _

theorem energy_term (z : Env) (a : Path) (i : Step) :
    |z (clock n i, posAt x n i a)| ≤ pathEnergy (absEnv z) x n a := by
  rw [← split_arrival x n a i]
  exact Finset.single_le_sum (f := fun j => |z (pathArrival 0 n (Nat.zero_le _) x a j)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem partition_dom (z : Env) (t M : ℝ) (ht : |t| ≤ M) :
    partition p x n t z ≤ partition p x n M (absEnv z) := by
  rw [partition_series, partition_series]
  apply ENNReal.tsum_le_tsum
  intro a
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul ht (energy_abs x n z a) (abs_nonneg _) ((abs_nonneg _).trans ht)

variable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (μ : ℝ) (v : ℝ≥0) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
include hIndep hLaw

theorem int_log (t : ℝ) : Integrable
    (fun η => Real.log (partition p x n t (fun j => ω j η)).toReal) P :=
  (log_pointToPlanePartitionFunction_centered_eq_normalized p (gaussianReal μ v) t
    (integrable_exp_mul_gaussianReal t)
    (((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)).const_mul t)
    P ω hIndep hLaw 0 n (Nat.zero_le _) x).2.1

theorem abs_log (M : ℝ) :
    (∀ᵐ η ∂P, partition p x n M (absEnv (fun j => ω j η)) ≠ ∞) ∧
    Integrable (fun η => Real.log (partition p x n M (absEnv (fun j => ω j η))).toReal) P := by
  let ν := gaussianReal μ v
  let f : ℝ → ℝ := fun r => |r|
  have hm : Measurable f := by unfold f; fun_prop
  have : IsProbabilityMeasure (ν.map f) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hl : ∀ j, IdentDistrib (f ∘ ω j) id P (ν.map f) := by
    intro j
    refine ⟨((hLaw j).comp hm).aemeasurable_fst,measurable_id.aemeasurable,?_⟩
    rw [Measure.map_id]
    exact ((hLaw j).comp hm).map_eq
  have hexp : Integrable (fun r => Real.exp (M * r)) (ν.map f) := by
    apply (integrable_map_measure (by fun_prop) hm.aemeasurable).2
    apply ((integrable_exp_mul_gaussianReal (μ := μ) (v := v) M).add
      (integrable_exp_mul_gaussianReal (-M))).mono' (by unfold f; fun_prop)
    refine Eventually.of_forall fun r => ?_
    simp only [Function.comp_apply, f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Pi.add_apply]
    rcases le_total 0 r with hr|hr
    · rw [abs_of_nonneg hr]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hr, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hint : Integrable (fun r => M * r) (ν.map f) := by
    apply (integrable_map_measure (by fun_prop) hm.aemeasurable).2
    exact (((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)).abs.const_mul M)
  have h := log_pointToPlanePartitionFunction_centered_eq_normalized p (ν.map f) M hexp hint
    P (fun j => f ∘ ω j) (hIndep.comp (fun _ => f) (fun _ => hm)) hl 0 n (Nat.zero_le _) x
  exact ⟨h.1.mono fun _ he => he.2.1.ne, h.2.1⟩

theorem ae_every :
    ∀ᵐ η ∂P, ∀ t : ℝ, partition p x n t (fun j => ω j η) ≠ ∞ := by
  have ha := ae_all_iff.mpr (fun m : ℕ => (abs_log p x n P μ v ω hIndep hLaw m).1)
  filter_upwards [ha] with η h t
  obtain ⟨m,hm⟩ := exists_nat_gt |t|
  exact ne_top_of_le_ne_top (h m) (partition_dom p x n _ t m hm.le)

end
end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
