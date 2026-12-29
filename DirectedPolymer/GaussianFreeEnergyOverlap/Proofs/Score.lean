module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitPath
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.OverlapProofs.Bounds
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Domination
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

def score (t : ℝ) (z : Env) : ℝ :=
  ∑' a, prob p x n t z a * pathEnergy z x n a

def scoreAt (t : ℝ) (i : Step) (z : Env) : ℝ :=
  ∑' a, prob p x n t z a * z (clock n i, posAt x n i a)

theorem meas_score (t : ℝ) : Measurable (score p x n t) := by
  unfold score
  exact Measurable.tsum fun a => (meas_prob p x n t a).mul (meas_energy x n a)

theorem meas_scoreAt (t : ℝ) (i : Step) : Measurable (scoreAt p x n t i) := by
  unfold scoreAt
  exact Measurable.tsum fun a => (meas_prob p x n t a).mul (measurable_pi_apply _)

theorem path_dom (M t : ℝ) (z : Env) (ht : |t| + 1 ≤ M)
    (hf : ∀ s, partition p x n s z ≠ ∞) (ha : partition p x n M (absEnv z) ≠ ∞)
    (a : Path) (r : ℝ) (hr : |r| ≤ pathEnergy (absEnv z) x n a) :
    ‖prob p x n t z a * r‖ ≤ majorant p x n M t z a := by
  rw [norm_mul, Real.norm_of_nonneg (prob_pos p x n t z a), Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hr (prob_pos p x n t z a)).trans
    (prob_dom p x n M t z ht hf ha a)

theorem score_dom (M t : ℝ) (z : Env) (ht : |t| + 1 ≤ M)
    (hf : ∀ s, partition p x n s z ≠ ∞) (ha : partition p x n M (absEnv z) ≠ ∞)
    (g : Path → ℝ) (hg : ∀ a, |g a| ≤ pathEnergy (absEnv z) x n a) :
    ‖∑' a, prob p x n t z a * g a‖ ≤ budget p x n M z := by
  have hs := majorant_sum p x n M t z (hf _) ha
  have h : ∀ a, ‖prob p x n t z a * g a‖ ≤ majorant p x n M t z a :=
    fun a => path_dom p x n M t z ht hf ha a _ (hg a)
  exact (hs.summable.of_norm_bounded h).hasSum.norm_le_of_bounded hs h

theorem score_sum (t : ℝ) (z : Env)
    (hf : ∀ s, partition p x n s z ≠ ∞)
    (ha : partition p x n (|t| + 1) (absEnv z) ≠ ∞) :
    score p x n t z = ∑ i : Step, scoreAt p x n t i z := by
  let f := fun (i : Step) (a : Path) => prob p x n t z a * z (clock n i, posAt x n i a)
  have hs (i : Step) : Summable (f i) :=
    (majorant_sum p x n _ _ z (hf t) ha).summable.of_norm_bounded
      fun a => path_dom p x n _ t z le_rfl hf ha a _ (energy_term x n z a i)
  unfold scoreAt
  rw [← Summable.tsum_finsetSum (f := f) (fun i _ => hs i)]
  apply tsum_congr
  intro a
  simp only [f, pathEnergy, split_arrival, Finset.mul_sum]

variable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (μ : ℝ) (v : ℝ≥0) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
include hIndep hLaw

theorem budget_int (M : ℝ) :
    Integrable (fun η => budget p x n M (fun j => ω j η)) P :=
  (((abs_log p x n P μ v ω hIndep hLaw M).2.abs.const_mul 2).add (integrable_const 1))

theorem scoreAt_int (t : ℝ) (i : Step) :
    Integrable (fun η => scoreAt p x n t i (fun j => ω j η)) P := by
  have hm : AEMeasurable (fun η j => ω j η) P :=
    AEMeasurable.of_eval (fun j => (hLaw j).aemeasurable_fst)
  refine (budget_int p x n P μ v ω hIndep hLaw (|t| + 1)).mono'
    ((meas_scoreAt p x n t i).comp_aemeasurable hm).aestronglyMeasurable ?_
  filter_upwards [ae_every p x n P μ v ω hIndep hLaw,
    (abs_log p x n P μ v ω hIndep hLaw (|t|+1)).1] with η hf ha
  exact score_dom p x n _ t _ le_rfl hf ha
    (fun a => ω (clock n i, posAt x n i a) η) (fun a => energy_term x n (fun j => ω j η) a i)

end
end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
