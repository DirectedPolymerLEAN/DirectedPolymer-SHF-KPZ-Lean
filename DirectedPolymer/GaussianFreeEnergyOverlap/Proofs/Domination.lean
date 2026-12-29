module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitPath
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.OverlapProofs.Bounds
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Finite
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

/-- A bound uniform over |t| ≤ M-1, using the partition function in absolute disorder. -/
def budget (M : ℝ) (z : Env) : ℝ :=
  2 * |Real.log (partition p x n M (absEnv z)).toReal| + 1

def majorant (M t : ℝ) (z : Env) (a : Path) : ℝ :=
  prob p x n t z a * (2 * |Real.log (partition p x n M (absEnv z)).toReal|) +
    prob p x n M (absEnv z) a

theorem prob_sum (t : ℝ) (z : Env) (h : partition p x n t z ≠ ∞) :
    HasSum (prob p x n t z) 1 := by
  let q := polymerMeasure p (gibbsFactor t z) 0 n (Nat.zero_le _) x h
  rw [funext (prob_eq p x n t z h)]
  simpa only [pmf_real_sum] using (pmf_real_summable q).hasSum

theorem majorant_sum (M t : ℝ) (z : Env) (h : partition p x n t z ≠ ∞)
    (ha : partition p x n M (absEnv z) ≠ ∞) :
    HasSum (majorant p x n M t z) (budget p x n M z) := by
  unfold majorant budget
  simpa only [one_mul] using
    ((prob_sum p x n t z h).mul_right (2 * |Real.log (partition p x n M (absEnv z)).toReal|)).add
      (prob_sum p x n M (absEnv z) ha)

theorem prob_pos (t : ℝ) (z : Env) (a : Path) : 0 ≤ prob p x n t z a := by
  unfold prob
  positivity

theorem partition_pos (t : ℝ) (z : Env) (h : partition p x n t z ≠ ∞) :
    0 < (partition p x n t z).toReal :=
  ENNReal.toReal_pos (pointToPlanePartitionFunction_pos p _ 0 n _ x).ne' h

theorem log_lower (M t : ℝ) (z : Env) (ht : |t| ≤ M)
    (hf : ∀ s, partition p x n s z ≠ ∞) (ha : partition p x n M (absEnv z) ≠ ∞) :
    -Real.log (partition p x n t z).toReal ≤ Real.log (partition p x n M (absEnv z)).toReal := by
  have hconv : ConvexOn ℝ Set.univ (fun s => Real.log (partition p x n s z).toReal) :=
    convexOn_log_partition p z x n hf
  have hm := hconv.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_neg, add_neg_cancel] at hm
  have h0 : (partition p x n 0 z).toReal = 1 := by
    exact (partition_mgf p z x n 0 (hf 0)).2.trans (by simp)
  rw [h0, Real.log_one] at hm
  have hle := Real.log_le_log (partition_pos p x n (-t) z (hf _))
    (ENNReal.toReal_mono ha (partition_dom p x n z (-t) M (by simpa using ht)))
  linarith

theorem prob_log_form (t : ℝ) (z : Env) (hf : partition p x n t z ≠ ∞) (a : Path) :
    prob p x n t z a = (referencePathProbability p a).toReal *
      Real.exp (t * pathEnergy z x n a - Real.log (partition p x n t z).toReal) := by
  rw [prob, Real.exp_sub, Real.exp_log (partition_pos p x n t z hf), mul_div_assoc]

/-- Bound the absolute score path by path. Sum the two normalized probabilities
after applying u ≤ exp u to the difference of the log weights. -/
theorem prob_dom (M t : ℝ) (z : Env) (ht : |t| + 1 ≤ M)
    (hf : ∀ s, partition p x n s z ≠ ∞) (ha : partition p x n M (absEnv z) ≠ ∞)
    (a : Path) :
    prob p x n t z a * pathEnergy (absEnv z) x n a ≤ majorant p x n M t z a := by
  let L := Real.log (partition p x n M (absEnv z)).toReal
  let u := t * pathEnergy z x n a - Real.log (partition p x n t z).toReal
  let w := M * pathEnergy (absEnv z) x n a - L
  have h1 := log_lower p x n M t z (by linarith) hf ha
  have h2 := energy_abs x n z a
  have hm := mul_le_mul_of_nonneg_right ht ((abs_nonneg _).trans h2)
  have he : t * pathEnergy z x n a ≤ |t| * pathEnergy (absEnv z) x n a :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have h3 : pathEnergy (absEnv z) x n a - 2 * |L| ≤ w - u := by
    dsimp [w,u,L]
    linarith only [he, hm, h1, le_abs_self L]
  unfold majorant
  rw [← sub_le_iff_le_add', ← mul_sub]
  apply le_trans (mul_le_mul_of_nonneg_left
    (h3.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
    (prob_pos p x n t z a))
  rw [prob_log_form p x n t z (hf t), prob_log_form p x n M (absEnv z) ha]
  change _ * Real.exp u * Real.exp (w - u) ≤ _ * Real.exp w
  rw [mul_assoc, ← Real.exp_add, add_sub_cancel]

end
end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
