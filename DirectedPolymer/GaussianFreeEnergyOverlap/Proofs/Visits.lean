module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitPath
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.OverlapProofs.Bounds
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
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

def partition (t : ℝ) (z : Env) :=
  pointToPlanePartitionFunction p (gibbsFactor t z) 0 n (Nat.zero_le _) x

def prob (t : ℝ) (z : Env) (a : Path) : ℝ :=
  (referencePathProbability p a).toReal * Real.exp (t * pathEnergy z x n a) /
    (partition p x n t z).toReal

def arrival (i : Step) : Set.Icc 0 n :=
  ⟨i.val + 1, Nat.zero_le _, by omega⟩

def clock (i : Step) : ℕ+ := ⟨i.val+1,Nat.succ_pos _⟩

def posAt (i : Step) (a : Path) := pathPosition 0 n x a (arrival n i)

theorem split_arrival (a : Path) (i : Step) :
    pathArrival 0 n (Nat.zero_le _) x a i = (clock n i, posAt x n i a) := by
  apply Prod.ext
  · exact Subtype.ext (by simp [pathArrival, clock])
  · simp only [pathArrival, posAt, arrival, Nat.zero_add]

def visit (t : ℝ) (i : Step) (y : LatticeSite d) (z : Env) : ℝ :=
  ∑' a : Path, prob p x n t z a * (if y = posAt x n i a then 1 else 0)

theorem partition_series (t : ℝ) (z : Env) :
    partition p x n t z = ∑' a : Path, referencePathProbability p a *
      ENNReal.ofReal (Real.exp (t * pathEnergy z x n a)) := by
  rw [partition, pointToPlanePartitionFunction_eq_tsum]
  simp_rw [unnormalizedPolymerWeight, pathWeight_eq_exp_pathEnergy]

theorem prob_eq (t : ℝ) (z : Env) (h : partition p x n t z ≠ ∞) (a : Path) :
    prob p x n t z a =
      ((polymerMeasure p (gibbsFactor t z) 0 n (Nat.zero_le _) x h) a).toReal := by
  simp only [polymerMeasure, PMF.normalize_apply]
  rw [← pointToPlanePartitionFunction_eq_tsum,
    unnormalizedPolymerWeight, pathWeight_eq_exp_pathEnergy, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_inv]
  exact div_eq_mul_inv _ _

theorem visit_eq (t : ℝ) (z : Env) (h : partition p x n t z ≠ ∞)
    (i : Step) (y : LatticeSite d) :
    visit p x n t i y z =
      polymerVisitProbability p (gibbsFactor t z) 0 n (Nat.zero_le _) x h (arrival n i) y := by
  simp_rw [visit, prob_eq p x n t z h]
  exact map_real_indicator _ (posAt x n i) y

theorem visit_bounds (t : ℝ) (i : Step) (y : LatticeSite d) (z : Env) :
    visit p x n t i y z ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : partition p x n t z ≠ ∞
  · rw [visit_eq p x n t z h]
    exact (visit_normalization p _ 0 n _ x h _).2.2 y
  · push Not at h
    simp [visit, prob, h]

theorem meas_energy (a : Path) : Measurable (fun z : Env => pathEnergy z x n a) :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply _

theorem meas_partition (t : ℝ) : Measurable (partition p x n t) := by
  simp_rw [funext (partition_series p x n t)]
  exact Measurable.tsum fun a => measurable_const.mul
    ((measurable_const.mul (meas_energy x n a)).exp.ennreal_ofReal)

theorem meas_prob (t : ℝ) (a : Path) : Measurable fun z : Env => prob p x n t z a :=
  (measurable_const.mul (measurable_const.mul (meas_energy x n a)).exp).div
    (meas_partition p x n t).ennreal_toReal

theorem meas_visit (t : ℝ) (i : Step) (y : LatticeSite d) : Measurable (visit p x n t i y) := by
  unfold visit
  exact Measurable.tsum fun a => (meas_prob p x n t a).mul measurable_const

end
end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
