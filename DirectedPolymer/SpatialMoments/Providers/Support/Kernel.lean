module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.ReferenceWalk.CollisionProbability
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.TransitionConcatenation
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
public import DirectedPolymer.SpatialLogVariance.Providers.Support.Mask

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uΩ
namespace DirectedPolymer.Internal.SpatialMoments
public section

open Internal.ReferenceWalkEstimates
variable {d : ℕ+} (p : PMF (LatticeSite d))

noncomputable abbrev q (r : ℕ) (x z : LatticeSite d) :=
  (referenceWalkTransitionProbability p 0 r (Nat.zero_le r) x z).toReal
noncomputable abbrev propAt (f : LatticeSite d → ℝ) (r : ℕ) (z : LatticeSite d) :=
  ∑' x, f x * q p r x z

theorem real_sum {ι : Type*} {f : ι → ℝ≥0∞} (h : ∑' x, f x ≠ ⊤) :
    HasSum (fun x => (f x).toReal) (∑' x, f x).toReal := by
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h)]
  exact ENNReal.hasSum_toReal h

theorem row (r : ℕ) (x : LatticeSite d) : HasSum (q p r x) 1 := by
  have e := (SpatialLogVariance.transition_mass p x r).tsum_eq
  simpa only [e, ENNReal.toReal_one] using
    (real_sum (e.trans_ne ENNReal.one_ne_top))

theorem col (r : ℕ) (z : LatticeSite d) : HasSum (fun x => q p r x z) 1 := by
  have e : (∑' x, referenceWalkTransitionProbability p 0 r (Nat.zero_le _) x z) = 1 := by
    simp only [transition_eq_endpointProbability, Nat.sub_zero]
    exact ((Equiv.subLeft z).tsum_eq _).trans (endpointProbability_total p r)
  simpa only [e, ENNReal.toReal_one] using
    (real_sum (e.trans_ne ENNReal.one_ne_top))

theorem q_add (r k : ℕ) (x z : LatticeSite d) :
    HasSum (fun y => q p r x y * q p k y z) (q p (r+k) x z) := by
  have e : (∑' y, referenceWalkTransitionProbability p 0 r (Nat.zero_le _) x y *
      referenceWalkTransitionProbability p 0 k (Nat.zero_le _) y z) =
      referenceWalkTransitionProbability p 0 (r+k) (Nat.zero_le _) x z := by
    symm
    refine (referenceWalkTransitionProbability_concatenation p 0 r (r+k) (Nat.zero_le _)
      (Nat.le_add_right _ _) x z).trans ?_
    simp only [transition_eq_endpointProbability, Nat.add_sub_cancel_left, Nat.sub_zero]
  have h : referenceWalkTransitionProbability p 0 (r+k) (Nat.zero_le _) x z ≠ ⊤ := by
    rw [transition_eq_endpointProbability]
    exact ne_of_lt ((endpointProbability_le_one _ _ _).trans_lt ENNReal.one_lt_top)
  simpa only [e, ENNReal.toReal_mul] using real_sum (e.trans_ne h)

variable {f : LatticeSite d → ℝ}
theorem bound_profile (hf : Summable (fun x => (f x)^2)) (x : LatticeSite d) :
    |f x| ≤ (∑' y, (f y)^2) + 1 := by
  have h := hf.le_tsum x (fun y _ => sq_nonneg _)
  nlinarith only [h, sq_nonneg (|f x| - 1), sq_abs (f x)]

theorem coord (hf : Summable (fun x => (f x)^2)) (r : ℕ) (z : LatticeSite d) :
    Summable (fun x => f x * q p r x z) := by
  refine Summable.of_norm_bounded ((col p r z).summable.mul_left ((∑' y, (f y)^2)+1)) ?_
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ q p r x z from ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_right (bound_profile hf x) ENNReal.toReal_nonneg

theorem contract (hf : Summable (fun x => (f x)^2)) (r : ℕ) :
    Summable (fun z => (propAt p f r z)^2) ∧
    (∑' z, (propAt p f r z)^2) ≤ ∑' x, (f x)^2 := by
  let A := fun x z => (f x)^2 * q p r x z
  have ha (x) : HasSum (A x) ((f x)^2) := by
    simpa only [mul_one] using (row p r x).mul_left ((f x)^2)
  have hs : Summable (Function.uncurry A) := by
    refine (summable_prod_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)).2
      ⟨fun x => (ha x).summable, ?_⟩
    change Summable (fun x => ∑' z, A x z)
    simp_rw [fun x => (ha x).tsum_eq]
    exact hf
  have h (z) : propAt p f r z ^ 2 ≤ ∑' x, A x z := by
    let a := propAt p f r z
    have v : HasSum (fun x => f x * q p r x z) a := (coord p hf r z).hasSum
    have w := ((v.mul_left (2*a)).sub ((col p r z).mul_left (a^2)))
    have c : Summable (fun x => A x z) := hs.prod_symm.prod_factor z
    have e := w.summable.tsum_le_tsum (g := fun x => A x z) (fun x => by
      dsimp [A]
      nlinarith only [mul_nonneg (sq_nonneg (f x-a)) (show 0 ≤ q p r x z from ENNReal.toReal_nonneg)]) c
    rw [w.tsum_eq] at e
    change a^2 ≤ _
    linarith only [e]
  have ht : Summable (fun z => ∑' x, A x z) := hs.prod_symm.prod
  have hv := Summable.of_nonneg_of_le (fun z => sq_nonneg _) h ht
  refine ⟨hv, (hv.tsum_le_tsum h ht).trans_eq ?_⟩
  rw [hs.tsum_comm]
  exact tsum_congr fun x => (ha x).tsum_eq

theorem prop_add (hf : Summable (fun x => (f x)^2)) (r k : ℕ) :
    propAt p f (r+k) = propAt p (propAt p f r) k := by
  funext z
  let A := fun x y => (q p r x y * q p k y z)
  have hA : Summable (Function.uncurry A) := by
    refine (summable_prod_of_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).2
      ⟨fun x => (q_add p r k x z).summable, ?_⟩
    change Summable (fun x => ∑' y, q p r x y * q p k y z)
    simp_rw [fun x => (q_add p r k x z).tsum_eq]
    exact (col p _ z).summable
  have hs : Summable (Function.uncurry (fun x y => f x * A x y)) := by
    refine Summable.of_norm_bounded (hA.mul_left ((∑' y, (f y)^2)+1)) ?_
    rintro ⟨x,y⟩
    have h : 0 ≤ A x y := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_right (bound_profile hf x) h
  unfold propAt
  simp_rw [← tsum_mul_right]
  simp only [mul_assoc, A] at hs ⊢
  rw [hs.tsum_comm]
  apply tsum_congr
  intro x
  rw [tsum_mul_left, (q_add p r k x z).tsum_eq]

end
end DirectedPolymer.Internal.SpatialMoments
