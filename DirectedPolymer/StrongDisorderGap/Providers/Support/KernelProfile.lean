module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.KernelStep
public import DirectedPolymer.RandomEnvironment.Proofs.PathNormalization
import Mathlib.Tactic
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPointPartitionFunctionConcatenation
public import DirectedPolymer.ReferenceWalk.TransitionProbability
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

open DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
namespace Reveal
variable {d : ℕ+} (hd : FiniteWalk d)

@[expose] noncomputable def updateProfile (w : LatticeSite d → ℝ)
    (f : FiniteKernel (LatticeSite d)) : FiniteKernel (LatticeSite d) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset f.coeff.support (fun x => w x * f.coeff x)
    (fun x h => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)))

@[expose] noncomputable def profile (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) :
    ℕ → FiniteKernel (LatticeSite d)
  | 0 => 1
  | n+1 => updateProfile (fun x => (w (⟨n+1,Nat.succ_pos n⟩,x)).val)
      (stepKernel hd * profile w n)

variable (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})

theorem profile_coeff (n : ℕ) (x : LatticeSite d) :
    (profile hd w (n+1)).coeff x = (w (⟨n+1,Nat.succ_pos n⟩,x)).val *
      (stepKernel hd * profile hd w n).coeff x := by
  simp only [profile, updateProfile, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply]

theorem profile_nonneg (n : ℕ) : ∀ x, 0 ≤ (profile hd w n).coeff x := by
  induction n with
  | zero => exact finiteKernel_one_nonneg
  | succ n ih =>
    intro x
    rw [profile_coeff]
    exact mul_nonneg (w _).property.le (finiteKernel_mul_nonneg _ _ (stepKernel_nonneg hd) ih x)

theorem point_eq_profile (n : ℕ) (y : LatticeSite d) :
    pointToPointPartitionFunction hd.val w 0 n (Nat.zero_le n) 0 y =
      ENNReal.ofReal ((profile hd w n).coeff y) := by
  induction n generalizing y with
  | zero =>
    rw [zero_duration_pointToPoint]
    simp [profile, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
    split <;> simp
  | succ n ih =>
    rw [pointToPointPartitionFunction_concatenation hd.val w 0 n (n+1) (Nat.zero_le n)
        (Nat.le_succ _), profile_coeff, ENNReal.ofReal_mul (w _).property.le,
      step_ofReal hd _ (profile_nonneg hd w n), ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro x
    rw [ih, step_point]
    ac_rfl

theorem plain_profile (n : ℕ) :
    profile hd (fun _ => ⟨1,one_pos⟩) n = stepKernel hd ^ n := by
  induction n with
  | zero => simp [profile]
  | succ n ih =>
    ext x
    rw [profile_coeff, ih, pow_succ']
    exact one_mul _

theorem transition_pow (n : ℕ) (x : LatticeSite d) :
    referenceWalkTransitionProbability hd.val 0 n (Nat.zero_le _) 0 x =
      ENNReal.ofReal ((stepKernel hd ^ n).coeff x) := by
  rw [← plain_profile, ← point_eq_profile]
  simp [pointToPointPartitionFunction, referenceWalkTransitionProbability,
    unnormalizedPolymerWeight, pathWeight]

@[expose] noncomputable def walkBox (hd : FiniteWalk d) : ℕ → Finset (LatticeSite d)
  | 0 => {0}
  | n+1 => walkBox hd n ∪ ((stepKernel hd).coeff.support.biUnion fun y =>
      (walkBox hd n).image fun x => y + x)

theorem walkBox_mono : Monotone (walkBox hd) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [walkBox]
  exact Finset.subset_union_left

theorem walkBox_nonempty (n : ℕ) : (walkBox hd n).Nonempty :=
  ⟨0, walkBox_mono hd (Nat.zero_le n) (by simp [walkBox])⟩

theorem profile_support (n : ℕ) : (profile hd w n).coeff.support ⊆ walkBox hd n := by
  induction n with
  | zero => simp [profile, walkBox, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  | succ n ih =>
    intro x hx
    rw [walkBox]
    apply Finset.mem_union_right
    have hne := Finsupp.mem_support_iff.mp hx
    rw [profile_coeff, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum] at hne
    obtain ⟨y, hy, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
    refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr
      ⟨-y + x, ih (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)), ?_⟩⟩
    simp

end Reveal

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
