module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.Occupation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

variable {α ι : Type*} {w : α → ℝ} (S : α → Finset ι) (hw : HasSum w 1) (hn : ∀ a, 0 ≤ w a)
    {b : ℝ} (hb : 0 ≤ b)

@[expose] noncomputable def partialExp (w : α → ℝ) (b : ℝ) (F : Finset ι) (z : α × α) : ℝ :=
  w z.1 * w z.2 * Real.exp (-b * shared S F z.1 z.2)

include hw hn hb

lemma weighted_exp (F : Finset ι) (a : α) :
    Summable (fun c => w c * Real.exp (-b * shared S F a c)) :=
  .of_nonneg_of_le (fun c => mul_nonneg (hn _) (Real.exp_pos _).le) (fun c =>
    mul_le_of_le_one_right (hn _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (shared_bounds S F a c).1))) hw.summable

lemma projection_exp (F : Finset ι) (a : α) :
    Real.exp (-b * meanShared w S F a) ≤
    ∑' c, w c * Real.exp (-b * shared S F a c) := by
  let r := -b * meanShared w S F a
  have h := (((weighted_shared S hw hn F a).mul_left (-b)).sub (hw.mul_left r) |>.add hw).mul_left
    (Real.exp r)
  have he : -b * meanShared w S F a - r * 1 + 1 = 1 := by unfold r; ring
  rw [he, mul_one] at h
  apply hasSum_le _ h (weighted_exp S hw hn hb F a).hasSum
  intro c
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-b * shared S F a c - r))
    (mul_nonneg (hn c) (Real.exp_pos r).le)
  rw [mul_assoc, mul_assoc (w c) (Real.exp r) (Real.exp _), ← Real.exp_add, add_sub_cancel] at hh
  convert hh using 1
  ring

omit hw in
lemma partial_le (F : Finset ι) (z : α × α) :
    ‖partialExp S w b F z‖ ≤ w z.1 * w z.2 := by
  have hp := mul_nonneg (hn z.1) (hn z.2)
  unfold partialExp
  rw [Real.norm_of_nonneg (mul_nonneg hp (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hp (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (shared_bounds S F _ _).1))

lemma sum_exp (F : Finset ι) :
    HasSum (fun a => w a * ∑' c, w c * Real.exp (-b * shared S F a c))
      (∑' z, partialExp S w b F z) := by
  have h : Summable (partialExp S w b F) :=
    .of_norm_bounded (weights_pair hw hn).summable (partial_le S hn hb F)
  exact h.hasSum.prod_fiberwise fun a => by
    simpa only [partialExp,mul_assoc] using ((weighted_exp S hw hn hb F a).hasSum.mul_left (w a))

lemma limit_exp {H : ℝ}
    (hH : HasSum (fun z : α × α => w z.1 * w z.2 * Real.exp (-b *
        ((S z.1 ∩ S z.2).card : ℝ))) H) :
    Tendsto (fun F => ∑' z, partialExp S w b F z) atTop (𝓝 H) := by
  rw [← hH.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (weights_pair hw hn).summable
  · intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (S z.1 ∩ S z.2)] with F hF
    simp only [partialExp,shared_eq,Finset.inter_eq_right.mpr hF]
  · exact Eventually.of_forall (partial_le S hn hb)

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
