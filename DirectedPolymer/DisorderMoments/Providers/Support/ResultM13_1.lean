module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u v uα uγ
namespace DirectedPolymer.Internal.DisorderMoments.Proofs
public section


theorem M13_1 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) (h : ℝ),
  let W := fun r => (normalizedDisorderWeight ν β hExp r).val
  let M := ∫⁻ r, (ENNReal.ofReal (W r)) ^ h ∂ν
  (M < ⊤ ↔ Integrable (fun r : ℝ => Real.exp ((h * β) * r)) ν) ∧
  (Integrable (fun r : ℝ => Real.exp ((h * β) * r)) ν →
    M = ENNReal.ofReal (Real.exp (cgf id ν (h * β) - h * cgf id ν β))) ∧
  (0 < h → (MemLp (fun r => W r - 1) (ENNReal.ofReal h) ν ↔ M < ⊤))
) := by
  intro ν hν β hExp h W M
  let Y := fun r : ℝ => Real.exp ((h * β) * r)
  let c := Real.exp (-(h * cgf id ν β))
  have hc : 0 < c := Real.exp_pos _
  have hW : ∀ r, 0 < W r := fun r => (normalizedDisorderWeight ν β hExp r).property
  have hf : (fun r => W r ^ h) = fun r => c * Y r := by
    funext r
    dsimp only [W, normalizedDisorderWeight, c, Y]
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hnn : 0 ≤ᵐ[ν] (fun r => W r ^ h) :=
    Eventually.of_forall fun r => (Real.rpow_pos_of_pos (hW r) h).le
  have hM : M = ∫⁻ r, ENNReal.ofReal (W r ^ h) ∂ν :=
    lintegral_congr fun r => ENNReal.ofReal_rpow_of_pos (hW r)
  have hm : Measurable W := by
    dsimp only [W, normalizedDisorderWeight]
    fun_prop
  have iffI : M < ⊤ ↔ Integrable (fun r => W r ^ h) ν := by
    rw [hM, ← hasFiniteIntegral_iff_ofReal hnn]
    exact ⟨fun hi => ⟨(hm.pow_const _).aestronglyMeasurable, hi⟩, fun hi => hi.2⟩
  have eqI : M < ⊤ ↔ Integrable Y ν := by
    rw [iffI, hf, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne')]
  refine ⟨eqI, ?_, ?_⟩
  · intro hY
    rw [hM, ← ofReal_integral_eq_lintegral_ofReal (iffI.mp (eqI.mpr hY)) hnn,
      hf, integral_const_mul]
    change ENNReal.ofReal (c * mgf id ν (h * β)) = _
    rw [← exp_cgf (X := id) hY, mul_comm, Real.exp_sub, div_eq_mul_inv]
    simp only [c, Real.exp_neg]
  · intro hh
    have h0 := ENNReal.ofReal_ne_zero_iff.mpr hh
    have hi := memLp_norm_rpow_iff (μ := ν) (p := ENNReal.ofReal h) hm.aestronglyMeasurable
      h0 ENNReal.ofReal_ne_top
    rw [ENNReal.div_self h0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable,
      ENNReal.toReal_ofReal hh.le] at hi
    simp only [Real.norm_eq_abs, abs_of_pos (hW _)] at hi
    rw [iffI, hi]
    have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal h) ν := memLp_const _
    refine ⟨fun hξ => ?_, fun hW' => hW'.sub h1⟩
    simpa only [Pi.add_def, sub_add_cancel] using hξ.add h1

end
end DirectedPolymer.Internal.DisorderMoments.Proofs
