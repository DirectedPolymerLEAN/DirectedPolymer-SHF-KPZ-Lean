module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

variable {ι : Type*} {Ω : Type u} [MeasurableSpace Ω] (ω : ι → Ω → ℝ)
    (q : ι → ℝ) (B : Set ℝ)

@[expose] noncomputable def observation (F : Finset ι) (r : ℝ) (η : Ω) : ℝ :=
  ∑ i ∈ F, q i * (B.indicator 1 (ω i η) - r)

lemma centered_mgf (P : Measure Ω) [IsProbabilityMeasure P] (hi : iIndepFun ω P)
    (law : ι → Measure ℝ) (hl : ∀ i, IdentDistrib (ω i) id P (law i))
    (hq : ∀ i, 0 ≤ q i) (hB : MeasurableSet B) (F : Finset ι) :
    HasSubgaussianMGF (fun η => ∑ i ∈ F, q i *
      (B.indicator 1 (ω i η) - (law i B).toReal)) (∑ i ∈ F, (‖q i‖₊ / 2)^2) P := by
  let X := fun i (r : ℝ) => q i * (B.indicator 1 r - (law i B).toReal)
  have hi' := hi.comp X (fun i => by unfold X; fun_prop)
  apply HasSubgaussianMGF.sum_of_iIndepFun hi'
  intro i _
  let Y := fun η => q i * B.indicator 1 (ω i η)
  have hm : Measurable (B.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hB
  have hy : AEMeasurable Y P := (hm.comp_aemeasurable (hl i).aemeasurable_fst).const_mul _
  have hyb : ∀ᵐ η ∂P, Y η ∈ Set.Icc 0 (q i) := by
    filter_upwards with η
    unfold Y
    by_cases h : ω i η ∈ B <;> simp [h,hq]
  have h := hasSubgaussianMGF_of_mem_Icc hy hyb
  have he : (∫ η, Y η ∂P) = q i * (law i B).toReal := by
    unfold Y
    rw [integral_const_mul]
    exact congrArg (q i * ·) (((hl i).comp hm).integral_eq.trans (integral_indicator_one hB))
  rw [he,sub_zero] at h
  simpa only [Function.comp_def,X,Y,mul_sub] using h

lemma exp_observation (P : Measure Ω) [IsProbabilityMeasure P] (hi : iIndepFun ω P)
    (law : ι → Measure ℝ) (hl : ∀ i, IdentDistrib (ω i) id P (law i))
    (hq : ∀ i, 0 ≤ q i) (hB : MeasurableSet B) (F : Finset ι)
    {G : ℝ} (hG : ∑ i ∈ F, q i ^ 2 ≤ G) (r t : ℝ) :
    Integrable (fun η => Real.exp (t * observation ω q B F r η)) P ∧
      (∫ η, Real.exp (t * observation ω q B F r η) ∂P) ≤ Real.exp (t^2 * G / 8) *
        Real.exp (t * ∑ i ∈ F, q i * ((law i B).toReal - r)) := by
  let A := fun η => ∑ i ∈ F, q i * (B.indicator 1 (ω i η) - (law i B).toReal)
  let D := ∑ i ∈ F, q i * ((law i B).toReal - r)
  have hc := centered_mgf ω q B P hi law hl hq hB F
  have he : (fun η => Real.exp (t * observation ω q B F r η)) =
      fun η => Real.exp (t * A η) * Real.exp (t * D) := by
    funext η
    rw [← Real.exp_add, ← mul_add]
    congr 2
    unfold observation A D
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,integral_mul_const]
  refine ⟨(hc.integrable_exp_mul t).mul_const _,mul_le_mul_of_nonneg_right
    ((hc.mgf_le t).trans (Real.exp_le_exp.mpr ?_)) (Real.exp_pos _).le⟩
  simp only [NNReal.coe_sum,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnnorm,
    Real.norm_eq_abs,div_pow,sq_abs,← Finset.sum_div]
  linarith only [mul_le_mul_of_nonneg_left hG (sq_nonneg t)]

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
