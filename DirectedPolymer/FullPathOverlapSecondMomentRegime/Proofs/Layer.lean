module
public import DirectedPolymer.FullPathOverlapSecondMomentRegime.Proofs.LayerVariance
public import DirectedPolymer.CollisionSecondMoments.Variance
import Mathlib.Tactic

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.FiniteVolume.Overlaps

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
public section

open CollisionSecondMoments OverlapAndLayerRemoval.Proofs

set_option maxHeartbeats 1200000 in
/-- For a fixed past, the variance of the new layer pays for its
expected logarithmic loss. Only a first logarithmic moment is used. -/
theorem layerEstimate {ι : Type} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (he : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hlg : Integrable (fun r => max 0 (-Real.log (normalizedDisorderWeight ν β he r).val)) ν)
    (hc : normalizedDisorderWeightVariance ν β he < ⊤)
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
    (hi : iIndepFun ξ P) (hl : ∀ j, IdentDistrib (ξ j) id P ν)
    (π : ι → ℝ) (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1)
    (w : ℝ) (hw : 0 < w) (f : Ω → ℝ)
    (hf : ∀ᵐ z ∂P, 0 < f z ∧ ∑' i, π i * (normalizedDisorderWeight ν β he (ξ i z)).val = f z / w)
    (h2 : Integrable (fun z => f z ^ 2) P)
    (l : ℝ) :
    let v := (normalizedDisorderWeightVariance ν β he).toReal
    let H := ∫ r, max 0 (-Real.log (normalizedDisorderWeight ν β he r).val) ∂ν
    let C := (1 + 16 * H) * (1 + v)
    0 ≤ (∫ z, f z ^ 2 ∂P) - w^2 ∧
    (1/2 ≤ w → v * (∫ z, Real.log w - Real.log (f z) + l * (w - f z) ∂P) ≤
      4 * C * ((∫ z, f z ^ 2 ∂P) - w^2)) := by
  intro v H C
  let Y := fun r => (normalizedDisorderWeight ν β he r).val
  let X := fun i z => Y (ξ i z)
  let Z := fun z => ∑' i, π i * X i z
  have hY : Measurable Y := ((measurable_const.mul measurable_id).sub measurable_const).exp
  have hpos (r) : 0 < Y r := (normalizedDisorderWeight ν β he r).property
  have hy : Integrable Y ν := (scalar_normalization ν β he).2.1
  have hy1 : (∫ r, Y r ∂ν) = 1 := (scalar_normalization ν β he).2.2
  have hv : variance Y ν = v := by
    unfold v
    rw [weight_variance_eq_evariance]
    rfl
  have hyv : MemLp Y 2 ν := (evariance_lt_top_iff_memLp hy.1).mp
    ((weight_variance_eq_evariance ν β he) ▸ hc)
  have hy2 : (∫ r, Y r ^ 2 ∂ν) ≤ 1 + v := by
    have h := variance_eq_sub hyv
    rw [hv, hy1, one_pow] at h
    change v = (∫ r, Y r ^ 2 ∂ν) - 1 at h
    linarith
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := by
    have hH : 0 ≤ H := integral_nonneg fun _ => le_max_left _ _
    unfold C
    positivity
  have hX (i) : IdentDistrib (X i) Y P ν := (hl i).comp hY
  have hXp (i) : ∀ᵐ z ∂P, 0 < X i z := Eventually.of_forall fun _ => hpos _
  have hXe i := (hX i).integral_eq.trans hy1
  have hZi : Integrable (fun z => Z z ^ 2) P := by
    refine (h2.div_const (w^2)).congr ?_
    filter_upwards [hf] with z hz
    exact (div_pow (f z) w 2).symm.trans (congrArg (· ^ 2) hz.2.symm)
  have hvar := varianceLower π hp hs X (hi.comp (fun _ => Y) (fun _ => hY))
    hXp (fun i => (hX i).memLp_iff.mpr hyv) hXe v
    (fun i => (hX i).variance_eq.trans hv) hZi
  obtain ⟨_,hZ,hZ1⟩ := weights_mean_one hp hs hXp
    (fun i => (hX i).integrable_iff.mpr hy) hXe
  obtain ⟨hlZ,_,hu⟩ := weights_comparison (P := P) (X := Y) (Y := Y) (ε := 0)
    (H := H) hp hs hi hl le_rfl (le_add_of_nonneg_right hv0) hY hpos hy hy1 hlg le_rfl
    hY (fun r => (hpos r).le) hy hy1 hyv.integrable_sq hy2 (by simp)
  rw [zero_add] at hu
  have feq : f =ᵐ[P] fun z => w * Z z := by
    filter_upwards [hf] with z hz
    exact ((congrArg (w * ·) hz.2).trans (mul_div_cancel₀ (f z) hw.ne')).symm
  have hfe : (∫ z, f z ∂P) = w := by
    rw [integral_congr_ae feq, integral_const_mul, hZ1, mul_one]
  have hfs : (∫ z, f z ^ 2 ∂P) = w^2 * ∫ z, Z z ^ 2 ∂P := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [feq] with z hz
    rw [hz, mul_pow]
  let S := ∑' i, π i ^ 2
  have hS : 0 ≤ S := tsum_nonneg fun i => sq_nonneg _
  have hd : w^2 * (v*S) ≤ (∫ z, f z ^ 2 ∂P) - w^2 := by
    rw [hfs]
    linarith only [mul_le_mul_of_nonneg_left hvar (sq_nonneg w)]
  refine ⟨le_trans (by positivity) hd, ?_⟩
  intro hw'
  have hfi : Integrable f P := (hZ.const_mul w).congr feq.symm
  have heq : (fun z => Real.log w - Real.log (f z)) =ᵐ[P] fun z => -Real.log (Z z) := by
    filter_upwards [hf] with z hz
    rw [show Z z = f z / w from hz.2, Real.log_div hz.1.ne' hw.ne']
    ring
  have hlin : Integrable (fun z => l * (w - f z)) P := ((integrable_const w).sub hfi).const_mul l
  rw [integral_add (hlZ.neg.congr heq.symm) hlin,
      integral_congr_ae heq, integral_neg, integral_const_mul,
      integral_sub (integrable_const w) hfi, integral_const, probReal_univ,
      one_smul, hfe, sub_self, mul_zero, add_zero]
  refine (mul_le_mul_of_nonneg_left hu hv0).trans ?_
  calc
    v * (C * S) = C * (v*S) := by ring
    _ ≤ 4 * C * (w^2 * (v*S)) := by
      have hw2 : 1 ≤ 4 * w^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hw2 (show 0 ≤ C * (v*S) by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
