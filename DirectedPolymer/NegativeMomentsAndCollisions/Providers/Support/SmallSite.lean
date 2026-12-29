module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.WeightedBasics
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.NegativeMoments.A3
public import DirectedPolymer.Frozen.NegativeMoments.B1
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.StoppedMoments.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

lemma centered_low {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
    (hNeg : Integrable (fun y : ℝ => y ^ (-q)) μ) :
    ∃ (K : ℝ) (g : ℝ → ℝ), 0 < K ∧ Measurable g ∧ Integrable g μ ∧
    (∫ y, g y ∂μ) ≤ 0 ∧
    (∀ y : ℝ, y ≤ 1 / 4 → g y = y ^ (-q) - K) ∧
    (∀ y : ℝ, 1 / 4 < y → g y = 0) := by
  let D := Set.Iic (1 / 4 : ℝ)
  let m := μ.real D
  let u := ∫ y in D, y ^ (-q) ∂μ
  have hex : ∃ K : ℝ, 0 < K ∧ u ≤ m * K := by
    by_cases h : μ D = 0
    · exact ⟨1,one_pos,by simp [u,m,Measure.real,h]⟩
    have hm : 0 < m := ENNReal.toReal_pos h (measure_ne_top _ _)
    refine ⟨max 1 (u/m),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
    rw [mul_comm, ← div_le_iff₀ hm]
    exact le_max_right _ _
  obtain ⟨K,hK,h⟩ := hex
  have hd : MeasurableSet D := measurableSet_Iic
  refine ⟨K,D.indicator (fun y => y ^ (-q) - K),hK,
    ((measurable_id.pow_const (-q)).sub measurable_const).indicator hd,
    (hNeg.sub (integrable_const K)).indicator hd,?_,?_,?_⟩
  · rw [integral_indicator hd,integral_sub hNeg.integrableOn (integrable_const K).integrableOn,
      setIntegral_const,smul_eq_mul]
    exact sub_nonpos.mpr h
  · exact fun y hy => Set.indicator_of_mem (show y ∈ D from hy) _
  · exact fun y hy => Set.indicator_of_notMem (show y ∉ D from not_le.mpr hy) _

lemma small_gap {s : ℝ} (hs : s ≤ 1 / 2) :
    1 ≤ 16 * (Real.sqrt s - 1)^2 := by
  have h : Real.sqrt s ≤ 3 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  nlinarith [sq_nonneg (Real.sqrt s - 3/4)]

lemma small_scalar {q K y a t s : ℝ} {g : ℝ → ℝ} (hq : 0 < q) (hK : 0 < K)
    (hlo : ∀ y : ℝ, y ≤ 1 / 4 → g y = y ^ (-q) - K)
    (hhi : ∀ y : ℝ, 1 / 4 < y → g y = 0)
    (hy : 0 < y) (ha : 0 ≤ a) (ha' : a ≤ 1) (he : s = a*y+t) :
    (if s ≤ 1 / 4 then y ^ (-q) else 0) ≤
      (K + (1/4 : ℝ) ^ (-q)) * 16 * (Real.sqrt s - 1)^2 +
        (if t ≤ 1/4 then g y else 0) := by
  have hp : 0 < (1/4 : ℝ) ^ (-q) := Real.rpow_pos_of_pos (by norm_num) _
  have h0 : 0 < K + (1/4 : ℝ) ^ (-q) := by positivity
  have h1 (h : s ≤ 1/2) : K + (1/4 : ℝ) ^ (-q) ≤
      (K + (1/4 : ℝ) ^ (-q)) * 16 * (Real.sqrt s - 1)^2 := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right h0.le (small_gap h)
  by_cases ht : t ≤ 1/4
  · rw [ite_eq_left ht]
    rcases le_or_gt y (1/4) with hl|hl
    · have h := h1 (by nlinarith)
      rw [hlo y hl]
      split <;> linarith [Real.rpow_pos_of_pos hy (-q)]
    · rw [hhi y hl,add_zero]
      split
      · next hs => exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/4)
          hl.le (neg_nonpos.mpr hq.le)).trans ((le_add_of_nonneg_left hK.le).trans (h1 (by linarith)))
      · positivity
  · have hs : ¬ s ≤ 1/4 := by nlinarith
    rw [ite_eq_right ht,ite_eq_right hs,add_zero]
    positivity

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
