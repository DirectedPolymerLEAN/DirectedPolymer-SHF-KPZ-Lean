module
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

lemma small_step_scale {q A v w : ℝ} (hq : 0 < q) (hA : 1 < A)
    (hv : 0 < v) (hw : 0 < w) (hle : v⁻¹ ≤ A) :
    let f := (Set.Iic (1/4 : ℝ)).indicator (fun y => y ^ (-q))
    (w⁻¹) ^ q ≤ A ^ (q + 1/2) *
      ((4:ℝ)^q + Real.sqrt v * f (w / v)) := by
  intro f
  have ha : 0 < A := zero_lt_one.trans hA
  have hr := div_pos hw hv
  have hid : (w⁻¹)^q = (v⁻¹)^q * (w/v) ^ (-q) := by
    rw [Real.rpow_neg hr.le, ← Real.inv_rpow hr.le, ← Real.mul_rpow (inv_nonneg.mpr hv.le)
      (inv_nonneg.mpr hr.le)]
    congr 1
    field_simp
  have hv' : (v⁻¹)^q ≤ A^q := Real.rpow_le_rpow (inv_nonneg.mpr hv.le) hle hq.le
  have h : 1 ≤ A * v := (inv_le_iff_one_le_mul₀ hv).mp hle
  rw [hid,Real.rpow_add ha,← Real.sqrt_eq_rpow]
  apply le_trans (mul_le_mul_of_nonneg_right hv' (Real.rpow_nonneg hr.le _))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha.le _)
  rcases le_or_gt (w/v) (1/4) with hl|hl
  · rw [show f (w/v) = (w/v)^(-q) from Set.indicator_of_mem (show w/v ∈ Set.Iic (1/4:ℝ) from hl) _,
      mul_add,← mul_assoc (Real.sqrt A),← Real.sqrt_mul ha.le]
    exact (le_mul_of_one_le_left (Real.rpow_nonneg hr.le _)
      (Real.one_le_sqrt.mpr h)).trans (le_add_of_nonneg_left (by positivity))
  · rw [show f (w/v) = 0 from Set.indicator_of_notMem
      (show w/v ∉ Set.Iic (1/4:ℝ) from not_le.mpr hl) _,mul_zero,add_zero]
    rw [Real.rpow_neg hr.le,← Real.inv_rpow hr.le]
    refine (Real.rpow_le_rpow (inv_nonneg.mpr hr.le) ?_ hq.le).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hA.le))
    rw [inv_le_iff_one_le_mul₀ hr]
    linarith

lemma small_step_series {Ω : Type u} {W : ℕ → Ω → ℝ≥0∞} {q A : ℝ}
    (hq : 0 < q) (hA : 1 < A) {z : Ω}
    (hp : ∀ n, 0 < (W n z).toReal) (h0 : (W 0 z).toReal = 1) :
    let f := (Set.Iic (1/4 : ℝ)).indicator (fun y => y ^ (-q))
    let V := fun n => (W n z).toReal
    let G := fun n => ENNReal.ofReal (Real.sqrt (V n)) * ENNReal.ofReal (f (V (n+1) / V n))
    valueAtFirstCrossing (fun n y => (W n y)⁻¹) (ENNReal.ofReal A) z ^ q ≤
      ENNReal.ofReal (A ^ (q + 1/2)) * (ENNReal.ofReal ((4:ℝ)^q) + ∑' n, G n) := by
  intro f V G
  let U := fun n y => (W n y)⁻¹
  have hh := firstCrossingTime_and_valueAtFirstCrossing U (ENNReal.ofReal A) z
  have hu (n) : U n z ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (fun he => (hp n).ne' (by rw [he,ENNReal.toReal_zero]))
  by_cases ht : firstCrossingTime U (ENNReal.ofReal A) z = ⊤
  · rw [hh.2.2.1 ht, ENNReal.zero_rpow_of_pos hq]
    exact bot_le
  obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp ht
  have hhit := (hh.1 j).mp hj.symm
  rw [hh.2.2.2 j hj.symm]
  cases j with
  | zero => exact False.elim ((by decide : ¬ 1 ≤ (0:ℕ)) hhit.1)
  | succ n =>
    have hle : (V n)⁻¹ ≤ A := by
      by_cases h : n = 0
      · simpa [V,h,h0] using hA.le
      have hlt := hhit.2.2 n (by omega) (by omega)
      simpa [U,V] using ((ENNReal.lt_ofReal_iff_toReal_lt (hu n)).mp hlt).le
    have he : U (n+1) z = ENNReal.ofReal (V (n+1))⁻¹ := by
      unfold V
      rw [← ENNReal.toReal_inv (W (n+1) z)]
      exact (ENNReal.ofReal_toReal (hu (n+1))).symm
    rw [he, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hp _).le) hq.le]
    refine (ENNReal.ofReal_le_ofReal (small_step_scale hq hA (hp n) (hp (n+1)) hle)).trans ?_
    have hn : 0 ≤ f (V (n+1) / V n) :=
      by
        unfold f
        rw [Set.indicator]
        split
        · exact Real.rpow_nonneg (div_pos (hp _) (hp _)).le _
        · exact le_rfl
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A ^ (q + 1/2)),
      ENNReal.ofReal_add (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hn),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul_right (add_le_add_right (ENNReal.le_tsum (f := G) n) _) _

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
