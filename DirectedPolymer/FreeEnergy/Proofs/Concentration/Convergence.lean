module

public import DirectedPolymer.FreeEnergy.Proofs.Concentration.Chernoff
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace DirectedPolymer.Internal.FreeEnergy.Concentration
public section

/-- The two MGF estimates at order `1 / sqrt n` bound the normalized first absolute moment. -/
theorem integral_abs_div_le_of_mgf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Integrable X P)
    (n : ℕ) (hn : 1 ≤ n) (δ C : ℝ) (hδ : 0 < δ)
    (hMGF : ∀ t : ℝ, |t| ≤ δ / 2 →
      Integrable (fun η => Real.exp (t * X η)) P ∧
        (∫ η, Real.exp (t * X η) ∂P) ≤ Real.exp ((n : ℝ) * C * t ^ 2)) :
    (∫ η, |X η / (n : ℝ)| ∂P) ≤
      (4 * Real.exp (C * δ ^ 2 / 4) / δ) / Real.sqrt (n : ℝ) := by
  let s := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hs : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs1 : 1 ≤ s := by
    dsimp only [s]
    apply (Real.le_sqrt (by norm_num) hn_pos.le).mpr
    norm_num only [one_pow]
    exact_mod_cast hn
  have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  let t := δ / (2 * s)
  have ht : 0 < t := div_pos hδ (mul_pos (by norm_num) hs)
  have ht_abs : |t| ≤ δ / 2 := by
    rw [abs_of_pos ht]
    dsimp only [t]
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith only [hs1])
  have hquad : (n : ℝ) * C * t ^ 2 = C * δ ^ 2 / 4 := by
    rw [← hsq]
    dsimp only [t]
    field_simp [hs.ne']
    ring
  obtain ⟨hPlus, hPlusBound⟩ := hMGF t ht_abs
  obtain ⟨hMinus, hMinusBound⟩ := hMGF (-t) (by simpa only [abs_neg] using ht_abs)
  rw [hquad] at hPlusBound
  rw [neg_sq, hquad] at hMinusBound
  have hPoint (η : Ω) : t * |X η| ≤ Real.exp (t * X η) + Real.exp ((-t) * X η) := by
    rcases le_total 0 (X η) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have he := Real.add_one_le_exp (t * X η)
      linarith only [he, Real.exp_nonneg ((-t) * X η)]
    · rw [abs_of_nonpos hneg]
      have he := Real.add_one_le_exp ((-t) * X η)
      linarith only [he, Real.exp_nonneg (t * X η)]
  have hInt := integral_mono (hX.abs.const_mul t) (hPlus.add hMinus) hPoint
  simp only [Pi.add_apply] at hInt
  rw [integral_const_mul,
    integral_add (f := fun η => Real.exp (t * X η))
      (g := fun η => Real.exp ((-t) * X η)) hPlus hMinus] at hInt
  have hUpper : t * (∫ η, |X η| ∂P) ≤ 2 * Real.exp (C * δ ^ 2 / 4) := by
    linarith only [hInt, hPlusBound, hMinusBound]
  have hNormalize : (∫ η, |X η / (n : ℝ)| ∂P) = (∫ η, |X η| ∂P) / (n : ℝ) := by
    simp only [abs_div, abs_of_nonneg hn_pos.le, integral_div]
  rw [hNormalize]
  apply (div_le_iff₀ hn_pos).mpr
  apply (mul_le_mul_iff_left₀ ht).mp
  calc
    (∫ η, |X η| ∂P) * t = t * (∫ η, |X η| ∂P) := mul_comm _ _
    _ ≤ 2 * Real.exp (C * δ ^ 2 / 4) := hUpper
    _ = (((4 * Real.exp (C * δ ^ 2 / 4) / δ) / s) * (n : ℝ)) * t := by
      rw [← hsq]
      dsimp only [t]
      field_simp [hδ.ne', hs.ne']
      ring

/-- Fixed small-parameter MGF bounds imply almost-sure vanishing after division by time. -/
theorem ae_tendsto_div_zero_of_mgf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hMGF : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ δ / 2 →
      Integrable (fun η => Real.exp (t * X n η)) P ∧
        (∫ η, Real.exp (t * X n η) ∂P) ≤ Real.exp ((n : ℝ) * C * t ^ 2)) :
    ∀ᵐ η ∂P, Tendsto (fun n : ℕ => X n η / (n : ℝ)) atTop (nhds 0) := by
  let c : ℝ := min (1 / (4 * C)) (δ / 4)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hThreshold (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ η ∂P, ∀ᶠ n : ℕ in atTop, |X n η / (n : ℝ)| < ε := by
    let E (n : ℕ) := {η | (n : ℝ) * ε ≤ |X n η|}
    have hBound (n : ℕ) : P.real (E n) ≤
        2 * Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) := by
      by_cases hn : 1 ≤ n
      · exact measureReal_abs_ge_le_of_mgf P (X n) n hn δ C hδ hC (hMGF n hn) ε hε
      · have hn0 : n = 0 := by omega
        subst n
        calc
          P.real (E 0) ≤ 1 := measureReal_le_one
          _ ≤ _ := by norm_num
    have hrate : 0 < c * min (ε ^ 2) ε := mul_pos hc (lt_min (sq_pos_of_pos hε) hε)
    have hSum : Summable (fun n : ℕ => 2 * Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε)) := by
      have hh := (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hrate)).mul_left (2 : ℝ)
      convert hh using 1
      funext n
      congr 1
      congr 1
      ring
    have hReal : Summable (fun n : ℕ => P.real (E n)) :=
      hSum.of_nonneg_of_le (fun _ => measureReal_nonneg) hBound
    have hFin : (∑' n : ℕ, P (E n)) ≠ ∞ := by
      have heq : (∑' n : ℕ, P (E n)) = ∑' n : ℕ, ENNReal.ofReal (P.real (E n)) := by
        apply tsum_congr
        intro n
        exact (ENNReal.ofReal_toReal (measure_ne_top P (E n))).symm
      rw [heq]
      exact hReal.tsum_ofReal_ne_top
    filter_upwards [ae_eventually_notMem hFin] with η hη
    filter_upwards [hη, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    rw [abs_div, abs_of_nonneg hn_pos.le]
    apply (div_lt_iff₀ hn_pos).mpr
    change ¬ ((n : ℝ) * ε ≤ |X n η|) at hn
    simpa only [mul_comm] using (not_le.mp hn)
  have hAll : ∀ᵐ η ∂P, ∀ k : ℕ,
      ∀ᶠ n : ℕ in atTop, |X n η / (n : ℝ)| < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr (fun k => hThreshold _ (by positivity))
  filter_upwards [hAll] with η hη
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hη k)
  refine ⟨K, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hK n hn).trans hk

/-- The same MGF bounds give convergence of normalized first absolute moments. -/
theorem L1_tendsto_div_zero_of_mgf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Integrable (X n) P) (δ C : ℝ) (hδ : 0 < δ)
    (hMGF : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ δ / 2 →
      Integrable (fun η => Real.exp (t * X n η)) P ∧
        (∫ η, Real.exp (t * X n η) ∂P) ≤ Real.exp ((n : ℝ) * C * t ^ 2)) :
    Tendsto (fun n : ℕ => ∫ η, |X n η / (n : ℝ)| ∂P) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => integral_nonneg (fun η => abs_nonneg _)))
    (g := fun n : ℕ => (4 * Real.exp (C * δ ^ 2 / 4) / δ) / Real.sqrt (n : ℝ))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact integral_abs_div_le_of_mgf P (X n) (hX n) n hn δ C hδ (hMGF n hn)
  · exact (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop _

/-- Almost-sure and L1 convergence of centered real variables from uniform local MGF bounds. -/
theorem centered_ae_and_L1_tendsto_of_mgf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → Ω → ℝ)
    (hG : ∀ n, Integrable (G n) P) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hMGF : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, |t| ≤ δ / 2 →
      Integrable (fun η => Real.exp (t * (G n η - ∫ ξ, G n ξ ∂P))) P ∧
        (∫ η, Real.exp (t * (G n η - ∫ ξ, G n ξ ∂P)) ∂P) ≤ Real.exp ((n : ℝ) * C * t ^ 2)) :
    (∀ᵐ η ∂P, Tendsto (fun n : ℕ => (G n η - ∫ ξ, G n ξ ∂P) / (n : ℝ)) atTop (nhds 0)) ∧
      Tendsto (fun n : ℕ => ∫ η, |(G n η - ∫ ξ, G n ξ ∂P) / (n : ℝ)| ∂P) atTop (nhds 0) := by
  exact ⟨ae_tendsto_div_zero_of_mgf P _ δ C hδ hC hMGF,
    L1_tendsto_div_zero_of_mgf P _ (fun n => (hG n).sub (integrable_const _)) δ C hδ hMGF⟩

end
end DirectedPolymer.Internal.FreeEnergy.Concentration
