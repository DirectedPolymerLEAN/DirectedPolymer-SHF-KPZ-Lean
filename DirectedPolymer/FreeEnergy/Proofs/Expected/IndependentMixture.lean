module

public import DirectedPolymer.FreeEnergy.Proofs.ExpectedLogBounds
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- Freeze the coefficients of an independent countable mixture, use Jensen in the
second coordinate, and then use Fubini. All finiteness and logarithmic integrability
premises are analytic helper premises, supplied from the actual polymer below. -/
theorem expected_log_independent_mixture_ge {α κ ι : Type*}
    [MeasurableSpace α] [MeasurableSpace κ]
    (P : Measure α) [IsProbabilityMeasure P]
    (Q : Measure κ) [IsProbabilityMeasure Q]
    (r : α → ι → ℝ≥0∞) (U : α → ℝ≥0∞)
    (X : ι → κ → ℝ≥0∞) (V : α × κ → ℝ≥0∞)
    (hr : ∀ a, (∑' i, r a i) = U a)
    (hU : ∀ᵐ a ∂P, 0 < U a ∧ U a ≠ ⊤)
    (hX : ∀ᵐ b ∂Q, ∀ i, 0 < X i b ∧ X i b ≠ ⊤)
    (hV : ∀ᵐ w ∂P.prod Q, 0 < V w ∧ V w ≠ ⊤)
    (heq : ∀ᵐ w ∂P.prod Q, V w = ∑' i, r w.1 i * X i w.2)
    (hUint : Integrable (fun a => Real.log (U a).toReal) P)
    (hVint : Integrable (fun w => Real.log (V w).toReal) (P.prod Q))
    (hXint : ∀ i, Integrable (fun b => Real.log (X i b).toReal) Q)
    (c : ℝ) (hXmean : ∀ i, (∫ b, Real.log (X i b).toReal ∂Q) = c) :
    (∫ a, Real.log (U a).toReal ∂P) + c ≤
      ∫ w, Real.log (V w).toReal ∂P.prod Q := by
  have hinner : ∀ᵐ a ∂P,
      Real.log (U a).toReal + c ≤ ∫ b, Real.log (V (a, b)).toReal ∂Q := by
    filter_upwards [hU, Measure.ae_ae_of_ae_prod hV, Measure.ae_ae_of_ae_prod heq,
      hVint.prod_right_ae] with a ha hVa hEq hIa
    let s (i : ι) : ℝ≥0∞ := r a i / U a
    let W (b : κ) : ℝ≥0∞ := V (a, b) / U a
    have hs : (∑' i, s i) = 1 := by
      simp only [s, div_eq_mul_inv, ENNReal.tsum_mul_right, hr]
      exact ENNReal.mul_inv_cancel ha.1.ne' ha.2
    have hWfin : ∀ᵐ b ∂Q, W b ≠ ⊤ :=
      hVa.mono (fun b hb => ENNReal.div_ne_top hb.2 ha.1.ne')
    have hWlog : (fun b => Real.log (W b).toReal) =ᵐ[Q]
        (fun b => Real.log (V (a, b)).toReal - Real.log (U a).toReal) := by
      filter_upwards [hVa] with b hb
      exact (congrArg Real.log (ENNReal.toReal_div (V (a,b)) (U a))).trans
        (Real.log_div (ENNReal.toReal_pos hb.1.ne' hb.2).ne'
          (ENNReal.toReal_pos ha.1.ne' ha.2).ne')
    have hWi : Integrable (fun b => Real.log (W b).toReal) Q :=
      (hIa.sub (integrable_const _)).congr hWlog.symm
    have hLower : ∀ᵐ b ∂Q, (∑' i, s i * ENNReal.ofReal (X i b).toReal) ≤ W b := by
      filter_upwards [hX, hEq] with b hb hE
      apply le_of_eq
      simp_rw [ENNReal.ofReal_toReal (hb _).2]
      dsimp only [s, W]
      simp_rw [div_eq_mul_inv, mul_right_comm (r a _) (U a)⁻¹]
      rw [ENNReal.tsum_mul_right, hE]
    have hj := expected_log_countable_mixture_ge_ae Q s hs
      (fun i b => (X i b).toReal)
      (hX.mono (fun b hb i => ENNReal.toReal_pos (hb i).1.ne' (hb i).2))
      W hWfin hLower hWi hXint c hXmean
    have hi : (∫ b, Real.log (W b).toReal ∂Q) =
        (∫ b, Real.log (V (a, b)).toReal ∂Q) - Real.log (U a).toReal := by
      rw [integral_congr_ae hWlog, integral_sub hIa (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [hi] at hj
    linarith only [hj]
  have h := integral_mono_ae (hUint.add (integrable_const c))
    hVint.integral_prod_left hinner
  simp only [Pi.add_apply] at h
  rw [integral_add hUint (integrable_const c), integral_const, probReal_univ,
    one_smul, ← integral_prod _ hVint] at h
  exact h

end
end DirectedPolymer.Internal.FreeEnergy
