module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.TestFunction
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

lemma stopped_test_bound {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, Measurable (W n))
    (hf : ∀ n, ∀ᵐ ζ ∂P, W n ζ ≠ ∞) (h₀ : ∀ ζ, W 0 ζ = 1)
    (a : ℝ≥0∞) (b : ℝ) (hb : 1 ≤ b)
    (he : ∀ n : ℕ, MeasurableSet {ζ | (n : WithTop ℕ) < firstCrossingTime W a ζ})
    (hs : ∀ n : ℕ, let E := {ζ | (n : WithTop ℕ) < firstCrossingTime W a ζ}
      (∫⁻ ζ in E, ENNReal.ofReal (crossingTest b (W (n+1) ζ).toReal) ∂P) ≤
      (∫⁻ ζ in E, ENNReal.ofReal (crossingTest b (W n ζ).toReal) ∂P)) :
    let τ := firstCrossingTime W a
    let H := valueAtFirstCrossing W a
    (∀ N : ℕ, (∫⁻ ζ, (stoppedProcess W τ N ζ)^2 ∂P) ≤ ENNReal.ofReal (2*b)) ∧
    (∫⁻ ζ, (H ζ)^2 ∂P) ≤ ENNReal.ofReal (2*b) := by
  intro τ H
  let T := fun n => stoppedProcess W τ n
  let E := fun n : ℕ => {ζ | (n : WithTop ℕ) < τ ζ}
  let g := fun z : ℝ≥0∞ => ENNReal.ofReal (crossingTest b z.toReal)
  have hzero (ζ) : T 0 ζ = 1 := by
    have ht : ((0:ℕ) : WithTop ℕ) ≤ τ ζ := by simp
    exact (stoppedProcess_eq_of_le ht).trans (h₀ ζ)
  have hstep (n) (ζ) (hz : ζ ∈ E n) : T (n+1) ζ = W (n+1) ζ := by
    apply stoppedProcess_eq_of_le
    by_cases h : τ ζ = ⊤
    · rw [h]; exact le_top
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← hk]
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp
      ((show (n : WithTop ℕ) < τ ζ from hz).trans_eq hk.symm)))
  have hstay (n) (ζ) (hz : ζ ∉ E n) : T (n+1) ζ = T n ζ := by
    have h : τ ζ ≤ (n : WithTop ℕ) := le_of_not_gt hz
    exact (stoppedProcess_eq_of_ge (h.trans (WithTop.coe_le_coe.mpr (Nat.le_succ n)))).trans
      (stoppedProcess_eq_of_ge h).symm
  have hmT (n) : Measurable (T n) := by
    induction n with
    | zero => rw [show T 0 = _ from funext hzero]; exact measurable_const
    | succ n ih =>
      have h : T (n+1) = (E n).piecewise (W (n+1)) (T n) := by
        ext ζ
        by_cases hz : ζ ∈ E n
        · rw [hstep n ζ hz, Set.piecewise_eq_of_mem _ _ _ hz]
        · rw [hstay n ζ hz, Set.piecewise_eq_of_notMem _ _ _ hz]
      rw [h]
      exact Measurable.piecewise (he n) (hm _) ih
  have htest (n) : (∫⁻ ζ, g (T n ζ) ∂P) ≤ ENNReal.ofReal (2*b) := by
    induction n with
    | zero =>
      simp only [hzero, g, ENNReal.toReal_one, test_low hb, lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    | succ n ih =>
      refine le_trans ?_ ih
      rw [← lintegral_add_compl _ (he n), ← lintegral_add_compl (fun ζ => g (T n ζ)) (he n)]
      apply add_le_add
      · refine le_trans (b := ∫⁻ ζ in E n, g (W (n+1) ζ) ∂P)
          (le_of_eq (lintegral_congr_ae ?_)) ((hs n).trans ?_)
        · filter_upwards [ae_restrict_mem (he n)] with ζ hz
          exact congrArg g (hstep n ζ hz)
        · apply le_of_eq
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (he n)] with ζ hz
          exact congrArg g (stoppedProcess_eq_of_le
            (show (n : WithTop ℕ) < τ ζ from hz).le).symm
      · apply le_of_eq
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (he n).compl] with ζ hz
        exact congrArg g (hstay n ζ hz)
  have ht (n) : (∫⁻ ζ, T n ζ ^ 2 ∂P) ≤ ENNReal.ofReal (2*b) := by
    refine le_trans (lintegral_mono_ae ?_) (htest n)
    filter_upwards [ae_all_iff.mpr hf] with ζ hz
    have hf' : T n ζ ≠ ∞ := hz _
    have h := ENNReal.ofReal_le_ofReal (test_ge (zero_le_one.trans hb)
      (ENNReal.toReal_nonneg (a := T n ζ)))
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf'] at h
    exact h
  refine ⟨ht,?_⟩
  refine le_trans (b := ∫⁻ ζ, liminf (fun n => T n ζ ^ 2) atTop ∂P)
    (lintegral_mono ?_) ((lintegral_liminf_le (f := fun n ζ => T n ζ ^ 2)
      (fun n => (hmT n).pow_const 2)).trans ?_)
  · intro ζ
    by_cases h : τ ζ = ⊤
    · change H ζ ^ 2 ≤ _
      rw [show H ζ = 0 from (B1 W a ζ).2.2.1 h]
      simp
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp h
    have hlim : Tendsto (fun n => T n ζ ^ 2) atTop (𝓝 (H ζ ^ 2)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      have hle := hk.symm.trans_le (WithTop.coe_le_coe.mpr hn)
      have heq : H ζ = W k ζ := (B1 W a ζ).2.2.2 k hk.symm
      rw [heq, show T n ζ = W (τ ζ).untopA ζ from stoppedProcess_eq_of_ge hle, ← hk]
      rfl
    exact hlim.liminf_eq.ge
  · refine liminf_le_of_le (h := ?_)
    intro c hc
    obtain ⟨n,hn⟩ := hc.exists
    exact hn.trans (ht n)

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
