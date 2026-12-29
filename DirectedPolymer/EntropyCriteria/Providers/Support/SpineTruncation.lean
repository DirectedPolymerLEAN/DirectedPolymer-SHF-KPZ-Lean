module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import DirectedPolymer.EntropyCriteria.Providers.Support.ResultB1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

/-- A nonnegative function of infinite integral has bounded lower
approximations of arbitrarily large mean. -/
lemma spine_truncate (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hm : Measurable g) (hn : ∀ r, 0 ≤ g r) (hi : ¬ Integrable g μ) (b : ℝ) :
    ∃ t : ℝ → ℝ, Measurable t ∧ Integrable t μ ∧ (∀ r, t r ≤ g r) ∧
      b < ∫ r, t r ∂μ := by
  let t := fun (k : ℕ) (r : ℝ) => min (g r) (k : ℝ)
  let u := fun (k : ℕ) (r : ℝ) => ENNReal.ofReal (t k r)
  have htm (k) : Measurable (t k) := hm.min measurable_const
  have htn (k r) : 0 ≤ t k r := le_min (hn r) (Nat.cast_nonneg k)
  have hum (k) : Measurable (u k) := (htm k).ennreal_ofReal
  have huo : Monotone u := fun i j hij r =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
  have hs (r) : (⨆ k, u k r) = ENNReal.ofReal (g r) := by
    obtain ⟨k,hk⟩ := exists_nat_ge (g r)
    refine le_antisymm (iSup_le fun i => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    exact le_trans (le_of_eq (congrArg ENNReal.ofReal (min_eq_left hk).symm))
      (le_iSup (fun i => u i r) k)
  have hb : ENNReal.ofReal b < ⨆ k, ∫⁻ r, u k r ∂μ := by
    rw [← lintegral_iSup hum huo]
    simp only [hs]
    by_contra! h
    exact hi ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  obtain ⟨k,hk⟩ := lt_iSup_iff.mp hb
  have hti : Integrable (t k) μ := by
    apply (integrable_const (k : ℝ)).mono' (htm k).aestronglyMeasurable
    refine ae_of_all _ fun r => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (htn k r)]
    exact min_le_right _ _
  refine ⟨t k, htm k, hti, fun _ => min_le_left _ _, ?_⟩
  unfold u at hk
  rw [← ofReal_integral_eq_lintegral_ofReal hti (ae_of_all _ (htn k))] at hk
  exact lt_of_not_ge fun h => not_le_of_gt hk (ENNReal.ofReal_le_ofReal h)

/-- Approximate the tilted log weight from below while retaining the
strict gap. In the infinite case add the integrable exponential first. -/
lemma spine_log_weight (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (b : ℝ) (h : ENNReal.ofReal b < InformationTheory.klDiv (ν.tilted (fun r => β * r)) ν) :
    let μ := ν.tilted (fun r => β * r)
    ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f μ ∧
      (∀ r, f r ≤ β * r - cgf id ν β) ∧ b < ∫ r, f r ∂μ := by
  intro μ
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (f := fun r => β * r) e
  let L := cgf id ν β
  have hc : Integrable (fun _ : ℝ => L) μ := integrable_const _
  by_cases hi : Integrable (fun r => β * r) μ
  · refine ⟨_, by fun_prop, hi.sub hc, fun _ => le_rfl, ?_⟩
    rw [(B1 ν β e).2 hi] at h
    rw [integral_sub' hi hc, integral_const]
    simp only [probReal_univ, one_smul]
    exact lt_of_not_ge fun hle => not_le_of_gt h (ENNReal.ofReal_le_ofReal hle)
  let v := fun r => Real.exp (-(β * r))
  have hv : Integrable v μ := by
    apply (integrable_tilted_iff (f := fun r => β * r) e v).mpr
    simp only [v, smul_eq_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact integrable_const _
  let g := fun r => β * r + v r
  have hg : ∀ r, 0 ≤ g r := by
    intro r
    unfold g v
    linarith only [Real.add_one_le_exp (-(β * r))]
  have hgi : ¬ Integrable g μ := by
    intro hgi
    exact hi (by simpa only [Pi.sub_def, g, add_sub_cancel_right] using hgi.sub hv)
  obtain ⟨t,ht,hti,htg,hb⟩ := spine_truncate μ g (by unfold g v; fun_prop) hg hgi
    (b + L + ∫ r, v r ∂μ)
  refine ⟨_, by unfold v; fun_prop, (hti.sub hv).sub hc, ?_, ?_⟩
  · intro r
    exact sub_le_sub (sub_le_iff_le_add.mpr (htg r)) le_rfl
  · rw [integral_sub' (hti.sub hv) hc, integral_sub' hti hv, integral_const]
    simp only [probReal_univ, one_smul]
    exact (lt_sub_iff_add_lt.mpr (lt_sub_iff_add_lt.mpr hb))

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
