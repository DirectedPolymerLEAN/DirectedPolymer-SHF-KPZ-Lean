module

public import DirectedPolymer.RenewalCounts.Proofs.Estimates.CountEstimate
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! A finite renewal-count estimate using gaps capped at the observation horizon.

The count split is the one used in Birkner–Sun (2010), Appendix (A.2), and
the author's checked Path Overlap CountEstimate. The capped-sum argument below
is an additional finite-time proof: it retains the contribution from large gaps
and assumes no finite untruncated gap moment. No upstream proof code is copied.
-/

open scoped BigOperators Classical ENNReal
open MeasureTheory
open DirectedPolymer.Internal.RenewalCounts.Basic

namespace DirectedPolymer.Internal.RenewalCounts.Estimates
public section

theorem min_sum_le_sum_min {ι : Type*} (s : Finset ι) (f : ι → ℕ) (h : ℕ) :
    min (∑ i ∈ s, f i) h ≤ ∑ i ∈ s, min (f i) h := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Nat.zero_min, le_refl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hm : min (f i + ∑ j ∈ s, f j) h ≤ min (f i) h + min (∑ j ∈ s, f j) h := by
      omega
    exact hm.trans (add_le_add le_rfl ih)

/-- Sum the first m available gaps after capping each one at h. -/
@[expose] noncomputable def cappedGapPrefixSum {n : ℕ}
    (r : Fin n → ℕ+) (m h : ℕ) : ℕ :=
  ∑ j : Fin n, if j.val < m then min (r j : ℕ) h else 0

theorem capped_gap_prefix_ge_min {n : ℕ} (r : Fin n → ℕ+) (m h : ℕ) :
    min (gapPrefixSum r m) h ≤ cappedGapPrefixSum r m h := by
  unfold gapPrefixSum cappedGapPrefixSum
  apply (min_sum_le_sum_min Finset.univ
    (fun j : Fin n => if j.val < m then (r j : ℕ) else 0) h).trans_eq
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < m
  · simp only [hj, ite_true]
  · simp only [hj, ite_false, Nat.zero_min]

theorem capped_gap_prefix_cast {n : ℕ} (r : Fin n → ℕ+) (m h : ℕ) :
    (cappedGapPrefixSum r m h : ℝ) =
      ∑ j : Fin n, if j.val < m then (min (r j : ℕ) h : ℝ) else 0 := by
  simp only [cappedGapPrefixSum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_min]

theorem integrable_capped_gap (K : PMF ℕ+) (h : ℕ) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun r : ℕ+ => (min (r : ℕ) h : ℝ)) K.toMeasure := by
  let : MeasurableSpace ℕ+ := ⊤
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (h : ℝ)
  apply Filter.Eventually.of_forall
  intro r
  rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (min (r : ℕ) h : ℝ) by positivity)]
  exact_mod_cast min_le_right (r : ℕ) h

theorem capped_gap_integral_eq_tsum (K : PMF ℕ+) (h : ℕ) :
    letI : MeasurableSpace ℕ+ := ⊤
    (∫ r : ℕ+, (min (r : ℕ) h : ℝ) ∂K.toMeasure) =
      ∑' r : ℕ+, (K r).toReal * (min (r : ℕ) h : ℝ) := by
  let : MeasurableSpace ℕ+ := ⊤
  simpa only [smul_eq_mul] using
    K.integral_eq_tsum (fun r : ℕ+ => (min (r : ℕ) h : ℝ)) (integrable_capped_gap K h)

theorem capped_gap_prefix_mean (K : PMF ℕ+) (n m h : ℕ) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun r : Fin n → ℕ+ => (cappedGapPrefixSum r m h : ℝ))
      (Measure.pi (fun _ : Fin n => K.toMeasure)) ∧
      (∫ r : Fin n → ℕ+, (cappedGapPrefixSum r m h : ℝ)
        ∂Measure.pi (fun _ : Fin n => K.toMeasure)) ≤
          (m : ℝ) * (∫ r : ℕ+, (min (r : ℕ) h : ℝ) ∂K.toMeasure) := by
  let : MeasurableSpace ℕ+ := ⊤
  let μ := Measure.pi (fun _ : Fin n => K.toMeasure)
  let s := Finset.univ.filter (fun j : Fin n => j.val < m)
  let F (r : Fin n → ℕ+) := (cappedGapPrefixSum r m h : ℝ)
  have hc : Integrable (fun r : ℕ+ => (min (r : ℕ) h : ℝ)) K.toMeasure :=
    integrable_capped_gap K h
  have hcoord (j : Fin n) : Integrable (fun r : Fin n → ℕ+ => (min (r j : ℕ) h : ℝ)) μ :=
    (measurePreserving_eval (μ := fun _ : Fin n => K.toMeasure) j).integrable_comp_of_integrable hc
  have hcoordint (j : Fin n) :
      (∫ r : Fin n → ℕ+, (min (r j : ℕ) h : ℝ) ∂μ) =
        ∫ r : ℕ+, (min (r : ℕ) h : ℝ) ∂K.toMeasure :=
    integral_comp_eval (μ := fun _ : Fin n => K.toMeasure) (i := j) hc.aestronglyMeasurable
  have hFexpr : F = fun r => ∑ j ∈ s, (min (r j : ℕ) h : ℝ) := by
    funext r
    dsimp only [F]
    rw [capped_gap_prefix_cast]
    simp only [s, Finset.sum_filter]
  have hF : Integrable F μ := by
    rw [hFexpr]
    exact integrable_finsetSum s (fun j _ => hcoord j)
  refine ⟨hF, ?_⟩
  calc
    (∫ r, F r ∂μ) = (s.card : ℝ) * (∫ r : ℕ+, (min (r : ℕ) h : ℝ) ∂K.toMeasure) := by
      rw [hFexpr, integral_finsetSum s (fun j _ => hcoord j)]
      simp only [hcoordint, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (∫ r : ℕ+, (min (r : ℕ) h : ℝ) ∂K.toMeasure) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast prefix_filter_card_le n m
      · exact integral_nonneg (fun r => by positivity)

theorem count_penalty_capped_gap_bound {n : ℕ} (r : Fin n → ℕ+)
    (m : ℕ) (hm : m ≤ n) (hn : 0 < n) (a : ℝ) (ha : 0 ≤ a) :
    Real.exp (-a * (finite_gap_count r n : ℝ)) ≤
      (cappedGapPrefixSum r m n : ℝ) / (n : ℝ) + Real.exp (-a * (m : ℝ)) := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcap : 0 ≤ (cappedGapPrefixSum r m n : ℝ) / (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hnr.le
  by_cases hs : gapPrefixSum r m ≤ n
  · have hc : (m : ℝ) ≤ (finite_gap_count r n : ℝ) :=
      Nat.cast_le.mpr (count_ge_of_prefix_le r m n hm hs)
    exact (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr ha))).trans
        (le_add_of_nonneg_left hcap)
  · have hmin := capped_gap_prefix_ge_min r m n
    rw [min_eq_right (not_le.mp hs).le] at hmin
    have hone : (1 : ℝ) ≤ (cappedGapPrefixSum r m n : ℝ) / (n : ℝ) :=
      (le_div_iff₀ hnr).mpr (by simpa only [one_mul] using Nat.cast_le.mpr hmin)
    have he : Real.exp (-a * (finite_gap_count r n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Nat.cast_nonneg _))
    exact he.trans (hone.trans (le_add_of_nonneg_right (Real.exp_pos _).le))

theorem renewal_count_transform_le_capped_gap_mean (K : PMF ℕ+)
    (a : ℝ) (ha : 0 ≤ a) (n m : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    renewalCountLaplaceTransform K a n ≤ Real.exp (-a * (m : ℝ)) +
      ((m : ℝ) / (n : ℝ)) * ∑' r : ℕ+, (K r).toReal * (min (r : ℕ) n : ℝ) := by
  let : MeasurableSpace ℕ+ := ⊤
  let μ := Measure.pi (fun _ : Fin n => K.toMeasure)
  let F (r : Fin n → ℕ+) := (cappedGapPrefixSum r m n : ℝ)
  obtain ⟨hF, hFB⟩ := capped_gap_prefix_mean K n m n
  have hR : Integrable (fun r : Fin n → ℕ+ => F r / (n : ℝ) + Real.exp (-a * (m : ℝ))) μ :=
    (hF.div_const _).add (integrable_const _)
  have hpen : Integrable (fun r : Fin n → ℕ+ => Real.exp (-a * (finite_gap_count r n : ℝ))) μ :=
    finite_count_integrable K a n n
  rw [renewal_count_transform_eq_finite]
  change (∫ r : Fin n → ℕ+, Real.exp (-a * (finite_gap_count r n : ℝ)) ∂μ) ≤ _
  calc
    _ ≤ ∫ r : Fin n → ℕ+, F r / (n : ℝ) + Real.exp (-a * (m : ℝ)) ∂μ :=
      integral_mono hpen hR (fun r => count_penalty_capped_gap_bound r m hm hn a ha)
    _ = (∫ r : Fin n → ℕ+, F r ∂μ) / (n : ℝ) + Real.exp (-a * (m : ℝ)) := by
      rw [integral_add (hF.div_const _) (integrable_const _), integral_div]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      rfl
    _ ≤ ((m : ℝ) * (∫ r : ℕ+, (min (r : ℕ) n : ℝ) ∂K.toMeasure)) / (n : ℝ) +
        Real.exp (-a * (m : ℝ)) :=
      add_le_add (div_le_div_of_nonneg_right hFB (Nat.cast_nonneg n)) le_rfl
    _ = _ := by
      rw [capped_gap_integral_eq_tsum]
      ring

end
end DirectedPolymer.Internal.RenewalCounts.Estimates
