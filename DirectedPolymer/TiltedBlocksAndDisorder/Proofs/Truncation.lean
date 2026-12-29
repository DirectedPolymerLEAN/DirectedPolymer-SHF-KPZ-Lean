module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.PNat.Interval
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical Topology
universe u
namespace DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
public section

/-- A common integrable bound in distribution controls the loss from truncating
a lower bound that is an average. Independence is unnecessary here. -/
theorem nonneg_of_average_lower_bound {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    (D : ℝ → ℝ) (hm : Measurable D) (hi : Integrable D ν)
    (X : (N : ℕ+) → Fin N.val → Ω → ℝ)
    (hl : ∀ N j, IdentDistrib (X N j) id P ν)
    (H : ℕ+ → Ω → ℝ) (hH : ∀ N, Integrable (H N) P)
    (lim : ∀ᵐ η ∂P, Tendsto (fun N => H N η) atTop (𝓝 0))
    (lo : ∀ N, ∀ᵐ η ∂P, -(∑ j, D (X N j η)) / (N : ℝ) ≤ H N η)
    (F : ℝ) (upper : ∀ N, (∫ η, H N η ∂P) ≤ F) : 0 ≤ F := by
  let tail (k : ℕ) (r : ℝ) := max (D r - (k : ℝ)) 0
  have mt (k : ℕ) : Measurable (tail k) := (hm.sub measurable_const).max measurable_const
  have bd (k : ℕ) (r : ℝ) : ‖tail k r‖ ≤ |D r| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _ : 0 ≤ tail k r)]
    exact max_le ((sub_le_self _ (Nat.cast_nonneg k)).trans (le_abs_self _)) (abs_nonneg _)
  have it (k : ℕ) : Integrable (tail k) ν :=
    hi.abs.mono' (mt k).aestronglyMeasurable (Eventually.of_forall (bd k))
  have ht : Tendsto (fun k => ∫ r, tail k r ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun r => |D r|)
      (fun k => (it k).aestronglyMeasurable) hi.abs
      (fun k => Eventually.of_forall (bd k)) ?_
    refine Eventually.of_forall fun r => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (D r))] with k hk
    exact (max_eq_right (sub_nonpos.mpr hk)).symm
  have lower (k : ℕ) : 0 ≤ F + ∫ r, tail k r ∂ν := by
    let C (N : ℕ+) (η : Ω) := min (max (-H N η) 0) (k : ℝ)
    have mc (N : ℕ+) : AEStronglyMeasurable (C N) P := by
      exact (((hH N).aemeasurable.neg.max aemeasurable_const).min
        aemeasurable_const).aestronglyMeasurable
    have bc (N : ℕ+) (η : Ω) : ‖C N η‖ ≤ (k : ℝ) := by
      have hc : 0 ≤ C N η := le_min (le_max_right _ _) (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hc]
      exact min_le_right _ _
    have ic (N : ℕ+) : Integrable (C N) P :=
      (integrable_const (k : ℝ)).mono' (mc N) (Eventually.of_forall (bc N))
    have hc : Tendsto (fun N => ∫ η, C N η ∂P) atTop (𝓝 0) := by
      rw [← integral_zero Ω ℝ (μ := P)]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (k : ℝ))
        (Eventually.of_forall mc) (Eventually.of_forall fun N => Eventually.of_forall (bc N))
        (integrable_const _) ?_
      filter_upwards [lim] with η hη
      simpa only [neg_zero, max_self, min_eq_left (Nat.cast_nonneg k)] using
        ((hη.neg.max (tendsto_const_nhds (x := (0 : ℝ)))).min
          (tendsto_const_nhds (x := (k : ℝ))))
    rw [← neg_zero]
    refine le_of_tendsto' hc.neg ?_
    intro N
    have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr N.property
    let Y (j : Fin N.val) (η : Ω) := tail k (X N j η)
    have law (j : Fin N.val) : IdentDistrib (Y j) (tail k) P ν := (hl N j).comp (mt k)
    have iy (j : Fin N.val) : Integrable (Y j) P := (law j).integrable_iff.mpr (it k)
    let R (η : Ω) := (∑ j, Y j η) / (N : ℝ)
    have ir : Integrable R P := (integrable_finsetSum _ (fun j _ => iy j)).div_const _
    have er : (∫ η, R η ∂P) = ∫ r, tail k r ∂ν := by
      unfold R
      rw [integral_div, integral_finsetSum _ (fun j _ => iy j)]
      simp_rw [show ∀ j, (∫ η, Y j η ∂P) = ∫ r, tail k r ∂ν from fun j => (law j).integral_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ hn.ne'
    have lb : (fun η => -C N η) ≤ᵐ[P] (fun η => H N η + R η) := by
      filter_upwards [lo N] with η hη
      have hr : 0 ≤ R η :=
        div_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _) hn.le
      have hs : ∑ j, D (X N j η) ≤ (k : ℝ) * (N : ℝ) + ∑ j, Y j η := by
        calc
          _ ≤ ∑ j, ((k : ℝ) + Y j η) :=
            Finset.sum_le_sum fun j _ => sub_le_iff_le_add'.mp (le_max_left _ _)
          _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_comm]
      have hk : -(k : ℝ) ≤ H N η + R η := by
        have hh := (div_le_iff₀ hn).mp hη
        apply sub_le_iff_le_add.mp
        unfold R
        rw [sub_div' hn.ne', div_le_iff₀ hn]
        linarith only [hs, hh]
      change -min (max (-H N η) 0) (k : ℝ) ≤ H N η + R η
      rw [neg_le]
      exact le_min ((neg_le_neg (le_add_of_nonneg_right hr)).trans (le_max_left _ _)) (neg_le.mp hk)
    have h := integral_mono_ae (ic N).neg ((hH N).add ir) lb
    simp only [Pi.neg_apply, Pi.add_apply] at h
    rw [integral_neg, integral_add (hH N) ir, er] at h
    exact h.trans (add_le_add_left (upper N) _)
  simpa only [add_zero] using ge_of_tendsto' (tendsto_const_nhds.add ht) lower

end
end DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
