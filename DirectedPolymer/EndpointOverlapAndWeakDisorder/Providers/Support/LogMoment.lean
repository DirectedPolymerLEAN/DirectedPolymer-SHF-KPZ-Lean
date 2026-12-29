module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.FiniteEnergy
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open PredictiveOverlapAndSecondMoments

/-- A small opposite exponential moment together with the normalizing moment
controls the negative part of the log of the normalized weight, for either sign of β. -/
theorem log_weight_of_opposite_moment (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hne : ¬ (∀ᵐ r ∂ν, (normalizedDisorderWeight ν β hExp r).val = 1))
    (hop : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν) :
    Integrable (fun r : ℝ => |r|) ν ∧
    Integrable (fun r => (max 0 (-Real.log (normalizedDisorderWeight ν β hExp r).val)) ^ 2) ν := by
  have hb : β ≠ 0 := by
    intro h
    apply hne
    subst β
    exact Eventually.of_forall fun r => by simp [normalizedDisorderWeight]
  obtain ⟨δ,hδ,hδ',hminus⟩ := hop
  let X : ℝ → ℝ := fun r => β * r
  have hint : Integrable (fun r => Real.exp (1 * X r)) ν := by
    simpa only [one_mul, X] using hExp
  have ip := integrable_exp_mul_of_nonneg_of_le (X := X) hint hδ.le hδ'
  have im : Integrable (fun r => Real.exp (-δ * X r)) ν := by simpa only [X,mul_assoc] using hminus
  have h2 : Integrable (fun r => X r ^ 2) ν := by
    simpa only [sq_abs] using integrable_pow_abs_of_integrable_exp_mul hδ.ne' ip im 2
  let b := cgf id ν β
  have hl : Integrable (fun r => (max 0 (-Real.log
      (normalizedDisorderWeight ν β hExp r).val)) ^ 2) ν := by
    have bound := (h2.const_mul 2).add (integrable_const (μ := ν) (2 * b ^ 2))
    have hm : Measurable X := measurable_const.mul measurable_id
    simp only [normalizedDisorderWeight, Real.log_exp]
    refine bound.mono' ((measurable_const.max (hm.sub measurable_const).neg).pow_const 2).aestronglyMeasurable
      (ae_of_all ν fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (max 0 (-(X r - b))) ^ 2 ≤ 2 * X r ^ 2 + 2 * b ^ 2
    rcases le_total 0 (-(X r - b)) with h|h
    · rw [max_eq_right h]
      nlinarith only [sq_nonneg (X r + b)]
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg (X r), sq_nonneg b]
  exact ⟨abs_moment ν β hExp (fun r => (normalizedDisorderWeight ν β hExp r).val)
    (fun r => rfl) hb hl, hl⟩

theorem pos_liminf_averages_false_of_summable (u : ℕ → ℝ) (hu : Summable u) :
    ¬ 0 < liminf (fun N : ℕ => (∑ n ∈ Finset.range N, u n) / (N : ℝ)) atTop := by
  have ht := hu.hasSum.tendsto_sum_nat.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [ht.liminf_eq]
  exact lt_irrefl _

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
