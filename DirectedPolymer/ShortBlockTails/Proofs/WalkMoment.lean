module

public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Order.Filter.AtTopBot.Basic
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Analysis.MeanInequalitiesPow
public import DirectedPolymer.FiniteVolume.Identities.PathSplitting
public import DirectedPolymer.ReferenceWalk.TransitionProbability
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

theorem sum_displacements {d : ℕ+} {N : ℕ} (a : PathIncrements d N)
    {α δ : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (had : α ≤ δ) :
    (1 + ‖∑ i, a i‖) ^ α ≤ 1 + ∑ i, (1 + ‖a i‖ ^ δ) := by
  suffices h : ∀ S : Finset (Fin N), (1 + ‖∑ i ∈ S, a i‖) ^ α ≤
      1 + ∑ i ∈ S, (1 + ‖a i‖ ^ δ) from h _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (a i)]
    have hs : ‖a i‖ ^ α ≤ 1 + ‖a i‖ ^ δ := by
      rcases le_total ‖a i‖ 1 with h|h
      · exact (Real.rpow_le_one (norm_nonneg _) h ha.le).trans (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_le h had).trans (by simp)
    refine (Real.rpow_le_rpow (by positivity) (show 1 + ‖(∑ j ∈ S, a j) + a i‖ ≤
      1 + ‖∑ j ∈ S, a j‖ + ‖a i‖ by linarith [norm_add_le (∑ j ∈ S, a j) (a i)]) ha.le).trans ?_
    refine (Real.rpow_add_le_add_rpow (by positivity) (norm_nonneg _) ha.le ha1).trans ?_
    linarith

/-- Group the product measure by its endpoint, then use the one-step marginals. -/
theorem walk_moment {d : ℕ+} (p : PMF (LatticeSite d)) (N : ℕ)
    {α δ : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (had : α ≤ δ)
    (hδ : Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure) :
    (∑' y : LatticeSite d, ENNReal.ofReal ((1 + ‖y‖)^α) *
      referenceWalkTransitionProbability p 0 N (Nat.zero_le _) 0 y) ≤
    ENNReal.ofReal (1 + (N : ℝ) * (∫ z, 1 + ‖z‖ ^ δ ∂p.toMeasure)) := by
  let μ := fun _ : Fin (N-0) => p.toMeasure
  let H := fun z : LatticeSite d => 1 + ‖z‖ ^ δ
  have hH : ∀ z, 0 ≤ H z := by intro z; unfold H; positivity
  have hi : Integrable H p.toMeasure := (integrable_const _).add hδ
  let F := fun z : LatticeSite d => ENNReal.ofReal ((1 + ‖z‖)^α)
  have hh : (∑' y : LatticeSite d, F y *
      referenceWalkTransitionProbability p 0 N (Nat.zero_le _) 0 y) =
      ∫⁻ a : PathIncrements d (N-0), F (∑ i, a i) ∂Measure.pi μ := by
    unfold referenceWalkTransitionProbability
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm, lintegral_countable']
    apply tsum_congr
    intro a
    have he : pathPosition 0 N 0 a ⟨N, Nat.zero_le _, le_rfl⟩ = ∑ i, a i :=
      (pathPosition_endpoint 0 N (Nat.zero_le _) 0 a).trans (zero_add _)
    rw [tsum_eq_single (∑ i, a i)]
    · rw [ite_eq_left he]
      simp only [Measure.pi_singleton,
        referencePathProbability, μ, PMF.toMeasure_apply_singleton, measurableSet_singleton]
    · intro y hy
      rw [ite_eq_right (show pathPosition 0 N 0 a ⟨N, Nat.zero_le _, le_rfl⟩ ≠ y
        from fun h => hy (h.symm.trans he)), mul_zero]
  change (∑' y, F y * _) ≤ _
  rw [hh]
  have step (i : Fin (N-0)) :
      (∫⁻ a : PathIncrements d (N-0), ENNReal.ofReal (H (a i)) ∂Measure.pi μ) =
      ENNReal.ofReal (∫ z, H z ∂p.toMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hH)]
    exact (measurePreserving_eval μ i).lintegral_comp
      (f := fun z => ENNReal.ofReal (H z)) (measurable_of_countable _)
  calc
    _ ≤ ∫⁻ a : PathIncrements d (N-0), (1 + ∑ i, ENNReal.ofReal (H (a i))) ∂Measure.pi μ := by
      apply lintegral_mono
      intro a
      have h := ENNReal.ofReal_le_ofReal (sum_displacements a ha ha1 had)
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => hH (a i))] at h
      exact h
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_finsetSum _ (fun _ _ => measurable_of_countable _)]
      rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Nat.sub_zero, nsmul_eq_mul]
      have h0 : 0 ≤ ∫ z, H z ∂p.toMeasure := integral_nonneg (fun z => hH z)
      rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (Nat.cast_nonneg N) h0),
        ENNReal.ofReal_one, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
