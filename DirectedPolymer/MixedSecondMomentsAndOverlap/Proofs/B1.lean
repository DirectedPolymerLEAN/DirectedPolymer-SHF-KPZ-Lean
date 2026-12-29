module
import Mathlib.Tactic

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

theorem expTilt (a : ℝ) (ha : 0 ≤ a) : 1 ≤ ENNReal.ofReal (Real.exp a) := by
  simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr ha)

theorem tiltMono (χ : ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a) :
    χ ≤ (1 + χ) * ENNReal.ofReal (Real.exp a) - 1 := by
  have h : 1 + χ ≤ (1 + χ) * ENNReal.ofReal (Real.exp a) :=
    le_mul_of_one_le_right bot_le (expTilt a ha)
  exact (ENNReal.add_sub_cancel_left ENNReal.one_ne_top).symm.trans_le (tsub_le_tsub_right h 1)

theorem exists_positive_collision_tilt_iff : (
∀ (χ G : ℝ≥0∞),
  (∃ a : ℝ, 0 < a ∧ ((1 + χ) * ENNReal.ofReal (Real.exp a) - 1) * G < 1) ↔
    G < ⊤ ∧ χ * G < 1
) :=
by
  intro χ G
  constructor
  · rintro ⟨a, ha, hs⟩
    have he : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp a) := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos a)).mpr (Real.one_lt_exp_iff.mpr ha)
    have h : 0 < (1 + χ) * ENNReal.ofReal (Real.exp a) - 1 :=
      tsub_pos_iff_lt.mpr (he.trans_le (le_mul_of_one_le_left bot_le le_self_add))
    refine ⟨lt_top_iff_ne_top.mpr ?_, (mul_le_mul_left (tiltMono χ a ha.le) G).trans_lt hs⟩
    intro e
    rw [e, ENNReal.mul_top h.ne'] at hs
    exact (not_lt_of_ge le_top) hs
  · rintro ⟨hf, hs⟩
    have ht : Tendsto (fun a => ENNReal.ofReal (Real.exp a)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt
        (x := 0) |>.continuousWithinAt (s := Set.Ioi 0) |>.tendsto)
    have hm := ENNReal.Tendsto.mul (tendsto_const_nhds (x := 1 + χ))
      (Or.inr ENNReal.one_ne_top) ht (Or.inl one_ne_zero)
    have hh := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.sub hm (tendsto_const_nhds (x := 1))
      (Or.inr ENNReal.one_ne_top)) (Or.inr hf.ne)
    rw [mul_one, ENNReal.add_sub_cancel_left ENNReal.one_ne_top] at hh
    obtain ⟨a, ha, h⟩ := (Eventually.and (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin) (hh.eventually (gt_mem_nhds hs))).exists
    exact ⟨a, ha, h⟩

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
