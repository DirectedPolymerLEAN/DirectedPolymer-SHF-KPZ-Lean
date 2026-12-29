module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.MaxTail
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open OverlapAndDowncrossing.Proofs

/-- Outside the infimum event there is strict slack in the multiplicative
lower bound. A supremum at the threshold therefore gives an actual crossing
of the weighted process even when the original supremum is not attained. -/
lemma tail_of_weighted_counts {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ m} {H : ℕ → Ω → ℝ}
    (W X : ℕ+ → Ω → ℝ≥0∞) {K : ℝ≥0∞} (hK : K < ∞)
    (hs : Submartingale H F P) (hn : 0 ≤ H)
    (hb : ∀ n, (∫ z, H n z ∂P) ≤ K.toReal)
    (hw : ∀ᵐ z ∂P, ∀ i : ℕ+, W i z ^ 2 * X i z ≤ ENNReal.ofReal (H i.val z))
    {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    P {z | ENNReal.ofReal u ≤ ⨆ i, X i z} ≤
      P {z | (⨅ i, W i z) ≤ ENNReal.ofReal a} + K / ENNReal.ofReal (a ^ 2 * u) := by
  let E := {z | (⨅ i, W i z) ≤ ENNReal.ofReal a}
  let T := {z | ∃ n, a ^ 2 * u ≤ H n z}
  have hcover : {z | ENNReal.ofReal u ≤ ⨆ i, X i z} ≤ᵐ[P] E ∪ T := by
    filter_upwards [hw] with z hz
    intro hsup
    by_cases he : z ∈ E
    · exact Or.inl he
    have low : ENNReal.ofReal a < ⨅ i, W i z := lt_of_not_ge he
    have high : ENNReal.ofReal (a ^ 2 * u) < (⨅ i, W i z) ^ 2 * (⨆ i, X i z) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ha.le]
      exact (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hu).ne' ENNReal.ofReal_ne_top
        (ENNReal.pow_lt_pow_left (by decide : (2 : ℕ) ≠ 0) low)).trans_le
        (mul_le_mul_right hsup _)
    rw [ENNReal.mul_iSup] at high
    obtain ⟨i,hi⟩ := lt_iSup_iff.mp high
    refine Or.inr ⟨i.val, (ENNReal.ofReal_le_ofReal_iff (hn _ _)).mp ?_⟩
    exact hi.le.trans ((mul_le_mul_left
      (pow_le_pow_left₀ bot_le (iInf_le (fun j => W j z) i) 2) _).trans (hz i))
  have hpos : 0 < a^2 * u := mul_pos (sq_pos_of_pos ha) hu
  refine (measure_mono_ae hcover).trans ((measure_union_le E T).trans (add_le_add le_rfl ?_))
  have hi := tail_of_max hs hn hb hpos
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_toReal hK.ne] at hi
  exact hi

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
