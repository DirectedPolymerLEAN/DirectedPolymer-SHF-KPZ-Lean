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
public import DirectedPolymer.InfiniteVolume.Providers.Support.PositiveInfimum
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

lemma late_zero {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℝ≥0∞) (hw : AEMeasurable W P) (hp : ∀ᵐ η ∂P, 0 < W η)
    (X : ℕ → Ω → ℝ≥0∞) (hx : ∀ η, Antitone (fun m => X m η))
    (L : ℕ → ℝ≥0∞) (hl : Tendsto L atTop (𝓝 0))
    (hb : ∀ (m : ℕ) (a u : ℝ), 0 < a → 0 < u →
      P {η | ENNReal.ofReal u ≤ X m η} ≤
        P {η | W η ≤ ENNReal.ofReal a} + L m / ENNReal.ofReal (a^2 * u)) :
    ∀ᵐ η ∂P, Tendsto (fun m => X m η) atTop (𝓝 0) := by
  let c (n : ℕ) := (n + 1 : ℝ)⁻¹
  have hc (n : ℕ) : 0 < c n := by unfold c; positivity
  have each (u : ℝ) (hu : 0 < u) : ∀ᵐ η ∂P, ¬ ENNReal.ofReal u ≤ ⨅ m, X m η := by
    apply ae_iff.mpr
    simp only [not_not]
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto (small_weight P W hw hp) ?_)
    refine Eventually.of_forall fun n => ?_
    have ha := hc n
    have hd : ENNReal.ofReal (c n ^ 2 * u) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos ha _) hu)).ne'
    have ht := (tendsto_const_nhds (x := P {η | W η ≤ ENNReal.ofReal (c n)})).add
      (ENNReal.Tendsto.div_const hl (Or.inr hd))
    rw [ENNReal.zero_div, add_zero] at ht
    refine ge_of_tendsto ht (Eventually.of_forall fun m => le_trans (measure_mono ?_) (hb m (c n) u ha hu))
    intro η h
    change ENNReal.ofReal u ≤ X m η
    exact le_trans h (iInf_le (fun n => X n η) m)
  filter_upwards [ae_all_iff.mpr (fun n => each (c n) (hc n))] with η h
  have ht : Tendsto (fun n => ENNReal.ofReal (c n)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, c] using (ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp hh))
  have he : (⨅ m, X m η) = 0 := nonpos_iff_eq_zero.mp
    (ge_of_tendsto ht (Eventually.of_forall fun n => (lt_of_not_ge (h n)).le))
  exact he ▸ tendsto_atTop_iInf (hx η)

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
