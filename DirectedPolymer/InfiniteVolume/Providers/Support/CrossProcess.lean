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
public import DirectedPolymer.InfiniteVolume.Providers.Support.CrossGrowth
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

/- Adapt PairProcess to the truncated weighted sum. -/
variable {d : ℕ+} {Ω : Type u} [m : MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun r : ℝ => Real.exp (β*r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (r : ℕ)

include hi hl in
theorem weightedLateMeetings_submartingale {K : ℝ≥0∞} (hK : K < ∞)
    (hb : ∀ n, (∫⁻ z, weightedLateMeetings p (normalizedGibbsFactor ν β e (fun q => ω q z)) x r n ∂P) ≤ K) :
    let H := fun k z => (weightedLateMeetings p (normalizedGibbsFactor ν β e (fun q => ω q z)) x r k).toReal
    Submartingale H (disorderFiltration ω hm) P ∧ 0 ≤ H ∧
      (∀ n, (∫ z, H n z ∂P) ≤ K.toReal) := by
  intro H
  let V := fun k z => weightedLateMeetings p (normalizedGibbsFactor ν β e (fun q => ω q z)) x r k
  have hv (n) : AEMeasurable (V n) P :=
    ((weightedLateMeetings_past p ν β e ω hm x r n).mono ((disorderFiltration ω hm).le n) le_rfl).aemeasurable
  have hfin (n) : ∀ᵐ z ∂P, V n z < ∞ := ae_lt_top' (hv n) ((hb n).trans_lt hK).ne
  have hint (n) : Integrable (H n) P := integrable_toReal_of_lintegral_ne_top (hv n)
    ((hb n).trans_lt hK).ne
  have hsub : Submartingale H (disorderFiltration ω hm) P := by
    refine submartingale_of_setIntegral_le_succ
      (fun n => (weightedLateMeetings_past p ν β e ω hm x r n).ennreal_toReal.stronglyMeasurable) hint ?_
    intro n A hA
    change (∫ z in A, (V n z).toReal ∂P) ≤ (∫ z in A, (V (n+1) z).toReal ∂P)
    rw [integral_toReal (hv n).restrict (ae_restrict_of_ae (hfin n)),
      integral_toReal (hv _).restrict (ae_restrict_of_ae (hfin _))]
    exact ENNReal.toReal_mono ((setLIntegral_le_lintegral _ _).trans_lt
      ((hb _).trans_lt hK)).ne (weightedLateMeetings_growth p ν β e P ω hm hi hl x r n A hA)
  refine ⟨hsub,fun _ _ => ENNReal.toReal_nonneg,?_⟩
  · intro n
    change (∫ z, (V n z).toReal ∂P) ≤ _
    rw [integral_toReal (hv n) (hfin n)]
    exact ENNReal.toReal_mono hK.ne (hb n)

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
