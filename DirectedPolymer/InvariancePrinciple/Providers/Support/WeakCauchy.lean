module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation
public import DirectedPolymer.InvariancePrinciple.PolymerExpectation
public import DirectedPolymer.InvariancePrinciple.RescaledWalkPath
public import DirectedPolymer.InvariancePrinciple.Providers.Support.WeakWeights
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

open DirectedPolymer.Internal.InfiniteVolume.Proofs
open DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
variable {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun y : ℝ => Real.exp (β*y)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (hw : WeakDisorder p ν β e P ω x)

include hi hl hw in
lemma uniform_cauchy (ε : ℝ) (hε : 0 < ε) :
    let W := fun η n => weightedPathExpectation p
      (fun j => (normalizedGibbsFactor ν β e (fun i => ω i η) j).val) x n (fun _ => 1)
    ∀ᶠ m : ℕ in atTop, ∀ N, m ≤ N → (∫ η, |W η N - W η m| ∂P) < ε := by
  intro W
  let Z := fun n η => (normalizedPointToPlanePartitionFunction p ν β e
    (fun i => ω i η) 0 n (Nat.zero_le _) x).toReal
  let L := fun η => (normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => ω i η) x).toReal
  obtain ⟨hlm,_,ht⟩ := meanLimit p ν β e P ω hi hl x hw
  have mz (n) : AEMeasurable (Z n) P :=
    (weightFacts p ν β e P ω hi hl 0 n (Nat.zero_le _) x).1.ennreal_toReal
  have ml : AEMeasurable L P := hlm.ennreal_toReal
  let D := fun n η => ENNReal.ofReal |Z n η - L η|
  have md (n) : AEMeasurable (D n) P := by
    simp only [D,← Real.norm_eq_abs]
    exact ((mz n).sub ml).norm.ennreal_ofReal
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (show 0 < ε/2 by positivity))))
  filter_upwards [eventually_ge_atTop k] with m hm
  intro N hn
  have hz : (∫ η, |W η N - W η m| ∂P) = (∫ η, |Z N η - Z m η| ∂P) := by
    apply integral_congr_ae
    filter_upwards [A4 p ν β e P ω hi hl x] with η h
    have h1 (n) : Z n η = W η n := by
      unfold Z
      rw [← (h n).2.1, ENNReal.toReal_ofReal (h n).1.le]
    simp only [h1]
  rw [hz, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun η => abs_nonneg _)
    (show AEStronglyMeasurable (fun η => |Z N η - Z m η|) P from by
      simp_rw [← Real.norm_eq_abs]; exact ((mz N).sub (mz m)).norm.aestronglyMeasurable)]
  have H : (∫⁻ η, ENNReal.ofReal |Z N η - Z m η| ∂P) < ENNReal.ofReal ε := by
    refine lt_of_le_of_lt (b := ∫⁻ η, D N η + D m η ∂P) ?_ ?_
    · apply lintegral_mono
      intro η
      exact (ENNReal.ofReal_le_ofReal (abs_sub_le (Z N η) (L η) (Z m η))).trans
        (by rw [abs_sub_comm (L η), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)])
    rw [lintegral_add_left' (md N)]
    exact (ENNReal.add_lt_add (hk N (hm.trans hn)) (hk m hm)).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves])
  exact (ENNReal.toReal_lt_toReal (ne_top_of_lt H) ENNReal.ofReal_ne_top).mpr H
    |>.trans_eq (ENNReal.toReal_ofReal hε.le)

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
