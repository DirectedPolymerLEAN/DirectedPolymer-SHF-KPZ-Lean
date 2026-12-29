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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultA4
public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultB1
public import DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedDisorderWeightMeanOne
public import DirectedPolymer.InfiniteVolume.Providers.Support.MeanLimit
public import DirectedPolymer.InfiniteVolume.Providers.Support.PositiveInfimum
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.PairWeight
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

omit [IsProbabilityMeasure P] in
include hi hl in
lemma site_weights :
    let w := fun j η => (normalizedGibbsFactor ν β e (fun i => ω i η) j).val
    iIndepFun w P ∧ (∀ i, Integrable (w i) P) ∧
    (∀ i, ∀ᵐ η ∂P, 0 ≤ w i η) ∧ (∀ i, (∫ η, w i η ∂P) = 1) := by
  intro w
  let g := fun y => (normalizedDisorderWeight ν β e y).val
  have hm : Measurable g := by unfold g normalizedDisorderWeight; fun_prop
  have hd (i) : IdentDistrib (w i) g P ν := (hl i).comp hm
  obtain ⟨hg, hn⟩ := (normalizedDisorderWeight_mean_one ν β e).2
  exact ⟨hi.comp (fun _ => g) (fun _ => hm), fun i => (hd i).integrable_iff.mpr hg,
    fun i => ae_of_all _ fun η => (normalizedDisorderWeight ν β e (ω i η)).property.le,
    fun i => (hd i).integral_eq.trans hn⟩

include hi hl hw in
lemma uniform_denominator (ε : ℝ) (hε : 0 < ε) :
    let W := fun η n => weightedPathExpectation p
      (fun j => (normalizedGibbsFactor ν β e (fun i => ω i η) j).val) x n (fun _ => 1)
    ∃ c : ℝ, 0 < c ∧ ∃ S : Set Ω, MeasurableSet S ∧ P.real S < ε ∧
      ∀ᵐ η ∂P, ∀ n : ℕ, 0 < n → η ∉ S → c ≤ W η n := by
  intro W
  let Z := fun (n : ℕ) η => normalizedPointToPlanePartitionFunction p ν β e
    (fun i => ω i η) 0 n (Nat.zero_le _) x
  let L := fun η => ⨅ n : ℕ+, Z n.val η
  have hm : AEMeasurable L P :=
    AEMeasurable.iInf (fun n : ℕ+ => (weightFacts p ν β e P ω hi hl 0 n (Nat.zero_le _) x).1)
  have hp : ∀ᵐ η ∂P, 0 < L η := by
    have hall := ae_all_iff.mpr (fun n => (weightFacts p ν β e P ω hi hl 0 n (Nat.zero_le _) x).2.2)
    filter_upwards [hall, hw] with η h h'
    obtain ⟨r, hr, ht⟩ := h'
    exact inf_positive _ (fun n => (h n).1) (ENNReal.ofReal_pos.mpr hr) ht
  have hs := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (small_weight P L hm hp)
  obtain ⟨k,hk⟩ := (hs.eventually (gt_mem_nhds (show (0 : ℝ≥0∞).toReal < ε by simpa using hε))).exists
  let c : ℝ := ((k : ℝ)+1)⁻¹
  obtain ⟨S,hS,hsm,he⟩ := exists_measurable_superset P {η | L η ≤ ENNReal.ofReal c}
  refine ⟨c, by unfold c; positivity,S,hsm,by rw [Measure.real,he];exact hk,?_⟩
  filter_upwards [A4 p ν β e P ω hi hl x] with η h
  intro n hn hη
  have h0 : ENNReal.ofReal c ≤ L η := (lt_of_not_ge fun he => hη (hS he)).le
  have hc : ENNReal.ofReal c ≤ Z n η := h0.trans (iInf_le (fun j : ℕ+ => Z j.val η) ⟨n,hn⟩)
  exact (ENNReal.ofReal_le_ofReal_iff (h n).1.le).mp (hc.trans_eq (h n).2.1.symm)

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
