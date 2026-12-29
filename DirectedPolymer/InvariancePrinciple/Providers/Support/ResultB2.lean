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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.BoundedQuotient
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ)
    (F : (ℕ → LatticeSite d) → ℝ) (hF : Measurable F)
    (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1)
    (hAfter : ∀ b b', (∀ i, m ≤ i → b i = b' i) → F b = F b'),
    Integrable (fun η => polymerExpectation p (w η) x N F) P ∧
    (∫ η, |polymerExpectation p (w η) x N F -
      (∫ b, F b ∂referenceWalkIncrementLaw p)| ∂P) < ε
) := by
  intro d p ν _ β e Ω _ P _ ω hi hl x hw w ε hε
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by unfold referenceWalkIncrementLaw; infer_instance
  obtain ⟨δ,hd,ht⟩ := weighted_to_unweighted p ν β e P ω hi hl x hw ε hε
  filter_upwards [ht] with m hm
  intro N F hf hb hafter
  refine ⟨(bounded_quotient p ν β e P ω hi hl x N F hf hb).1,?_⟩
  by_cases hn : m ≤ N
  · refine hm N hn F hf hb ?_
    have e0 (b c : ℕ → LatticeSite d) : F b = F (fun i => if i < m then c i else b i) :=
      hafter _ _ (fun i h => (ite_eq_right (not_lt.mpr h)).symm)
    have hzero (b c : ℕ → LatticeSite d) : |F b - F (fun i => if i < m then c i else b i)| = 0 :=
      by rw [← e0, sub_self,abs_zero]
    simpa only [hzero,integral_zero] using hd
  obtain ⟨ha,hi',hp,hmean⟩ := site_weights ν β e P ω hi hl
  have H := (A2 p P _ ha hi' hp hmean x N F (bounded_integrable hf hb) hf).1
  have he : (∫ η, |polymerExpectation p (w η) x N F - (∫ b, F b ∂referenceWalkIncrementLaw p)| ∂P) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [A4 p ν β e P ω hi hl x,H] with η h h1
    have he := after_weight p x N (w η) F (fun b c hc =>
      hafter _ _ (fun i h => hc _ ((le_of_not_ge hn).trans h))) h1
    have hZ : 0 < weightedPathExpectation p (w η) x N (fun _ => 1) := (h N).1
    simp only [polymerExpectation,he,mul_div_cancel_right₀ _ hZ.ne',sub_self,abs_zero,Pi.zero_apply]
  exact he.trans_lt hε

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
