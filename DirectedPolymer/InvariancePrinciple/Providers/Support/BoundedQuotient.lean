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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.WeakCauchy
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

variable {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun y : ℝ => Real.exp (β*y)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (hw : WeakDisorder p ν β e P ω x)

include hi hl in
lemma bounded_quotient (N : ℕ) (F : (ℕ → LatticeSite d) → ℝ) (hf : Measurable F)
    (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1) :
    let w := fun η j => (normalizedGibbsFactor ν β e (fun i => ω i η) j).val
    let Y := fun η => polymerExpectation p (w η) x N F
    Integrable Y P ∧ ∀ᵐ η ∂P, Y η ∈ Set.Icc (0 : ℝ) 1 := by
  intro w Y
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by unfold referenceWalkIncrementLaw; infer_instance
  obtain ⟨ha,hi',hp,hm⟩ := site_weights ν β e P ω hi hl
  have H := A2 p P _ ha hi' hp hm x N
  obtain ⟨hF, iF, _⟩ := H F (bounded_integrable hf hb) hf
  obtain ⟨h1, i1, _⟩ := H (fun _ => 1) (integrable_const _) measurable_const
  have bnd : ∀ᵐ η ∂P, Y η ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [A4 p ν β e P ω hi hl x, hF,h1] with η h hη hη'
    have hpos : 0 < weightedPathExpectation p (w η) x N (fun _ => 1) := (h N).1
    have nn (b) : 0 ≤ along x N (w η) b := Finset.prod_nonneg fun i _ =>
      (normalizedGibbsFactor ν β e (fun i => ω i η) _).property.le
    refine ⟨div_nonneg (integral_nonneg (fun b => mul_nonneg (hb b).1 (nn b))) hpos.le,
      (div_le_one hpos).mpr (integral_mono hη hη' fun b =>
        mul_le_mul_of_nonneg_right (hb b).2 (nn b))⟩
  refine ⟨Integrable.of_bound ?_ 1 ?_, bnd⟩
  · exact (iF.aemeasurable.div i1.aemeasurable).aestronglyMeasurable
  · filter_upwards [bnd] with η h using (Real.norm_of_nonneg h.1).le.trans h.2

include hi hl hw in
lemma weighted_to_unweighted (ε : ℝ) (hε : 0 < ε) :
    let w := fun η j => (normalizedGibbsFactor ν β e (fun i => ω i η) j).val
    let R := referenceWalkIncrementLaw p
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ N, m ≤ N →
      ∀ F : (ℕ → LatticeSite d) → ℝ, Measurable F → (∀ b, F b ∈ Set.Icc (0 : ℝ) 1) →
      (∫ z, |F z.1 - F (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R)) < δ →
      (∫ η, |polymerExpectation p (w η) x N F - (∫ b, F b ∂R)| ∂P) < ε := by
  intro w R
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  obtain ⟨c,hc,S,hs,hμ,hd⟩ := uniform_denominator p ν β e P ω hi hl x hw (ε/2) (half_pos hε)
  let δ := c * ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [uniform_cauchy p ν β e P ω hi hl x hw δ hδ, eventually_ge_atTop 1] with m hC h1
  intro N hN F hf hb hr
  let a := ∫ b, F b ∂R
  let Z := fun η => weightedPathExpectation p (w η) x N (fun _ => 1)
  let T := fun η => weightedPathExpectation p (w η) x N F
  let Y := fun η => polymerExpectation p (w η) x N F
  have ii : Integrable F R := bounded_integrable hf hb
  obtain ⟨ha,hi',hp,hm⟩ := site_weights ν β e P ω hi hl
  have H := A2 p P _ ha hi' hp hm x N
  have iT : Integrable T P := (H F ii hf).2.1
  have iZ : Integrable Z P := (H _ (integrable_const _) measurable_const).2.1
  have iD : Integrable (fun η => |T η - a * Z η|) P := (iT.sub (iZ.const_mul a)).abs
  have iS : Integrable (S.indicator (fun _ => c)) P := (integrable_const _).indicator hs
  obtain ⟨iy,by'⟩ := bounded_quotient p ν β e P ω hi hl x N F hf hb
  have a0 : 0 ≤ a := integral_nonneg fun b => (hb b).1
  have a1 : a ≤ 1 := by simpa using integral_mono ii (integrable_const (1 : ℝ)) (fun b => (hb b).2)
  have he : (∫ η, |T η - a * Z η| ∂P) < δ+δ :=
    (B1 p P _ ha hi' hp hm x m N hN F hf hb).trans_lt (add_lt_add (hC N hN) hr)
  have H1 : (∫ η, c * |Y η - a| ∂P) ≤ ∫ η, S.indicator (fun _ => c) η + |T η - a * Z η| ∂P := by
    refine integral_mono_ae (((iy.sub (integrable_const a)).abs).const_mul c) (iS.add iD) ?_
    filter_upwards [by',hd] with η hy ht
    by_cases hη : η ∈ S
    · rw [Set.indicator_of_mem hη]
      have hy1 : |Y η - a| ≤ 1 := abs_le.mpr ⟨by linarith [show 0 ≤ Y η from hy.1],
        by linarith [show Y η ≤ 1 from hy.2]⟩
      exact (mul_le_of_le_one_right hc.le hy1).trans (le_add_of_nonneg_right (abs_nonneg _))
    rw [Set.indicator_of_notMem hη, zero_add]
    have hZ : c ≤ Z η := ht N (h1.trans hN) hη
    have hz := hc.trans_le hZ
    have ht' : T η - a * Z η = Z η * (Y η - a) := by
      change T η - a * Z η = Z η * (T η / Z η - a)
      rw [mul_sub, mul_div_cancel₀ _ hz.ne', mul_comm (Z η)]
    rw [ht',abs_mul,abs_of_pos hz]
    exact mul_le_mul_of_nonneg_right hZ (abs_nonneg _)
  rw [integral_const_mul, integral_add iS iD,integral_indicator_const c hs,smul_eq_mul] at H1
  apply lt_of_mul_lt_mul_left _ hc.le
  refine H1.trans_lt ?_
  unfold δ at he
  nlinarith [mul_lt_mul_of_pos_right hμ hc]

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
