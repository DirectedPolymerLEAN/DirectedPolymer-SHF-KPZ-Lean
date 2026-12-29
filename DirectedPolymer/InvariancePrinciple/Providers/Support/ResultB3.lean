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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultB2
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let R := referenceWalkIncrementLaw p
  ∀ (F : ℕ → (ℕ → LatticeSite d) → ℝ) (hF : ∀ n, Measurable (F n))
    (hBound : ∃ C : ℝ, ∀ n b, |F n b| ≤ C)
    (hReplace : ∀ m : ℕ, Tendsto (fun n =>
      ∫ z, |F n z.1 - F n (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R)) atTop (𝓝 0)),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
      Integrable (fun η => polymerExpectation p (w η) x N (F n)) P ∧
      (∫ η, |polymerExpectation p (w η) x N (F n) - (∫ b, F n b ∂R)| ∂P) < ε
) := by
  intro d p ν _ β e Ω _ P _ ω hi hl x hw w R F hf hbound hr ε hε
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  obtain ⟨C,hC⟩ := hbound
  let K := |C| + 1
  let D := K + K
  have hk : 0 < K := by unfold K; positivity
  have hd : 0 < D := add_pos hk hk
  let G := fun n b => (F n b + K) / D
  have hg (n) : Measurable (G n) := ((hf n).add measurable_const).div_const D
  have hb (n b) : G n b ∈ Set.Icc (0 : ℝ) 1 := by
    have hh : |F n b| ≤ K := (hC n b).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    exact ⟨div_nonneg (by linarith [(abs_le.mp hh).1]) hd.le,
      (div_le_one hd).mpr (add_le_add_left (abs_le.mp hh).2 _)⟩
  have he (n b) : F n b = D * G n b - K := by
    unfold G; rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel_right]
  obtain ⟨δ,hδ,ht⟩ := weighted_to_unweighted p ν β e P ω hi hl x hw (ε/D) (div_pos hε hd)
  obtain ⟨m,hm⟩ := ht.exists
  have hgr : Tendsto (fun n => ∫ z, |G n z.1 - G n (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R))
      atTop (𝓝 0) := by
    have t := (hr m).div_const D
    simp only [zero_div] at t
    simp_rw [G,← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos hd,integral_div]
    exact t
  obtain ⟨ha,hi',hp,hmean⟩ := site_weights ν β e P ω hi hl
  filter_upwards [eventually_ge_atTop m, hgr.eventually (gt_mem_nhds hδ)] with n hmn hn
  intro N hN
  have hu := hm N (hmn.trans hN) (G n) (hg n) (hb n) hn
  let Y := fun η => polymerExpectation p (w η) x N (G n)
  let a := ∫ b, G n b ∂R
  have iy : Integrable Y P := (bounded_quotient p ν β e P ω hi hl x N (G n) (hg n) (hb n)).1
  have ig : Integrable (G n) R := bounded_integrable (hg n) (hb n)
  have er : (∫ b, F n b ∂R) = D * a - K := by
    simp_rw [he n]
    rw [integral_sub (ig.const_mul D) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ,one_smul]
  have heq : (fun η => polymerExpectation p (w η) x N (F n)) =ᵐ[P] fun η => D * Y η - K := by
    have A := A2 p P _ ha hi' hp hmean x N
    filter_upwards [(A _ ig (hg n)).1,(A (fun _ => 1) (integrable_const _) measurable_const).1,
      A4 p ν β e P ω hi hl x] with η h1 h2 h3
    let L := along x N (w η)
    have iz : Integrable L R := by
      simpa only [one_mul, L, along, walkSite] using! h2
    have ij : Integrable (fun b => G n b * L b) R := h1
    have hz : 0 < ∫ b, L b ∂R := by
      simpa only [weightedPathExpectation,one_mul,L,along,walkSite] using! (h3 N).1
    change (∫ b, F n b * L b ∂R) / (∫ b, 1 * L b ∂R) =
      D * ((∫ b, G n b * L b ∂R)/(∫ b, 1 * L b ∂R)) - K
    simp_rw [he n,sub_mul,mul_assoc,one_mul]
    rw [integral_sub (ij.const_mul D) (iz.const_mul K),integral_const_mul,integral_const_mul,
      sub_div,mul_div_assoc, mul_div_cancel_right₀ _ hz.ne']
  refine ⟨((iy.const_mul D).sub (integrable_const K)).congr heq.symm,?_⟩
  refine lt_of_eq_of_lt ?_ ((lt_div_iff₀' hd).mp hu)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [heq] with η h
  change |polymerExpectation p (w η) x N (F n) - _| = D * |Y η - a|
  rw [h,er,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hd]

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
