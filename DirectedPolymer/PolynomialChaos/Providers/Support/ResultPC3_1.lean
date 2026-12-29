module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.SupportSum
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Proofs
public section

variable {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ ξ' : ι → Ω → ℝ}
  {ψ φ : Finset ι → ℝ} {X Y : Ω → ℝ}

theorem PC3_1 : (
∀ {ι : Type uι} [DecidableEq ι] {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₂ : ∀ i, MemLp (ξ i) 2 P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  {α : Type uα} (c : α → ℝ) (S : α → Finset ι)
  (hc : Summable (fun a => |c a| * ∏ i ∈ S a, Real.sqrt (1 + ∫ η, (ξ i η) ^ 2 ∂P))),
  let ψ := fun A : Finset ι => ∑' a, if A ⊆ S a then c a else 0
  let W := fun a η => c a * ∏ i ∈ S a, (1 + ξ i η)
  (∀ A : Finset ι, Summable (fun a => if A ⊆ S a then c a else 0)) ∧
  (∀ᵐ η ∂P, Summable (fun a => W a η)) ∧
  HasPolynomialChaos P ξ ψ (fun η => ∑' a, W a η) ∧
  (∫ η, ∑' a, W a η ∂P) = ∑' a, c a
) := by
  intro ι inst Ω m P hp ξ hi h₂ h₀ α c S hc ψ W
  let v := fun i => ∫ η, (ξ i η) ^ 2 ∂P
  have hv (i) : 0 ≤ v i := integral_nonneg fun _ => sq_nonneg _
  let d := fun a => |c a| * ∏ i ∈ S a, Real.sqrt (1 + v i)
  have hd (a) : 0 ≤ d a := mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hb := base_sum hv hc
  have hw (a) : MemLp (fun η => |W a η|) 2 P :=
    (ltwo (single_exp hi h₂ (c a) (S a))).abs
  have hn (a) : ‖(hw a).toLp _‖ = d a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (hd a)).mp
    rw [← real_inner_self_eq_norm_sq, inner_L2]
    simp only [← sq,sq_abs]
    have hh := single_pair hi h₂ h₀ (c a) (c a) (S a) (S a)
    simp only [← sq, Finset.inter_self] at hh
    unfold d
    rw [mul_pow,sq_abs,← Finset.prod_pow]
    simp only [Real.sq_sqrt (add_nonneg zero_le_one (hv _))]
    exact hh
  have h1 : Summable (fun a => ∫ η, |W a η| ∂P) := by
    have ho : MemLp (fun _ : Ω => (1 : ℝ)) 2 P := memLp_const _
    refine (hc.mul_right ‖ho.toLp _‖).of_norm_bounded fun a => ?_
    have hh := abs_real_inner_le_norm ((hw a).toLp _) (ho.toLp _)
    rw [inner_L2,hn] at hh
    simpa only [Real.norm_eq_abs,mul_one] using hh
  have h2 : Summable (fun z : α × α => ∫ η, |W z.1 η| * |W z.2 η| ∂P) := by
    refine (hc.mul_of_nonneg hc hd hd).of_norm_bounded fun z => ?_
    have hh := abs_real_inner_le_norm ((hw z.1).toLp _) ((hw z.2).toLp _)
    rw [inner_L2,hn,hn] at hh
    exact hh
  obtain ⟨ha,hx⟩ := sum_exp hi h₂ h₀ hb S W (fun _ _ => rfl) h1 h2
  refine ⟨incl_sum hb S,ha,hx,?_⟩
  simpa using chaos_mean hi h₀ hx

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
