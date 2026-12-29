module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Dominated
public import DirectedPolymer.PolynomialChaos.Providers.Support.OneSet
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

variable {α : Type*} [DecidableEq ι] {c : α → ℝ} {S : α → Finset ι}

omit [DecidableEq ι] in
theorem base_sum {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hc : Summable (fun a => |c a| * ∏ i ∈ S a, Real.sqrt (1 + r i))) : Summable c := by
  refine hc.of_norm_bounded fun a => ?_
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_right (abs_nonneg _) (Finset.one_le_prod₀ fun i _ =>
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (hr i)))

theorem incl_sum (hc : Summable c) (S : α → Finset ι) (A : Finset ι) :
    Summable (fun a => if A ⊆ S a then c a else 0) := by
  refine hc.abs.of_norm_bounded fun a => ?_
  split <;> simp

omit [DecidableEq ι] in
theorem pairs_subtype {f : α × α → ℝ} (hf : Summable f) (s : Set α) :
    Summable (fun z : s × s => f (z.1,z.2)) := by
  refine hf.comp_injective (i := fun z : s × s => (z.1.val,z.2.val)) ?_
  exact fun a b h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem sum_exp (hi : iIndepFun ξ P) (h₂ : ∀ i, MemLp (ξ i) 2 P)
    (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
    (hc : Summable c) (S : α → Finset ι)
    (W : α → Ω → ℝ) (he : ∀ a η, W a η = c a * ∏ i ∈ S a, (1 + ξ i η))
    (hw : Summable (fun a => ∫ η, |W a η| ∂P))
    (hw₂ : Summable (fun z : α × α => ∫ η, |W z.1 η| * |W z.2 η| ∂P)) :
    (∀ᵐ η ∂P, Summable (fun a => W a η)) ∧
    HasPolynomialChaos P ξ (fun A => ∑' a, if A ⊆ S a then c a else 0)
      (fun η => ∑' a, W a η) := by
  let s := Function.support c
  let : Countable s := hc.countable_support.to_subtype
  let f := fun a (A : Finset ι) => if A ⊆ S a then c a else 0
  have hx (a : s) : HasPolynomialChaos P ξ (f a.val) (W a.val) := by
    rw [funext (he a.val)]
    exact single_exp hi h₂ _ _
  have hh := sum_exp_count hi h₀ (mono_mem hi h₂) hx
    (fun A => (incl_sum hc S A).subtype s) (hw.subtype s) (pairs_subtype hw₂ s)
  have hW (η) : Function.support (fun a => W a η) ⊆ s := by
    intro a ha
    exact fun h => ha (by simp [he,h])
  have hf (A) : Function.support (fun a => f a A) ⊆ s := by
    intro a ha
    exact fun h => ha (by simp [f,h])
  constructor
  · filter_upwards [hh.1] with η hη
    exact ((hasSum_subtype_iff_of_support_subset (hW η)).mp hη.hasSum).summable
  · rw [show (fun η => ∑' a, W a η) = (fun η => ∑' a : s, W a.val η) from
      funext fun η => (tsum_subtype_eq_of_support_subset (hW η)).symm]
    change HasPolynomialChaos P ξ (fun A => ∑' a, f a A) _
    rw [show (fun A => ∑' a, f a A) = (fun A => ∑' a : s, f a.val A) from
      funext fun A => (tsum_subtype_eq_of_support_subset (hf A)).symm]
    exact hh.2

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
