module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC2_3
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

theorem mix_int {B : Ω → Bool} {δ : ℝ}
    (hb : IndepFun (fun η => (X η,Y η)) B P)
    (hm : Measurable B) (hδ : P.real {η | B η = true} = δ)
    {F G : ℝ × ℝ → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hi : Integrable (fun η => F (X η,Y η)) P) (hj : Integrable (fun η => G (X η,Y η)) P) :
    (∫ η, if B η then G (X η,Y η) else F (X η,Y η) ∂P) =
      (1-δ) * (∫ η, F (X η,Y η) ∂P) + δ * (∫ η, G (X η,Y η) ∂P) := by
  let s := {η | B η = true}
  have hs : MeasurableSet s := hm (measurableSet_singleton true)
  let u := s.indicator (fun _ => (1:ℝ))
  let f := fun η => F (X η, Y η)
  let g := fun η => G (X η, Y η)
  have hd : IndepFun (g-f) u P := by
    have h := hb.comp (hg.sub hf) (show Measurable (fun b : Bool => if b then (1:ℝ) else 0)
      from measurable_of_finite _)
    have eu : u = fun η => if B η then (1:ℝ) else 0 := by
      funext η
      cases e : B η <;> simp [s,u,e]
    rw [eu]
    exact h
  have hu : Integrable u P := (integrable_const _).indicator hs
  have he : (fun η => if B η then G (X η,Y η) else F (X η,Y η)) = f + (g-f)*u := by
    funext η
    cases h : B η <;> simp [u,s,h,f,g]
  change Integrable f P at hi
  change Integrable g P at hj
  rw [he, integral_add' hi (hd.integrable_mul (hj.sub hi) hu),
    hd.integral_mul_eq_mul_integral (hj.sub hi).aestronglyMeasurable hu.aestronglyMeasurable,
    integral_sub' hj hi, show (∫ η, u η ∂P) = δ from (integral_indicator_one hs).trans hδ]
  dsimp [g,f]
  ring

theorem switched {B : Ω → Bool} {δ : ℝ} (hp : IndepFun X Y P)
    (hb : IndepFun (fun η => (X η,Y η)) B P) (hl : IdentDistrib X Y P P)
    (hm : Measurable B) (hδ : P.real {η | B η = true} = δ)
    (h : MemLp X 2 P) (h₀ : ∫ η, X η ∂P = 0) :
    let Z := fun η => if B η then Y η else X η
    MemLp Z 2 P ∧ (∫ η, Z η ∂P) = 0 ∧
    (∫ η, Z η ^ 2 ∂P) = (∫ η, X η ^ 2 ∂P) ∧
    (∫ η, X η * Z η ∂P) = (1-δ) * ∫ η, X η ^ 2 ∂P := by
  intro Z
  have h' := hl.memLp_iff.mp h
  have hs : MeasurableSet {η | B η = true} := hm (measurableSet_singleton true)
  refine ⟨?_,?_,?_,?_⟩
  · have he : Z = Set.piecewise {η | B η = true} Y X := by
      funext η
      cases e : B η <;> simp [Z,e]
    rw [he]
    exact MemLp.piecewise hs.nullMeasurableSet (h'.restrict _) (h.restrict _)
  · have e := mix_int hb hm hδ measurable_fst measurable_snd
      (h.integrable (by norm_num)) (h'.integrable (by norm_num))
    dsimp at e
    rw [← hl.integral_eq, h₀] at e
    simpa using e
  · have e := mix_int hb hm hδ (measurable_fst.pow_const 2) (measurable_snd.pow_const 2)
      h.integrable_sq h'.integrable_sq
    have eq : (∫ η, X η ^ 2 ∂P) = ∫ η, Y η ^ 2 ∂P :=
      (hl.comp (show Measurable (fun t : ℝ => t ^ 2) by fun_prop)).integral_eq
    simp only [Z, ite_pow]
    dsimp at e
    rw [e, ← eq]
    ring
  · have e := mix_int hb hm hδ (measurable_fst.pow_const 2)
      (measurable_fst.mul measurable_snd) h.integrable_sq (h.integrable_mul h')
    dsimp at e
    have eq : (∫ η, X η * Y η ∂P) = 0 := by
      simpa [h₀] using hp.integral_mul_eq_mul_integral h.aestronglyMeasurable h'.aestronglyMeasurable
    rw [eq,mul_zero,add_zero] at e
    simpa only [Z,mul_ite,sq] using e

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
