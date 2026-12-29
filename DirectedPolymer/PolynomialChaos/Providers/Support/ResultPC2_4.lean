module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Switch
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

theorem group_nonempty {w : Finset ι → ℝ} {v q : ℝ} (hw : Summable w)
    (h : HasSum (fun A : Finset ι => if A = ∅ then 0 else q ^ A.card * w A) v) :
    HasSum (fun k : ℕ => q ^ (k+1) *
      (∑' A : Finset ι, if A.card = k+1 then w A else 0)) v := by
  let g := fun k : ℕ => if k = 0 then 0 else
    q ^ k * (∑' A : Finset ι, if A.card = k then w A else 0)
  have hs : HasSum g v := by
    apply group_sum h
    intro k
    by_cases hk : k = 0
    · subst k
      simp only [g,ite_true]
      refine hasSum_zero.congr_fun fun A => ?_
      by_cases he : A = ∅ <;> simp [he]
    · have ht : Summable (fun A : Finset ι => if A.card = k then w A else 0) := by
        refine (hw.indicator {A | A.card = k}).congr fun A => ?_
        by_cases e : A.card = k <;> simp [e]
      simp only [g,ite_eq_right hk]
      refine (ht.hasSum.mul_left _).congr_fun fun A => ?_
      by_cases he : A = ∅
      · simp [he, Ne.symm hk]
      · by_cases ha : A.card = k <;> simp [ha,he]
  have hv := (hasSum_nat_add_iff (f := g) (g := v) 1).mpr (by simpa [g] using hs)
  simpa [g] using hv

theorem PC2_4 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ ξ' : ι → Ω → ℝ) (B : ι → Ω → Bool)
  (hi : iIndepFun (fun i η => (ξ i η, ξ' i η, B i η)) P)
  (hp : ∀ i, IndepFun (ξ i) (ξ' i) P)
  (hb : ∀ i, IndepFun (fun η => (ξ i η, ξ' i η)) (B i) P)
  (hlaw : ∀ i, IdentDistrib (ξ i) (ξ' i) P P)
  (hm : ∀ i, Measurable (B i)) (δ : ℝ)
  (hδ : ∀ i, P.real {η | B i η = true} = δ)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X),
  let ζ := fun i η => if B i η then ξ' i η else ξ i η
  let w := fun k : ℕ =>
    ∑' A : Finset ι, if A.card = k then (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P) else 0
  (∀ k : ℕ, Summable (fun A : Finset ι =>
    if A.card = k then (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P) else 0)) ∧
  HasSum (fun k : ℕ => w (k + 1)) (Var[X; P]) ∧
  (∃ Y, HasPolynomialChaos P ζ ψ Y) ∧
  ∀ Y, HasPolynomialChaos P ζ ψ Y → Var[Y; P] = Var[X; P] ∧
    HasSum (fun k : ℕ => (1 - δ) ^ (k + 1) * w (k + 1)) (cov[X, Y; P])
) := by
  intro ι Ω m P hp ξ ξ' B hi hind hb hlaw hm δ hδ h₀ ψ X hx ζ w
  have hj : iIndepFun (fun i η => (ξ i η,ζ i η)) P := by
    let f := fun (z : ℝ × ℝ × Bool) => (z.1, if z.2.2 then z.2.1 else z.1)
    have hf : Measurable f := by
      apply Measurable.prodMk measurable_fst
      exact Measurable.ite ((measurable_snd.comp measurable_snd) (measurableSet_singleton true))
        (measurable_fst.comp measurable_snd) measurable_fst
    exact hi.comp (fun _ => f) (fun _ => hf)
  have hξ : iIndepFun ξ P := hj.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hζ : iIndepFun ζ P := hj.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have he (i) := switched (hind i) (hb i) (hlaw i) (hm i) (hδ i) (coords hx i) (h₀ i)
  have hz : ∀ i, ∫ η, ζ i η ∂P = 0 := fun i => (he i).2.1
  have hv : ∀ i, (∫ η, ζ i η ^ 2 ∂P) = (∫ η, ξ i η ^ 2 ∂P) := fun i => (he i).2.2.1
  have hc : ∀ i, (∫ η, ξ i η * ζ i η ∂P) = (1-δ) * (∫ η, ξ i η ^ 2 ∂P) :=
    fun i => (he i).2.2.2
  have hX := PC1_3 P ξ hξ h₀ ψ X hx
  have hs := hX.2.1.summable
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    refine (hs.indicator {A | A.card = k}).congr fun A => ?_
    by_cases e : A.card = k <;> simp [e]
  · simpa [w] using group_nonempty (q := 1) hs (by simpa using hX.2.2)
  · apply (PC1_2 P ζ hζ (fun i => (he i).1) hz ψ).mpr
    simpa only [hv] using hs
  · intro Y hy
    constructor
    · refine (PC1_3 P ζ hζ hz ψ Y hy).2.2.unique ?_
      simpa only [hv] using hX.2.2
    · apply group_nonempty (q := 1-δ) hs
      refine (PC1_4 P ξ ζ hj h₀ hz ψ X hx ψ Y hy).2.congr_fun fun A => ?_
      simp only [hc, Finset.prod_mul_distrib, Finset.prod_const, sq]
      split <;> ring

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
