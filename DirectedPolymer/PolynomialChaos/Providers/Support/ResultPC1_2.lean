module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Hilbert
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

theorem PC1_2 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₂ : ∀ i, MemLp (ξ i) 2 P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (ψ : Finset ι → ℝ),
  (∃ X, HasPolynomialChaos P ξ ψ X) ↔
    Summable (fun A => (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P))
) := by
  intro ι Ω m P hP ξ hi h₂ h₀ ψ
  let h := mono_mem hi h₂
  let f := fun A => ψ A • (h A).toLp (chaosMonomial ξ A)
  let w := fun A => (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P)
  have e (s : Finset (Finset ι)) : ‖∑ A ∈ s, w A‖ = ‖∑ A ∈ s, f A‖ ^ 2 := by
    change ‖∑ A ∈ s, (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P)‖ = _
    rw [← energy hi h₀ h ψ, Real.norm_of_nonneg (sq_nonneg _)]
  constructor
  · rintro ⟨X, hX⟩
    have hf : Summable f := (expansion hX h).summable
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hf _ (Real.sqrt_pos.mpr hε)
    refine ⟨s, fun t ht => ?_⟩
    rw [e t]
    exact (Real.lt_sqrt (norm_nonneg _)).mp (hs t ht)
  · intro hw
    have hf : Summable f := by
      apply summable_iff_vanishing_norm.mpr
      intro ε hε
      obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hw _ (sq_pos_of_pos hε)
      refine ⟨s, fun t ht => ?_⟩
      have aux := hs t ht
      rw [e t] at aux
      exact lt_of_pow_lt_pow_left₀ 2 hε.le aux
    let Z := ∑' A, f A
    refine ⟨Z, Lp.memLp Z, h, ?_⟩
    rw [Lp.toLp_coeFn]
    exact hf.hasSum

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
