module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_4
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

omit [IsProbabilityMeasure P] in
theorem sub_exp (hx : HasPolynomialChaos P ξ ψ X) (hy : HasPolynomialChaos P ξ φ Y) :
    HasPolynomialChaos P ξ (ψ - φ) (X - Y) := by
  obtain ⟨hX,h,s⟩ := hx
  obtain ⟨hY,_,t⟩ := hy
  refine ⟨hX.sub hY,h,?_⟩
  rw [MemLp.toLp_sub]
  simpa only [Pi.sub_apply, sub_smul] using s.sub t

omit [IsProbabilityMeasure P] in
theorem ae_exp (hx : HasPolynomialChaos P ξ ψ X) (hxy : X =ᵐ[P] Y) :
    HasPolynomialChaos P ξ ψ Y := by
  obtain ⟨hX,h,s⟩ := hx
  have hY := hX.ae_eq hxy
  exact ⟨hY,h, ((hX.toLp_eq_toLp_iff hY).mpr hxy) ▸ s⟩

theorem PC1_5 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (φ : Finset ι → ℝ) (Y : Ω → ℝ) (hY : HasPolynomialChaos P ξ φ Y),
  (X =ᵐ[P] Y) ↔ ∀ A, 0 < (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P) → ψ A = φ A
) := by
  intro ι Ω m P hp ξ hi h₀ ψ X hx φ Y hy
  have hz := sub_exp hx hy
  have hs := (PC1_3 P ξ hi h₀ _ _ hz).2.1
  have hnn (A : Finset ι) : 0 ≤ ∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P :=
    Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  constructor
  · intro he A hA
    have hh := le_hasSum hs A (fun j _ => mul_nonneg (sq_nonneg _) (hnn j))
    have he' : (∫ η, ((X - Y) η) ^ 2 ∂P) = 0 := by
      rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (ltwo hz).integrable_sq]
      filter_upwards [he] with η hη
      simp [hη]
    rw [he'] at hh
    by_contra hne
    exact (not_lt.mpr hh) (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hA)
  · intro h
    have he : (∫ η, ((X - Y) η) ^ 2 ∂P) = 0 := by
      refine hs.unique ?_
      refine hasSum_zero.congr_fun fun A => ?_
      by_cases hA : 0 < ∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P
      · simp [h A hA]
      · simp [(hnn A).antisymm (not_lt.mp hA) |>.symm]
    have he' := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (ltwo hz).integrable_sq).mp he
    filter_upwards [he'] with η hη
    exact sub_eq_zero.mp (by simpa using hη)

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
