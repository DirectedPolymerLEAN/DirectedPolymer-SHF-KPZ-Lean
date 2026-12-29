module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Condition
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

theorem PC2_2 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ℱ : ι → MeasurableSpace Ω) (hle : ∀ i, ℱ i ≤ ‹MeasurableSpace Ω›)
  (hi : iIndep ℱ P) (ξ : ι → Ω → ℝ) (hm : ∀ i, Measurable[ℱ i] (ξ i))
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (J : Set ι),
  let Y := P[X | ⨆ i ∈ J, ℱ i]
  HasPolynomialChaos P ξ (fun A => if (↑A : Set ι) ⊆ J then ψ A else 0) Y ∧
  HasSum (fun A : Finset ι => if (↑A : Set ι) ⊆ J then 0 else (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P))
    (∫ η, (X η - Y η) ^ 2 ∂P)
) := by
  intro ι Ω m P hp ℱ hle hi ξ hm h₀ ψ X hx J
  have hl : (⨆ i ∈ J, ℱ i) ≤ m := iSup₂_le fun i _ => hle i
  let C : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
    (lpMeas ℝ ℝ (⨆ i ∈ J, ℱ i) 2 P).subtypeL.comp (condExpL2 ℝ ℝ hl)
  have hc (Z : Ω → ℝ) (hz : MemLp Z 2 P) :
      ⇑(C (hz.toLp Z)) =ᵐ[P] P[Z | ⨆ i ∈ J, ℱ i] :=
    MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) hl hz
  let S := {A : Finset ι | (↑A : Set ι) ⊆ J}
  have h₂ := coords hx
  obtain ⟨hX,h,s⟩ := hx
  let Y := C (hX.toLp _)
  have hY : HasPolynomialChaos P ξ (S.indicator ψ) Y := by
    refine ⟨Lp.memLp Y,h,?_⟩
    rw [Lp.toLp_coeFn]
    refine (s.mapL C).congr_fun fun A => ?_
    rw [map_smul]
    have hA := (hc _ (h A)).trans (cond_mono hle hi hm h₂ h₀ J A)
    by_cases ha : (↑A : Set ι) ⊆ J
    · rw [ite_eq_left ha] at hA
      rw [Set.indicator_of_mem (show A ∈ S from ha)]
      exact congrArg (fun v : Lp ℝ 2 P => ψ A • v) (Lp.ext (hA.trans (h A).coeFn_toLp.symm)) |>.symm
    · rw [ite_eq_right ha] at hA
      have he : C ((h A).toLp _) = 0 := Lp.ext (hA.trans (Lp.coeFn_zero ..).symm)
      rw [Set.indicator_of_notMem (show A ∉ S from ha), he, smul_zero, zero_smul]
  have hz := ae_exp hY (hc X hX)
  refine ⟨hz,?_⟩
  have hr := sub_exp (show HasPolynomialChaos P ξ ψ X from ⟨hX,h,s⟩) hz
  refine (PC1_3 P ξ (field_indep hi hm) h₀ _ _ hr).2.1.congr_fun fun A => ?_
  by_cases ha : (↑A : Set ι) ⊆ J <;> simp [S,Set.indicator,ha]

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
