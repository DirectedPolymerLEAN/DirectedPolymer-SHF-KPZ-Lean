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

theorem pair_limit (hi : iIndepFun (fun i η => (ξ i η, ξ' i η)) P)
    (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (h₀' : ∀ i, ∫ η, ξ' i η ∂P = 0)
    (hx : HasPolynomialChaos P ξ ψ X) (hy : HasPolynomialChaos P ξ' φ Y) :
    HasSum (fun A => ψ A * φ A * ∏ i ∈ A, ∫ η, ξ i η * ξ' i η ∂P)
      (∫ η, X η * Y η ∂P) := by
  obtain ⟨hX,h,s⟩ := hx
  obtain ⟨hY,g,t⟩ := hy
  unfold HasSum at s t ⊢
  have he := s.inner (𝕜 := ℝ) t
  simp only [pair_sum hi h₀ h₀' h g, inner_L2] at he
  exact he

theorem chaos_mean (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
    (hx : HasPolynomialChaos P ξ ψ X) : (∫ η, X η ∂P) = ψ ∅ := by
  obtain ⟨hX,h,s⟩ := hx
  let u : Ω → ℝ := fun _ => 1
  have hu : MemLp u 2 P := memLp_const _
  have hd : HasPolynomialChaos P ξ (fun A => if A = ∅ then 1 else 0) u := by
    refine ⟨hu,h, ?_⟩
    refine (hasSum_ite_eq (∅ : Finset ι) (hu.toLp u)).congr_fun ?_
    intro A
    by_cases he : A = ∅
    · subst A
      simp only [ite_true, one_smul]
      apply Lp.ext
      filter_upwards [hu.coeFn_toLp, (h ∅).coeFn_toLp] with η hu' ha'
      simp [ha',u,chaosMonomial]
    · simp [he]
  have hh := pair_limit (dup_indep hi) h₀ h₀ (show HasPolynomialChaos P ξ ψ X from ⟨hX,h,s⟩) hd
  have hv := hh.tsum_eq
  rw [tsum_eq_single ∅] at hv
  · simpa [u] using hv.symm
  · intro A ha
    simp [ha]

theorem excise {w : Finset ι → ℝ} {a : ℝ} (hw : HasSum w a) :
    HasSum (fun A => if A = ∅ then 0 else w A) (a - w ∅) := by
  have h := hw.sub (hasSum_ite_eq ∅ (w ∅))
  refine h.congr_fun ?_
  intro A
  by_cases he : A = ∅ <;> simp [he]

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
