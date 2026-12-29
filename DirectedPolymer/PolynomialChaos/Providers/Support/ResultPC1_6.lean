module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_5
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
theorem coe_series_sum {α : Type uα} (s : Finset α) (f : α → Lp ℝ 2 P)
    (g : α → Ω → ℝ) (he : ∀ a, ⇑(f a) =ᵐ[P] g a) :
    ⇑(∑ i ∈ s, f i) =ᵐ[P] fun η => ∑ i ∈ s, g i η := by
  refine (Lp.coeFn_fun_finsetSum s f).trans ?_
  filter_upwards [s.eventually_all.mpr (fun i _ => he i)] with η hη
  exact Finset.sum_congr rfl hη

omit [IsProbabilityMeasure P] in
theorem conv_rep {α : Type uα} {l : Filter α}
    (f : α → Lp ℝ 2 P) (g : α → Ω → ℝ) (he : ∀ a, ⇑(f a) =ᵐ[P] g a)
    (hX : MemLp X 2 P) (ht : Tendsto f l (𝓝 (hX.toLp X))) :
    Tendsto (fun n => eLpNorm (fun η => X η - g n η) 2 P) l (𝓝 0) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ X hX).mp ht
  refine h.congr fun n => ?_
  rw [eLpNorm_sub_comm]
  exact eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub (he n))

theorem PC1_6 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) (ξ : ι → Ω → ℝ)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (Λ : ℕ → Finset ι) (hΛ : ∀ i, ∀ᶠ n in atTop, i ∈ Λ n),
  Tendsto (fun n => eLpNorm (fun η =>
    X η - ∑ A ∈ (Λ n).powerset, ψ A * chaosMonomial ξ A η) 2 P) atTop (𝓝 0)
) := by
  intro ι Ω m P ξ ψ X hx Λ hΛ
  obtain ⟨hX,h,s⟩ := hx
  have ht : Tendsto (fun n => (Λ n).powerset) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    have hh : ∀ᶠ n in atTop, ∀ A ∈ a, ∀ i ∈ A, i ∈ Λ n :=
      a.eventually_all.mpr fun A _ => A.eventually_all.mpr fun i _ => hΛ i
    exact hh.mono fun n hn A hA => Finset.mem_powerset.mpr (fun i hi => hn A hA i hi)
  refine conv_rep _ _ ?_ hX (s.comp ht)
  intro n
  refine coe_series_sum (Λ n).powerset (fun A => ψ A • (h A).toLp _) (fun A η =>
    ψ A * chaosMonomial ξ A η) ?_
  intro A
  filter_upwards [Lp.coeFn_smul (ψ A) ((h A).toLp _), (h A).coeFn_toLp] with η he ha
  rw [he, Pi.smul_apply, ha, smul_eq_mul]

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
