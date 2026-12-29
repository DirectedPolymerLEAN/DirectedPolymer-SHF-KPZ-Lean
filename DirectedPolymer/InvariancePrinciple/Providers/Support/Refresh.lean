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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultA3
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

open Critical2DKPZ.Gaussian
variable {d : ℕ+}
lemma bounded_integrable {α : Type u} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {F : α → ℝ} (hm : Measurable F) (hb : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable F P :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (hb x).1).le.trans (hb x).2)

lemma refresh (p : PMF (LatticeSite d)) (m : ℕ) (F : (ℕ → LatticeSite d) → ℝ)
    (hf : Measurable F) (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1) :
    let R := referenceWalkIncrementLaw p
    ∃ J : (ℕ → LatticeSite d) → ℝ, Measurable J ∧ Integrable J R ∧
    (∀ b c, (∀ i, m ≤ i → b i = c i) → J b = J c) ∧
    (∫ b, J b ∂R) = (∫ b, F b ∂R) ∧
    (∫ b, |F b - J b| ∂R) ≤
      ∫ z, |F z.1 - F (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R) := by
  intro R
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  let s := Finset.range m
  let V := fun z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d) => F (s.piecewise z.2 z.1)
  have hV : Measurable V := hf.comp ((measurable_finsetPiecewise s).comp measurable_swap)
  have iV : Integrable V (R.prod R) := bounded_integrable hV (fun _ => hb _)
  let J := fun b => ∫ c, V (b,c) ∂R
  refine ⟨J,hV.stronglyMeasurable.integral_prod_right'.measurable,iV.integral_prod_left,?_,?_,?_⟩
  · intro b c he
    apply integral_congr_ae
    refine ae_of_all _ fun a => congrArg F ?_
    funext i
    by_cases hi : i < m
    · simp [s,Finset.piecewise,hi]
    · simp [s,Finset.piecewise,hi,he i (le_of_not_gt hi)]
  · unfold J
    rw [integral_integral_swap iV]
    exact integral_integral_piecewise (fun _ : ℕ => p.toMeasure) (s := s) (bounded_integrable hf hb)
  · have hi : Integrable F R := bounded_integrable hf hb
    have hD : Integrable (fun z => |F z.1 - V z|) (R.prod R) :=
      ((hi.comp_fst R).sub iV).abs
    have ee : (fun z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d) =>
        |F z.1 - F (fun i => if i < m then z.2 i else z.1 i)|) = fun z => |F z.1 - V z| := by
      funext z
      have e : (fun i => if i < m then z.2 i else z.1 i) = s.piecewise z.2 z.1 := by
        funext i; simp [s,Finset.piecewise]
      rw [e]
    rw [ee,integral_prod _ hD]
    refine integral_mono_ae (hi.sub iV.integral_prod_left).abs hD.integral_prod_left ?_
    filter_upwards [iV.prod_right_ae] with b h
    change |F b - ∫ c, V (b,c) ∂R| ≤ ∫ c, |F b - V (b,c)| ∂R
    have t : |∫ c, F b - V (b,c) ∂R| ≤ ∫ c, |F b - V (b,c)| ∂R := abs_integral_le_integral_abs
    rwa [integral_sub (integrable_const _) h,integral_const,probReal_univ,one_smul] at t

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
