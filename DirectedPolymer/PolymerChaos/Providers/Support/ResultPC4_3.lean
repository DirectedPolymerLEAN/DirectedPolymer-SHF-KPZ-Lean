module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
public import DirectedPolymer.CollisionSecondMoments.Variance
import Mathlib.Tactic
public import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι u uα uγ
namespace DirectedPolymer.Internal.PolymerChaos.Proofs
public section

open DirectedPolymer.Internal.SpatialMoments
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {p : PMF (LatticeSite d)} {m n : ℕ} {hmn : m ≤ n} {x y : LatticeSite d}
  {g : LatticeSite d → ℝ} {A : Finset (ℕ+ × LatticeSite d)}

open CollisionSecondMoments

theorem meas_xi (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
    Measurable (fun r => (normalizedDisorderWeight ν β hExp r).val - 1) := by
  simp only [normalizedDisorderWeight]
  fun_prop

theorem PC4_3 : (
∀ {ι : Type uι} {Ω : Type u} [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P) (hLaw : ∀ i, IdentDistrib (ω i) id P ν),
  let ξ := fun i η => (normalizedDisorderWeight ν β hExp (ω i η)).val - 1
  let σSq := (normalizedDisorderWeightVariance ν β hExp).toReal
  iIndepFun ξ P ∧ (∀ i, MemLp (ξ i) 2 P) ∧ (∀ i, ∫ η, ξ i η ∂P = 0) ∧
    (∀ i, ∫ η, ξ i η ^ 2 ∂P = σSq)
) := by
  intro ι Ω m ν hν β hExp hσ P hp ω hi hl ξ v
  let f := fun r => (normalizedDisorderWeight ν β hExp r).val - 1
  have hm : Measurable f := meas_xi ν β hExp
  have hd (i) : IdentDistrib (ξ i) f P ν := (hl i).comp hm
  have hw := (scalar_normalization ν β hExp).2
  rw [weight_variance_eq_evariance, evariance_lt_top_iff_memLp hw.1.1] at hσ
  have hf : MemLp f 2 ν := hσ.sub (memLp_const (1 : ℝ))
  refine ⟨hi.comp (fun _ => f) (fun _ => hm),fun i => (hd i).memLp_iff.mpr hf,?_,?_⟩
  · intro i
    rw [(hd i).integral_eq]
    unfold f
    rw [integral_sub hw.1 (integrable_const 1),hw.2]
    simp
  · intro i
    have es := ((hd i).comp (measurable_id.pow_const 2)).integral_eq
    refine es.trans ?_
    change (∫ r, (f r)^2 ∂ν) = (∫⁻ r, ENNReal.ofReal ((f r)^2) ∂ν).toReal
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun r => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun r => sq_nonneg _)]

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
