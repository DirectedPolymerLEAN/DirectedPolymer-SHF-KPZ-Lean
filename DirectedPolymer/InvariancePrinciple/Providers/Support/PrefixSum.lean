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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultC1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

variable {d : ℕ+}
@[expose] def cyl (n : ℕ) (a : PathIncrements d (n - 0)) : Set (ℕ → LatticeSite d) :=
  {b | ∀ i : Fin (n-0), b i.val = a i}

@[expose] def fill (n : ℕ) (a : PathIncrements d (n - 0)) (i : ℕ) : LatticeSite d :=
  if hi : i < n - 0 then a ⟨i,hi⟩ else 0

lemma cyl_meas (n : ℕ) (a : PathIncrements d (n-0)) : MeasurableSet (cyl n a) := by
  unfold cyl
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply i.val) measurable_const

lemma prefix_sum (n : ℕ) (R : Measure (ℕ → LatticeSite d))
    (F L : (ℕ → LatticeSite d) → ℝ) (hi : Integrable (fun b => F b * L b) R)
    (hp : ∀ b c, (∀ i, i < n → b i = c i) → F b = F c) :
    HasSum (fun a => F (fill n a) * ∫ b in cyl n a, L b ∂R) (∫ b, F b * L b ∂R) := by
  have hd : Pairwise (Function.onFun Disjoint (cyl (d := d) n)) := by
    intro a c h
    exact Set.disjoint_left.mpr fun b ha hc => h (funext fun i => (ha i).symm.trans (hc i))
  have hu : (⋃ a : PathIncrements d (n-0), cyl n a) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro b
    exact Set.mem_iUnion.mpr ⟨fun i => b i.val,fun i => rfl⟩
  have hs := hasSum_integral_iUnion (cyl_meas n) hd hi.integrableOn
  rw [hu,setIntegral_univ] at hs
  refine hs.congr_fun fun a => ?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (cyl_meas n a)
  intro b hb
  have he : F b = F (fill n a) := hp b _ (fun i hi => by
    have hit : i < n - 0 := by simpa
    simpa only [fill,dite_eq_left hit] using hb ⟨i,hit⟩)
  simp only [he]

lemma law_sum (n : ℕ) (R : Measure (ℕ → LatticeSite d)) [IsProbabilityMeasure R]
    (F : (ℕ → LatticeSite d) → ℝ) (hi : Integrable F R)
    (hp : ∀ b c, (∀ i, i < n → b i = c i) → F b = F c) :
    HasSum (fun a => F (fill n a) * (R (cyl n a)).toReal) (∫ b, F b ∂R) := by
  have h := prefix_sum n R F (fun _ => 1) (by simpa) hp
  simpa [Measure.real] using h

lemma weighted_sum (p : PMF (LatticeSite d)) (x : LatticeSite d) (n N : ℕ)
    (w : ℕ+ × LatticeSite d → ℝ) (hp : ∀ i, 0 ≤ w i)
    (hz : 0 < weightedPathExpectation p w x N (fun _ => 1)) (F : (ℕ → LatticeSite d) → ℝ)
    (hi : Integrable (fun b => F b * along x N w b) (referenceWalkIncrementLaw p))
    (hc : ∀ b c, (∀ i, i < n → b i = c i) → F b = F c) :
    HasSum (fun a => F (fill n a) * (ENNReal.ofReal
      (polymerExpectation p w x N ((cyl n a).indicator (fun _ => 1)))).toReal)
      (polymerExpectation p w x N F) := by
  let Z := weightedPathExpectation p w x N (fun _ => 1)
  have h := (prefix_sum n _ F _ hi hc).div_const Z
  refine h.congr_fun fun a => ?_
  let L := along x N w
  have he : polymerExpectation p w x N ((cyl n a).indicator (fun _ => 1)) =
      (∫ b in cyl n a, L b ∂referenceWalkIncrementLaw p) / Z := by
    change (∫ b, (cyl n a).indicator (fun _ => (1 : ℝ)) b * L b ∂referenceWalkIncrementLaw p) / Z = _
    rw [← integral_indicator (cyl_meas n a)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun b => by by_cases h : b ∈ cyl n a <;> simp [h]
  have h0 : 0 ≤ ∫ b in cyl n a, L b ∂referenceWalkIncrementLaw p :=
    integral_nonneg fun b => Finset.prod_nonneg fun j _ => hp _
  rw [he,ENNReal.toReal_ofReal (div_nonneg h0 hz.le),mul_div_assoc]

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
