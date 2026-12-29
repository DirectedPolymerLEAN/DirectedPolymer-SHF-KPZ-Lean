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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.PastFactor
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (w : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun w P)
  (hInt : ∀ j, Integrable (w j) P) (hPos : ∀ j, ∀ᵐ η ∂P, 0 ≤ w j η)
  (hMean : ∀ j, (∫ η, w j η ∂P) = 1) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N)
    (F : (ℕ → LatticeSite d) → ℝ) (hF : Measurable F)
    (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1),
  let R := referenceWalkIncrementLaw p
  let W := fun η n f => weightedPathExpectation p (fun j => w j η) x n f
  (∫ η, |W η N F - (∫ b, F b ∂R) * W η N (fun _ => 1)| ∂P) ≤
    (∫ η, |W η N (fun _ => 1) - W η m (fun _ => 1)| ∂P) +
    ∫ z, |F z.1 - F (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R)
) := by
  intro d p Ω _ P _ w hind hi hp hw x m N hm F hf hb R W
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  let G := fun b => 1 - F b
  let u := fun _ : ℕ → LatticeSite d => (1 : ℝ)
  let a := ∫ b, F b ∂R
  have h0 : 0 ≤ a := integral_nonneg (fun b => (hb b).1)
  have h1 : a ≤ 1 := by
    have hh := integral_mono (bounded_integrable (P := R) hf hb) (integrable_const (1 : ℝ))
      (fun b => (hb b).2)
    simpa [a] using hh
  have hF : Integrable F R := bounded_integrable hf hb
  have hG : Measurable G := measurable_const.sub hf
  have hGi : Integrable G R := (integrable_const (1 : ℝ)).sub hF
  have H := A2 p P w hind hi hp hw x
  have I (n) := H n F hF hf
  have J (n) := H n G hGi hG
  have U (n) := H n u (integrable_const _) measurable_const
  have eq (n) : ∀ᵐ η ∂P, W η n G = W η n u - W η n F := by
    filter_upwards [(I n).1,(U n).1] with η he hu
    unfold W weightedPathExpectation G u
    simp_rw [sub_mul]
    exact integral_sub hu he
  let D := fun f η => |W η N f - W η m f|
  have fI : Integrable (D F) P := ((I N).2.1.sub (I m).2.1).abs
  have gI : Integrable (D G) P := ((J N).2.1.sub (J m).2.1).abs
  have fL : (∫ η, D F η ∂P) ≤ ∫ η, D u η ∂P :=
    A3 p P w hind hi hp hw x m N hm F u hf measurable_const (fun b => (hb b).1)
      (fun b => (hb b).2) (integrable_const _)
  have gL : (∫ η, D G η ∂P) ≤ ∫ η, D u η ∂P :=
    A3 p P w hind hi hp hw x m N hm G u hG measurable_const (fun b => sub_nonneg.mpr (hb b).2)
      (fun b => sub_le_self _ (hb b).1) (integrable_const _)
  let T := fun n η => |W η n F - a * W η n u|
  have it (n) : Integrable (T n) P := ((I n).2.1.sub ((U n).2.1.const_mul a)).abs
  have hL : (∫ η, T N η ∂P) ≤ ∫ η, (1-a) * D F η + a * D G η + T m η ∂P := by
    refine integral_mono_ae (it N) (((fI.const_mul _).add (gI.const_mul _)).add (it m)) ?_
    filter_upwards [eq m, eq N] with η hm' hn'
    simp only [T,D,hm',hn']
    have e : W η N F - a * W η N u =
        ((1 - a) * (W η N F - W η m F) -
          a * ((W η N u - W η N F) - (W η m u - W η m F))) +
        (W η m F - a * W η m u) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    simpa only [abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1)] using
      abs_sub ((1 - a) * (W η N F - W η m F)) (a * ((W η N u - W η N F) - (W η m u - W η m F)))
  erw [integral_add ((fI.const_mul _).add (gI.const_mul _)) (it m),
    integral_add (fI.const_mul _) (gI.const_mul _),integral_const_mul, integral_const_mul] at hL
  refine hL.trans (add_le_add ?_ (at_cutoff p P w hind hi hp hw x m F hf hb))
  change _ ≤ ∫ η, D u η ∂P
  exact (add_le_add (mul_le_mul_of_nonneg_left fL (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left gL h0)).trans_eq (by ring)

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
