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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.CompareIncrements
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (w : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun w P)
  (hInt : ∀ j, Integrable (w j) P) (hPos : ∀ j, ∀ᵐ η ∂P, 0 ≤ w j η)
  (hMean : ∀ j, (∫ η, w j η ∂P) = 1) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N)
  (F G : (ℕ → LatticeSite d) → ℝ) (hF : Measurable F) (hG : Measurable G)
  (h0 : ∀ b, 0 ≤ F b) (hFG : ∀ b, F b ≤ G b)
  (hIntG : Integrable G (referenceWalkIncrementLaw p)),
  let W := fun η n f => weightedPathExpectation p (fun j => w j η) x n f
  (∫ η, |W η N F - W η m F| ∂P) ≤ ∫ η, |W η N G - W η m G| ∂P
) := by
  intro d p Ω _ P _ w hind hi hp hw x m N hm F G hf hg hn hl hig
  let μ := fun i => P.map (w i)
  let Q := Measure.infinitePi μ
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hi i).aemeasurable).mpr inferInstance
  let a := fun η i => w i η
  have hmap : P.map a = Q := hind.map_fun_eq_infinitePi_map₀' (fun i => (hi i).aemeasurable)
  have ha : AEMeasurable a P := aemeasurable_pi_iff.mpr (fun i => (hi i).aemeasurable)
  have hm1 (i) : (∫ z, max (z i) 0 ∂Q) = 1 := by
    rw [← hmap, integral_map ha ((measurable_pi_apply i).max measurable_const).aestronglyMeasurable]
    refine (integral_congr_ae ?_).trans (hw i)
    filter_upwards [hp i] with η h using max_eq_left h
  have eq (H) (hh : Measurable H) :
      (∫ z, |canon p x H N z - canon p x H m z| ∂Q) =
      ∫ η, |weightedPathExpectation p (a η) x N H - weightedPathExpectation p (a η) x m H| ∂P := by
    simp_rw [← Real.norm_eq_abs]
    erw [← hmap, integral_map ha ((canon_meas p x hh N).sub (canon_meas p x hh m)).norm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hp] with η hh
    have e (n) : canon p x H n (a η) = weightedPathExpectation p (a η) x n H := by
      unfold canon weightedPathExpectation
      apply integral_congr_ae
      refine ae_of_all _ fun b => congrArg (H b * ·) ?_
      unfold pathFactor
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [zero_add, max_eq_left (show 0 ≤ a η _ from hh _)]
      rfl
    exact congrArg norm (congrArg₂ (· - ·) (e N) (e m))
  have h := canon_comparison p x μ hm1 hm hf hg hn hl hig
  rw [eq F hf,eq G hg] at h
  exact h

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
