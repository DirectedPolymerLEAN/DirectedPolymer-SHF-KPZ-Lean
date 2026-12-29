module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

public import Mathlib.Tactic
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.Centered

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open DirectedPolymer.Internal.InvariancePrinciple.Proofs
open DirectedPolymer.Internal.InfiniteVolume.Proofs
noncomputable section
theorem A1 : (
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
  ∀ u : ℝ, 0 < u →
    ENNReal.ofReal u *
      P {η | ∃ n : ℕ, n ≤ N ∧
        u ≤ |W η n F - (∫ b, F b ∂R) * W η n (fun _ => 1)|} ≤
    ENNReal.ofReal ((∫ η, |W η N (fun _ => 1) - W η m (fun _ => 1)| ∂P) +
      ∫ z, |F z.1 - F (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R))
) := by
  intro d p Ω _ P _ w hind hi hp hw x m N hm F hf hb R W u hu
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

  let c := ∫ b, F b ∂R
  let X := fun n z => canon p x F n z - c * canon p x (fun _ => 1) n z
  have hx (n) : Measurable (X n) :=
    (canon_meas p x hf n).sub (measurable_const.mul (canon_meas p x measurable_const n))
  have he : ∀ᵐ η ∂P, ∀ n, X n (a η) = W η n F - c * W η n (fun _ => 1) := by
    filter_upwards [ae_all_iff.mpr hp] with η hh
    have e (n H) : canon p x H n (a η) = W η n H := by
      unfold canon W weightedPathExpectation
      apply integral_congr_ae
      refine ae_of_all _ fun b => congrArg (H b * ·) ?_
      unfold pathFactor
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [zero_add, max_eq_left (show 0 ≤ a η _ from hh _)]
      rfl
    intro n
    simp only [X,e]
  have mx (n) : Measurable (fun z => |X n z|) := by simpa only [Real.norm_eq_abs] using (hx n).norm
  have ms : MeasurableSet {z | ∃ n, n ≤ N ∧ u ≤ |X n z|} := by
    simp only [Set.ofPred_exists,Set.ofPred_and]
    exact MeasurableSet.iUnion (fun n => (MeasurableSet.const _).inter
      (measurableSet_le measurable_const (mx n)))
  have q := centeredMax p x μ hm1 hf hb c u hu N
  change ENNReal.ofReal u * Q {z | ∃ n, n ≤ N ∧ u ≤ |X n z|} ≤
    ENNReal.ofReal (∫ z, |X N z| ∂Q) at q
  rw [← hmap, Measure.map_apply_of_aemeasurable ha ms,
    integral_map ha (mx N).aestronglyMeasurable] at q
  refine le_trans (le_of_eq (congrArg (ENNReal.ofReal u * ·) (measure_congr ?_)))
    (q.trans (ENNReal.ofReal_le_ofReal ?_))
  · filter_upwards [he] with η h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,h,c]
  · refine le_trans (le_of_eq (integral_congr_ae ?_))
      (abs_weightedPathExpectation_sub_mean_le p P w hind hi hp hw x m N hm F hf hb)
    filter_upwards [he] with η h using congrArg abs (h N)

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
