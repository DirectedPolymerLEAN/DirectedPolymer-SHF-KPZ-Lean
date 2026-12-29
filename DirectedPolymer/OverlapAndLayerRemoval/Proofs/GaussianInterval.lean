module
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

/-- Measurability in arbitrary positive site weights, including the zero
representative on environments with infinite partition function. -/
theorem measurable_interval_overlap {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (w : Ω → ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (hw : ∀ j, Measurable (fun η => (w η j).val))
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    Measurable (fun η =>
      if h : pointToPlanePartitionFunction p (w η) m n hmn x ≠ ∞ then
        expectedIntervalOverlap p (w η) m n hmn x h a b hma hab hbn
      else 0) := by
  have hpt (s t : ℕ) (hst : s ≤ t) (y z : LatticeSite d) :
      Measurable (fun η => pointToPointPartitionFunction p (w η) s t hst y z) := by
    unfold pointToPointPartitionFunction
    refine Measurable.tsum fun u => ?_
    split_ifs
    · unfold unnormalizedPolymerWeight
      refine measurable_const.mul (Measurable.ennreal_ofReal ?_)
      dsimp only [pathWeight]
      refine Finset.measurable_prod _ fun i _ => ?_
      exact hw _
    · exact measurable_const
  have hpl (s t : ℕ) (hst : s ≤ t) (y : LatticeSite d) :
      Measurable (fun η => pointToPlanePartitionFunction p (w η) s t hst y) :=
    Measurable.tsum (hpt s t hst y)
  let k : ↥(Finset.Icc a b) → Set.Icc m n := fun i =>
    ⟨i.val, hma.trans (Finset.mem_Icc.mp i.property).1,
      (Finset.mem_Icc.mp i.property).2.trans hbn⟩
  let q (i : Set.Icc m n) (y : LatticeSite d) (η : Ω) :=
    ((pointToPointPartitionFunction p (w η) m i.val i.property.1 x y *
      pointToPlanePartitionFunction p (w η) i.val n i.property.2 y) /
        pointToPlanePartitionFunction p (w η) m n hmn x).toReal
  have hq (i : Set.Icc m n) (y : LatticeSite d) : Measurable (q i y) :=
    (((hpt m i.val i.property.1 x y).mul (hpl i.val n i.property.2 y)).div
      (hpl m n hmn x)).ennreal_toReal
  let g := fun η => (∑ i : ↥(Finset.Icc a b), ∑' y, q (k i) y η ^ 2) /
    ((Finset.Icc a b).card : ℝ)
  have hg : Measurable g :=
    (Finset.measurable_sum _ fun i _ => Measurable.tsum fun y =>
      (hq (k i) y).pow_const 2).div_const _
  have he : (fun η =>
      if h : pointToPlanePartitionFunction p (w η) m n hmn x ≠ ∞ then
        expectedIntervalOverlap p (w η) m n hmn x h a b hma hab hbn
      else 0) = (fun η =>
      if pointToPlanePartitionFunction p (w η) m n hmn x ≠ ∞ then g η else 0) := by
    funext η
    split_ifs with h
    · unfold expectedIntervalOverlap
      unfold g
      refine congrArg (· / ((Finset.Icc a b).card : ℝ)) (Finset.sum_congr rfl fun i _ =>
        tsum_congr fun y => congrArg (· ^ 2) ?_)
      exact polymerVisitProbability_eq_partition_function_ratio p (w η) m n hmn x h
        (k i).val (k i).property.1 (k i).property.2 y
    · rfl
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun (hpl m n hmn x) measurable_const).compl
    hg measurable_const

/-- Almost everywhere measurable weights suffice on a finite measure space. -/
theorem integrable_interval_overlap {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (P : Measure Ω) [IsFiniteMeasure P]
    (w : Ω → ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (hw : ∀ j, AEMeasurable (fun η => (w η j).val) P)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    Integrable (fun η =>
      if h : pointToPlanePartitionFunction p (w η) m n hmn x ≠ ∞ then
        expectedIntervalOverlap p (w η) m n hmn x h a b hma hab hbn
      else 0) P := by
  have hm : AEMeasurable w P :=
    AEMeasurable.of_eval fun j =>
      (hw j).subtype_mk (s := {r : ℝ | 0 < r}) (hfs := fun η => (w η j).property)
  have hg := measurable_interval_overlap p id
    (fun j => measurable_subtype_coe.comp (measurable_pi_apply j)) m n hmn x a b hma hab hbn
  refine (integrable_const (1 : ℝ)).mono' (hg.comp_aemeasurable hm).aestronglyMeasurable ?_
  refine ae_of_all _ fun η => ?_
  split_ifs with h
  · have hh := (conditionalOverlap_and_expectedIntervalOverlap_bounds p (w η)
      m n hmn x h a b hma hab hbn).2
    rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
    exact hh.2
  · rw [norm_zero]
    exact zero_le_one

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
