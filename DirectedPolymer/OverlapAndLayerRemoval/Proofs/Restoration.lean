module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.VisitNormalization
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.AverageInterval
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.OneStep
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

open FreeEnergy PredictiveOverlapAndSecondMoments

/- On a fixed background, reinsert the layer at k. Both the change of the
logarithm and the overlap are expressed using the very same weighted sum. -/
set_option maxHeartbeats 900000 in
theorem restore_on_background {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (x : LatticeSite d) (m n : ℕ) (k : ℕ+) (hmk : m < (k : ℕ)) (hkn : (k : ℕ) ≤ n)
    (g f : ℕ+ × LatticeSite d → ℝ)
    (hfg : ∀ j : ℕ+ × LatticeSite d, j.1 ≠ k → f j = g j)
    (hu : pointToPlanePartitionFunction p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp g) k) m n (hmk.le.trans hkn) x ≠ ∞)
    (hf : normalizedPointToPlanePartitionFunction p ν β hExp f m n (hmk.le.trans hkn) x ≠ ∞) :
    let hmn := hmk.le.trans hkn
    let w := weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp g) k
    let U := pointToPlanePartitionFunction p w m n hmn x
    let W := normalizedPointToPlanePartitionFunction p ν β hExp f m n hmn x
    let π := polymerVisitProbability p w m n hmn x hu ⟨k,hmk.le,hkn⟩
    let a := fun y => π y * (normalizedDisorderWeight ν β hExp (f (k,y))).val
    let R := if h : pointToPlanePartitionFunction p (gibbsFactor β f) m n hmn x ≠ ∞ then
        expectedIntervalOverlap p (gibbsFactor β f) m n hmn x h k k hmk.le le_rfl hkn
      else 0
    Real.log U.toReal - Real.log W.toReal = -Real.log (∑' y, a y) ∧
      R = ∑' y, (a y / ∑' i, a i) ^ 2 := by
  intro hmn w U W π a R
  have hw : w = weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp f) k := by
    funext j
    by_cases hh : j.1 = k
    · simp [w,weightWithoutTimeLayer,hh]
    simp [w,weightWithoutTimeLayer,hh,normalizedGibbsFactor,hfg j hh]
  have hraw := (WposFinite p ν β hExp f m n hmn x).2.mp hf
  have hn := hf
  rw [normalized_pointToPlane_eq] at hn
  have hu' : pointToPlanePartitionFunction p w m n hmn x ≠ ∞ := hu
  have hu'' := hu'
  rw [hw] at hu''
  have h1 := partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer
    p (normalizedGibbsFactor ν β hExp f) m n x k hmk hkn hu'' hn
  have hπ (i) : π i = polymerVisitProbability p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp f) k) m n hmn x hu''
      ⟨k,hmk.le,hkn⟩ i := by
    change polymerVisitProbability p w m n hmn x hu' _ i = _
    generalize_proofs
    congr 1
  constructor
  · have hZ : (∑' y, a y) = W.toReal / U.toReal := by
      unfold a W U
      simp_rw [hπ,hw,normalized_pointToPlane_eq]
      exact h1.1.tsum_eq
    have hp := ENNReal.toReal_pos (WposFinite p ν β hExp f m n hmn x).1.ne' hf
    have hp' := ENNReal.toReal_pos (pointToPlanePartitionFunction_pos p w m n hmn x).ne' hu'
    rw [hZ,Real.log_div hp.ne' hp'.ne',neg_sub]
  · unfold R
    rw [dite_eq_left hraw,singleton_interval_overlap_eq]
    apply tsum_congr
    intro y
    rw [visit_normalization p ν β hExp f m n hmn x hraw hn]
    unfold a
    simp_rw [hπ]
    exact congrArg (fun z : ℝ => z^2) (h1.2.2 y)

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
