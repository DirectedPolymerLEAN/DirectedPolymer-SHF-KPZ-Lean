module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.B5
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.LayerExpectation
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

open PredictiveOverlapAndSecondMoments

set_option maxHeartbeats 1000000 in

theorem expected_log_partitionFunction_increment_le_expected_overlap_on_Icc : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 < b)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (hB : Integrable (fun r : ℝ => Real.exp (b * r)) ν)
  (ε : ℝ) (hε : 0 ≤ ε)
  (hTwo : ε = 0 → Integrable (fun r : ℝ => Real.exp ((2 * b) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ β ∈ Set.Icc (0 : ℝ) b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (m n : ℕ) (k : ℕ+) (hmk : m < (k : ℕ)) (hkn : (k : ℕ) ≤ n),
  let hmn := hmk.le.trans hkn
  let hPrev := Nat.le_sub_one_of_lt (hmk.trans_le hkn)
  let W : ∀ l : ℕ, m ≤ l → Ω → ℝ≥0∞ := fun l h η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m l h x
  let U : Ω → ℝ≥0∞ := fun η =>
    pointToPlanePartitionFunction p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp (fun j => ω j η)) k)
      m n hmn x
  let R : Ω → ℝ := fun η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w m n hmn x ≠ ∞ then
      expectedIntervalOverlap p w m n hmn x h k k hmk.le le_rfl hkn
    else 0
  let L := ∫ η, Real.log (W n hmn η).toReal ∂P
  let Lprev := ∫ η, Real.log (W (n - 1) hPrev η).toReal ∂P
  let Ldel := ∫ η, Real.log (U η).toReal ∂P
  (∀ᵐ η ∂P, pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
    m n hmn x ≠ ∞) ∧
  Integrable R P ∧
  0 ≤ Lprev - L ∧ Lprev - L ≤ Ldel - L ∧ Ldel - L ≤ ε + C * (∫ η, R η ∂P)
) :=
by
  intro ν _ b hb hAbs hB ε hε hTwo
  obtain ⟨C,hC,hβ⟩ := weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.{u,0}
    ν b hb hAbs hB ε hε hTwo
  refine ⟨C,hC,?_⟩
  intro β hb'
  obtain ⟨hExp,hs⟩ := hβ β hb'
  refine ⟨hExp,?_⟩
  intro d Ω _ p P _ ω hi hl x m n k hmk hkn hmn hPrev W U R L Lprev Ldel
  have hchange (j : ℕ+) (hmj : m < (j : ℕ)) (hjn : (j : ℕ) ≤ n) :=
    expected_layer_change p ν β hExp hAbs P ω hi hl x m n j hmj hjn ε C
      (fun π hp hsum => by
        have hinj : Function.Injective (fun i : LatticeSite d => (j,i)) := fun _ _ he => congrArg Prod.snd he
        exact (hs P π hp hsum (fun i => ω (j,i)) (iIndepFun.precomp hinj hi)
          (fun i => hl (j,i))).2.2.2)
  have hfull := segment_moments p ν β hExp hAbs P ω hi hl m n hmn x
  refine ⟨?_,?_,?_,sub_le_sub_right
    (expected_log_partitionFunction_without_time_layer_ge ν β hExp hAbs p P ω hi hl x m n k hmk hkn).2.2.2 L,
    (hchange k hmk hkn).2⟩
  · filter_upwards [hfull.2.2.1] with η hη
    exact (WposFinite p ν β hExp (fun j => ω j η) m n hmn x).2.mp hη.2.ne
  · exact integrable_interval_overlap p P (fun η => gibbsFactor β (fun j => ω j η))
      (fun j => ((hl j).aemeasurable_fst.const_mul β).exp) m n hmn x k k hmk.le le_rfl hkn
  · have hmn' := hmk.trans_le hkn
    let j : ℕ+ := ⟨n, (Nat.zero_le m).trans_lt hmn'⟩
    have hh := (hchange j hmn' le_rfl).1
    have heq (η : Ω) : pointToPlanePartitionFunction p
        (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp (fun z => ω z η)) j)
        m n hmn x = W (n-1) hPrev η := by
      unfold W j
      rw [normalized_pointToPlane_eq]
      generalize_proofs
      cases n with
      | zero => exact (Nat.not_lt_zero _ hmn').elim
      | succ n => exact removed_terminal p _ m n hPrev x
    dsimp only at hh
    simp_rw [heq] at hh
    exact hh

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
