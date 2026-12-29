module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.PairWeight
import Mathlib.Tactic

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

theorem normalizedPointToPlane_mul_polymerPairExpectation_lintegral : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n l : ℕ) (hmn : m ≤ n) (hml : m ≤ l) (x y : LatticeSite d)
  (f : PathIncrements d (n - m) → PathIncrements d (l - m) → ℝ≥0∞),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
  let U : Ω → ℝ≥0∞ := fun η =>
    if hx : pointToPlanePartitionFunction p (w η) m n hmn x ≠ ∞ then
      if hy : pointToPlanePartitionFunction p (w η) m l hml y ≠ ∞ then
        polymerPairExpectation p (w η) m n l hmn hml x y hx hy f
      else 0
    else 0
  (∀ᵐ η ∂P, pointToPlanePartitionFunction p (w η) m n hmn x ≠ ∞ ∧
    pointToPlanePartitionFunction p (w η) m l hml y ≠ ∞) ∧
  AEMeasurable U P ∧
  (∫⁻ η, W η m n hmn x * W η m l hml y * U η ∂P) =
    ∑' a, ∑' b, referencePathProbability p a * referencePathProbability p b *
      f a b * (1 + χ) ^ pathCollisionLocalTimeFromSites x y a b
) :=
by
  intro d Ω _ p ν _ β he P _ ω hi hl m n l hn hk x y f χ w W U
  let Y (r : ℕ) (hr : m ≤ r) (z : LatticeSite d) (a : PathIncrements d (r-m)) (η : Ω) :=
    ENNReal.ofReal (pathWeight (normalizedGibbsFactor ν β he (fun j => ω j η)) m r hr z a).val
  have hY (r : ℕ) (hr : m ≤ r) (z : LatticeSite d) (a : PathIncrements d (r-m)) :
      AEMeasurable (Y r hr z a) P := by
    obtain ⟨v, hv, _, _, hvω⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
    refine (normalized_pathWeight_measurable ν β he v m r hr
      (fun j _ _ => hv j) z a).aemeasurable.congr ?_
    filter_upwards [hvω] with η h
    simp only [Y, h]
  let F := fun a b η => referencePathProbability p a * referencePathProbability p b *
    f a b * (Y n hn x a η * Y l hk y b η)
  have hF (a b) : AEMeasurable (F a b) P :=
    aemeasurable_const.mul ((hY _ hn x a).mul (hY _ hk y b))
  obtain ⟨hm, _, ha⟩ := weightFacts p ν β he P ω hi hl m n hn x
  obtain ⟨hm', _, hb⟩ := weightFacts p ν β he P ω hi hl m l hk y
  have eq : (fun η => W η m n hn x * W η m l hk y * U η) =ᵐ[P]
      fun η => ∑' a, ∑' b, F a b η := by
    filter_upwards [ha, hb] with η hx hy
    dsimp only [U]
    rw [dite_eq_left hx.2.2, dite_eq_left hy.2.2, polymerPairExpectation, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro b
    rw [← mul_assoc, mul_mul_mul_comm]
    unfold W w
    rw [weightTimesProbability, weightTimesProbability]
    unfold unnormalizedPolymerWeight F Y
    ac_rfl
  have hS (a) : AEMeasurable (fun η => ∑' b, F a b η) P := AEMeasurable.tsum (hF a)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ha, hb] with η hx hy using ⟨hx.2.2, hy.2.2⟩
  · have hmS : AEMeasurable (fun η => ∑' a, ∑' b, F a b η) P := AEMeasurable.tsum hS
    refine ((hm.mul hm').inv.mul hmS).congr ?_
    filter_upwards [ha, hb, eq] with η hx hy e
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← e]
    exact ENNReal.inv_mul_cancel_left (mul_ne_zero hx.1.ne' hy.1.ne')
      (ENNReal.mul_ne_top hx.2.1.ne hy.2.1.ne)
  · rw [lintegral_congr_ae eq, lintegral_tsum hS]
    apply tsum_congr
    intro a
    rw [lintegral_tsum (hF a)]
    apply tsum_congr
    intro b
    exact (lintegral_const_mul'' _ ((hY _ hn x a).mul (hY _ hk y b))).trans
      (congrArg (fun s => referencePathProbability p a * referencePathProbability p b * f a b * s)
        (averageTwoWeights ν β he P ω hi hl m n l hn hk x y a b))

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
