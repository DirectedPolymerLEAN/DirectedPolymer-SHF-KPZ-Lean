module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.PairProduct
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.CollisionSecondMoments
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

open CollisionSecondMoments DisorderPhases
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)

include hi hl in
theorem weightFacts (m n : ℕ) (hn : m ≤ n) (x : LatticeSite d) :
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m n hn x
    AEMeasurable W P ∧ (∫⁻ η, W η ∂P) = 1 ∧
    ∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤ ∧
      pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η)) m n hn x ≠ ∞ := by
  intro W
  obtain ⟨v, hv, hvi, hvl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  obtain ⟨hm, h1, hf⟩ := normalizedPointToPlanePartitionFunction_first_moment
    p ν β hExp P v hv hvi hvl m n hn x
  have e : W =ᵐ[P] fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => v j η) m n hn x := by
    filter_upwards [he] with η h
    exact congrArg (fun g => normalizedPointToPlanePartitionFunction p ν β hExp g m n hn x) (funext h)
  refine ⟨hm.aemeasurable.congr e.symm, (lintegral_congr_ae e).trans h1, ?_⟩
  filter_upwards [hf, e] with η ht heq
  have hW : W η ≠ ∞ := heq.symm ▸ ht
  refine ⟨?_, lt_top_iff_ne_top.mpr hW, ?_⟩
  · unfold W
    rw [normalized_pointToPlane_eq]
    exact pointToPlanePartitionFunction_pos _ _ _ _ _ _
  · intro h
    apply hW
    unfold W
    rw [normalizedPointToPlane_eq_scalar, h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (Real.exp_pos _)).ne']

theorem weightTimesProbability (v : ℕ+ × LatticeSite d → ℝ)
    (m n : ℕ) (hn : m ≤ n) (x : LatticeSite d)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β v) m n hn x ≠ ∞)
    (a : PathIncrements d (n-m)) :
    normalizedPointToPlanePartitionFunction p ν β hExp v m n hn x *
      polymerMeasure p (gibbsFactor β v) m n hn x hf a =
    unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp v) m n hn x a := by
  rw [normalizedPointToPlane_eq_scalar, unnormalizedPolymerWeight_normalization,
    polymerMeasure, PMF.normalize_apply, ← pointToPlanePartitionFunction_eq_tsum,
    mul_mul_mul_comm, ENNReal.mul_inv_cancel
      (pointToPlanePartitionFunction_pos p _ m n hn x).ne' hf, mul_one]

include hi hl in
theorem averageTwoWeights (m n l : ℕ) (hn : m ≤ n) (hk : m ≤ l) (x y : LatticeSite d)
    (a : PathIncrements d (n-m)) (b : PathIncrements d (l-m)) :
    (∫⁻ η, ENNReal.ofReal
      (pathWeight (normalizedGibbsFactor ν β hExp (fun q => ω q η)) m n hn x a).val *
      ENNReal.ofReal
      (pathWeight (normalizedGibbsFactor ν β hExp (fun q => ω q η)) m l hk y b).val ∂P) =
    (1 + normalizedDisorderWeightVariance ν β hExp) ^ pathCollisionLocalTimeFromSites x y a b := by
  obtain ⟨v, hv, hvi, hvl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let Y (q : ℕ+ × LatticeSite d) (η : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (normalizedDisorderWeight ν β hExp (v q η)).val
  have hs := normalized_weight_measurable ν β hExp
  have hY : ∀ q, Measurable (Y q) := fun q => hs.comp (hv q)
  have hI : iIndepFun Y P := hvi.comp
    (fun _ r => ENNReal.ofReal (normalizedDisorderWeight ν β hExp r).val) (fun _ => hs)
  have h1 (q : ℕ+ × LatticeSite d) : (∫⁻ η, Y q η ∂P) = 1 :=
    ((hvl q).comp hs).lintegral_eq.trans (normalized_weight_lintegral ν β hExp)
  have h2 (q : ℕ+ × LatticeSite d) :
      (∫⁻ η, (Y q η) ^ 2 ∂P) = 1 + normalizedDisorderWeightVariance ν β hExp :=
    ((hvl q).comp (hs.pow_const 2)).lintegral_eq.trans
      (weight_second_moment_eq_one_add_variance ν β hExp)
  rw [← arrivalInter m n l hn hk x y a b]
  refine Eq.trans ?_ (averageTwoProducts P Y hY hI h1 _ h2 _ _)
  apply lintegral_congr_ae
  filter_upwards [he] with η h
  rw [Finset.prod_image (pathArrival_injective m n hn x a).injOn,
      Finset.prod_image (pathArrival_injective m l hk y b).injOn,
      normalized_pathWeight_eq_prod, normalized_pathWeight_eq_prod]
  simp only [Y, h]

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
