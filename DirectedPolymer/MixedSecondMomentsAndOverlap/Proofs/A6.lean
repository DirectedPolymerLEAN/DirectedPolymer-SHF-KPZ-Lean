module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.A5
public import Mathlib.Analysis.Normed.Group.Tannery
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

open DirectedPolymer.Internal.ReferenceWalkEstimates

theorem normalizedPointToPlane_covariance_tendsto_zero_uniformly : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  χ * G < 1 → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x y : LatticeSite d),
  let W : LatticeSite d → ℕ → Ω → ℝ≥0∞ := fun z k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) z
  let C : ℕ → ℕ → ℝ := fun n l =>
    cov[fun η => (W x n η).toReal, fun η => (W y l η).toReal; P]
  R ≤ ‖x - y‖ → ∀ n l, |C n l| < ε
) :=
by
  intro d p ν _ β he χ G hs ε hε
  let B := (1 - χ * G)⁻¹
  let q (z : LatticeSite d) (k : ℕ+) := endpointProbability (differenceStepDistribution p) k z
  let w (k : ℕ+) := χ * referenceWalkCollisionProbability p k
  let f (z : LatticeSite d) (k : ℕ+) := (χ * q z k).toReal
  have hw : (∑' k, w k) = χ * G := ENNReal.tsum_mul_left
  have hwf : (∑' k, w k) ≠ ∞ := (hw.trans_lt (hs.trans ENNReal.one_lt_top)).ne
  have hq (x y : LatticeSite d) (k : ℕ+) :
      referenceWalkCollisionProbabilityFromSites p x y k = q (y-x) k := by
    rw [(referenceWalkCollisionProbabilityFromSites_identities_and_bound p x y k).1,
      transition_eq_endpointProbability, Nat.sub_zero, sub_zero]
  have ht : Tendsto (fun z => ∑' k, f z k) cofinite (𝓝 (∑' _ : ℕ+, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal hwf) ?_ ?_
    · intro k
      have heq : (∑' z, q z k) = 1 := endpointProbability_total _ _
      have hz := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top (heq.trans_ne ENNReal.one_ne_top)
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
      simpa only [f, ENNReal.toReal_mul, ENNReal.toReal_zero, Function.comp_def, mul_zero]
        using (tendsto_const_nhds (x := χ.toReal)).mul h
    · refine Eventually.of_forall fun z k => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ f z k from ENNReal.toReal_nonneg)]
      refine ENNReal.toReal_mono ((ENNReal.le_tsum (f := w) k).trans_lt
        (lt_top_iff_ne_top.mpr hwf)).ne (mul_le_mul_right ?_ _)
      have h := (referenceWalkCollisionProbabilityFromSites_identities_and_bound p 0 z k).2.2.1
      rwa [hq, sub_zero] at h
  have ht' : Tendsto (fun z => (∑' k, f z k) * B.toReal) cofinite (𝓝 0) := by
    simpa using ht.mul_const B.toReal
  have hf : {z | (∑' k, f z k) * B.toReal < ε}ᶜ.Finite :=
    mem_cofinite.mp (ht'.eventually (gt_mem_nhds hε))
  obtain ⟨r, hr⟩ := (hf.image (fun z => ‖z‖)).bddAbove
  refine ⟨max r 0 + 1, by positivity, ?_⟩
  intro Ω _ P _ ω hi hl m x y W C hdist n l
  have h := (normalizedPointToPlane_covariance_limit_and_error p ν β he P ω hi hl m x y hs).2.2.2 n l
  rw [abs_of_nonneg (show 0 ≤ C n l from h.1)]
  apply lt_of_le_of_lt h.2.1
  have el : (χ * referenceWalkCollisionGreenFunctionFromSites p x y * B).toReal =
      (∑' k, f (y-x) k) * B.toReal := by
    rw [ENNReal.toReal_mul, referenceWalkCollisionGreenFunctionFromSites,
      ← ENNReal.tsum_mul_left, ENNReal.tsum_toReal_eq
        (fun k : ℕ+ => ENNReal.mul_ne_top (finiteTilt hs).ne (qFinite p x y k))]
    simp only [f, hq]
  rw [el]
  by_contra hn
  have hle : ‖y-x‖ ≤ r := hr ⟨y-x, hn, rfl⟩
  rw [norm_sub_rev] at hle
  linarith [le_max_left r 0]

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
