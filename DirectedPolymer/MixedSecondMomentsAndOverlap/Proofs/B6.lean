module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.B3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.B4
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.B5
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.PartialComparison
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
public import DirectedPolymer.Frozen.GaussianPartitionFunction.P3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

open DirectedPolymer.Internal.ReferenceWalkEstimates

theorem polymer_collision_exponential_moment_and_full_path_overlap_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (x : LatticeSite d)
  (N : ℕ+) (a : ℝ) (ha : 0 < a) (r : ℝ) (hr : 0 < r),
  let ν := gaussianReal μ v
  let hExp := integrable_exp_mul_gaussianReal (μ := μ) (v := v) β
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le _) x
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let U : ℝ → ℕ → Ω → ℝ≥0∞ := fun t n η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 n (Nat.zero_le _) x ≠ ∞ then
      polymerPairExpectation p (w η) 0 n n (Nat.zero_le _) (Nat.zero_le _) x x hf hf
        (fun s s' => ENNReal.ofReal (Real.exp (t * (pathCollisionLocalTime n s s' : ℝ))))
    else 0
  let R : Ω → ℝ := fun η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  let χa := (1 + χ) * ENNReal.ofReal (Real.exp a) - 1
  let Ba := ((1 - χa * G)⁻¹).toReal
  let B := ((1 - χ * G)⁻¹).toReal
  let θ := r / (r + 2)
  χa * G < 1 →
  (∀ᵐ η ∂P, 0 < W N η ∧ W N η < ⊤ ∧
    pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞) ∧
  Integrable R P ∧ Integrable (fun η => (U (θ * a) N η).toReal) P ∧
  Integrable (fun η => Real.exp (θ * a * (N : ℝ) * R η)) P ∧
  (∫ η, Real.exp (θ * a * (N : ℝ) * R η) ∂P) ≤
    (∫ η, (U (θ * a) N η).toReal ∂P) ∧
  (∫ η, (U (θ * a) N η).toReal ∂P) ≤
    Ba ^ θ * (B ^ (r * (r + 1) / 2)) ^ (1 - θ) ∧
  0 < (referenceWalkCollisionProbability p 1).toReal ∧
  (referenceWalkCollisionProbability p 1).toReal / (B * (N : ℝ)) ≤
    (∫ η, R η ∂P) ∧
  (∫ η, R η ∂P) ≤ Real.log (Ba * B) / (a * (N : ℝ))
) :=
by
  intro d Ω _ p μ v β P _ ω hi hl x N a ha r hr ν he W w U R χ G χa Ba B θ hs
  have hs0 : χ * G < 1 := (mul_le_mul_left (tiltMono χ a ha.le) G).trans_lt hs
  have hc := finiteTilt hs0
  obtain ⟨_, hR, h2, hb, hlow⟩ := expected_full_path_overlap_ge_of_finite_second_moment
    p ν β he P ω hi hl x N hc
  let b := ∫ η, (W N η).toReal ^ 2 ∂P
  have hbet : b ≤ B := by
    have hx := normalizedPointToPlane_second_moment_limit_and_criterion p ν β he P ω hi hl 0 x
    have hh := (le_iSup _ (N:ℕ)).trans_eq hx.2.1
    simp only [zero_add] at hh
    have hf := (weightFacts p ν β he P ω hi hl 0 N (Nat.zero_le _) x)
    have hm : AEMeasurable (fun η => W N η ^ 2) P := hf.1.pow_const 2
    unfold b
    simp_rw [← ENNReal.toReal_pow]
    rw [integral_toReal hm (hf.2.2.mono (fun _ h => ENNReal.pow_lt_top h.2.1))]
    exact ENNReal.toReal_mono (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hs0)).ne hh
  have hP := normalizedPointToPlanePartitionFunction_averaged_gaussian p (PMF.pure x)
    μ v β P ω hi hl 0 N (Nat.zero_le _)
  have hneg : Integrable (fun η => (W N η).toReal ^ (-r)) P := by
    simpa [W, ν, he, PMF.pure_apply, ite_mul] using (hP.2.2.2.2.2.2.2.1 r hr.le).1
  have hk : (∫ η, (W N η).toReal ^ (-r) ∂P) ≤ B ^ (r * (r+1) / 2) := by
    refine le_trans ?_ (Real.rpow_le_rpow hb.le hbet (by positivity : 0 ≤ r * (r+1) / 2))
    simpa [b, W, ν, he, PMF.pure_apply, ite_mul] using (hP.2.2.2.2.2.2.2.2.2.2.2 r hr.le)
  obtain ⟨hf, hu, he', hu1, hu2⟩ := polymer_collision_exponential_moment_le_of_inverse_moment
    p ν β he P ω hi hl x N a ha r _ hr hs hneg hk
  have hq : 0 < (referenceWalkCollisionProbability p 1).toReal := by
    obtain ⟨z,hz⟩ := p.support_nonempty
    have hp : 0 < p z := (p.apply_pos_iff z).2 hz
    refine ENNReal.toReal_pos ?_ ((collisionProbability_le_one p 1).trans_lt ENNReal.one_lt_top).ne
    apply ne_of_gt
    rw [collision_eq_endpointProbability_square_sum]
    apply lt_of_lt_of_le (ENNReal.pow_pos hp 2)
    simpa only [endpointProbability_one] using
      (ENNReal.le_tsum z (f := fun z => (endpointProbability p 1 z)^2))
  have hN : 0 < (N:ℝ) := by exact_mod_cast N.property
  have hbB : 0 < B := hb.trans_le hbet
  refine ⟨hf, hR, hu, he', hu1, hu2, hq, ?_, ?_⟩
  · apply le_trans _ hlow
    rw [mul_comm B]
    refine div_le_div₀ (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) ?_
      (mul_pos hN hb) (mul_le_mul_of_nonneg_left hbet hN.le)
    exact Finset.single_le_sum (f := fun k => (referenceWalkCollisionProbability p k).toReal)
      (fun i _ => ENNReal.toReal_nonneg) (Finset.mem_Icc.mpr ⟨le_rfl, N.property⟩)
  · have hlog : Integrable (fun η => Real.log (W N η).toReal) P := by
      have hs2 : Integrable (fun η => Real.log (W N η).toReal ^ 2) P := by
        simpa [W, ν, he, PMF.pure_apply, ite_mul] using hP.2.2.2.2.2.1
      exact ((memLp_two_iff_integrable_sq
        (weightFacts p ν β he P ω hi hl 0 N (Nat.zero_le _) x).1.ennreal_toReal.log.aestronglyMeasurable).mpr
          hs2).integrable (by norm_num)
    have hlb : -2 * (∫ η, Real.log (W N η).toReal ∂P) ≤ Real.log b := by
      simpa [W, b, ν, he, PMF.pure_apply, ite_mul] using hP.2.2.2.2.2.2.2.2.2.2.1
    have hBa : 0 < Ba := ENNReal.toReal_pos
      (ENNReal.inv_ne_zero.mpr (ne_of_lt ((tsub_le_self : 1 - χa * G ≤ 1).trans_lt ENNReal.one_lt_top)))
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hs)).ne
    have hlc := (expected_full_path_overlap_le_of_log_moment
      p ν β he P ω hi hl x N a ha hs).2.2.2 hlog
    change a * (N:ℝ) * (∫ η, R η ∂P) ≤ Real.log Ba -
      2 * (∫ η, Real.log (W N η).toReal ∂P) at hlc
    rw [le_div_iff₀ (mul_pos ha hN), Real.log_mul hBa.ne' hbB.ne']
    linarith only [hlc, hlb, Real.log_le_log hb hbet]

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
