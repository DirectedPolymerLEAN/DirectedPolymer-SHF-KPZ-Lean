module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.TiltedMoment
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

theorem tiltSmaller (χ G : ℝ≥0∞) (a : ℝ) (ha : 0 ≤ a) (θ : ℝ) (ht : θ ≤ 1)
    (hs : ((1 + χ) * ENNReal.ofReal (Real.exp a) - 1) * G < 1) :
    ((1 + χ) * ENNReal.ofReal (Real.exp (θ * a)) - 1) * G < 1 := by
  exact lt_of_le_of_lt (mul_le_mul_left (tsub_le_tsub_right
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_of_le_one_left ha ht))) _) _) _) hs

theorem polymer_collision_exponential_moment_le_of_inverse_moment : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)
  (N : ℕ+) (a : ℝ) (ha : 0 < a)
  (r K : ℝ) (hr : 0 < r),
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
  let θ := r / (r + 2)
  χa * G < 1 →
  Integrable (fun η => (W N η).toReal ^ (-r)) P →
  (∫ η, (W N η).toReal ^ (-r) ∂P) ≤ K →
  (∀ᵐ η ∂P, 0 < W N η ∧ W N η < ⊤ ∧
    pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞) ∧
  Integrable (fun η => (U (θ * a) N η).toReal) P ∧
  Integrable (fun η => Real.exp (θ * a * (N : ℝ) * R η)) P ∧
  (∫ η, Real.exp (θ * a * (N : ℝ) * R η) ∂P) ≤
    (∫ η, (U (θ * a) N η).toReal ∂P) ∧
  (∫ η, (U (θ * a) N η).toReal ∂P) ≤ Ba ^ θ * K ^ (1 - θ)
) :=
by
  intro d Ω _ p ν _ β he P _ ω hi hl x N a ha r K hr W w U R χ G χa Ba θ hs hinv hk
  obtain ⟨h, hR, hv, hvb, hj⟩ := tiltEstimate p ν β he P ω hi hl x N a ha hs
  have ht : 0 < θ := div_pos hr (by positivity)
  have ht1 : θ < 1 := (div_lt_one (by positivity : 0 < r+2)).mpr (by linarith)
  let X := fun η => (U a N η).toReal
  let g := fun η => (W N η).toReal ^ 2
  have fpos : ∀ᵐ η ∂P, 0 < g η := by
    filter_upwards [h] with η hη
    exact pow_pos (ENNReal.toReal_pos hη.1.ne' hη.2.1.ne) _
  have hpow : (fun η => (g η) ^ (-θ / (1 - θ))) =
      fun η => (W N η).toReal ^ (-r) := by
    funext η
    have hθ : (2:ℝ) * (-θ / (1-θ)) = -r := by
      have hd := (sub_pos.mpr ht1).ne'
      rw [← mul_div_assoc]
      rw [div_eq_iff hd]
      unfold θ
      field_simp
      ring
    unfold g
    rw [← Real.rpow_natCast_mul ENNReal.toReal_nonneg, Nat.cast_ofNat, hθ]
  have hg : Integrable (fun η => (g η) ^ (-θ / (1 - θ))) P := hpow.symm ▸ hinv
  obtain ⟨hiX, hu⟩ := integrable_rpow_and_integral_rpow_le_change_of_measure P X g θ ht ht1
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) fpos hg hv
  change (∫ η, X η ^ θ ∂P) ≤ (∫ η, g η ^ (-θ / (1-θ)) ∂P) ^ (1-θ) *
    (∫ η, g η * X η ∂P) ^ θ at hu
  rw [hpow, mul_comm] at hu
  have hnon : 0 ≤ (∫ η, g η * X η ∂P) := integral_nonneg fun η => by unfold g X; positivity
  have hini : 0 ≤ (∫ η, (W N η).toReal ^ (-r) ∂P) :=
    integral_nonneg fun η => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hUb : ∀ᵐ η ∂P, (U (θ*a) N η).toReal ≤ X η ^ θ :=
    hj.mono fun _ h' => h'.2 θ ht ht1.le
  have hm := (normalizedPointToPlane_weighted_collision_exponential_moment_iSup
    p ν β he P ω hi hl x (θ*a) (mul_pos ht ha).le).2.1 N
  have hiU : Integrable (fun η => (U (θ*a) N η).toReal) P := by
    refine hiX.mono' hm.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [hUb] with η hη
    exact (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le hη
  have hExp : ∀ᵐ η ∂P, Real.exp (θ * a * (N : ℝ) * R η) ≤ (U (θ*a) N η).toReal :=
    (tiltEstimate p ν β he P ω hi hl x N (θ*a) (mul_pos ht ha)
      (tiltSmaller χ G a ha.le θ ht1.le hs)).2.2.2.2.mono (fun _ h' => h'.1)
  have hie : Integrable (fun η => Real.exp (θ * a * (N : ℝ) * R η)) P := by
    refine hiU.mono' ((hR.const_mul _).aemeasurable.exp.aestronglyMeasurable) ?_
    filter_upwards [hExp] with η hη
    exact (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le hη
  exact ⟨h, hiU, hie, integral_mono_ae hie hiU hExp, (integral_mono_ae hiU hiX hUb).trans
    (hu.trans (mul_le_mul (Real.rpow_le_rpow hnon hvb ht.le)
      (Real.rpow_le_rpow hini hk (sub_nonneg.mpr ht1.le))
      (Real.rpow_nonneg hini _) (Real.rpow_nonneg (hnon.trans hvb) _)))⟩

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
