module
public import DirectedPolymer.FullPathOverlapSecondMomentRegime.Proofs.Step
public import DirectedPolymer.FullPathOverlapSecondMomentRegime.Proofs.Restart
public import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.FiniteVolume.Overlaps

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
public section

open FreeEnergy MixedSecondMomentsAndOverlap.Proofs
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (he : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (hlg : Integrable (fun r => max 0 (-Real.log (normalizedDisorderWeight ν β he r).val)) ν)
    (hs : normalizedDisorderWeightVariance ν β he * referenceWalkCollisionGreenFunction p < 1)

include hm hi hl hlg hs in
set_option maxHeartbeats 1800000 in
theorem atOrigin (N : ℕ) :
    let W := fun (k : ℕ) (η : Ω) =>
      (normalizedPointToPlanePartitionFunction p ν β he (fun j => ω j η) 0 k (Nat.zero_le _) 0).toReal
    let v := (normalizedDisorderWeightVariance ν β he).toReal
    let H := ∫ r, max 0 (-Real.log (normalizedDisorderWeight ν β he r).val) ∂ν
    let C := (1 + 16 * H) * (1 + v)
    let G := referenceWalkCollisionGreenFunction p
    let B := ((1 - normalizedDisorderWeightVariance ν β he * G)⁻¹).toReal
    0 ≤ -(∫ z, Real.log (W N z) ∂P) ∧
    -(∫ z, Real.log (W N z) ∂P) ≤ 16 * C * G.toReal * B ^ 2 := by
  intro W v H C G B
  have hW (i) : Measurable (W i) :=
    (normalized_partitionFunctions_measurable p ν β he ω 0 i (Nat.zero_le _)
      (fun j _ _ => hm j) 0).2.ennreal_toReal
  have h0 (z) : W 0 z = 1 := by
    unfold W
    rw [normalized_pointToPlane_eq, zero_duration_pointToPlane, ENNReal.toReal_one]
  have hL := logFinite p ν β he hlg P ω hl hi
  have hsec (i) := uniformSecond p ν β he P ω hi hl hs 0 i
  have hboth (i) := logBounds P (hsec i).1 (hsec i).2.1
    (hL.1.mono fun _ h => ENNReal.toReal_pos (h 0 i).1.ne' (h 0 i).2.ne) (hL.2 0 i)
  have hb : 1 ≤ B ∧ B - 1 = v * G.toReal * B := scalarBound hs
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hH : 0 ≤ H := integral_nonneg fun _ => le_max_left _ _
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨(hboth N).1, ?_⟩
  rcases hv.eq_or_lt with h|h
  · have hB : B = 1 := by
      have ht := hb.2
      rw [← h,zero_mul,zero_mul] at ht
      exact sub_eq_zero.mp ht
    have hz : (∫ z, Real.log (W N z) ∂P) = 0 :=
      (hboth N).2 ((hsec N).2.2.trans_eq hB)
    rw [hz, neg_zero]
    positivity
  induction N using Nat.strong_induction_on with
  | h N ih =>
    apply stoppedBound P W hW h0 (fun i => (hsec i).1.integrable (by norm_num))
      (fun i => (hsec i).1.integrable_sq) (hL.2 0) v G.toReal C B h ENNReal.toReal_nonneg
      hC hb.1 hb.2 N (hsec N).2.2
    · intro k _
      exact stoppedStep p ν β he P ω hm hi hl hlg hs k (16 * C * G.toReal * B)
    · intro k hk
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ N from hk)
      have hlt : n < N := by omega
      have hh := restart p ν β he P ω hm hi hl hlg k n (16 * C * G.toReal * B^2) (ih n hlt)
      rw [hn]
      exact hh

set_option maxHeartbeats 1300000 in

theorem neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun z : ℝ => Real.exp (β * z)) ν)
  (hLog : Integrable (fun z => max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val)) ν),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  let H := ∫ z, max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val) ∂ν
  let B := ((1 - χ * G)⁻¹).toReal
  let C₀ := (1 + 16 * H) * (1 + χ.toReal)
  G < ⊤ → χ * G < 1 →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x
    (∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤) ∧
    Integrable (fun η => Real.log (W η).toReal) P ∧
    0 ≤ -(∫ η, Real.log (W η).toReal ∂P) ∧
    -(∫ η, Real.log (W η).toReal ∂P) ≤ 16 * C₀ * G.toReal * B ^ 2
) :=
by
  intro d p ν _ β he hlg χ G H B C hf hs Ω _ P _ ω hi hl m n hmn x
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hmn
  intro W
  obtain ⟨f,hm,hI,hL,_⟩ := exists_measurable_iid_version P ν ω hl hi
  have hd := IdentDistrib.pi (fun j => (hl j).trans (hL j).symm) hi hI
  have hw := hd.comp (normalized_partitionFunctions_measurable p ν β he
    (fun j (ξ : ℕ+ × LatticeSite d → ℝ) => ξ j) m (m+r) hmn
    (fun j _ _ => measurable_pi_apply j) x).2
  have heq : IdentDistrib (fun z => Real.log (W z).toReal)
      (fun z => Real.log (normalizedPointToPlanePartitionFunction p ν β he
        (fun j => f j z) 0 r (Nat.zero_le _) 0).toReal) P P :=
    (hw.comp (measurable_id.ennreal_toReal.log)).trans (expected_log_shift_eq p ν β he P f hm hI hL m r x)
  have hp := (weightFacts p ν β he P ω hi hl m (m+r) hmn x).2.2
  refine ⟨hp.mono (fun z hz => ⟨hz.1,hz.2.1⟩),
    heq.integrable_iff.mpr ((logFinite p ν β he hlg P f hL hI).2 0 r),?_⟩
  rw [heq.integral_eq]
  exact atOrigin p ν β he P f hm hI hL hlg hs r

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs
