module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.OverlapPair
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

theorem tiltEstimate : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)
  (N : ℕ+) (a : ℝ) (ha : 0 < a),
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
  χa * G < 1 →
  (∀ᵐ η ∂P, 0 < W N η ∧ W N η < ⊤ ∧
    pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞) ∧
  Integrable R P ∧
  Integrable (fun η => (W N η).toReal ^ 2 * (U a N η).toReal) P ∧
  (∫ η, (W N η).toReal ^ 2 * (U a N η).toReal ∂P) ≤ Ba ∧
  (∀ᵐ η ∂P, Real.exp (a * (N : ℝ) * R η) ≤ (U a N η).toReal ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 → (U (θ * a) N η).toReal ≤ (U a N η).toReal ^ θ)
) := by
  intro d Ω _ p ν _ β he P _ ω hi hl x N a ha W w U R χ G χa Ba hs
  obtain ⟨h, hm, _, _, hs'⟩ :=
    normalizedPointToPlane_weighted_collision_exponential_moment_iSup p ν β he P ω hi hl x a ha.le
  let V (η : Ω) := W N η ^ 2 * U a N η
  have hmV : AEMeasurable V P :=
    ((weightFacts p ν β he P ω hi hl 0 N (Nat.zero_le _) x).1.pow_const 2).mul (hm N)
  have hue : (∫⁻ η, V η ∂P) ≤ (1 - χa * G)⁻¹ :=
    (le_iSup _ (N:ℕ)).trans_eq hs'
  have htop := (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hs))
  have hvt := hue.trans_lt htop
  have hiv := integrable_toReal_of_lintegral_ne_top hmV hvt.ne
  have hv : (∫ η, (V η).toReal ∂P) ≤ Ba := by
    rw [integral_toReal hmV (ae_lt_top' hmV hvt.ne)]
    exact ENNReal.toReal_mono htop.ne hue
  simp only [V, ENNReal.toReal_mul, ENNReal.toReal_pow] at hiv hv
  refine ⟨?_, fullIntegrable p ν β P ω hl x N, hiv, hv, ?_⟩
  · filter_upwards [h] with η hη
    exact ⟨(hη N).1, (hη N).2.1, (hη N).2.2.1⟩
  · filter_upwards [h] with η hη
    have hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ := (hη N).2.2.1
    simp only [R, U, dite_eq_left hf]
    exact overlapFromPaths p (w η) x N hf a ha.le

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
