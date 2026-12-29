module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.ReferenceWalk.CollisionProbability
public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.Floor.Ring

public import DirectedPolymer.RenewalMoments.Providers.Support.Cutoff
public import DirectedPolymer.Frozen.TransitionAveragedMoments.M1
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A1
public import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3
public import DirectedPolymer.SpatialLogVariance.Providers.Support.Mask
public import DirectedPolymer.TransitionAveragedMoments.Providers.Support.Integrability
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uΩ
namespace DirectedPolymer.Internal.RenewalMoments
public section

open Finset

theorem real_square {Ω : Type uΩ} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ≥0∞}
    (hy : AEMeasurable Y P) {b : ℝ} (hb : 0 ≤ b)
    (he : (∫⁻ η, Y η ^ 2 ∂P) = ENNReal.ofReal b) :
    MemLp (fun η => (Y η).toReal) 2 P ∧ (∫ η, (Y η).toReal ^ 2 ∂P) = b := by
  have hm : AEMeasurable (fun η => Y η ^ 2) P := by
    simp only [sq]
    exact hy.mul hy
  have hfin := he.trans_ne ENNReal.ofReal_ne_top
  constructor
  · apply (memLp_two_iff_integrable_sq hy.ennreal_toReal.aestronglyMeasurable).mpr
    simp_rw [← ENNReal.toReal_pow]
    exact integrable_toReal_of_lintegral_ne_top hm hfin
  · simp_rw [← ENNReal.toReal_pow]
    rw [integral_toReal hm (ae_lt_top' hm hfin), he, ENNReal.toReal_ofReal hb]

theorem lift_cutoff {a : ℝ≥0∞} {q B : ℕ → ℝ≥0∞} {s t : ℕ}
    (ha : a < ⊤) (hq : ∀ r, q r ≠ ⊤)
    (h : ∀ j < t, B j = ENNReal.ofReal (total (fun r => (q r).toReal) a.toReal j)) :
    1 + a * ∑ r ∈ Icc (s+1) t, q r * B (t-r) =
      ENNReal.ofReal (cutoff (fun r => (q r).toReal) a.toReal s t) := by
  let u := fun r => (q r).toReal
  have hu : ∀ r ∈ Icc 1 t, 0 ≤ u r := fun _ _ => ENNReal.toReal_nonneg
  have hh (r : ℕ) : 0 ≤ u r * total u a.toReal (t-r) :=
    mul_nonneg ENNReal.toReal_nonneg (total_nn hu ENNReal.toReal_nonneg (Nat.sub_le _ _))
  rw [cutoff, ENNReal.ofReal_add zero_le_one
    (mul_nonneg ENNReal.toReal_nonneg (sum_nonneg (fun r _ => hh r))),
    ENNReal.ofReal_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha.ne,
    ENNReal.ofReal_sum_of_nonneg (fun r _ => hh r)]
  congr 2
  refine sum_congr rfl fun r hr => ?_
  have := mem_Icc.mp hr
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hq r), h (t-r) (by omega)]

theorem polymerMoments : (
∀ {d : ℕ+} {Ω : Type uΩ} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (s t : ℕ) (hs : s ≤ t) (x : LatticeSite d),
  let σSq := (normalizedDisorderWeightVariance ν β hExp).toReal
  let u := fun r : ℕ => (referenceWalkCollisionProbability p r).toReal
  let U := fun j : ℕ =>
    renewalMassFunction (fun _ r => σSq * u (r : ℕ)) 0 j (Nat.zero_le j)
  let b := fun j : ℕ => ∑ k ∈ Finset.range (j + 1), U k
  let Z := fun η : Ω =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun i => ω i η) 0 t (Nat.zero_le t) x
  let Zhat := fun η : Ω =>
    ∑' y : LatticeSite d, referenceWalkTransitionProbability p 0 s (Nat.zero_le s) x y *
      normalizedPointToPlanePartitionFunction p ν β hExp (fun i => ω i η) s t hs y
  MemLp (fun η => (Z η).toReal) 2 P ∧ MemLp (fun η => (Zhat η).toReal) 2 P ∧
  (∫⁻ η, (Z η) ^ 2 ∂P) = ENNReal.ofReal (b t) ∧
  (∫⁻ η, (Zhat η) ^ 2 ∂P) =
    ENNReal.ofReal (1 + σSq * ∑ r ∈ Finset.Icc (s + 1) t, u r * b (t - r)) ∧
  (∫ η, (Z η).toReal ^ 2 ∂P) = b t ∧
  (∫ η, (Zhat η).toReal ^ 2 ∂P) =
    1 + σSq * ∑ r ∈ Finset.Icc (s + 1) t, u r * b (t - r)
) := by
  intro d Ω m p ν hν β hExp hσ P hP ω hi hl s t hs x v u U b Z Zhat
  let q := referenceWalkCollisionProbability p
  let a := normalizedDisorderWeightVariance ν β hExp
  let B := fun j : ℕ => ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun i => ω i η) 0 j (Nat.zero_le j) 0) ^ 2 ∂P
  have hq (r) : q r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (ReferenceWalkEstimates.collisionProbability_le_one p r)
  have hd (z : LatticeSite d) (r : ℕ) :
      referenceWalkCollisionProbabilityFromSites p z z r = q r :=
    (referenceWalkCollisionProbabilityFromSites_identities_and_bound p z z r).2.2.2.1
  have hr (k : ℕ) (z : LatticeSite d) :
      (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun i => ω i η) 0 k (Nat.zero_le k) z)^2 ∂P) =
      1 + a * ∑ r ∈ Icc 1 k, q r * B (k-r) := by
    have h := normalizedPointToPlane_mixed_second_moment p ν β hExp P ω hi hl 0 z z k k
    simpa only [Nat.zero_add, min_self, hd, ← pow_two] using h
  have hB (k : ℕ) : B k = ENNReal.ofReal (total u v k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      exact (hr k 0).trans ((lift_cutoff (s := 0) hσ hq ih).trans (by rw [cutoff_zero]))
  have he : (∫⁻ η, (Z η)^2 ∂P) = ENNReal.ofReal (total u v t) :=
    (hr t x).trans ((hr t 0).symm.trans (hB t))
  have hh : (∫⁻ η, (Zhat η)^2 ∂P) = ENNReal.ofReal (cutoff u v s t) := by
    apply Eq.trans _ (lift_cutoff (s := s) (t := t) (B := B) hσ hq (fun j _ => hB j))
    have h := (normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance
      p ν β hExp P ω hi hl s s t hs hs x x).1
    simpa only [max_self, hd, ← pow_two] using h
  have hz : AEMeasurable Z P := by
    have hm := (TransitionAveragedMoments.prefix_mean p ν β hExp P ω hi hl 0 t
      (Nat.zero_le t) x).1
    convert hm using 1
    funext η
    exact (SpatialLogVariance.smooth_zero p x ν β hExp (fun i => ω i η) t).symm
  have hu : ∀ r ∈ Icc 1 t, 0 ≤ u r := fun _ _ => ENNReal.toReal_nonneg
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hc : 0 ≤ cutoff u v s t := add_nonneg zero_le_one (mul_nonneg hv
    (sum_nonneg fun r _ => mul_nonneg ENNReal.toReal_nonneg (total_nn hu hv (Nat.sub_le _ _))))
  have h1 := real_square hz (total_nn hu hv le_rfl) he
  have h2 := real_square (TransitionAveragedMoments.prefix_mean p ν β hExp P ω hi hl s t hs x).1 hc hh
  exact ⟨h1.1,h2.1,he,hh,h1.2,h2.2⟩

end
end DirectedPolymer.Internal.RenewalMoments
