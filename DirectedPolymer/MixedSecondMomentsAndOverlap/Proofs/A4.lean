module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.A3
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
section
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)

theorem qFinite (x y : LatticeSite d) (k : ℕ) :
    referenceWalkCollisionProbabilityFromSites p x y k ≠ ∞ :=
  ((referenceWalkCollisionProbabilityFromSites_identities_and_bound p x y k).2.2.1.trans
    (collisionProbability_le_one p k)).trans_lt ENNReal.one_lt_top |>.ne

include hi hl in
theorem diagFinite (m : ℕ) (hc : normalizedDisorderWeightVariance ν β hExp < ⊤) (n : ℕ) :
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
        m (m+n) (Nat.le_add_right m n) 0)^2 ∂P) ≠ ∞ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    simp_rw [pow_two]
    rw [normalizedPointToPlane_mixed_second_moment p ν β hExp P ω hi hl m 0 0 n n, min_self]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hc.ne
      (ENNReal.sum_ne_top.mpr ?_)⟩
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact ENNReal.mul_ne_top (qFinite p 0 0 k) (ih _ (by omega))

include hi hl in
theorem realWeight (m : ℕ) (x : LatticeSite d)
    (hc : normalizedDisorderWeightVariance ν β hExp < ⊤) (n : ℕ) :
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      m (m+n) (Nat.le_add_right m n) x
    MemLp (fun η => (W η).toReal) 2 P ∧ (∫ η, (W η).toReal ∂P) = 1 := by
  intro W
  obtain ⟨hm, hw, htop⟩ := weightFacts p ν β hExp P ω hi hl m (m+n) (Nat.le_add_right m n) x
  constructor
  · rw [memLp_two_iff_integrable_sq hm.ennreal_toReal.aestronglyMeasurable]
    have hsq : (∫⁻ η, (W η)^2 ∂P) ≠ ∞ := by
      unfold W
      rw [diagonalReduction p ν β hExp P ω hi hl m n x,
        ← diagonalReduction p ν β hExp P ω hi hl m n 0]
      exact diagFinite p ν β hExp P ω hi hl m hc n
    simp_rw [← ENNReal.toReal_pow]
    exact integrable_toReal_of_lintegral_ne_top (hm.pow_const 2) hsq
  · rw [integral_toReal hm (htop.mono (fun _ h => h.2.1)), hw, ENNReal.toReal_one]
end

theorem normalizedPointToPlane_covariance : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x y : LatticeSite d),
  let W : LatticeSite d → ℕ → Ω → ℝ≥0∞ := fun z k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) z
  let χ := normalizedDisorderWeightVariance ν β hExp
  let b : ℕ → ℝ≥0∞ := fun j => ∫⁻ η, (W 0 j η) ^ 2 ∂P
  let C : ℕ → ℕ → ℝ := fun n l =>
    cov[fun η => (W x n η).toReal, fun η => (W y l η).toReal; P]
  χ < ⊤ → ∀ n l : ℕ,
    let h := min n l
    Integrable (fun η => (W x n η).toReal * (W y l η).toReal) P ∧
    C n l = χ.toReal * ∑ k ∈ Finset.Icc 1 h,
      (referenceWalkCollisionProbabilityFromSites p x y k).toReal * (b (h - k)).toReal
) :=
by
  intro d Ω _ p ν _ β he P _ ω hi hl m x y W χ b C hc n l h
  have mx := realWeight p ν β he P ω hi hl m x hc n
  have my := realWeight p ν β he P ω hi hl m y hc l
  have ex := weightFacts p ν β he P ω hi hl m (m+n) (Nat.le_add_right _ _) x
  have ey := weightFacts p ν β he P ω hi hl m (m+l) (Nat.le_add_right _ _) y
  have hprod : (∫ η, (W x n η).toReal * (W y l η).toReal ∂P) =
      (∫⁻ η, W x n η * W y l η ∂P).toReal := by
    simp_rw [← ENNReal.toReal_mul]
    refine integral_toReal (ex.1.mul ey.1) ?_
    filter_upwards [ex.2.2, ey.2.2] with η a b' using ENNReal.mul_lt_top a.2.1 b'.2.1
  have hq (k : ℕ) (_ : k ∈ Finset.Icc 1 h) :
      referenceWalkCollisionProbabilityFromSites p x y k * b (h-k) ≠ ∞ :=
    ENNReal.mul_ne_top (qFinite p x y k) (diagFinite p ν β he P ω hi hl m hc (h-k))
  refine ⟨mx.1.integrable_mul my.1, ?_⟩
  unfold C
  rw [covariance_eq_sub mx.1 my.1, mx.2, my.2]
  simp only [Pi.mul_apply, mul_one]
  have hmix := normalizedPointToPlane_mixed_second_moment p ν β he P ω hi hl m x y n l
  change (∫ η, (W x n η).toReal * (W y l η).toReal ∂P) - 1 = _
  rw [hprod, hmix, ENNReal.toReal_add ENNReal.one_ne_top
    (ENNReal.mul_ne_top hc.ne (ENNReal.sum_ne_top.mpr hq)), ENNReal.toReal_one,
    add_sub_cancel_left, ENNReal.toReal_mul, ENNReal.toReal_sum hq]
  simp only [ENNReal.toReal_mul]

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
