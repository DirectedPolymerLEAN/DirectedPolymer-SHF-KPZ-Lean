module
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

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

theorem normalizedPointToPlane_covariance_limit_and_error : (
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
  let G := referenceWalkCollisionGreenFunction p
  let b : ℕ → ℝ≥0∞ := fun j => ∫⁻ η, (W 0 j η) ^ 2 ∂P
  let C : ℕ → ℕ → ℝ := fun n l =>
    cov[fun η => (W x n η).toReal, fun η => (W y l η).toReal; P]
  let Wlim : LatticeSite d → Ω → ℝ := fun z η =>
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) z).toReal
  let B := (1 - χ * G)⁻¹
  let L := (χ * referenceWalkCollisionGreenFunctionFromSites p x y * B).toReal
  χ * G < 1 →
    cov[Wlim x, Wlim y; P] = L ∧
    (⨆ n : ℕ, ⨆ l : ℕ, C n l) = L ∧
    Tendsto (fun n => C n n) atTop (𝓝 L) ∧
    (∀ n l, 0 ≤ C n l ∧ C n l ≤ L ∧ L - C n l ≤ B.toReal - (b (min n l)).toReal)
) :=
by
  intro d Ω _ p ν _ β he P _ ω hi hl m x y W χ G b C Wlim B L hs
  obtain ⟨_, hsup, ht, _⟩ :=
    normalizedPointToPlane_second_moment_limit_and_criterion p ν β he P ω hi hl m 0
  have hb (k : ℕ) : b k ≤ B := le_iSup_of_le k le_rfl |>.trans_eq hsup
  have hB : B ≠ ∞ := (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hs)).ne
  have hconv : Tendsto (fun k => (b k).toReal) atTop (𝓝 B.toReal) :=
    (ENNReal.tendsto_toReal hB).comp ht
  have hd (k : ℕ) : b k = 1 + χ * ∑ i ∈ Finset.Icc 1 k,
      referenceWalkCollisionProbability p i * b (k-i) := by
    have h := normalizedPointToPlane_mixed_second_moment p ν β he P ω hi hl m 0 0 k k
    have eq (i : ℕ) := (referenceWalkCollisionProbabilityFromSites_identities_and_bound
      p 0 0 i).2.2.2.1
    simpa only [min_self, eq, ← pow_two] using h
  have hu (n l : ℕ) : 0 ≤ C n l ∧ C n l ≤ L ∧ L - C n l ≤ B.toReal - (b (min n l)).toReal := by
    have ec : C n l = χ.toReal * ∑ k ∈ Finset.Icc 1 (min n l),
        (referenceWalkCollisionProbabilityFromSites p x y k).toReal * (b (min n l-k)).toReal :=
      (normalizedPointToPlane_covariance p ν β he P ω hi hl m x y (finiteTilt hs) n l).2
    rw [ec]
    exact comparison p x y χ hs b hb _ (hd _)
  have hdiag : Tendsto (fun n => C n n) atTop (𝓝 L) := by
    have hlow : Tendsto (fun n => L - (B.toReal - (b n).toReal)) atTop (𝓝 L) := by
      simpa using (tendsto_const_nhds (x := L)).sub
        ((tendsto_const_nhds (x := B.toReal)).sub hconv)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_
      (fun n => (hu n n).2.1)
    intro n
    have h := (hu n n).2.2
    rw [min_self] at h
    exact sub_le_comm.mp h
  refine ⟨?_, le_antisymm ?_ ?_, hdiag, hu⟩
  · obtain ⟨fx, ax, tx⟩ := (normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one
      p ν β he P ω hi hl m x).mpr hs
    obtain ⟨fy, ay, ty⟩ := (normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one
      p ν β he P ω hi hl m y).mpr hs
    exact tendsto_nhds_unique (covarianceLimit fx ax tx fy ay ty) hdiag
  · exact ciSup_le (fun n => ciSup_le (fun l => (hu n l).2.1))
  · have ub (n : ℕ) : (⨆ l, C n l) ≤ L := ciSup_le (fun l => (hu n l).2.1)
    refine le_of_tendsto hdiag (Eventually.of_forall fun n => ?_)
    exact (le_ciSup (show BddAbove (Set.range (C n)) from
      ⟨L, Set.forall_mem_range.mpr (fun l => (hu n l).2.1)⟩) n).trans
      (le_ciSup (f := fun k => ⨆ l, C k l) ⟨L, Set.forall_mem_range.mpr ub⟩ n)

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
