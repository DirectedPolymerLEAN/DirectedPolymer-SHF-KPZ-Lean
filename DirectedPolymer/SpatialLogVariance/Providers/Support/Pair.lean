module

public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.SpatialLogVariance.Providers.Support.Mask
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.SpatialLogVariance
public section

open Internal Internal.CollisionSecondMoments Internal.OverlapAndLayerRemoval.Proofs
open Internal.MixedSecondMomentsAndOverlap.Proofs

-- The normalized site model in V4 yields the finite-set expectation
-- even when the coordinates are only almost everywhere measurable.
theorem mean_two_products {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (S T : Finset (ℕ+ × LatticeSite d)) :
    let F := fun (q : ℕ+ × LatticeSite d) (η : Ω) =>
      ENNReal.ofReal (normalizedDisorderWeight ν β hExp (ω q η)).val
    (∫⁻ η, (∏ q ∈ S, F q η) * ∏ q ∈ T, F q η ∂P) =
      (1 + normalizedDisorderWeightVariance ν β hExp) ^ (S ∩ T).card := by
  intro F
  obtain ⟨v, hv, hvi, hvl, he⟩ := Internal.FreeEnergy.exists_measurable_iid_version P ν ω hl hi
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
  refine Eq.trans ?_ (averageTwoProducts P Y hY hI h1 _ h2 S T)
  apply lintegral_congr_ae
  filter_upwards [he] with η h
  simp only [F, Y, h]

-- Countable nonnegative path sums, using the calculation in A7.
theorem mean_two_path_sums {α : Type} [Countable α] {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (p q : α → ℝ≥0∞) (U V : α → Ω → ℝ≥0∞)
    (hu : ∀ i, AEMeasurable (U i) P) (hv : ∀ j, AEMeasurable (V j) P) :
    (∫⁻ η, (∑' i, p i * U i η) * (∑' j, q j * V j η) ∂P) =
      ∑' i, ∑' j, p i * q j * ∫⁻ η, U i η * V j η ∂P := by
  let F (i j : α) (η : Ω) := p i * q j * (U i η * V j η)
  have hF (i j) : AEMeasurable (F i j) P := aemeasurable_const.mul ((hu i).mul (hv j))
  have hS (i) : AEMeasurable (fun η => ∑' j, F i j η) P := AEMeasurable.tsum (hF i)
  have eq (η : Ω) : (∑' i, p i * U i η) * (∑' j, q j * V j η) =
      ∑' i, ∑' j, F i j η := by
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro i
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => mul_mul_mul_comm _ _ _ _
  simp_rw [eq]
  rw [lintegral_tsum hS]
  apply tsum_congr
  intro i
  rw [lintegral_tsum (hF i)]
  exact tsum_congr fun j => lintegral_const_mul'' (f := fun η => U i η * V j η)
    (p i * q j) ((hu i).mul (hv j))


/-- Two smoothing times. Each site used by exactly one of the two paths
integrates to one. Only the common arrivals after both cutoffs survive. -/
theorem smoothed_pair_moment {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x y : LatticeSite d) (s t n : ℕ) (hs : s ≤ n) (ht : t ≤ n) :
    let W := fun (k : ℕ) (hk : k ≤ n) (z : LatticeSite d) (η : Ω) =>
      ∑' v, referenceWalkTransitionProbability p 0 k (Nat.zero_le k) z v *
        normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) k n hk v
    let S := fun (z : LatticeSite d) (a : PathIncrements d (n - 0)) =>
      Finset.univ.image (pathArrival 0 n (Nat.zero_le n) z a)
    let r := 1 + normalizedDisorderWeightVariance ν β hExp
    (∫⁻ η, W s hs x η * W t ht y η ∂P) =
      ∑' a, ∑' b, referencePathProbability p a * referencePathProbability p b *
        r ^ ((S x a ∩ S y b).filter (fun j => max s t < j.1.val)).card := by
  intro W S r
  let Y := fun (q : ℕ+ × LatticeSite d) (η : Ω) =>
    ENNReal.ofReal (normalizedDisorderWeight ν β hExp (ω q η)).val
  let U := fun (k : ℕ) (z : LatticeSite d) (a : PathIncrements d (n - 0)) (η : Ω) =>
    ∏ q ∈ (S z a).filter (fun j => k < j.1.val), Y q η
  have hU (k z a) : AEMeasurable (U k z a) P := by
    apply Finset.aemeasurable_fun_prod _ (f := Y)
    exact fun j _ => (normalized_weight_measurable ν β hExp).comp_aemeasurable
      (hl j).aemeasurable_fst
  let q : PathIncrements d (n - 0) → ℝ≥0∞ := referencePathProbability p
  have he (k : ℕ) (hk : k ≤ n) (z η) :
      W k hk z η = ∑' a, q a * U k z a η :=
    smoothed_path_sum p z ν β hExp (fun j => ω j η) k n hk
  simp_rw [he]
  rw [mean_two_path_sums P q q (U s x) (U t y) (hU s x) (hU t y)]
  apply tsum_congr
  intro a
  apply tsum_congr
  intro b
  apply congrArg (q a * q b * ·)
  let A := (S x a).filter (fun j => s < j.1.val)
  let B := (S y b).filter (fun j => t < j.1.val)
  have heq : A ∩ B = (S x a ∩ S y b).filter (fun j => max s t < j.1.val) := by
    ext j
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, max_lt_iff]
    tauto
  rw [← heq]
  exact mean_two_products ν β hExp P ω hi hl A B
end
end DirectedPolymer.Internal.SpatialLogVariance
