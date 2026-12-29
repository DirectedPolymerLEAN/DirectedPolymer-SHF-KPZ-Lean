module
public import DirectedPolymer.FractionalMoments.Proofs.WeightedHolder
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Average
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

open PredictiveOverlapAndSecondMoments

variable {ι : Type v} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

theorem weights_mean_one [Countable ι] {π : ι → ℝ} {Y : ι → Ω → ℝ}
    (hp : ∀ i, 0 ≤ π i) (hs : HasSum π 1) (hy : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
    (hi : ∀ i, Integrable (Y i) P) (he : ∀ i, (∫ η, Y i η ∂P) = 1) :
    let Z := fun η => ∑' i, π i * Y i η
    (∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η) ∧
      Integrable Z P ∧ (∫ η, Z η ∂P) = 1 := by
  intro Z
  have hsum : HasSum (fun i => ∫ η, π i * Y i η ∂P) 1 := by
    simpa only [integral_const_mul,he,mul_one] using! hs
  obtain ⟨hs',hz,h1⟩ := mixture_sum (F := fun i η => π i * Y i η)
    (fun i => (hy i).mono fun _ h => mul_nonneg (hp i) h.le)
    (fun i => (hi i).const_mul (π i)) hsum.summable
  refine ⟨?_,hz,h1.unique hsum⟩
  obtain ⟨i,hi'⟩ : ∃ i, 0 < π i := by
    by_contra! h
    have heq : π = fun _ => 0 := funext fun i => le_antisymm (h i) (hp i)
    have ht := hs.tsum_eq
    simp [heq] at ht
  filter_upwards [hs',ae_all_iff.mpr hy] with η hη hy'
  exact ⟨hη,(mul_pos hi' (hy' i)).trans_le
    (hη.le_tsum i (fun j _ => mul_nonneg (hp j) (hy' j).le))⟩

/-- Apply the library's geometric Hölder estimate to q² and Z, then cube.
No step requires division by the deterministic weight. -/
theorem weights_holder_cube {p a : ℝ} {Y Z : Ω → ℝ}
    (hp : 0 ≤ p) (hy : ∀ᵐ η ∂P, 0 < Y η)
    (hz : Integrable Z P) (h1 : (∫ η, Z η ∂P) = 1) (hzp : ∀ᵐ η ∂P, 0 < Z η)
    (hqi : Integrable (fun η => (p * Y η / Z η) ^ 2) P)
    (ha : 0 ≤ a) (hlow : a ≤ ∫ η, Y η ^ (2 / 3 : ℝ) ∂P) :
    a ^ 3 * p ^ 2 ≤ ∫ η, (p * Y η / Z η) ^ 2 ∂P := by
  let q := fun η => p * Y η / Z η
  have h := (FractionalMoments.integrable_geometric_product_and_integral_le P
    (fun η => q η ^ 2) Z (1/3) (2/3) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ => sq_nonneg _) (hzp.mono fun _ h => h.le) hqi hz).2
  have heq : (fun η => (q η ^ 2) ^ (1/3 : ℝ) * Z η ^ (2/3 : ℝ)) =ᵐ[P]
      (fun η => p ^ (2/3 : ℝ) * Y η ^ (2/3 : ℝ)) := by
    filter_upwards [hy,hzp] with η hy' hz'
    have hn : 0 ≤ q η := div_nonneg (mul_nonneg hp hy'.le) hz'.le
    rw [← Real.rpow_natCast_mul hn, show (↑(2 : ℕ) : ℝ) * (1/3) = 2/3 by norm_num,
      ← Real.mul_rpow hn hz'.le, show q η * Z η = p * Y η from div_mul_cancel₀ _ hz'.ne',
      Real.mul_rpow hp hy'.le]
  rw [integral_congr_ae heq,integral_const_mul,h1,Real.one_rpow,mul_one] at h
  have hbound := (mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hp (2/3))).trans h
  have hpow := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hp (2/3)) ha) hbound 3
  have hpos : 0 ≤ ∫ η, q η ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  rw [mul_pow,← Real.rpow_mul_natCast hp,← Real.rpow_mul_natCast hpos,
    show (2/3 : ℝ) * ↑(3 : ℕ) = ↑(2 : ℕ) by norm_num,
    show (1/3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num, Real.rpow_natCast,Real.rpow_one,mul_comm] at hpow
  exact hpow

set_option maxHeartbeats 650000 in

theorem expected_overlap_after_reweighting_ge : (
∀ {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (Y : ι → Ω → ℝ) (hPos : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
  (hInt : ∀ i, Integrable (Y i) P) (hMean : ∀ i, (∫ η, Y i η ∂P) = 1),
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  let q : ι → Ω → ℝ := fun i η => π i * Y i η / Z η
  let R : Ω → ℝ := fun η => ∑' i, q i η ^ 2
  (∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η ∧
    HasSum (fun i => q i η) 1 ∧ Summable (fun i => q i η ^ 2)) ∧
  Integrable R P ∧
  ∀ a : ℝ, 0 ≤ a → (∀ i, a ≤ ∫ η, Y i η ^ (2 / 3 : ℝ) ∂P) →
    a ^ 3 * (∑' i, π i ^ 2) ≤ ∫ η, R η ∂P
) :=
by
  intro ι _ Ω _ P _ π hp hs Y hy hi he Z q R
  obtain ⟨hzs,hz,h1⟩ := weights_mean_one hp hs hy hi he
  have hq : ∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η ∧
      HasSum (fun i => q i η) 1 ∧ Summable (fun i => q i η ^ 2) ∧
      (∀ i, 0 ≤ q i η) ∧ R η ≤ 1 := by
    filter_upwards [hzs,ae_all_iff.mpr hy] with η hη hy'
    have hzpos := hη.2
    have hsum : HasSum (fun i => q i η) 1 :=
      (div_self hzpos.ne' : Z η / Z η = 1) ▸ hη.1.hasSum.div_const (Z η)
    have hn (i) : 0 ≤ q i η := div_nonneg (mul_nonneg (hp i) (hy' i).le) hzpos.le
    have hsq := weight_sq hn hsum
    refine ⟨hη.1,hzpos,hsum,hsq,hn,(hsq.tsum_le_tsum (fun i => ?_) hsum.summable).trans_eq hsum.tsum_eq⟩
    rw [sq]
    exact mul_le_of_le_one_right (hn i)
      ((hsum.summable.le_tsum i (fun j _ => hn j)).trans_eq hsum.tsum_eq)
  have hm (i) : AEStronglyMeasurable (fun η => q i η ^ 2) P :=
    (((hi i).const_mul (π i)).aemeasurable.div hz.aemeasurable).aestronglyMeasurable.pow _
  have hR : Integrable R P := by
    refine (integrable_const (1 : ℝ)).mono' (AEStronglyMeasurable.tsum hm) ?_
    filter_upwards [hq] with η hη
    rw [Real.norm_of_nonneg (tsum_nonneg (fun i => sq_nonneg _))]
    exact hη.2.2.2.2.2
  have hEq : HasSum (fun i => ∫ η, q i η ^ 2 ∂P) (∫ η, R η ∂P) :=
    hasSum_integral_of_dominated_convergence (fun i η => q i η ^ 2) hm
      (fun i => Eventually.of_forall fun η => (Real.norm_of_nonneg (sq_nonneg _)).le)
      (hq.mono fun _ h => h.2.2.2.1) hR (hq.mono fun _ h => h.2.2.2.1.hasSum)
  refine ⟨hq.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩),hR,?_⟩
  intro a ha hlow
  refine hasSum_le (fun i => ?_) ((weight_sq hp hs).hasSum.mul_left (a ^ 3)) hEq
  have hqi : Integrable (fun η => q i η ^ 2) P := by
    refine hR.mono' (hm i) ?_
    filter_upwards [hq] with η hη
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hη.2.2.2.1.le_tsum i (fun _ _ => sq_nonneg _)
  exact weights_holder_cube (hp i) (hy i) hz h1 (hzs.mono fun _ h => h.2) hqi ha (hlow i)

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
