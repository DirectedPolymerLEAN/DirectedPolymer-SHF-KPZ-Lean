module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Mixture
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

open PredictiveOverlapAndSecondMoments

lemma weighted_sum_variance {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hn : ∀ᵐ y ∂μ, 0 ≤ f y) (h₂ : MemLp f 2 μ)
    {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ}
    (hp : Pairwise (fun i j => IndepFun (Y i) (Y j) P))
    (hl : ∀ i, IdentDistrib (Y i) f P μ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    let s := ∑' i, a i
    let S := fun ζ => ∑' i, a i * Y i ζ
    let m := ∫ y, f y ∂μ
    (∀ᵐ ζ ∂P, Summable (fun i => a i * Y i ζ)) ∧ MemLp S 2 P ∧
    (∫ ζ, S ζ ∂P) = s * m ∧
    (∫ ζ, (S ζ - s * m)^2 ∂P) = variance f μ * ∑' i, (a i)^2 := by
  intro s S m
  let X := fun i ζ => a i * Y i ζ
  have hX (i) : MemLp (X i) 2 P := ((hl i).memLp_iff.mpr h₂).const_mul _
  have hXi (i) := (hX i).integrable (by norm_num)
  have hXn (i) : ∀ᵐ ζ ∂P, 0 ≤ X i ζ := by
    have hi : ∀ᵐ ζ ∂P, 0 ≤ Y i ζ := (hl i).symm.ae_snd measurableSet_Ici hn
    exact hi.mono fun ζ h => mul_nonneg (ha i) h
  have he (i) : (∫ ζ, X i ζ ∂P) = a i * m := by
    dsimp only [X, m]
    rw [integral_const_mul, (hl i).integral_eq]
  have hsum : HasSum (fun i => ∫ ζ, X i ζ ∂P) (s*m) := by
    simp_rw [he]
    exact hs.hasSum.mul_right m
  obtain ⟨hconv, hS, hmean⟩ := mixture_sum hXn hXi hsum.summable
  have hmean' : (∫ ζ, S ζ ∂P) = s * m := hmean.unique hsum
  have ha₂ : Summable (fun i => (a i)^2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hs.mul_right s)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hs.le_tsum i (fun i _ => ha i)) (ha i)
  let F := fun t : Finset ι => ∑ i ∈ t, X i
  have hF (t) : MemLp (F t) 2 P := memLp_finsetSum' t fun i _ => hX i
  have hsecond (t : Finset ι) : (∫ ζ, (F t ζ)^2 ∂P) =
      variance f μ * (∑ i ∈ t, (a i)^2) + (∑ i ∈ t, a i * m)^2 := by
    have hv := IndepFun.variance_sum (X := X) (s := t) (fun i _ => hX i)
      (fun i _ j _ h => (hp h).comp (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id))
    have hft : (∫ ζ, F t ζ ∂P) = ∑ i ∈ t, a i * m := by
      simp only [F, Finset.sum_apply]
      rw [integral_finsetSum _ (fun i _ => hXi i)]
      simp_rw [he]
    change variance (F t) P = _ at hv
    rw [variance_eq_sub (hF t), hft] at hv
    apply sub_eq_iff_eq_add.mp
    refine hv.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [X]
    rw [variance_const_mul, (hl i).variance_eq, mul_comm]
  have ht : ∀ᵐ ζ ∂P, Tendsto (fun t => F t ζ) atTop (𝓝 (S ζ)) := by
    filter_upwards [hconv] with ζ hz
    simp only [F, Finset.sum_apply]
    exact hz.hasSum
  let D := variance f μ * (∑' i, (a i)^2) + (s*m)^2
  have hd : 0 ≤ D := add_nonneg (mul_nonneg (variance_nonneg _ _) (tsum_nonneg fun _ => sq_nonneg _)) (sq_nonneg _)
  have hb (t : Finset ι) : (∫ ζ, (F t ζ)^2 ∂P) ≤ D := by
    rw [hsecond]
    have hm : 0 ≤ m := integral_nonneg_of_ae hn
    exact add_le_add (mul_le_mul_of_nonneg_left
      (ha₂.sum_le_tsum t (fun _ _ => sq_nonneg _)) (variance_nonneg _ _))
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) hm)
        (((hs.mul_right m).sum_le_tsum t (fun i _ => mul_nonneg (ha i) hm)).trans_eq
          (hs.hasSum.mul_right m).tsum_eq) 2)
  have hsi := (square_fatou (fun t => (hF t).integrable_sq) hS.1 ht hd hb).1
  have hmem : MemLp S 2 P := (memLp_two_iff_integrable_sq hS.1).mpr hsi
  have hlim : Tendsto (fun t => ∫ ζ, (F t ζ)^2 ∂P) atTop (𝓝 (∫ ζ, S ζ ^ 2 ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ => S ζ ^ 2)
      (.of_forall fun t => (hF t).integrable_sq.1) ?_ hsi (ht.mono fun ζ h => h.pow 2)
    refine .of_forall fun t => ?_
    filter_upwards [hconv, ae_all_iff.mpr hXn] with ζ hz hn'
    simp only [Real.norm_of_nonneg (sq_nonneg _), F, Finset.sum_apply]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hn' i)
      (hz.sum_le_tsum t fun i _ => hn' i) _
  have hlim' : Tendsto (fun t => ∫ ζ, (F t ζ)^2 ∂P) atTop (𝓝 D) := by
    simp_rw [hsecond]
    exact (tendsto_const_nhds.mul ha₂.hasSum).add ((hs.hasSum.mul_right m).pow 2)
  refine ⟨hconv, hmem, hmean', ?_⟩
  rw [← hmean', ← variance_eq_integral hmem.aemeasurable, variance_eq_sub hmem, hmean']
  change (∫ ζ, S ζ ^ 2 ∂P) - _ = _
  rw [tendsto_nhds_unique hlim hlim']
  exact add_sub_cancel_right _ _

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
