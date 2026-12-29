module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.CompareVisits
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open Finset

variable {E : Type} (p : ℕ+ → ℕ → E → ℝ) (q : ℕ → E → ℝ)
    (hp : ∀ N k z, 0 ≤ p N k z ∧ p N k z ≤ 1) (hq : ∀ k z, 0 ≤ q k z ∧ q k z ≤ 1)
    (hv : ∀ k, Tendsto (fun N => ∑' z, ENNReal.ofReal |p N k z - q k z|) atTop (𝓝 0))

include hv in
lemma early_error (s : Finset ℕ) :
    Tendsto (fun N => ∑ k ∈ s, 2 * ∑' z, ENNReal.ofReal |p N k z - q k z|)
      atTop (𝓝 0) := by
  have he (k : ℕ) : Tendsto (fun N => 2 * ∑' z, ENNReal.ofReal |p N k z - q k z|)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hv k)
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  simpa using tendsto_finsetSum s (fun k _ => he k)

include hp hq hv in
lemma limit_tail_bound (m K : ℕ) :
    (∑ k ∈ Ico m K, ∑' z, ENNReal.ofReal (q k z ^ 2)) ≤
      ⨆ N : ℕ+, ∑ k ∈ Ico m N.val, ∑' z, ENNReal.ofReal (p N k z ^ 2) := by
  let b := ⨆ N : ℕ+, ∑ k ∈ Ico m N.val, ∑' z, ENNReal.ofReal (p N k z ^ 2)
  have ht := (tendsto_const_nhds (x := b)).add (early_error p q hv (Ico m K))
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop K)] with N hn
  have hu : (∑ k ∈ Ico m K, ∑' z, ENNReal.ofReal (p N k z ^ 2)) ≤ b :=
    le_trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hn) (fun _ _ _ => bot_le))
      (le_iSup (fun j : ℕ+ => ∑ k ∈ Ico m j.val, ∑' z, ENNReal.ofReal (p j k z ^ 2)) N)
  refine le_trans ?_ (add_le_add hu le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  simpa only [abs_sub_comm] using compare_squares (q k) (p N k) (hq k) (hp N k)

include hp hq hv in
lemma visit_squares_converge
    (hz : ∀ N : ℕ+, ∀ k : ℕ, N.val ≤ k → ∀ z, p N k z = 0)
    (hlate : Tendsto (fun m => ⨆ N : ℕ+, ∑ k ∈ Ico m N.val,
        ∑' z, ENNReal.ofReal (p N k z ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun N => ∑' k, ∑' z, ENNReal.ofReal ((p N k z - q k z)^2))
      atTop (𝓝 0) := by
  let b (m : ℕ) := ⨆ N : ℕ+, ∑ k ∈ Ico m N.val, ∑' z, ENNReal.ofReal (p N k z ^ 2)
  have hb : Tendsto (fun m => b m + b m) atTop (𝓝 0) := by
    simpa only [zero_add] using hlate.add hlate
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hhalf := ENNReal.half_pos hε.ne'
  obtain ⟨m,hm⟩ := (ENNReal.tendsto_nhds_zero.mp hb _ hhalf).exists
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop m),
    ENNReal.tendsto_nhds_zero.mp (early_error p q hv (range m)) _ hhalf] with N hN hE
  let D (k : ℕ) := ∑' z, ENNReal.ofReal ((p N k z - q k z)^2)
  have hd : (∑ k ∈ range m, D k) ≤ ε/2 := by
    refine (sum_le_sum fun k _ => (visit_difference (p N k) (q k) (hp N k) (hq k)).1.trans
      (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2))).trans hE
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun K => ?_
  let J := max m K
  have hj : (∑ k ∈ Ico m J, D k) ≤ ε/2 := by
    have hu : (∑ k ∈ Ico m J, ∑' z, ENNReal.ofReal (p N k z ^ 2)) ≤ b m := by
      refine le_trans ?_ (le_iSup (fun j : ℕ+ =>
        ∑ k ∈ Ico m j.val, ∑' z, ENNReal.ofReal (p j k z ^ 2)) N)
      by_cases h : J ≤ N.val
      · exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right h) (fun _ _ _ => bot_le)
      · have he := sum_subset (Ico_subset_Ico_right (le_of_not_ge h) (a := m))
          (f := fun k => ∑' z, ENNReal.ofReal (p N k z ^ 2))
        refine (he ?_).symm.le
        intro k hk hk'
        have hh : N.val ≤ k := le_of_not_gt fun hh =>
          hk' (mem_Ico.mpr ⟨(mem_Ico.mp hk).1,hh⟩)
        simp [hz N k hh]
    refine le_trans (sum_le_sum fun k _ => (visit_difference _ _ (hp N k) (hq k)).2) ?_
    rw [sum_add_distrib]
    exact (add_le_add hu (limit_tail_bound p q hp hq hv m J)).trans hm
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right m K))
    (fun _ _ _ => bot_le)) ?_
  rw [← sum_range_add_sum_Ico D (le_max_left m K)]
  exact (add_le_add hd hj).trans (ENNReal.add_halves ε).le

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
