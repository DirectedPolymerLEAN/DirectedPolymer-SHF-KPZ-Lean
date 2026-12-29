module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Visits
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
open DirectedPolymer.Internal.FreeEnergy DirectedPolymer.Internal.GibbsOverlap
public section
noncomputable section

/-- A strict lower bound for a sum of nonnegative continuous functions
already holds for some finite sum, hence persists in a neighborhood. -/
private theorem eventually_lt_tsum {ι : Type*} (f : ℝ → ι → ℝ)
    (hc : ∀ i, Continuous (fun t => f t i))
    (hp : ∀ t i, 0 ≤ f t i) (hs : ∀ t, Summable (f t))
    {t u : ℝ} (hu : u < ∑' i, f t i) :
    ∀ᶠ r in 𝓝 t, u < ∑' i, f r i := by
  obtain ⟨s, h⟩ := ((hs t).hasSum.eventually (lt_mem_nhds hu)).exists
  have hc' : Continuous (fun r => ∑ i ∈ s, f r i) :=
    continuous_finsetSum _ fun i _ => hc i
  filter_upwards [(hc'.continuousAt (x := t)).eventually (lt_mem_nhds h)] with r hr
  exact hr.trans_le ((hs r).sum_le_tsum s (fun i _ => hp r i))

/-- For a continuous family of individual probabilities with total mass one,
a continuous function between zero and each mass has a continuous sum.
Use finite lower bounds twice, for the sum and its complement in one. -/
private theorem continuous_sum_of_subprobability {ι : Type*} (q f : ℝ → ι → ℝ)
    (hq : ∀ t, HasSum (q t) 1) (hcq : ∀ i, Continuous (fun t => q t i))
    (hf : ∀ t i, 0 ≤ f t i ∧ f t i ≤ q t i) (hcf : ∀ i, Continuous (fun t => f t i)) :
    Continuous (fun t => ∑' i, f t i) := by
  have hs (t : ℝ) : Summable (f t) :=
    Summable.of_nonneg_of_le (fun i => (hf t i).1) (fun i => (hf t i).2) (hq t).summable
  let g : ℝ → ι → ℝ := fun t i => q t i - f t i
  have hsum (t : ℝ) : HasSum (g t) (1 - ∑' i, f t i) := (hq t).sub (hs t).hasSum
  refine continuous_iff_continuousAt.mpr fun t => tendsto_order.mpr ⟨?_, ?_⟩
  · intro u hu
    exact eventually_lt_tsum f hcf (fun r i => (hf r i).1) hs hu
  · intro u hu
    have h : 1 - u < ∑' i, g t i := by
      rw [(hsum t).tsum_eq]
      exact sub_lt_sub_left hu _
    have he := eventually_lt_tsum g (fun i => (hcq i).sub (hcf i))
      (fun r i => sub_nonneg.mpr (hf r i).2) (fun r => (hsum r).summable) h
    filter_upwards [he] with r hr
    rw [(hsum r).tsum_eq] at hr
    exact (sub_lt_sub_iff_left _).mp hr

variable {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d) (n : ℕ)
local notation "Env" => ℕ+ × LatticeSite d → ℝ
local notation "Path" => PathIncrements d (n - 0)
local notation "Step" => Fin (n - 0)

theorem continuous_prob (z : Env) (hf : ∀ t, partition p x n t z ≠ ∞) (a : Path) :
    Continuous (fun t : ℝ => prob p x n t z a) := by
  let q := (referenceIncrementDistribution p n).toMeasure
  let H := pathEnergy z x n
  have hset : integrableExpSet H q = Set.univ :=
    Set.eq_univ_of_forall fun t => (partition_mgf p z x n t (hf t)).1
  have hc : Continuous (mgf H q) :=
    continuous_iff_continuousAt.mpr fun t =>
      (analyticAt_mgf (show t ∈ interior (integrableExpSet H q) by
        rw [hset, interior_univ]; exact Set.mem_univ _)).continuousAt
  have he (t : ℝ) : (partition p x n t z).toReal = mgf H q t :=
    (partition_mgf p z x n t (hf t)).2
  simp_rw [prob, he]
  apply Continuous.div _ hc (fun t => (mgf_pos (partition_mgf p z x n t (hf t)).1).ne')
  fun_prop

theorem continuous_visit (z : Env) (hf : ∀ t, partition p x n t z ≠ ∞)
    (i : Step) (y : LatticeSite d) : Continuous (fun t : ℝ => visit p x n t i y z) := by
  let q : ℝ → Path → ℝ := fun t => prob p x n t z
  have hq (t : ℝ) : HasSum (q t) 1 := by
    let m := polymerMeasure p (gibbsFactor t z) 0 n (Nat.zero_le _) x (hf t)
    rw [show q t = fun a => (m a).toReal from funext (prob_eq p x n t z (hf t))]
    exact (pmf_real_summable m).hasSum_iff.mpr (pmf_real_sum m)
  refine continuous_sum_of_subprobability q
    (fun t a => prob p x n t z a * (if y = posAt x n i a then 1 else 0))
    hq (continuous_prob p x n z hf) ?_ ?_
  · intro t a
    have h : 0 ≤ prob p x n t z a := by
      rw [prob_eq p x n t z (hf t)]
      exact ENNReal.toReal_nonneg
    split_ifs <;> simp only [q, mul_one, mul_zero, h, le_refl, and_self]
  · exact fun a => (continuous_prob p x n z hf a).mul continuous_const

theorem continuous_square_sum (z : Env) (hf : ∀ t, partition p x n t z ≠ ∞)
    (i : Step) : Continuous (fun t : ℝ => ∑' y, (visit p x n t i y z)^2) := by
  let q : ℝ → LatticeSite d → ℝ := fun t y => visit p x n t i y z
  have hq (t : ℝ) : HasSum (q t) 1 := by
    have h := visit_normalization p (gibbsFactor t z) 0 n (Nat.zero_le _) x (hf t) (arrival n i)
    simp_rw [q, visit_eq p x n t z (hf t)]
    exact h.1.hasSum_iff.mpr h.2.1
  refine continuous_sum_of_subprobability q (fun t y => (q t y)^2) hq
    (continuous_visit p x n z hf i) ?_ (fun y => (continuous_visit p x n z hf i y).pow 2)
  intro t y
  have h := visit_bounds p x n t i y z
  exact ⟨sq_nonneg _, (pow_two _).trans_le (mul_le_of_le_one_right h.1 h.2)⟩

theorem square_bounds (t : ℝ) (z : Env) (i : Step) :
    (∑' y, (visit p x n t i y z)^2) ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : partition p x n t z ≠ ∞
  · simp_rw [visit_eq p x n t z h]
    exact pmf_square_sum_bounds ((polymerMeasure p (gibbsFactor t z) 0 n (Nat.zero_le _) x h).map
      (posAt x n i))
  · push Not at h
    simp [visit, prob, h]

/-- The arrival with index zero has actual time one. The last index has
actual time N. Thus the cardinality in the interval overlap is exactly N. -/
theorem overlap_eq (N : ℕ+) (z : Env) (t : ℝ) (h : partition p x N t z ≠ ∞) :
    expectedIntervalOverlap p (gibbsFactor t z) 0 N (Nat.zero_le _) x h
      1 N (Nat.zero_le _) N.property le_rfl =
    (∑ i : Fin ((N:ℕ) - 0), ∑' y, (visit p x N t i y z)^2) / (N : ℝ) := by
  let e : Fin ((N : ℕ) - 0) ≃ ↥(Finset.Icc 1 (N : ℕ)) :=
    { toFun := fun i => ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      invFun := fun k => ⟨k.val - 1, by have := Finset.mem_Icc.mp k.property; omega⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun k => Subtype.ext (by have := Finset.mem_Icc.mp k.property; dsimp; omega) }
  unfold expectedIntervalOverlap
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  congr 1
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp_rw [visit_eq p x N t z h]
  rfl

end
end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
