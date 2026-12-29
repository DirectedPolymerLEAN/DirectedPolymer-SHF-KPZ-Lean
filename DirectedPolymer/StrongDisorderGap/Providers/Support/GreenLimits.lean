module
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

-- Monotone convergence with a common index, allowing infinite values.
-- This is needed because normalizing a restricted law alone is not monotone.
section
variable {ι : Type*} [SemilatticeSup ι] {α : Type*}

theorem green_mul {f g : ι → ℝ≥0∞} {x y : ℝ≥0∞}
    (hf : Monotone f ∧ iSup f = x) (hg : Monotone g ∧ iSup g = y) :
    Monotone (fun i => f i * g i) ∧ (⨆ i, f i * g i) = x * y := by
  refine ⟨fun _ _ hij => mul_le_mul' (hf.1 hij) (hg.1 hij), le_antisymm ?_ ?_⟩
  · rw [← hf.2, ← hg.2]
    exact iSup_le fun i => mul_le_mul' (le_iSup f i) (le_iSup g i)
  · rw [← hf.2, ← hg.2, ENNReal.iSup_mul]
    refine iSup_le fun i => ?_
    rw [ENNReal.mul_iSup]
    exact iSup_le fun j => le_iSup_of_le (i ⊔ j)
      (mul_le_mul' (hf.1 le_sup_left) (hg.1 le_sup_right))

theorem green_pow [Nonempty ι] {f : ι → ℝ≥0∞} {x : ℝ≥0∞}
    (hf : Monotone f ∧ iSup f = x) (n : ℕ) :
    Monotone (fun i => f i ^ n) ∧ (⨆ i, f i ^ n) = x ^ n := by
  induction n with
  | zero => simp only [pow_zero, iSup_const, monotone_const, and_self]
  | succ n ih => simp only [pow_succ]; exact green_mul ih hf

theorem green_sum (s : Finset α) {f : α → ι → ℝ≥0∞} {x : α → ℝ≥0∞}
    (hf : ∀ a, Monotone (f a) ∧ iSup (f a) = x a) :
    Monotone (fun i => ∑ a ∈ s, f a i) ∧ (⨆ i, ∑ a ∈ s, f a i) = ∑ a ∈ s, x a := by
  refine ⟨fun _ _ hij => Finset.sum_le_sum fun a _ => (hf a).1 hij, ?_⟩
  rw [← ENNReal.finsetSum_iSup_of_monotone (fun a => (hf a).1)]
  exact Finset.sum_congr rfl fun a _ => (hf a).2

theorem green_tsum {f : α → ι → ℝ≥0∞} {x : α → ℝ≥0∞}
    (hf : ∀ a, Monotone (f a) ∧ iSup (f a) = x a) :
    Monotone (fun i => ∑' a, f a i) ∧ (⨆ i, ∑' a, f a i) = ∑' a, x a := by
  refine ⟨fun _ _ hij => ENNReal.tsum_le_tsum fun a => (hf a).1 hij, ?_⟩
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  rw [iSup_comm]
  exact iSup_congr fun s => (green_sum s hf).2

theorem green_sup {f : α → ι → ℝ≥0∞} {x : α → ℝ≥0∞}
    (hf : ∀ a, Monotone (f a) ∧ iSup (f a) = x a) :
    Monotone (fun i => ⨆ a, f a i) ∧ (⨆ i, ⨆ a, f a i) = ⨆ a, x a := by
  refine ⟨fun _ _ hij => iSup_mono fun a => (hf a).1 hij, ?_⟩
  rw [iSup_comm]
  exact iSup_congr fun a => (hf a).2

theorem green_prod [Nonempty ι] (s : Finset α) {f : α → ι → ℝ≥0∞} {x : α → ℝ≥0∞}
    (hf : ∀ a, Monotone (f a) ∧ iSup (f a) = x a) :
    Monotone (fun i => ∏ a ∈ s, f a i) ∧ (⨆ i, ∏ a ∈ s, f a i) = ∏ a ∈ s, x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, iSup_const, monotone_const, and_self]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact green_mul (hf a) ih
end

/-- Strict room below the specified level, including at infinite variance. -/
theorem green_slack {v b : ℝ≥0∞} (h : 1 < v * b) :
    ∃ g : ℝ≥0, (g : ℝ≥0∞) < b ∧ 1 < v * (g : ℝ≥0∞) := by
  rw [← ENNReal.iSup_lt_eq_self b, ENNReal.mul_iSup] at h
  obtain ⟨a, ha⟩ := lt_iSup_iff.mp h
  rw [ENNReal.mul_iSup] at ha
  obtain ⟨hab, hprod⟩ := lt_iSup_iff.mp ha
  obtain ⟨g, rfl, hb⟩ := ENNReal.lt_iff_exists_coe.mp hab
  exact ⟨g, hb, hprod⟩

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
