module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith

/-! Adapted from the local Path Overlap proof, using the pinned Mathlib Fekete lemma.

Fekete's lemma for normalized superadditive sequences indexed by positive lengths. -/

open Set Filter
open scoped Topology

namespace DirectedPolymer.Internal.FreeEnergy

public section

theorem exists_limit_of_nonneg_superadditive_pnat (a : ℕ+ → ℝ) (c : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, a n ≤ c)
    (hs : ∀ m n, (m.val : ℝ) * a m + (n.val : ℝ) * a n ≤
      ((m + n).val : ℝ) * a (m + n)) :
    ∃ f : ℝ, Tendsto a atTop (𝓝 f) ∧ (∀ n, a n ≤ f) ∧ 0 ≤ f ∧ f ≤ c := by
  let u (n : ℕ) : ℝ := if hn : 0 < n then -(n : ℝ) * a ⟨n, hn⟩ else 0
  have hu0 : u 0 = 0 := by simp only [u, Nat.lt_irrefl, dite_false]
  have hu (n : ℕ+) : u n.val = -(n.val : ℝ) * a n := by
    dsimp only [u]
    split
    · rfl
    · rename_i h
      exact False.elim (h n.property)
  have hc : 0 ≤ c := (ha 1).trans (hb 1)
  have hsub : Subadditive u := by
    intro m n
    by_cases hm : 0 < m
    · by_cases hn : 0 < n
      · have h := hs ⟨m, hm⟩ ⟨n, hn⟩
        have hmn : 0 < m + n := Nat.add_pos_left hm n
        simp only [u, dite_eq_left hm, dite_eq_left hn, dite_eq_left hmn]
        change -((m + n : ℕ) : ℝ) * a (⟨m, hm⟩ + ⟨n, hn⟩) ≤
          -(m : ℝ) * a ⟨m, hm⟩ + -(n : ℝ) * a ⟨n, hn⟩
        change (m : ℝ) * a ⟨m, hm⟩ + (n : ℝ) * a ⟨n, hn⟩ ≤
          ((m + n : ℕ) : ℝ) * a (⟨m, hm⟩ + ⟨n, hn⟩) at h
        linarith only [h]
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst n
        simp only [hu0, add_zero, le_refl]
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst m
      simp only [hu0, zero_add, le_refl]
  have hdiv (n : ℕ+) : u n.val / (n.val : ℝ) = -a n := by
    rw [hu]
    field_simp [show (n.val : ℝ) ≠ 0 from (Nat.cast_pos.mpr n.property).ne']
  have hbdd : BddBelow (range fun n : ℕ => u n / (n : ℝ)) := by
    refine ⟨-c, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : 0 < n
    · exact (neg_le_neg (hb ⟨n, hn⟩)).trans_eq (hdiv ⟨n, hn⟩).symm
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      simpa only [Nat.cast_zero, div_zero] using neg_nonpos.mpr hc
  let f : ℝ := -hsub.lim
  have ht : Tendsto a atTop (𝓝 f) := by
    have h := (hsub.tendsto_lim hbdd).neg.comp tendsto_PNat_val_atTop_atTop
    apply h.congr'
    exact Eventually.of_forall fun n => by simp only [Function.comp_apply, hdiv, neg_neg]
  have hle (n : ℕ+) : a n ≤ f := by
    have h : hsub.lim ≤ -a n := (hsub.lim_le_div hbdd n.property.ne').trans_eq (hdiv n)
    simpa only [neg_neg] using neg_le_neg h
  exact ⟨f, ht, hle, ge_of_tendsto ht (Eventually.of_forall ha),
    le_of_tendsto ht (Eventually.of_forall hb)⟩

theorem exists_limit_of_superadditive_pnat_bounds
    (a : ℕ+ → ℝ) (lower upper : ℝ)
    (ha : ∀ n, lower ≤ a n) (hb : ∀ n, a n ≤ upper)
    (hs : ∀ m n, (m.val : ℝ) * a m + (n.val : ℝ) * a n ≤
      ((m + n).val : ℝ) * a (m + n)) :
    ∃ f : ℝ, Tendsto a atTop (𝓝 f) ∧ (∀ n, a n ≤ f) ∧ lower ≤ f ∧ f ≤ upper := by
  let b (n : ℕ+) := a n - lower
  have hbs : ∀ m n, (m.val : ℝ) * b m + (n.val : ℝ) * b n ≤
      ((m + n).val : ℝ) * b (m + n) := by
    intro m n
    have h := hs m n
    change (m.val : ℝ) * a m + (n.val : ℝ) * a n ≤
      ((m.val + n.val : ℕ) : ℝ) * a (m + n) at h
    rw [Nat.cast_add] at h
    change (m.val : ℝ) * (a m - lower) + (n.val : ℝ) * (a n - lower) ≤
      ((m.val + n.val : ℕ) : ℝ) * (a (m + n) - lower)
    rw [Nat.cast_add]
    nlinarith only [h]
  obtain ⟨g, hg, hbg, hg0, hgu⟩ := exists_limit_of_nonneg_superadditive_pnat b (upper - lower)
    (fun n => sub_nonneg.mpr (ha n)) (fun n => sub_le_sub_right (hb n) lower) hbs
  refine ⟨g + lower, ?_, ?_, ?_, ?_⟩
  · simpa only [b, sub_add_cancel] using hg.add_const lower
  · intro n
    have h := hbg n
    dsimp only [b] at h
    linarith only [h]
  · linarith only [hg0]
  · linarith only [hgu]


end
end DirectedPolymer.Internal.FreeEnergy
