module

public import DirectedPolymer.RenewalCounts.Proofs.Basic.CountIntegral
public import DirectedPolymer.Renewal.RenewalCountLaplaceTransform
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Lean.Elab.Tactic.Omega

/-! Adapted from the full-path overlap formalization,
`Internal/RenewalComparison/Count.lean`. See docs/SOURCES.md.
The present adaptation changes the namespace and replaces paper imports
with independent library definitions.

The count uses coordinates indexed by the positive times up to the horizon. -/

open scoped BigOperators Classical ENNReal
open MeasureTheory Filter

namespace DirectedPolymer.Internal.RenewalCounts.Basic
public section

-- This coordinate equivalence adapts the elementary `timeIndexEquiv` in
-- Path-Overlap-Lean's Internal/PathConcatenation.lean; no walk API is imported.
@[expose] noncomputable def timeIndexEquiv (N : ℕ) :
    Fin N ≃ ↥(Finset.Icc (1 : ℕ) N) where
  toFun k := ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun k := ⟨k.val - 1, by have h := Finset.mem_Icc.mp k.property; omega⟩
  left_inv k := Fin.ext (Nat.add_sub_cancel k.val 1)
  right_inv k := Subtype.ext (Nat.sub_add_cancel (Finset.mem_Icc.mp k.property).1)

theorem icc_gap_count_eq_fin (N : ℕ)
    (r : ↥(Finset.Icc (1 : ℕ) N) → ℕ+) :
    (Finset.univ.filter (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
      (∑ j ∈ Finset.univ.filter (fun j : ↥(Finset.Icc (1 : ℕ) N) =>
        j.val ≤ k.val), (r j : ℕ)) ≤ N)).card =
      finite_gap_count (fun j : Fin N => r (timeIndexEquiv N j)) N := by
  let e := timeIndexEquiv N
  let S (k : ↥(Finset.Icc (1 : ℕ) N)) :=
    ∑ j ∈ Finset.univ.filter (fun j : ↥(Finset.Icc (1 : ℕ) N) =>
      j.val ≤ k.val), (r j : ℕ)
  have hS (k : Fin N) : S (e k) =
      finite_gap_partial_sum (fun j : Fin N => r (e j)) k := by
    dsimp only [S]
    rw [Finset.sum_filter, ← e.sum_comp
      (fun j : ↥(Finset.Icc (1 : ℕ) N) =>
        if j.val ≤ (e k).val then (r j : ℕ) else 0)]
    unfold finite_gap_partial_sum
    apply Finset.sum_congr rfl
    intro j _
    have hiff : (e j).val ≤ (e k).val ↔ j.val ≤ k.val := by
      change j.val + 1 ≤ k.val + 1 ↔ j.val ≤ k.val
      omega
    simp only [hiff]
  calc
    _ = ∑ k : ↥(Finset.Icc (1 : ℕ) N), if S k ≤ N then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ k : Fin N, if S (e k) ≤ N then 1 else 0 :=
      (e.sum_comp _).symm
    _ = _ := by
      rw [finite_gap_count_eq_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hS]

theorem renewal_count_transform_eq_finite (K : PMF ℕ+) (a : ℝ) (N : ℕ) :
    renewalCountLaplaceTransform K a N = finite_count_transform K a N N := by
  let : MeasurableSpace ℕ+ := ⊤
  let e := timeIndexEquiv N
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℕ+) e.symm
  let f (r : Fin N → ℕ+) := Real.exp (-a * (finite_gap_count r N : ℝ))
  have hE : MeasurePreserving E
      (Measure.pi (fun _ : ↥(Finset.Icc (1 : ℕ) N) => K.toMeasure))
      (Measure.pi (fun _ : Fin N => K.toMeasure)) :=
    measurePreserving_piCongrLeft (fun _ : Fin N => K.toMeasure) e.symm
  have hvec (r : ↥(Finset.Icc (1 : ℕ) N) → ℕ+) :
      (fun j : Fin N => r (e j)) = E r := by
    funext j
    have he := MeasurableEquiv.piCongrLeft_apply_apply e.symm
      (β := fun _ : Fin N => ℕ+) r (e j)
    symm
    simpa only [Equiv.symm_apply_apply] using he
  calc
    renewalCountLaplaceTransform K a N =
        ∫ r : ↥(Finset.Icc (1 : ℕ) N) → ℕ+, f (E r)
          ∂Measure.pi (fun _ : ↥(Finset.Icc (1 : ℕ) N) => K.toMeasure) := by
      unfold renewalCountLaplaceTransform renewalCount
      apply integral_congr_ae
      apply Eventually.of_forall
      intro r
      have hc := icc_gap_count_eq_fin N r
      rw [show (fun j : Fin N => r (timeIndexEquiv N j)) = E r from hvec r] at hc
      exact congrArg (fun c : ℕ => Real.exp (-a * (c : ℝ))) hc
    _ = ∫ r : Fin N → ℕ+, f r ∂Measure.pi (fun _ : Fin N => K.toMeasure) :=
      hE.integral_comp' f
    _ = finite_count_transform K a N N := rfl

theorem renewal_count_transform_zero (K : PMF ℕ+) (a : ℝ) :
    renewalCountLaplaceTransform K a 0 = 1 := by
  rw [renewal_count_transform_eq_finite, finite_count_transform_zero_horizon]

theorem renewal_count_eq_finite (N : ℕ)
    (r : ↥(Finset.Icc (1 : ℕ) N) → ℕ+) :
    renewalCount N r =
      finite_gap_count (fun j : Fin N => r (timeIndexEquiv N j)) N :=
  icc_gap_count_eq_fin N r

theorem renewal_count_le_horizon (N : ℕ)
    (r : ↥(Finset.Icc (1 : ℕ) N) → ℕ+) : renewalCount N r ≤ N := by
  rw [renewal_count_eq_finite]
  exact finite_gap_count_le _ _

theorem renewal_count_transform_pos (K : PMF ℕ+) (a : ℝ) (N : ℕ) :
    0 < renewalCountLaplaceTransform K a N := by
  rw [renewal_count_transform_eq_finite]
  exact finite_count_transform_pos K a N N

theorem renewal_count_transform_antitone_penalty (K : PMF ℕ+) (N : ℕ) :
    Antitone (fun a : ℝ => renewalCountLaplaceTransform K a N) := by
  intro a b hab
  change renewalCountLaplaceTransform K b N ≤ renewalCountLaplaceTransform K a N
  rw [renewal_count_transform_eq_finite, renewal_count_transform_eq_finite]
  exact finite_count_transform_antitone_penalty K N N hab

-- The boundedness argument adapts an earlier full-path overlap calculation
-- of integrability over the full space of increments.
theorem renewal_count_penalty_integrable (K : PMF ℕ+) (a : ℝ) (N : ℕ) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun r : ↥(Finset.Icc (1 : ℕ) N) → ℕ+ =>
      Real.exp (-a *
        ((Finset.univ.filter (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
          (∑ j ∈ Finset.univ.filter (fun j : ↥(Finset.Icc (1 : ℕ) N) =>
            j.val ≤ k.val), (r j : ℕ)) ≤ N)).card : ℝ)))
      (Measure.pi (fun _ : ↥(Finset.Icc (1 : ℕ) N) => K.toMeasure)) := by
  let : MeasurableSpace ℕ+ := ⊤
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    (Real.exp (|a| * (Fintype.card ↥(Finset.Icc (1 : ℕ) N) : ℝ)))
  apply Eventually.of_forall
  intro r
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hc : ((Finset.univ.filter (fun k : ↥(Finset.Icc (1 : ℕ) N) =>
      (∑ j ∈ Finset.univ.filter (fun j : ↥(Finset.Icc (1 : ℕ) N) =>
        j.val ≤ k.val), (r j : ℕ)) ≤ N)).card : ℝ) ≤
      (Fintype.card ↥(Finset.Icc (1 : ℕ) N) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  exact (mul_le_mul_of_nonneg_right (neg_le_abs a) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hc (abs_nonneg a))

theorem renewal_count_transform_zero_penalty (K : PMF ℕ+) (N : ℕ) :
    renewalCountLaplaceTransform K 0 N = 1 := by
  simp [renewalCountLaplaceTransform]

theorem renewal_count_transform_nonneg (K : PMF ℕ+) (a : ℝ) (N : ℕ) :
    0 ≤ renewalCountLaplaceTransform K a N := by
  rw [renewal_count_transform_eq_finite]
  exact finite_count_transform_nonneg K a N N

theorem renewal_count_transform_le_one (K : PMF ℕ+) (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    renewalCountLaplaceTransform K a N ≤ 1 := by
  rw [renewal_count_transform_eq_finite]
  exact finite_count_transform_le_one K a ha N N

theorem renewal_count_transform_antitone (K : PMF ℕ+) (a : ℝ) (ha : 0 ≤ a) :
    Antitone (renewalCountLaplaceTransform K a) := by
  intro M N hMN
  rw [renewal_count_transform_eq_finite, renewal_count_transform_eq_finite]
  calc
    finite_count_transform K a N N ≤ finite_count_transform K a N M :=
      finite_count_transform_antitone_horizon K a ha N hMN
    _ = finite_count_transform K a M M :=
      finite_count_transform_prefix_consistency K a M N hMN

theorem renewal_count_transform_first_gap_series (K : PMF ℕ+) (a : ℝ)
    (N : ℕ) (hN : 0 < N) :
    renewalCountLaplaceTransform K a N =
      ∑' x : ℕ+, (K x).toReal *
        (if (x : ℕ) ≤ N then Real.exp (-a) * renewalCountLaplaceTransform K a (N - (x : ℕ))
        else 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [renewal_count_transform_eq_finite, finite_count_transform_succ]
  apply tsum_congr
  intro x
  by_cases hx : (x : ℕ) ≤ M + 1
  · simp only [hx, ite_true]
    have hp := x.pos
    have hMx : M + 1 - (x : ℕ) ≤ M := by omega
    rw [finite_count_transform_prefix_consistency K a (M + 1 - (x : ℕ)) M hMx,
      ← renewal_count_transform_eq_finite]
  · simp only [hx, ite_false]

end
end DirectedPolymer.Internal.RenewalCounts.Basic
