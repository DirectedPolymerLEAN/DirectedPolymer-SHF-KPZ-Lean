module

public import DirectedPolymer.Foundations.LatticeSite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer
@[expose] public section

/-- The simple symmetric random walk increment distribution on the integer lattice. -/
noncomputable def simpleSymmetricStepDistribution (d : ℕ+) : PMF (LatticeSite d) := by
  classical
  let step (u : Fin (d : ℕ) × Bool) : LatticeSite d :=
    fun k => if k = u.1 then (if u.2 then (1 : ℤ) else -1) else 0
  let neighbours : Finset (LatticeSite d) := Finset.univ.image step
  have hInjective : Function.Injective step := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hij : i = j := by
      by_contra hij
      have hcoord := congrFun h i
      cases b <;> cases c <;> simp [step, hij] at hcoord
    subst j
    have hcoord := congrFun h i
    cases b <;> cases c <;> simp_all [step]
  have hCard : neighbours.card = 2 * (d : ℕ) := by
    change (Finset.univ.image step).card = 2 * (d : ℕ)
    rw [Finset.card_image_of_injective _ hInjective]
    simp [Nat.mul_comm]
  have hNeighbours (z : LatticeSite d) :
      (∑ i : Fin (d : ℕ), (z i).natAbs) = 1 ↔ z ∈ neighbours := by
    constructor
    · intro hnorm
      have hexists : ∃ i, z i ≠ 0 := by
        by_contra h
        have hzero (i : Fin (d : ℕ)) : z i = 0 := by
          by_contra hi
          exact h ⟨i, hi⟩
        simp [hzero] at hnorm
      obtain ⟨i, hi⟩ := hexists
      have hle : (z i).natAbs ≤ 1 := by
        calc
          (z i).natAbs ≤ ∑ j : Fin (d : ℕ), (z j).natAbs :=
            Finset.single_le_sum (f := fun k : Fin (d : ℕ) => (z k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          _ = 1 := hnorm
      have hpos : 0 < (z i).natAbs := Int.natAbs_pos.2 hi
      have hone : (z i).natAbs = 1 := by omega
      have hother (j : Fin (d : ℕ)) (hji : j ≠ i) : z j = 0 := by
        have herase := Finset.sum_erase_add Finset.univ
          (fun k : Fin (d : ℕ) => (z k).natAbs) (Finset.mem_univ i)
        have hsum : ∑ k ∈ Finset.univ.erase i, (z k).natAbs = 0 := by omega
        have hjle : (z j).natAbs ≤ ∑ k ∈ Finset.univ.erase i, (z k).natAbs :=
          Finset.single_le_sum (f := fun k : Fin (d : ℕ) => (z k).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
        exact Int.natAbs_eq_zero.1 (by omega)
      have hsign : z i = 1 ∨ z i = -1 :=
        (Int.natAbs_eq_natAbs_iff (a := z i) (b := 1)).1 hone
      rcases hsign with hpositive | hnegative
      · refine Finset.mem_image.2 ⟨(i, true), Finset.mem_univ _, ?_⟩
        funext j
        by_cases hji : j = i
        · subst j; simp [step, hpositive]
        · simp [step, hji, hother j hji]
      · refine Finset.mem_image.2 ⟨(i, false), Finset.mem_univ _, ?_⟩
        funext j
        by_cases hji : j = i
        · subst j; simp [step, hnegative]
        · simp [step, hji, hother j hji]
    · intro hz
      obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.1 hz
      cases b <;> simp [step, apply_ite]
  refine PMF.ofFinset
    (fun z : LatticeSite d => if (∑ i : Fin (d : ℕ), (z i).natAbs) = 1 then
      ((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹ else 0)
    neighbours ?_ ?_
  · calc
      (∑ z ∈ neighbours, if (∑ i : Fin (d : ℕ), (z i).natAbs) = 1 then
          ((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹ else 0) =
          ∑ _z ∈ neighbours, ((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹ := by
            apply Finset.sum_congr rfl
            intro z hz
            rw [ite_eq_left ((hNeighbours z).2 hz)]
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hCard]
        exact ENNReal.mul_inv_cancel
          (by
            rw [Nat.cast_ne_zero]
            exact Nat.mul_ne_zero (by decide) (Nat.ne_of_gt d.property))
          (ENNReal.natCast_ne_top _)
  · intro z hz
    rw [ite_eq_right (fun h => hz ((hNeighbours z).1 h))]

end
end DirectedPolymer
