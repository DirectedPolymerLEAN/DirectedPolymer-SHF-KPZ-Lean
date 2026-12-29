module

public import DirectedPolymer.CoarseGraining.Proofs.OneBlock
public import DirectedPolymer.ReferenceWalk.CoarseLatticeCell
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CoarseGraining.Proofs
public section

theorem truncated_cost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : Ω → ℝ) (s C : ℝ) (hC : 0 < C)
    (hg : (∫⁻ η, ENNReal.ofReal (g η) ^ s ∂P) ≤ ENNReal.ofReal C) :
    (∫⁻ η, ENNReal.ofReal (min (g η) 1) ^ s ∂P) ≤ ENNReal.ofReal (C+1) := by
  calc
    _ ≤ ∫⁻ η, ENNReal.ofReal (g η) ^ s + 1 ∂P := by
      apply lintegral_mono
      intro η
      dsimp only
      rcases le_total (g η) 1 with h | h
      · rw [min_eq_left h]
        exact le_self_add
      · rw [min_eq_right h, ENNReal.ofReal_one, ENNReal.one_rpow]
        exact le_add_self
    _ = (∫⁻ η, ENNReal.ofReal (g η) ^ s ∂P) + 1 := by
      rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add hC.le zero_le_one, ENNReal.ofReal_one]
      exact add_le_add hg le_rfl

theorem cell_coordinates {d : ℕ+} (l : ℕ+) (x i : LatticeSite d) :
    (fun b => x b / (l.val : ℤ)) = i ↔ x ∈ coarseLatticeCell l i := by
  have hl : (0 : ℤ) < l.val := by exact_mod_cast l.pos
  constructor
  · rintro rfl b
    constructor
    · rw [mul_comm]
      exact (Int.le_ediv_iff_mul_le hl).mp le_rfl
    · rw [mul_comm]
      exact (Int.ediv_lt_iff_lt_mul hl).mp (by dsimp only; omega)
  · intro h
    funext b
    obtain ⟨hb, hb'⟩ := h b
    rw [mul_comm] at hb hb'
    have hp := (Int.le_ediv_iff_mul_le hl).mpr hb
    have hq := (Int.ediv_lt_iff_lt_mul hl).mpr hb'
    exact le_antisymm (Int.le_of_lt_add_one hq) hp

end
end DirectedPolymer.Internal.CoarseGraining.Proofs
