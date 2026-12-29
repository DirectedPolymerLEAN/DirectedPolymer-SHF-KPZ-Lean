module
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Adapted from the private Path Overlap Lean project, StrongDisorderThreshold/
ShortBlockUnion.lean. Li, Sun, Wei and Zhang, Appendix A, lines 2544–2603.
Only the finite-union estimate is independent of the polymer model. -/
open Set

theorem exists_measure_ge_div_card_of_finite_union
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) (A : ι → Set Ω) (a : ℝ)
    (h : ENNReal.ofReal a ≤ P (⋃ i, A i)) :
    ∃ i, ENNReal.ofReal (a / (Fintype.card ι : ℝ)) ≤ P (A i) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun j => P (A j)) Finset.univ_nonempty
  have hsum : (∑ j, P (A j)) ≤ (Fintype.card ι : ℝ≥0∞) * P (A i) := by
    simpa only [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (fun j => P (A j))
        (P (A i)) hi
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨i, ?_⟩
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast]
  apply (ENNReal.div_le_iff' (y := (Fintype.card ι : ℝ≥0∞))
    (by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos))
    (ENNReal.natCast_ne_top (Fintype.card ι))).2
  exact h.trans ((measure_iUnion_fintype_le P A).trans hsum)

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
