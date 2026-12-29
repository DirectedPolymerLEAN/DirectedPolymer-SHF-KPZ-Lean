module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.GreenLimits
import Mathlib.Tactic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/-- Index restrictions by all finite sets, adjoining the same positive atom
to each one. The rescaled probabilities increase under inclusion. -/
theorem green_restrict {α : Type*} (p : PMF α) :
    ∃ (a : Finset α → ℝ≥0∞) (q : Finset α → PMF α),
      (∀ i, (q i).support.Finite) ∧
      (Monotone a ∧ iSup a = 1) ∧
      ∀ z, Monotone (fun i => a i * q i z) ∧ (⨆ i, a i * q i z) = p z := by
  classical
  obtain ⟨b, hb⟩ := p.support_nonempty
  let s (i : Finset α) : Set α := insert b (↑i : Set α)
  have good (i) : ∃ z ∈ s i, z ∈ p.support := ⟨b, Set.mem_insert _ _, hb⟩
  let a (i) := ∑' z, (s i).indicator p z
  let q (i) := p.filter (s i) (good i)
  have scaled (i z) : a i * q i z = (s i).indicator p z := by
    have ha : a i ≠ 0 := by simpa [a] using good i
    change a i * p.filter (s i) (good i) z = _
    rw [PMF.filter_apply, mul_left_comm, ENNReal.mul_inv_cancel ha
      (p.tsum_coe_indicator_ne_top (s i)), mul_one]
  have approx (z : α) : Monotone (fun i => (s i).indicator p z) ∧
      (⨆ i, (s i).indicator p z) = p z := by
    constructor
    · intro i j hij
      have sub : s i ⊆ s j := Set.insert_subset_insert (Finset.coe_subset.mpr hij)
      exact Set.indicator_le_indicator_of_subset sub (fun _ => bot_le) z
    · refine le_antisymm (iSup_le fun i => Set.indicator_le_self (s i) p z)
        (le_iSup_of_le ({z} : Finset α) ?_)
      rw [Set.indicator_of_mem (show z ∈ s {z} by simp [s])]
  refine ⟨a, q, ?_, ?_, ?_⟩
  · intro i
    unfold q
    rw [PMF.support_filter]
    exact ((i.finite_toSet).insert b).inter_of_left _
  · exact ⟨(green_tsum approx).1, (green_tsum approx).2.trans p.tsum_coe⟩
  · intro z
    simp_rw [scaled]
    exact approx z

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
