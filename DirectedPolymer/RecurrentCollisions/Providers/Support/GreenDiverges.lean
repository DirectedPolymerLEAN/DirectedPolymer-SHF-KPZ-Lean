module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

lemma green_diverges {d : ℕ+} (p : PMF (LatticeSite d))
    (hG : referenceWalkCollisionGreenFunction p = ∞) :
    Tendsto (fun n => 1 + (truncatedCollisionGreenFunction p n 0 0).toReal) atTop atTop := by
  let G := fun n => truncatedCollisionGreenFunction p n 0 0
  have hm : Monotone G := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  have hs : ⨆ n, G n = ∞ :=
    (truncatedCollisionGreenFunction_identities p 0 0 0).2.2.2.2.trans hG
  have hf (n) : G n ≠ ∞ := by
    have he := (truncatedCollisionGreenFunction_identities p n 0 0).2.1
    have hle : G n ≤ (n : ℝ≥0∞) := he ▸
      ENNReal.le_tsum (f := fun z => truncatedCollisionGreenFunction p n 0 z) 0
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle
  apply tendsto_atTop.2
  intro t
  have h : ENNReal.ofReal t < ⨆ n, G n := hs.symm ▸ ENNReal.ofReal_lt_top
  obtain ⟨k,hk⟩ := lt_iSup_iff.mp h
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (ENNReal.ofReal_le_iff_le_toReal (hf n) |>.mp (hk.le.trans (hm hn))).trans
    (le_add_of_nonneg_left zero_le_one)

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
