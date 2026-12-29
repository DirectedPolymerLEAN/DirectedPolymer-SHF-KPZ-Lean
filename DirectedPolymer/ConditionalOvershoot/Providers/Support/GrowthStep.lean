module
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPointPartitionFunctionConcatenation
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe v w
namespace DirectedPolymer.Internal.ConditionalOvershoot.Proofs
public section

/-- Evaluate the single-step point-to-point partition function by its one
increment. Compare the point-to-plane calculation in singleStepPlane. -/
lemma growth_one_step {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (n : ℕ) (x z : LatticeSite d) :
    pointToPointPartitionFunction p w n (n+1) (Nat.le_succ n) x z =
      p (z-x) * ENNReal.ofReal (w (⟨n+1, Nat.succ_pos n⟩, z)).val := by
  rw [pointToPointPartitionFunction_eq_increment_sum, Nat.add_sub_cancel_left]
  let e : PathIncrements d 1 ≃ LatticeSite d :=
    (Equiv.funUnique (Fin 1) (LatticeSite d)).trans (Equiv.addLeft x)
  rw [tsum_eq_single (e.symm z)]
  · have h : x + e.symm z 0 = z := e.apply_symm_apply z
    rw [show z - x = e.symm z 0 by rw [sub_eq_iff_eq_add, add_comm]; exact h.symm]
    simp [incrementPolymerWeight, referencePathProbability, incrementSiteWeight,
      incrementPrefixSum, h]
  · intro a ha
    have h : x + a 0 ≠ z := fun h => ha (e.eq_symm_apply.mpr h)
    simp [h]

end
end DirectedPolymer.Internal.ConditionalOvershoot.Proofs
