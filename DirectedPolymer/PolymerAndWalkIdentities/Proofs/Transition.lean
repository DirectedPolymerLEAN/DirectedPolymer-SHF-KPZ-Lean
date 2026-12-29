module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Condition
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (s u N : ℕ) (hsu : s ≤ u) (huN : u ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v)
    (hf : partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v ≠ ∞)
    (y : LatticeSite d),
  forwardPolymerTransitionProbability p w s u N hsu huN x v hp hf y =
    pointToPointPartitionFunction p w s u hsu x y *
      partitionFunctionWithTerminalCondition p w u N huN y v /
      partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v
) := by
  intro d p w m s n hms hsn x v hp hf y
  let F := raw p w v m n (hms.trans hsn) x
  let f := pin p w m s hms x y
  let g := raw p w v s n hsn y
  let k := fun q => pathPosition m n x q ⟨s,hms,hsn⟩
  have he := rawTotal p w v m n (hms.trans hsn) x
  unfold forwardPolymerTransitionProbability
  rw [rawLaw, mapped]
  have hfg : (∑' q, if k q = y then F q else 0) = tsum f * tsum g :=
    cutSum (cut d m s n hms hsn) _ f g (rawCut p w v m s n hms hsn x y)
  rw [hfg, he]
  unfold g
  rw [rawTotal]
  rfl

lemma transition_one_step {d : ℕ+} (p : PMF (LatticeSite d))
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

theorem B4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (s N : ℕ) (hs : s + 1 ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w s N (Nat.le_of_succ_le hs) x v)
    (hf : partitionFunctionWithTerminalCondition p w s N (Nat.le_of_succ_le hs) x v ≠ ∞)
    (y : LatticeSite d),
  forwardPolymerTransitionProbability p w s (s+1) N (Nat.le_succ s) hs x v hp hf y =
    p (y - x) * ENNReal.ofReal (w (⟨s+1, Nat.succ_pos s⟩, y)).val *
      partitionFunctionWithTerminalCondition p w (s+1) N hs y v /
      partitionFunctionWithTerminalCondition p w s N (Nat.le_of_succ_le hs) x v
) := by
  intro d p w s n hs x v hp hf y
  rw [B3,transition_one_step]

theorem B5 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m s : ℕ) (hms : m ≤ s) (x z : LatticeSite d)
    (hp : 0 < pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z)
    (hf : pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z ≠ ∞)
    (y : LatticeSite d),
  backwardPolymerTransitionProbability p w m s (s+1) hms (Nat.le_succ s) x z hp hf y =
    pointToPointPartitionFunction p w m s hms x y * p (z - y) *
      ENNReal.ofReal (w (⟨s+1, Nat.succ_pos s⟩, z)).val /
      pointToPointPartitionFunction p w m (s+1) (hms.trans (Nat.le_succ s)) x z
) := by
  intro d p w m s hms x z hp hf y
  unfold backwardPolymerTransitionProbability
  rw [pointToPointPolymerMeasure_position p w m (s+1) _ x z hp hf s hms (Nat.le_succ s) y,transition_one_step,mul_assoc]

theorem throughSite (a b c d : ℝ≥0∞) (hf : a * b ≠ ∞) (hc : c ≤ b) :
    (if _ : 0 < b ∧ b ≠ ∞ then a*b/d * (c/b) else 0) = a*c/d := by
  split
  next h =>
    rw [div_eq_mul_inv, mul_right_comm, mul_assoc a b, ENNReal.mul_div_cancel h.1.ne' h.2,
      div_eq_mul_inv]
  next h =>
    by_cases hb : b = 0
    · have hz := nonpos_iff_eq_zero.mp (hc.trans hb.le)
      rw [hz, mul_zero, ENNReal.zero_div]
    · have ht : b = ∞ := Classical.byContradiction fun hne => h ⟨pos_iff_ne_zero.mpr hb,hne⟩
      have ha : a = 0 := Classical.byContradiction fun ha => hf (ENNReal.mul_eq_top.mpr (.inl ⟨ha,ht⟩))
      rw [ha, zero_mul, ENNReal.zero_div]

theorem concatTerminal {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (s t n : ℕ) (hst : s ≤ t) (htn : t ≤ n)
    (x : LatticeSite d) (v : Option (LatticeSite d)) :
    partitionFunctionWithTerminalCondition p w s n (hst.trans htn) x v =
      ∑' y, pointToPointPartitionFunction p w s t hst x y *
        partitionFunctionWithTerminalCondition p w t n htn y v := by
  cases v with
  | none => exact concatenate_pointToPlane p w s t n hst htn x
  | some z => exact concatenate_pointToPoint p w s t n hst htn x z

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
