module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Transition
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

theorem B6 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (s u N : ℕ) (hsu : s ≤ u) (huN : u ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v)
    (hf : partitionFunctionWithTerminalCondition p w s N (hsu.trans huN) x v ≠ ∞)
    (t : ℕ) (hst : s ≤ t) (htu : t ≤ u) (z : LatticeSite d),
  forwardPolymerTransitionProbability p w s u N hsu huN x v hp hf z =
    ∑' y : LatticeSite d,
      if h : 0 < partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v ∧
             partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v ≠ ∞ then
        forwardPolymerTransitionProbability p w s t N hst (htu.trans huN) x v hp hf y *
        forwardPolymerTransitionProbability p w t u N htu huN y v h.1 h.2 z
      else 0
) := by
  intro d p w s u N hsu huN x v hp hf t hst htu z
  rw [B3, concatenate_pointToPoint p w s t u hst htu x z,
    ← ENNReal.tsum_mul_right, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro y
  have hfin : pointToPointPartitionFunction p w s t hst x y *
        partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v ≠ ∞ := by
    apply ne_top_of_le_ne_top hf
    rw [concatTerminal p w s t N hst (htu.trans huN)]
    exact ENNReal.le_tsum (f := fun y =>
      pointToPointPartitionFunction p w s t hst x y * partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v) y
  have hle : pointToPointPartitionFunction p w t u htu y z *
      partitionFunctionWithTerminalCondition p w u N huN z v ≤
      partitionFunctionWithTerminalCondition p w t N (htu.trans huN) y v := by
    rw [concatTerminal p w t u N htu huN]
    exact ENNReal.le_tsum (f := fun z =>
      pointToPointPartitionFunction p w t u htu y z * partitionFunctionWithTerminalCondition p w u N huN z v) z
  have e := throughSite _ _ _ (partitionFunctionWithTerminalCondition p w s N
    (hsu.trans huN) x v) hfin hle
  rw [← div_eq_mul_inv,mul_assoc,← e]
  split
  · rw [B3,B3]
  · rfl

theorem B7 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (x z : LatticeSite d)
    (hp : 0 < pointToPointPartitionFunction p w m u (hms.trans hsu) x z)
    (hf : pointToPointPartitionFunction p w m u (hms.trans hsu) x z ≠ ∞)
    (t : ℕ) (hst : s ≤ t) (htu : t ≤ u) (a : LatticeSite d),
  backwardPolymerTransitionProbability p w m s u hms hsu x z hp hf a =
    ∑' y : LatticeSite d,
      if h : 0 < pointToPointPartitionFunction p w m t (hms.trans hst) x y ∧
             pointToPointPartitionFunction p w m t (hms.trans hst) x y ≠ ∞ then
        backwardPolymerTransitionProbability p w m t u (hms.trans hst) htu x z hp hf y *
        backwardPolymerTransitionProbability p w m s t hms hst x y h.1 h.2 a
      else 0
) := by
  intro d p w m s u hms hsu x z hp hf t hst htu a
  have ratio (i j : ℕ) (him : m ≤ i) (hij : i ≤ j) (y b : LatticeSite d)
      (h : 0 < pointToPointPartitionFunction p w m j (him.trans hij) x y)
      (g : pointToPointPartitionFunction p w m j (him.trans hij) x y ≠ ∞) :
      backwardPolymerTransitionProbability p w m i j him hij x y h g b =
        pointToPointPartitionFunction p w m i him x b *
          pointToPointPartitionFunction p w i j hij b y /
          pointToPointPartitionFunction p w m j (him.trans hij) x y :=
    pointToPointPolymerMeasure_position p w m j (him.trans hij) x y h g i him hij b
  rw [ratio, concatenate_pointToPoint p w s t u hst htu a z,
    ← ENNReal.tsum_mul_left, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro y
  have hfin : pointToPointPartitionFunction p w t u htu y z *
      pointToPointPartitionFunction p w m t (hms.trans hst) x y ≠ ∞ := by
    rw [mul_comm]
    apply ne_top_of_le_ne_top hf
    rw [concatenate_pointToPoint p w m t u (hms.trans hst) htu]
    exact ENNReal.le_tsum (f := fun y =>
      pointToPointPartitionFunction p w m t (hms.trans hst) x y * pointToPointPartitionFunction p w t u htu y z) y
  have hle : pointToPointPartitionFunction p w m s hms x a *
      pointToPointPartitionFunction p w s t hst a y ≤
      pointToPointPartitionFunction p w m t (hms.trans hst) x y := by
    rw [concatenate_pointToPoint p w m s t hms hst]
    exact ENNReal.le_tsum (f := fun a =>
      pointToPointPartitionFunction p w m s hms x a * pointToPointPartitionFunction p w s t hst a y) a
  have e := throughSite _ _ _ (pointToPointPartitionFunction p w m u
    (hms.trans hsu) x z) hfin hle
  rw [← div_eq_mul_inv,← mul_assoc,mul_comm (_ * _),← e]
  split
  · rw [ratio, ratio, mul_comm (pointToPointPartitionFunction p w t u htu y z)]
  · rfl

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
