module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.SiteGibbs
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

open DirectedPolymer.Internal.GibbsOverlap

theorem A6 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (a b : ℕ) (hma : m < a) (hab : a ≤ b) (hbN : b ≤ N),
  let μ := polymerMeasureWithTerminalCondition p (gibbsFactor β ω) m N hmN x v hp hf
  let time := fun k : ↥(Finset.Icc a b) =>
    (⟨k.val, lt_of_le_of_lt (Nat.zero_le m)
      (hma.trans_le (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+)
  let partialDerivative := fun (k : ↥(Finset.Icc a b)) (y : LatticeSite d) =>
    deriv (fun r : ℝ => Real.log
      (partitionFunctionWithTerminalCondition p
        (gibbsFactor β (Function.update ω (time k, y) r)) m N hmN x v).toReal)
      (ω (time k, y))
  (∀ k, Summable (fun y => (partialDerivative k y) ^ 2)) ∧
  (∑ k : ↥(Finset.Icc a b), ∑' y : LatticeSite d, (partialDerivative k y) ^ 2) =
    β ^ 2 * ∑ k : ↥(Finset.Icc a b), ∑' y : LatticeSite d,
      ((PMF.map (fun z => pathPosition m N x z
        ⟨k.val, hma.le.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hbN⟩) μ y).toReal) ^ 2
) := by
  intro d p β ω m N hmN x v hp hf a b hma hab hbN μ time partialDerivative
  let g (k : ↥(Finset.Icc a b)) := fun z : PathIncrements d (N-m) =>
    pathPosition m N x z ⟨k.val, hma.le.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hbN⟩
  have hd (k : ↥(Finset.Icc a b)) (y : LatticeSite d) :
      (partialDerivative k y) ^ 2 = β ^ 2 * (((μ.map (g k)) y).toReal) ^ 2 := by
    have e := A4 p β ω m N hmN x v hp hf (time k)
      (hma.trans_le (Finset.mem_Icc.mp k.property).1)
      ((Finset.mem_Icc.mp k.property).2.trans hbN) y
    have eq : (∑' z, if g k z = y then (μ z).toReal else 0) =
        ((μ.map (g k)) y).toReal := by
      rw [← map_real_indicator]
      exact tsum_congr fun z => by simp [mul_ite, eq_comm]
    have he : partialDerivative k y =
        β * (∑' z, if g k z = y then (μ z).toReal else 0) := e.deriv
    rw [he, eq, mul_pow]
  constructor
  · intro k
    simp_rw [hd]
    exact (pmf_square_summable (μ.map (g k))).mul_left _
  · simp_rw [hd, tsum_mul_left]
    rw [← Finset.mul_sum]

theorem A7 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hf : pointToPlanePartitionFunction p (gibbsFactor β ω) m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m < a) (hab : a ≤ b) (hbN : b ≤ N),
  let time := fun k : ↥(Finset.Icc a b) =>
    (⟨k.val, lt_of_le_of_lt (Nat.zero_le m)
      (hma.trans_le (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+)
  (∑ k : ↥(Finset.Icc a b), ∑' y : LatticeSite d,
    (deriv (fun r : ℝ => Real.log
      (pointToPlanePartitionFunction p
        (gibbsFactor β (Function.update ω (time k, y) r)) m N hmN x).toReal)
      (ω (time k, y))) ^ 2) =
    β ^ 2 * ((Finset.Icc a b).card : ℝ) *
      expectedIntervalOverlap p (gibbsFactor β ω) m N hmN x hf a b hma.le hab hbN
) := by
  intro d p β ω m N hmN x hf a b hma hab hbN time
  have h := (A6 p β ω m N hmN x none
    (pointToPlanePartitionFunction_pos p (gibbsFactor β ω) m N hmN x) hf
    a b hma hab hbN).2
  have hn : ((Finset.Icc a b).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hab)).ne'
  refine h.trans ?_
  unfold expectedIntervalOverlap
  rw [mul_assoc, mul_div_cancel₀ _ hn]
  rfl

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
