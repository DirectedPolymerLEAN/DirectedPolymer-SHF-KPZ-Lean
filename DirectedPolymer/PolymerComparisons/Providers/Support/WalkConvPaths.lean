module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

section
variable {d : ℕ+} (p q : PMF (LatticeSite d))

/-- Marginalize the added increment, retaining the order of the two walks. -/
lemma walk_convolution_step (z : LatticeSite d) :
    (p.bind (fun x => q.map (fun y => x + y))) z =
      ∑' y, q y * p (z - y) := by
  rw [PMF.bind_apply]
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro y
  have h (x : LatticeSite d) : z = x + y ↔ x = z - y :=
    eq_comm.trans eq_sub_iff_add_eq.symm
  simp_rw [h, mul_ite, mul_zero]
  rw [tsum_ite_eq, mul_comm]

/-- Expand the product of one-step convolution sums over paths.
This is the finite-coordinate induction of `referencePathProbability_total`,
with a different nonnegative function in each coordinate. -/
lemma walk_convolution_product (n : ℕ) (f : Fin n → LatticeSite d → ℝ≥0∞) :
    (∏ j, ∑' y, f j y) = ∑' b : PathIncrements d n, ∏ j, f j (b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => LatticeSite d)).tsum_eq,
      ENNReal.tsum_prod', Fin.prod_univ_succ, ih (fun j => f j.succ)]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

lemma walk_convolution_path {n : ℕ} (z : PathIncrements d n) :
    referencePathProbability (p.bind (fun x => q.map (fun y => x + y))) z =
      ∑' b, referencePathProbability q b * referencePathProbability p (z - b) := by
  unfold referencePathProbability
  simp_rw [walk_convolution_step, walk_convolution_product n (fun j y => q y * p (z j - y)),
    Finset.prod_mul_distrib, Pi.sub_apply]

/-- The convolution walk is the pointwise sum of independent increment sequences. -/
lemma walk_convolution_average {n : ℕ} (F : PathIncrements d n → ℝ≥0∞) :
    (∑' z, referencePathProbability (p.bind (fun x => q.map (fun y => x + y))) z * F z) =
      ∑' b, referencePathProbability q b * ∑' a, referencePathProbability p a * F (a + b) := by
  simp_rw [walk_convolution_path, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro b
  rw [← (Equiv.addRight b).tsum_eq, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  change referencePathProbability q b * referencePathProbability p (a + b - b) * F (a + b) = _
  rw [add_sub_cancel_right, mul_assoc]
end

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
