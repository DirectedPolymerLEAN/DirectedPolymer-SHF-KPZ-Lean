module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.GreenPaths
import Mathlib.Tactic
public import DirectedPolymer.StrongDisorderGap.TruncatedCollisionGreenFunction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/-- Keep two powers of the discarded normalization per step in a collision.
Enlarging the finite set increases the rescaled sum, even if it decreases
the Green function of the conditional walk. -/
theorem green_above {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {d : ℕ+}
    {p : PMF (LatticeSite d)} {a : ι → ℝ≥0∞} {q : ι → PMF (LatticeSite d)}
    (ha : Monotone a ∧ iSup a = 1)
    (hq : ∀ z, Monotone (fun i => a i * q i z) ∧ (⨆ i, a i * q i z) = p z)
    (n : ℕ) {b : ℝ≥0∞} (hb : b < truncatedCollisionGreenFunction p n 0 0) :
    ∃ i, ∀ k, i ≤ k → b ≤ truncatedCollisionGreenFunction (q k) n 0 0 := by
  let c (r : PMF (LatticeSite d)) := referenceWalkCollisionProbabilityFromSites r 0 0
  let F (j : ℕ) (i : ι) := (a i ^ j * a i ^ j) * c (q i) j
  have step (j : ℕ) : Monotone (F j) ∧ iSup (F j) = c p j := by
    let t (i : ι) := referenceWalkTransitionProbability (q i) 0 j (Nat.zero_le _) 0
    have hx (z : LatticeSite d) := green_transition hq j 0 z
    have h := green_tsum (fun z => green_mul (hx z) (hx z))
    have he (i : ι) : (∑' z, (a i ^ j * t i z) * (a i ^ j * t i z)) = F j i := by
      unfold F c referenceWalkCollisionProbabilityFromSites
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun z => mul_mul_mul_comm _ _ _ _
    rw [← funext he]
    exact h
  have sums := green_sum (Finset.range n) (fun j => step (j+1))
  change b < ∑ j ∈ Finset.range n, c p (j+1) at hb
  rw [← sums.2] at hb
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp hb
  refine ⟨i, fun k hik => hi.le.trans ((sums.1 hik).trans ?_)⟩
  apply Finset.sum_le_sum
  intro j _
  have hk := pow_le_one' ((le_iSup a k).trans_eq ha.2) (j+1)
  exact (mul_le_mul' (mul_le_mul' hk hk) le_rfl).trans_eq (by rw [one_mul, one_mul])

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
