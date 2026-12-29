module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultB2
public import DirectedPolymer.RecurrentCollisions.Providers.Support.LapMono
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ) (b : ℝ) (_hb : 0 ≤ b),
  let G := truncatedCollisionGreenFunction p n 0 0
  let H := referenceWalkCollisionLocalTimeLaplaceTransform p
  G ≤ (n : ℝ≥0∞) ∧ Antitone (fun k : ℕ => H k b) ∧
  H n b ≤ 1 / (1 + (1 - Real.exp (-b)) * G.toReal)
) := by
  intro d p n b hb G H
  have ha := laplace_antitone p b hb
  have hG : G ≤ (n : ℝ≥0∞) := by
    dsimp [G]
    rw [G_eq]
    exact (Finset.sum_le_sum (fun j _ => collision_one p (j+1))).trans (by simp)
  refine ⟨hG,ha,?_⟩
  have hu : 0 ≤ 1 - Real.exp (-b) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))
  have hm : G.toReal * H n b ≤ ∑ j ∈ Finset.range n,
      (referenceWalkCollisionProbability p (j+1)).toReal * H (n-(j+1)) b := by
    dsimp only [G]
    rw [G_eq, ENNReal.toReal_sum (fun i _ => ne_top_of_le_ne_top ENNReal.one_ne_top
      (collision_one p _)), Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (ha (Nat.sub_le _ _)) ENNReal.toReal_nonneg
  have h := mul_le_mul_of_nonneg_left hm hu
  have eq := (B2 p n b).2.2.2.2
  change 1 - H n b = _ at eq
  rw [← eq] at h
  have : 0 ≤ G.toReal := ENNReal.toReal_nonneg
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [h]

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
