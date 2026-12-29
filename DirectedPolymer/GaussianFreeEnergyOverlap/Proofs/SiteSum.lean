module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Visits
import Mathlib.Tactic

/-! Regroup an absolutely summable energy contribution by the site visited
at one time. Tannery's theorem handles increasing finite sets of sites. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
public section

theorem site_sum {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d) (n : ℕ)
    (t : ℝ) (z : ℕ+ × LatticeSite d → ℝ) (i : Fin (n - 0))
    (b : PathIncrements d (n-0) → ℝ) (D : ℝ) (hs : HasSum b D)
    (h : ∀ a, ‖prob p x n t z a * z (clock n i, posAt x n i a)‖ ≤ b a) :
    (∀ S : Finset (LatticeSite d), ‖∑ y ∈ S, z (clock n i,y) * visit p x n t i y z‖ ≤ D) ∧
    HasSum (fun y => z (clock n i,y) * visit p x n t i y z)
      (∑' a, prob p x n t z a * z (clock n i, posAt x n i a)) := by
  let f := fun a => prob p x n t z a * z (clock n i, posAt x n i a)
  let g := fun (S : Finset (LatticeSite d)) a => if posAt x n i a ∈ S then f a else 0
  let w := fun y a => if y = posAt x n i a then f a else 0
  have hb (a) : 0 ≤ b a := (norm_nonneg _).trans (h a)
  have hw (y) : Summable (w y) := by
    apply hs.summable.of_norm_bounded
    intro a
    dsimp only [w]
    split
    · exact h a
    · rw [norm_zero]
      exact hb a
  have hwv (y) : z (clock n i,y) * visit p x n t i y z = ∑' a, w y a := by
    rw [visit, ← tsum_mul_left]
    apply tsum_congr
    intro a
    by_cases hy : y = posAt x n i a
    · rw [hy]
      simp [w, f, mul_comm]
    · simp only [w, ite_eq_right hy, mul_zero]
  have he (S : Finset (LatticeSite d)) :
      (∑ y ∈ S, z (clock n i,y) * visit p x n t i y z) = ∑' a, g S a := by
    simp_rw [hwv]
    rw [← Summable.tsum_finsetSum (s := S) (f := w) (fun y _ => hw y)]
    apply tsum_congr
    intro a
    exact Finset.sum_ite_eq' S (posAt x n i a) (fun _ => f a)
  have hg (S : Finset (LatticeSite d)) (a) : ‖g S a‖ ≤ b a := by
    dsimp only [g]
    split
    · exact h a
    · rw [norm_zero]
      exact hb a
  constructor
  · intro S
    rw [he S]
    exact (hs.summable.of_norm_bounded (hg S)).hasSum.norm_le_of_bounded hs (hg S)
  · have hlim (a) : Tendsto (fun S => g S a) atTop (𝓝 (f a)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ({posAt x n i a} : Finset _)] with S hS
      exact (ite_eq_left (show posAt x n i a ∈ S from hS (Finset.mem_singleton_self _))).symm
    have hl := tendsto_tsum_of_dominated_convergence (f := g) (g := f) hs.summable hlim
      (Eventually.of_forall hg)
    exact hl.congr' (Eventually.of_forall fun S => (he S).symm)

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
