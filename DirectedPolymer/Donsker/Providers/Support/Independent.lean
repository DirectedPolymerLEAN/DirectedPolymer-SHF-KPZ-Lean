module

public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance

public import DirectedPolymer.Donsker.ReferenceWalkCovariance
public import DirectedPolymer.Donsker.IsBrownianMotionLaw
public import DirectedPolymer.Donsker.Providers.Support.Mesh
public import DirectedPolymer.Frozen.TiltedBlocksAndDisorder.DisjointCoordinateSets
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u v w
namespace DirectedPolymer.Internal.Donsker.Proofs
public section

open DirectedPolymer.Internal.Donsker.WalkLimits
open DirectedPolymer.Internal.Donsker.Scalar
open scoped Real
noncomputable section
variable {d : ℕ+}
theorem mesh_coord (p : PMF (LatticeSite d)) (s t : Time) (hst : s ≤ t)
    (n : ℕ) (b : Path d) (i : Coord d) :
    (path p n b (mesh n t) - path p n b (mesh n s)) i =
    (√n)⁻¹ * ∑ k ∈ Finset.Ico ⌊(n : ℝ)*s.val⌋₊ ⌊(n : ℝ)*t.val⌋₊, step p i k b := by
  have he := mesh_proj_diff p (Pi.single i 1) s t hst n b
  rw [bsum_eq_sub _ _ hst] at he
  rw [Finset.sum_Ico_eq_sub (fun k => step p i k b) (Nat.floor_mono (mul_le_mul_of_nonneg_left (show s.val ≤ t.val from hst) (Nat.cast_nonneg n)))]
  simpa [proj, X, projectStep, step, Pi.single_apply, ite_mul] using he

theorem indep_mesh (p : PMF (LatticeSite d)) (N : ℕ) {k : ℕ} (t : Fin (k+1) → Time)
    (ht : Monotone t) :
    iIndepFun (fun (i : Fin k) (b : Path d) =>
      path p N b (mesh N (t i.succ)) - path p N b (mesh N (t i.castSucc))) (Walk p) := by
  let a (j : Fin (k+1)) := ⌊(N : ℝ) * (t j).val⌋₊
  have ha : Monotone a := fun _ _ hij => Nat.floor_mono
    (mul_le_mul_of_nonneg_left (ht hij) (Nat.cast_nonneg _))
  let S (i : Fin k) := Finset.Ico (a i.castSucc) (a i.succ)
  have hs (i j : Fin k) (hij : i < j) : Disjoint (↑(S i) : Set ℕ) ↑(S j) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hh := ha (show i.succ ≤ j.castSucc from (show i.val + 1 ≤ j.val from hij))
    exact (not_lt_of_ge (hh.trans (Finset.mem_Ico.mp hy).1)) (Finset.mem_Ico.mp hx).2
  have hd : Pairwise (fun i j => Disjoint (↑(S i) : Set ℕ) ↑(S j)) := by
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (hs i j) (fun h => (hs j i h).symm)
  let f (i : Fin k) (z : ↥(S i) → LatticeSite d) (j : Coord d) :=
    (√N)⁻¹ * ∑ r ∈ (S i).attach, ((z r j : ℝ) - mean p j)
  have e : (fun (i : Fin k) (b : Path d) =>
      path p N b (mesh N (t i.succ)) - path p N b (mesh N (t i.castSucc))) =
      fun i => f i ∘ (fun (b : Path d) (r : ↥(S i)) => b r) := by
    funext i b j
    rw [mesh_coord p _ _ (ht (Fin.castSucc_le_succ i))]
    dsimp only [Function.comp_apply, f]
    rw [Finset.sum_attach (S i) (fun r => (b r j : ℝ) - mean p j)]
    rfl
  rw [e]
  exact (iIndepFun_of_disjoint_coordinate_sets (Walk p) _ (increments p)
    (fun _ => (measurable_pi_apply _).aemeasurable) _ hd).comp f
      (fun _ => measurable_of_countable _)
end

end
end DirectedPolymer.Internal.Donsker.Proofs
