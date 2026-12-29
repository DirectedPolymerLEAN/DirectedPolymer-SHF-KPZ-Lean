module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

variable {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})

/-- Disintegrate a nonnegative terminal weight according to the final site. -/
lemma terminalSum (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (F : LatticeSite d → ℝ≥0∞) :
    (∑' a, unnormalizedPolymerWeight p w m n hmn x a *
        F (pathPosition m n x a ⟨n, hmn, le_rfl⟩)) =
      ∑' z, pointToPointPartitionFunction p w m n hmn x z * F z := by
  exact tsum_group_endpoint (unnormalizedPolymerWeight p w m n hmn x)
    (fun a => pathPosition m n x a ⟨n, hmn, le_rfl⟩) F

private lemma incrementRestriction (m A B : ℕ) (x : LatticeSite d)
    (F : LatticeSite d → ℝ≥0∞) (a : PathIncrements d A) (h : A ≤ A+B) :
    (∑' c : PathIncrements d (A+B),
      if (fun i => c (Fin.castLE h i)) = a then
        incrementPolymerWeight p w m x c * F (x + ∑ i, c i) else 0) =
      incrementPolymerWeight p w m x a *
        ∑' b : PathIncrements d B, incrementPolymerWeight p w (m+A) (x + ∑ i, a i) b *
          F ((x + ∑ i, a i) + ∑ j, b j) := by
  rw [tsum_increment_append]
  have first (u : PathIncrements d A) (b : PathIncrements d B) :
      (fun i => Fin.append u b (Fin.castLE h i)) = u :=
    funext fun i => Fin.append_left u b i
  simp_rw [first]
  rw [tsum_eq_single a]
  · simp only [ite_true, incrementPolymerWeight_append, incrementEndpoint_append, mul_assoc,
      ENNReal.tsum_mul_left]
  · intro u hu
    simp [hu]

/-- Restrict the path to its prescribed initial increments, keeping any continuation
weight at the terminal site. No positivity or finiteness of the continuation is used. -/
lemma restrictionSum (m n N : ℕ) (hmn : m ≤ n) (hnN : n ≤ N) (x : LatticeSite d)
    (F : LatticeSite d → ℝ≥0∞) (a : PathIncrements d (n-m)) :
    (∑' c : PathIncrements d (N-m),
      if (fun i => c (Fin.castLE (Nat.sub_le_sub_right hnN m) i)) = a then
        unnormalizedPolymerWeight p w m N (hmn.trans hnN) x c *
          F (pathPosition m N x c ⟨N, hmn.trans hnN, le_rfl⟩) else 0) =
      unnormalizedPolymerWeight p w m n hmn x a *
        ∑' z, pointToPointPartitionFunction p w n N hnN
          (pathPosition m n x a ⟨n, hmn, le_rfl⟩) z * F z := by
  rw [← terminalSum]
  simp only [pathPosition_endpoint m N (hmn.trans hnN), pathPosition_endpoint m n hmn,
    pathPosition_endpoint n N hnN, unnormalizedPolymerWeight_eq_incrementPolymerWeight]
  have hL : N-m = (n-m) + (N-n) := by omega
  have hm : m + (n-m) = n := by omega
  have expand (L : ℕ) (eq : L = (n-m) + (N-n)) (h : n-m ≤ L) :
      (∑' c : PathIncrements d L,
        if (fun i => c (Fin.castLE h i)) = a then
          incrementPolymerWeight p w m x c * F (x + ∑ i, c i) else 0) =
        incrementPolymerWeight p w m x a *
          ∑' b : PathIncrements d (N-n), incrementPolymerWeight p w n (x + ∑ i, a i) b *
            F ((x + ∑ i, a i) + ∑ j, b j) := by
    subst L
    simpa only [hm] using incrementRestriction p w m (n-m) (N-n) x F a h
  exact expand _ hL (Nat.sub_le_sub_right hnN m)

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
