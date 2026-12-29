module

public import DirectedPolymer.FiniteVolume.OverlapProofs.FiniteExpectations
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.GibbsOverlap
public section

theorem conditional_expectation : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  ∀ s : PathIncrements d (N - m),
    Summable (fun t : PathIncrements d (N - m) =>
      (polymerMeasure p w m N hmN x hFinite t).toReal *
        ((∑ k : ↥(Finset.Icc a b),
          if pathPosition m N x s
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩ =
            pathPosition m N x t
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩
          then (1 : ℝ) else 0) /
            ((Finset.Icc a b).card : ℝ))) ∧
    conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s =
      ∑' t : PathIncrements d (N - m),
        (polymerMeasure p w m N hmN x hFinite t).toReal *
          ((∑ k : ↥(Finset.Icc a b),
          if pathPosition m N x s
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩ =
            pathPosition m N x t
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩
          then (1 : ℝ) else 0) /
            ((Finset.Icc a b).card : ℝ))
) := by
  intro d p w m N hmN x hFinite a b hma hab hbN s
  have h := finite_indicator_expectation (polymerMeasure p w m N hmN x hFinite)
    (fun k : ↥(Finset.Icc a b) => fun s : PathIncrements d (N - m) =>
      pathPosition m N x s
        ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hbN⟩) s ((Finset.Icc a b).card : ℝ)
  exact ⟨h.1, h.2.symm⟩

theorem mean_overlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
    Summable (fun s : PathIncrements d (N - m) =>
      (polymerMeasure p w m N hmN x hFinite s).toReal *
        conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s) ∧
    (∑' s : PathIncrements d (N - m),
      (polymerMeasure p w m N hmN x hFinite s).toReal *
        conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s) =
      expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN
) := by
  intro d p w m N hmN x hFinite a b hma hab hbN
  exact finite_visit_expectation (polymerMeasure p w m N hmN x hFinite)
    (fun k : ↥(Finset.Icc a b) => fun s : PathIncrements d (N - m) =>
      pathPosition m N x s
        ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hbN⟩) ((Finset.Icc a b).card : ℝ)

theorem two_path_overlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
    expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN =
      (∑' s : PathIncrements d (N - m),
        ∑' t : PathIncrements d (N - m),
          (polymerMeasure p w m N hmN x hFinite s).toReal *
            (polymerMeasure p w m N hmN x hFinite t).toReal *
            ((∑ k : ↥(Finset.Icc a b),
              if pathPosition m N x s
                  ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                    (Finset.mem_Icc.mp k.property).2.trans hbN⟩ =
                pathPosition m N x t
                  ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                    (Finset.mem_Icc.mp k.property).2.trans hbN⟩
              then (1 : ℝ) else 0) /
                ((Finset.Icc a b).card : ℝ)))
) := by
  intro d p w m N hmN x hFinite a b hma hab hbN
  rw [← (mean_overlap p w m N hmN x hFinite a b hma hab hbN).2]
  apply tsum_congr
  intro s
  rw [(conditional_expectation p w m N hmN x hFinite a b hma hab hbN s).2,
    ← tsum_mul_left]
  apply tsum_congr
  intro t
  ring

end
end DirectedPolymer.Internal.GibbsOverlap
