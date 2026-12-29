module

public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.GibbsOverlap
public section

theorem visit_normalization : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ k : Set.Icc m N,
    Summable (fun y : LatticeSite d =>
      polymerVisitProbability p w m N hmN x hFinite k y) ∧
    (∑' y : LatticeSite d,
      polymerVisitProbability p w m N hmN x hFinite k y) = 1 ∧
    ∀ y : LatticeSite d,
      0 ≤ polymerVisitProbability p w m N hmN x hFinite k y ∧
      polymerVisitProbability p w m N hmN x hFinite k y ≤ 1
) := by
  intro d p w m N hmN x hFinite k
  exact ⟨pmf_real_summable _, pmf_real_sum _, fun y => pmf_real_bounds _ y⟩

theorem overlap_bounds : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
    (∀ s : PathIncrements d (N - m),
      0 ≤ conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s ∧
      conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s ≤ 1) ∧
    0 ≤ expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN ∧
    expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN ≤ 1
) := by
  intro d p w m N hmN x hFinite a b hma hab hbN
  have hc : 0 < ((Finset.Icc a b).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_Icc.mpr hab))
  have hv := visit_normalization p w m N hmN x hFinite
  constructor
  · intro s
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hc.le
    · apply (div_le_one hc).2
      calc
        _ ≤ ∑ _ : ↥(Finset.Icc a b), (1 : ℝ) :=
          Finset.sum_le_sum (fun k _ => (hv _).2.2 _ |>.2)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul, mul_one]
  · constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => sq_nonneg _) hc.le
    · apply (div_le_one hc).2
      calc
        _ ≤ ∑ _ : ↥(Finset.Icc a b), (1 : ℝ) :=
          Finset.sum_le_sum (fun k _ => (pmf_square_sum_bounds _).2)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul, mul_one]

end
end DirectedPolymer.Internal.GibbsOverlap
