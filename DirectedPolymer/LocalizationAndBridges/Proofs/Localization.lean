module

public import DirectedPolymer.FiniteVolume.OverlapProofs.FiniteExpectations
public import DirectedPolymer.Frozen.GibbsOverlap.MeanConditionalOverlap
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt

/-! The one-time marginal argument of Chatterjee, *Proof of the path localization
conjecture for directed polymers*, Proposition 1.4, extended to countable path
laws and finite observation intervals. -/

set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer.Internal.LocalizationAndBridges.Proofs
public section

-- Apply Cauchy–Schwarz in time, then keep one site in each sum of squares.
private theorem marginal_square_bound {X ι : Type} [Fintype ι]
    (q : ι → PMF X) (v : ι → X) :
    ((∑ k, (q k (v k)).toReal) / (Fintype.card ι : ℝ)) ^ 2 ≤
      (∑ k, ∑' y : X, (q k y).toReal ^ 2) / (Fintype.card ι : ℝ) := by
  have h := sum_div_card_sq_le_sum_sq_div_card
    (s := Finset.univ) (f := fun k => (q k (v k)).toReal)
  rw [Finset.card_univ] at h
  refine h.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (Nat.cast_nonneg _))
  intro k _
  exact (GibbsOverlap.pmf_square_summable (q k)).le_tsum (v k) (fun _ _ => sq_nonneg _)

-- If every path in the support were below the mean, even one positive mass
-- would make the inequality between the two convergent sums strict.
private theorem exists_support_ge_mean {α : Type} (μ : PMF α) (r : α → ℝ) (R : ℝ)
    (h : Summable (fun s => (μ s).toReal * r s) ∧
      (∑' s, (μ s).toReal * r s) = R) :
    ∃ s ∈ μ.support, R ≤ r s := by
  by_contra hn
  have hlt (s : α) (hs : s ∈ μ.support) :
      (μ s).toReal * r s < (μ s).toReal * R :=
    mul_lt_mul_of_pos_left (lt_of_not_ge fun hr => hn ⟨s, hs, hr⟩)
      (ENNReal.toReal_pos ((μ.mem_support_iff s).mp hs) (μ.apply_ne_top s))
  have hle (s : α) : (μ s).toReal * r s ≤ (μ s).toReal * R := by
    by_cases hs : s ∈ μ.support
    · exact (hlt s hs).le
    · simp only [(μ.apply_eq_zero_iff s).mpr hs, ENNReal.toReal_zero, zero_mul, le_refl]
  obtain ⟨s, hs⟩ := μ.support_nonempty
  have hstrict := h.1.tsum_lt_tsum hle (hlt s hs)
    ((GibbsOverlap.pmf_real_summable μ).mul_right R)
  rw [h.2, tsum_mul_right, GibbsOverlap.pmf_real_sum, one_mul] at hstrict
  exact (lt_irrefl R) hstrict

private theorem sup_bounds {α : Type} (S : Set α) (r : α → ℝ) (R : ℝ)
    (hsq : ∀ s, (r s) ^ 2 ≤ R) (hex : ∃ s ∈ S, R ≤ r s) :
    (⨆ s : S, r s.val) ^ 2 ≤ R ∧ R ≤ (⨆ s : S, r s.val) := by
  obtain ⟨s, hs, hR⟩ := hex
  let _ : Nonempty S := ⟨⟨s, hs⟩⟩
  have h0 := (sq_nonneg _).trans (hsq s)
  have hu (a : S) : r a.val ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (hsq a.val)
  have hb : BddAbove (Set.range fun a : S => r a.val) :=
    ⟨Real.sqrt R, Set.forall_mem_range.mpr hu⟩
  have hl := hR.trans (le_ciSup hb ⟨s, hs⟩)
  exact ⟨(pow_le_pow_left₀ (h0.trans hl) (ciSup_le hu) 2).trans_eq (Real.sq_sqrt h0), hl⟩

theorem L0 : (
∀ {α X ι : Type} [Countable α] [Countable X] [Fintype ι] [Nonempty ι]
    (μ : PMF α) (position : ι → α → X) (S : Set α) (_hS : μ.support ⊆ S),
  let r : α → ℝ := fun a =>
    (∑ k : ι, (PMF.map (position k) μ (position k a)).toReal) / (Fintype.card ι : ℝ)
  let R : ℝ :=
    (∑ k : ι, ∑' y : X, (PMF.map (position k) μ y).toReal ^ 2) / (Fintype.card ι : ℝ)
  (⨆ a : S, r a.val) ^ 2 ≤ R ∧ R ≤ (⨆ a : S, r a.val)
) := by
  intro α X ι _ _ _ _ μ position S hS r R
  apply sup_bounds S r R
  · intro s
    exact marginal_square_bound (fun k => μ.map (position k)) (fun k => position k s)
  · obtain ⟨s, hs, hr⟩ := exists_support_ge_mean μ r R
      (GibbsOverlap.finite_visit_expectation μ position (Fintype.card ι : ℝ))
    exact ⟨s, hS hs, hr⟩

theorem L1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  let r := conditionalOverlap p w m N hmN x hFinite a b hma hab hbN
  let R := expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN
  ∀ s : PathIncrements d (N - m), (r s) ^ 2 ≤ R
) := by
  intro d p w m N hmN x hFinite a b hma hab hbN r R s
  let t (k : ↥(Finset.Icc a b)) : Set.Icc m N :=
    ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1, (Finset.mem_Icc.mp k.property).2.trans hbN⟩
  have h := marginal_square_bound
    (fun k => PMF.map (fun u => pathPosition m N x u (t k)) (polymerMeasure p w m N hmN x hFinite))
    (fun k => pathPosition m N x s (t k))
  rw [Fintype.card_coe] at h
  exact h

theorem L2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  let r := conditionalOverlap p w m N hmN x hFinite a b hma hab hbN
  let R := expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN
  let μ := polymerMeasure p w m N hmN x hFinite
  ∃ s ∈ μ.support, R ≤ r s
) := by
  intro d p w m N hmN x hFinite a b hma hab hbN r R μ
  exact exists_support_ge_mean μ r R
    (tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap
      p w m N hmN x hFinite a b hma hab hbN)

theorem L3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  let r := conditionalOverlap p w m N hmN x hFinite a b hma hab hbN
  let R := expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN
  let μ := polymerMeasure p w m N hmN x hFinite
  (⨆ s : μ.support, r s.val) ^ 2 ≤ R ∧ R ≤ (⨆ s : μ.support, r s.val)
) := by
  intro d p w m N hmN x hFinite a b hma hab hbN r R μ
  exact sup_bounds μ.support r R
    (L1 p w m N hmN x hFinite a b hma hab hbN)
    (L2 p w m N hmN x hFinite a b hma hab hbN)

end
end DirectedPolymer.Internal.LocalizationAndBridges.Proofs
