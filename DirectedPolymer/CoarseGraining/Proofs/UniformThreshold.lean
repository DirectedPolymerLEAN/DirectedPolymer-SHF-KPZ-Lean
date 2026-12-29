module

public import DirectedPolymer.WalkBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CoarseGraining.Proofs
public section

variable {d : ℕ+}

/-- If an upper bound for each entry is small, the nearby terms contribute
at most ε. The same threshold works for every row with the given tail bound. -/
theorem small_row (d : ℕ+) (θ ε : ℝ) (hθ : 0 < θ) (hε : 0 < ε) (R : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : LatticeSite d) (a : LatticeSite d → ℝ≥0∞),
      (∑' y : {y : LatticeSite d // (R : ℝ) ≤ ‖y‖}, a (i + y.val) ^ θ) ≤
        ENNReal.ofReal ε →
      (∑' j, (min (ENNReal.ofReal δ) (a j)) ^ θ) ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by
  let B := Metric.closedBall (0 : LatticeSite d) (R : ℝ)
  let D := {y : LatticeSite d | (R : ℝ) ≤ ‖y‖}
  have hB : B.Finite := (isCompact_closedBall _ _).finite_of_discrete
  let := hB.fintype
  let M := Fintype.card ↥B
  let δ := (ε / ((M : ℝ) + 1)) ^ θ⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro i a ha
  have near : (∑' _y : ↥B, ENNReal.ofReal δ ^ θ) ≤ ENNReal.ofReal ε := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.ofReal_rpow_of_nonneg hδ.le hθ.le]
    change (M : ℝ≥0∞) * ENNReal.ofReal (((ε / ((M : ℝ) + 1)) ^ θ⁻¹) ^ θ) ≤ _
    rw [Real.rpow_inv_rpow (by positivity) hθ.ne', ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < M+1)]
    nlinarith
  have split : (∑' y, (min (ENNReal.ofReal δ) (a (i+y))) ^ θ) ≤
      (∑' _y : ↥B, ENNReal.ofReal δ ^ θ) + (∑' y : ↥D, a (i + y.val) ^ θ) := by
    rw [tsum_subtype B (fun _ => ENNReal.ofReal δ ^ θ),
      tsum_subtype D (fun y => a (i+y) ^ θ), ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      exact (ENNReal.rpow_le_rpow (min_le_left _ _) hθ.le).trans le_self_add
    · have hD : y ∈ D := by
        simp only [B, Metric.mem_closedBall, dist_zero_right, not_le] at hy
        exact hy.le
      rw [Set.indicator_of_mem hD]
      exact (ENNReal.rpow_le_rpow (min_le_right _ _) hθ.le).trans le_add_self
  rw [← (Equiv.addLeft i).tsum_eq (fun j => min (ENNReal.ofReal δ) (a j) ^ θ)]
  exact split.trans (add_le_add near ha)

/-- Choose the threshold before choosing the increment and disorder laws or the block length. -/
theorem uniform_cell_threshold (d : ℕ+) (c : ℝ≥0) (hc : 0 < c)
    (θ C : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : PMF (LatticeSite d))
      (_ : ∀ b : Fin d.val, HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (l n : ℕ+) (_ : n.val ≤ l.val ^ 2) (i : LatticeSite d),
      let μ := Measure.pi (fun _ : Fin (n.val - 0) => p.toMeasure)
      ENNReal.ofReal (C+1) ^ (1-θ) *
        (∑' j, (min (ENNReal.ofReal δ) (⨆ x : ↥(coarseLatticeCell l i),
          μ {a | pathPosition 0 n.val x.val a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈
            coarseLatticeCell l j})) ^ θ) ≤ ENNReal.ofReal (1/2) := by
  let A := (C+1) ^ (1-θ)
  have hA : 0 < A := by unfold A; positivity
  let ε := 1 / (4*A)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨R, _, hR⟩ := referenceWalk_coarseLatticeCell_fractional_moment_tail d c hc θ ε hθ hε
  obtain ⟨δ, hδ, hs⟩ := small_row d θ ε hθ hε R
  refine ⟨δ, hδ, ?_⟩
  intro p hp l n hn i μ
  let a (j : LatticeSite d) := ⨆ x : ↥(coarseLatticeCell l i),
    μ {v | pathPosition 0 n.val x.val v ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈ coarseLatticeCell l j}
  have hr := hs i a (hR p hp l n hn i)
  refine (mul_le_mul' le_rfl hr).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hθ1.le),
    ← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_mul hA.le]
  congr 1
  unfold ε
  field_simp
  ring

end
end DirectedPolymer.Internal.CoarseGraining.Proofs
