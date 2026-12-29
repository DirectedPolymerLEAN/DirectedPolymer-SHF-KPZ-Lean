module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.PartialSums
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.Renewal
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.Error
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.WalkTails

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
public section

theorem normalizedPointToPlane_mean_square_error_two_sided_of_memLp : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (hL2 : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let ρ := χ * referenceWalkCollisionGreenFunction p
  let d' := stepDistributionSupportAffineDimension p
  0 < χ → ρ < 1 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m : ℕ) (x : LatticeSite d),
      let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
        normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x
      let Wlim : Ω → ℝ≥0∞ := fun η =>
        normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
          (environmentShift m 0 (fun j => ω j η)) x
      let D : ℕ → ℝ≥0∞ := fun n =>
        ∫⁻ η, ENNReal.ofReal (((Wlim η).toReal - (W n η).toReal) ^ 2) ∂P
      ∀ n : ℕ+,
        let a := Real.rpow (n : ℝ) (1 - (d' : ℝ) / 2)
        ENNReal.ofReal (c * a) ≤ D (n : ℕ) ∧ D (n : ℕ) ≤ ENNReal.ofReal (C * a)
) := by
  intro d p hL2 ν _ β hExp χ ρ d' hχ hr
  let q := fun j : ℕ+ => χ.toReal * (referenceWalkCollisionProbability p j.val).toReal
  let Q := fun n : ℕ => ∑' k : ℕ, q ⟨n+k+1, Nat.succ_pos _⟩
  let U := fun k => renewalMassFunction (fun _ j => q j) 0 (0+k) (Nat.le_add_right 0 k)
  let T := fun n => ∑' k : ℕ, U (n+k+1)
  obtain ⟨h0, hs, he, hρ, htail, hstep, hhalf, l, u, hl, hu, hc⟩ :=
    walk_tails p hL2 χ hχ hr
  have ht := he.trans_lt hρ
  let H := (1 - ∑' j, q j)⁻¹
  have hH : 0 < H := inv_pos.mpr (sub_pos.mpr ht)
  obtain ⟨_, hn, _, _, heq⟩ := renewal_tails q h0 hs ht 0
  have lower (n : ℕ) : H * Q n ≤ T n := by
    apply le_trans _ (heq n).ge
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (h0 _) (hn _))
  -- The ratio converges before a sample space or a start has been chosen.
  obtain ⟨B, hB⟩ :=
    (tendsto_renewalMassFunction_tail_div_gap_tail q h0 hs ht hstep hhalf 0).bddAbove_range
  have upper (n : ℕ) : T n ≤ max B 1 * Q n := by
    apply (div_le_iff₀ (show 0 < Q n from (htail n).1)).mp
    exact le_trans (hB (Set.mem_range_self n)) (le_max_left _ _)
  have hB' : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨H * l, max B 1 * u, mul_pos hH hl, mul_pos hB' hu, ?_⟩
  intro Ω _ P _ ω hIndep hLaw m x W Wlim D n a
  have hD : D n.val = ENNReal.ofReal (T n.val) :=
    error_identity p ν β hExp P ω hIndep hLaw m x hχ hr he n.val
  rw [hD, mul_assoc, mul_assoc (max B 1)]
  exact ⟨ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hc n.val n.pos).1 hH.le).trans
    (lower n.val)), ENNReal.ofReal_le_ofReal ((upper n.val).trans
      (mul_le_mul_of_nonneg_left (hc n.val n.pos).2 hB'.le))⟩

end
end DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
