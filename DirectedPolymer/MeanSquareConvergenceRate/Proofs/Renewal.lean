module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.PartialSums
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.TailEstimates
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.Contraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
public section

theorem tendsto_renewalMassFunction_tail_div_gap_tail : (
∀ (q : ℕ+ → ℝ), (∀ j, 0 ≤ q j) → Summable q →
  let ρ := ∑' j : ℕ+, q j
  let Q : ℕ → ℝ := fun n => ∑' k : ℕ, q ⟨n + k + 1, Nat.succ_pos _⟩
  ρ < 1 →
  Tendsto (fun n : ℕ => Q (n + 1) / Q n) atTop (𝓝 1) →
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Q (n / 2) ≤ C * Q n) →
  ∀ m : ℕ,
    let U : ℕ → ℝ := fun k =>
      renewalMassFunction (fun _ j => q j) m (m + k) (Nat.le_add_right m k)
    Tendsto (fun n : ℕ => (∑' k : ℕ, U (n + k + 1)) / Q n)
      atTop (𝓝 ((1 - ρ) ^ 2)⁻¹)
) := by
  intro q hq hs ρ Q hr hstep hhalf m U
  obtain ⟨C, hc, hh⟩ := hhalf
  let a := fun i : ℕ => q ⟨i+1, Nat.succ_pos _⟩
  have ha : ∀ i, 0 ≤ a i := fun i => hq _
  have hsum : Summable a := (Equiv.pnatEquivNat.symm.summable_iff).mpr hs
  have hmass : (∑' i, a i) = ρ := Equiv.pnatEquivNat.symm.tsum_eq q
  have part : ∀ n, (∑ i ∈ Finset.range n, a i) + Q n = ∑' i, a i :=
    tail_partition a hsum
  have hmono : Antitone Q := by
    intro i j hij
    apply sub_nonneg.mp
    rw [← tail_interval part hij]
    exact Finset.sum_nonneg fun k _ => ha k
  have hQ (n) : 0 < Q n := by
    obtain ⟨j, hj, hp⟩ := ((eventually_ge_atTop n).and
      (hstep.eventually (lt_mem_nhds zero_lt_one))).exists
    refine lt_of_lt_of_le ?_ (hmono hj)
    have hnn : 0 ≤ Q j := tsum_nonneg fun _ => hq _
    exact lt_of_le_of_ne hnn (by intro heq; rw [← heq, div_zero] at hp; exact lt_irrefl _ hp)
  let H := (1 - ρ)⁻¹
  let T := fun n => ∑' k : ℕ, U (n+k+1)
  obtain ⟨_, ht, hm, hz, heq⟩ := renewal_tails q hq hs hr m
  let c := fun n i => a i * (Q (n-(i+1)) / Q n)
  let B := fun n => (∑ i ∈ Finset.Ico (n/2) n, a i * T (n-(i+1))) / Q n
  have hB : Tendsto B atTop (𝓝 0) := large_gaps ha part hQ hstep C hh ht hm hz
  have hsmall : Tendsto (fun n => ∑ i ∈ Finset.range (n/2), c n i) atTop (𝓝 ρ) := by
    rw [← hmass]
    exact small_gaps ha hsum hQ hmono hstep C hc hh
  have hid : ((1 - ρ) ^ 2)⁻¹ = H + ρ * ((1 - ρ) ^ 2)⁻¹ := by
    unfold H
    field_simp [(sub_pos.mpr hr).ne']
    ring
  apply contract (fun n => T n / Q n) B c H _ ρ (tsum_nonneg hq) hr hid
    (fun n i => mul_nonneg (ha i) (div_nonneg (hQ _).le (hQ _).le)) hsmall hB
  intro n
  have hT : T n = H * Q n + ∑ i ∈ Finset.range n, a i * T (n-(i+1)) := heq n
  rw [hT, ← Finset.sum_range_add_sum_Ico _ (show n/2 ≤ n by omega),
    add_div, mul_div_cancel_right₀ _ (hQ n).ne', add_div, add_comm
      ((∑ i ∈ Finset.range (n/2), a i * T (n-(i+1))) / Q n), ← add_assoc]
  apply congrArg (H + B n + ·)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold c
  rw [mul_assoc]
  field_simp [(hQ (n-(i+1))).ne', (hQ n).ne']

end
end DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
