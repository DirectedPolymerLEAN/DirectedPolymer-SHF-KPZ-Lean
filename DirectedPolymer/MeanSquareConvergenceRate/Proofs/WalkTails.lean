module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.Power
import DirectedPolymer.WeightedCollisionSummability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
public section

theorem finite_factors {d : ℕ+} (p : PMF (LatticeSite d)) (χ : ℝ≥0∞) (hχ : 0 < χ)
    (hr : χ * referenceWalkCollisionGreenFunction p < 1) :
    χ < ⊤ ∧ referenceWalkCollisionGreenFunction p < ⊤ := by
  exact (ENNReal.mul_lt_top_iff.mp (hr.trans ENNReal.one_lt_top)).resolve_right
    (not_or.mpr ⟨hχ.ne', (referenceWalkCollisionGreenFunction_pos p).ne'⟩)

/-- These estimates depend only on the walk and the variance. The weighted
collision criterion at exponent zero supplies the strict dimension bound. -/
theorem walk_tails {d : ℕ+} (p : PMF (LatticeSite d))
    (hL2 : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure)
    (χ : ℝ≥0∞) (hχ : 0 < χ) (hr : χ * referenceWalkCollisionGreenFunction p < 1) :
    let ρ := χ * referenceWalkCollisionGreenFunction p
    let d' := stepDistributionSupportAffineDimension p
    let q := fun j : ℕ+ => χ.toReal * (referenceWalkCollisionProbability p j.val).toReal
    let R := fun n : ℕ => ∑' k : ℕ, referenceWalkCollisionProbability p (n+k+1)
    let Q := fun n : ℕ => ∑' k : ℕ, q ⟨n+k+1, Nat.succ_pos _⟩
    (∀ j, 0 ≤ q j) ∧ Summable q ∧ (∑' j, q j) = ρ.toReal ∧ ρ.toReal < 1 ∧
    (∀ n, 0 < Q n ∧ 0 < R n ∧ R n < ⊤ ∧ Q n = χ.toReal * (R n).toReal) ∧
    Tendsto (fun n => Q (n+1) / Q n) atTop (𝓝 1) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Q (n/2) ≤ C * Q n) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      c * (n : ℝ) ^ (1 - (d' : ℝ)/2) ≤ Q n ∧ Q n ≤ C * (n : ℝ) ^ (1 - (d' : ℝ)/2) := by
  intro ρ d' q R Q
  obtain ⟨hf, hg⟩ := finite_factors p χ hχ hr
  have hx := ENNReal.toReal_pos hχ.ne' hf.ne
  have h0 (j : ℕ+) : 0 ≤ q j := mul_nonneg hx.le ENNReal.toReal_nonneg
  let r := fun j : ℕ+ => referenceWalkCollisionProbability p j.val
  have hrf (j : ℕ+) : r j ≠ ⊤ := (lt_of_le_of_lt (ENNReal.le_tsum (f := r) j) hg).ne
  have hs := ENNReal.summable_toReal (f := r) hg.ne
  have hq : Summable q := hs.mul_left χ.toReal
  have he : (∑' j, q j) = ρ.toReal := by
    change (∑' j, χ.toReal * (r j).toReal) = (χ * ∑' j, r j).toReal
    rw [ENNReal.toReal_mul, ENNReal.tsum_toReal_eq hrf, tsum_mul_left]
  have hρ : ρ.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (hr.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hr
  have hd : 0 < (d' : ℝ) / 2 - 1 := by
    apply (referenceWalkCollisionProbability_rpow_summable_iff_of_memLp p 0 hL2).mp
    simpa only [Real.rpow_eq_pow, Real.rpow_zero, one_mul] using hs
  let γ := -(d' : ℝ)/2
  have hγ : γ < -1 := by unfold γ; linarith only [hd]
  obtain ⟨u, hu, hh⟩ := referenceWalkCollisionProbability_two_sided_of_memLp p hL2
  let M := ∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure
  let l := 9 / (16 * (4 * Real.sqrt M + 1) ^ d')
  have hl : 0 < l := by unfold l; positivity
  let a := fun i : ℕ => q ⟨i+1, Nat.succ_pos _⟩
  have ha : Summable a := Equiv.pnatEquivNat.symm.summable_iff.mpr hq
  have comp (i : ℕ) : χ.toReal * l * (↑(i+1) : ℝ) ^ γ ≤ a i ∧
      a i ≤ χ.toReal * u * (↑(i+1) : ℝ) ^ γ := by
    let j : ℕ+ := ⟨i+1, Nat.succ_pos _⟩
    have lo : l * (↑(i+1) : ℝ) ^ γ ≤ (r j).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (hrf j)).mp (hh j).1
    have hi : (r j).toReal ≤ u * (↑(i+1) : ℝ) ^ γ := by
      have hb := (ENNReal.toReal_le_toReal (hrf j) ENNReal.ofReal_ne_top).mpr (hh j).2
      change (r j).toReal ≤ (ENNReal.ofReal (u * (↑j.val : ℝ) ^ γ)).toReal at hb
      rw [ENNReal.toReal_ofReal (mul_nonneg hu.le
        (Real.rpow_nonneg (Nat.cast_nonneg j.val) _))] at hb
      exact hb
    rw [mul_assoc, mul_assoc χ.toReal u]
    exact ⟨mul_le_mul_of_nonneg_left lo hx.le, mul_le_mul_of_nonneg_left hi hx.le⟩
  obtain ⟨hQ, hrat, hhalf, hb⟩ := power_tails a ha γ hγ _ _ (mul_pos hx hl) (mul_pos hx hu) comp
  rw [show γ+1 = 1 - (d' : ℝ)/2 by unfold γ; ring] at hb
  refine ⟨h0, hq, he, hρ, ?_, hrat, hhalf, hb⟩
  intro n
  let j := fun k : ℕ => (⟨n+k+1, Nat.succ_pos _⟩ : ℕ+)
  have hj : Function.Injective j := fun i k h =>
    Nat.add_left_cancel (Nat.add_right_cancel (congrArg Subtype.val h))
  have hR : R n < ⊤ := (ENNReal.tsum_comp_le_tsum_of_injective hj r).trans_lt hg
  have hQR : Q n = χ.toReal * (R n).toReal := by
    change (∑' k, χ.toReal * (r (j k)).toReal) =
      χ.toReal * (∑' k, r (j k)).toReal
    rw [tsum_mul_left, ENNReal.tsum_toReal_eq (fun k => hrf (j k))]
  have hn : 0 < Q n := hQ n
  refine ⟨hn, lt_of_le_of_ne bot_le ?_, hR, hQR⟩
  intro heq
  rw [hQR, ← heq, ENNReal.toReal_zero, mul_zero] at hn
  exact lt_irrefl _ hn

end
end DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
