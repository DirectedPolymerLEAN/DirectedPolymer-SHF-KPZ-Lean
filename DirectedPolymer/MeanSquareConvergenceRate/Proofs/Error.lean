module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.PartialSums
import DirectedPolymer.MeanSquareConvergenceRate.Proofs.WalkTails
import DirectedPolymer.CollisionSecondMoments.WalkBound
import DirectedPolymer.Frozen.L2AndConcentration.LimitError
import DirectedPolymer.Frozen.SharpSecondMoments.Polymer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
public section

open DirectedPolymer.Internal.CollisionSecondMoments

private theorem moment_as_sum {d : ℕ+} (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (hχ : 0 < χ) (hr : χ * referenceWalkCollisionGreenFunction p < 1) :
    let q := fun j : ℕ+ => χ.toReal * (referenceWalkCollisionProbability p j.val).toReal
    let U := fun k => renewalMassFunction (fun _ j => q j) 0 (0+k) (Nat.le_add_right 0 k)
    ∀ n, (collisionMoment p χ n).toReal = ∑ k ∈ Finset.range (n+1), U k := by
  intro q U
  obtain ⟨hf, hg⟩ := finite_factors p χ hχ hr
  have hC (n) : collisionMoment p χ n ≠ ⊤ :=
    ((collisionMoment_le_geometric p χ n).trans_lt
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr))).ne
  have hR (i : ℕ) : referenceWalkCollisionProbability p (i+1) ≠ ⊤ :=
    (lt_of_le_of_lt (ENNReal.le_tsum
      (f := fun j : ℕ+ => referenceWalkCollisionProbability p j.val) ⟨i+1, Nat.succ_pos _⟩) hg).ne
  let F := fun n i => χ * referenceWalkCollisionProbability p (i+1) *
    collisionMoment p χ (n-(i+1))
  have hF (n i) : F n i ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.ne (hR i)) (hC _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have recC : collisionMoment p χ n = 1 + ∑ i ∈ Finset.range n, F n i := by
      rw [collisionMoment_renewal, ← Fin.sum_univ_eq_sum_range]
    rw [recC, ENNReal.toReal_add ENNReal.one_ne_top
      (ENNReal.sum_ne_top.mpr (fun i _ => hF n i)), ENNReal.toReal_one,
      ENNReal.toReal_sum (fun i _ => hF n i)]
    refine Eq.trans ?_ (renewal_partial_sums q 0 n).symm
    apply congrArg (1 + ·)
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    dsimp only [F]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ih (n-(i+1)) (by omega)]
    rfl

/-- The error is a deterministic strict tail. The measurable versions below
follow the argument in SharpSecondMoments.Proofs.Polymer. -/
theorem error_identity : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let ρ := χ * referenceWalkCollisionGreenFunction p
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  let D : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ η, ENNReal.ofReal (((Wlim η).toReal - (W n η).toReal) ^ 2) ∂P
  let q := fun j : ℕ+ => χ.toReal * (referenceWalkCollisionProbability p j.val).toReal
  let U := fun k => renewalMassFunction (fun _ j => q j) 0 (0+k) (Nat.le_add_right 0 k)
  0 < χ → ρ < 1 → (∑' j, q j) = ρ.toReal →
  ∀ n, D n = ENNReal.ofReal (∑' k : ℕ, U (n+k+1))
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m x χ ρ W Wlim D q U hχ hr hqsum
  let M := fun n => ∫⁻ η, (W n η)^2 ∂P
  let f (j : ℕ+ × LatticeSite d) := (hLaw j).aemeasurable_fst.mk (ω j)
  have heq (j : ℕ+ × LatticeSite d) : ω j =ᵐ[P] f j :=
    (hLaw j).aemeasurable_fst.ae_eq_mk
  have hMeas (j : ℕ+ × LatticeSite d) : Measurable (f j) :=
    (hLaw j).aemeasurable_fst.measurable_mk
  have hI : iIndepFun f P := (iIndepFun_congr heq).mp hIndep
  have hL (j : ℕ+ × LatticeSite d) : IdentDistrib (f j) id P ν :=
    ((IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (heq j)).symm).trans (hLaw j)
  have hcommon : ∀ᵐ η ∂P, ∀ j, ω j η = f j η := ae_all_iff.mpr heq
  let C : ℕ → ℝ≥0∞ := fun n =>
      ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
        referencePathProbability p a * referencePathProbability p b *
          (1 + χ) ^ pathCollisionLocalTime n a b
  have hM (n : ℕ) : M n = C n := by
    calc
      _ = ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => f j η) m (m + n) (Nat.le_add_right m n) x) ^ 2 ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hcommon] with η hη
        exact congrArg (fun g => (normalizedPointToPlanePartitionFunction p ν β hExp
          g m (m + n) (Nat.le_add_right m n) x) ^ 2) (funext hη)
      _ = C (m + n - m) :=
        normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment
          p ν β hExp P f hMeas hI hL m (m + n) (Nat.le_add_right m n) x
      _ = C n := congrArg C (Nat.add_sub_cancel_left m n)
  have hsharp := normalizedPointToPlane_second_moment_limit_and_criterion
    p ν β hExp P ω hIndep hLaw m x
  have hbound : (⨆ n, M n) < ⊤ := hsharp.2.2.2.mpr hr
  have hid := normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error
    p ν β hExp P ω hIndep hLaw m x hbound
  obtain ⟨_, hg⟩ := finite_factors p χ hχ hr
  have hs : Summable q :=
    (ENNReal.summable_toReal (f := fun j : ℕ+ => referenceWalkCollisionProbability p j.val)
      hg.ne).mul_left χ.toReal
  have hq : (∑' j, q j) < 1 := by
    rw [hqsum]
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (hr.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hr
  intro n
  have hErr : D n + M n = (1-ρ)⁻¹ := (hid.2 n).trans hsharp.2.1
  have hfinite : D n + M n < ⊤ := (hid.2 n).trans_lt hbound
  have hD : D n ≠ ⊤ := (lt_of_le_of_lt (le_add_right le_rfl) hfinite).ne
  have hMn : M n ≠ ⊤ := ((le_iSup M n).trans_lt hbound).ne
  have hreal := congrArg ENNReal.toReal hErr
  rw [ENNReal.toReal_add hD hMn, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hr.le
    ENNReal.one_ne_top, ENNReal.toReal_one] at hreal
  have heq : M n = collisionMoment p χ n := by
    rw [hM]
    simp only [C, collisionMoment, collisionProduct_eq_power]
  rw [heq, moment_as_sum p χ hχ hr n] at hreal
  have mass := (renewal_tails q (fun _ => mul_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg) hs hq 0).1 n
  rw [hqsum, add_comm] at mass
  have eq : (D n).toReal = ∑' k : ℕ, U (n+k+1) := add_right_cancel (hreal.trans mass.symm)
  rw [← eq, ENNReal.ofReal_toReal hD]

end
end DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
