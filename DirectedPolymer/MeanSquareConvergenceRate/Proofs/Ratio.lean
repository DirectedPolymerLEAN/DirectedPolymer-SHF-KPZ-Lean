module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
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

theorem normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (hL2 : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let ρ := χ * referenceWalkCollisionGreenFunction p
  let R : ℕ → ℝ≥0∞ := fun n =>
    ∑' k : ℕ, referenceWalkCollisionProbability p (n + k + 1)
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  let D : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ η, ENNReal.ofReal (((Wlim η).toReal - (W n η).toReal) ^ 2) ∂P
  0 < χ → ρ < 1 →
    (∀ n : ℕ, 0 < R n ∧ R n < ⊤ ∧ D n < ⊤) ∧
    Tendsto (fun n : ℕ => D n / R n) atTop (𝓝 (χ / (1 - ρ) ^ 2))
) := by
  intro d Ω _ p hL2 ν _ β hExp P _ ω hIndep hLaw m x χ ρ R W Wlim D hχ hr
  let q := fun j : ℕ+ => χ.toReal * (referenceWalkCollisionProbability p j.val).toReal
  let Q := fun n : ℕ => ∑' k : ℕ, q ⟨n+k+1, Nat.succ_pos _⟩
  let U := fun k => renewalMassFunction (fun _ j => q j) 0 (0+k) (Nat.le_add_right 0 k)
  let T := fun n => ∑' k : ℕ, U (n+k+1)
  obtain ⟨h0, hs, he, hρ, htail, hstep, hhalf, _⟩ := walk_tails p hL2 χ hχ hr
  have hD : ∀ n, D n = ENNReal.ofReal (T n) :=
    error_identity p ν β hExp P ω hIndep hLaw m x hχ hr he
  constructor
  · intro n
    rw [hD]
    exact ⟨(htail n).2.1, (htail n).2.2.1, ENNReal.ofReal_lt_top⟩
  have hren : Tendsto (fun n => T n / Q n) atTop (𝓝 (((1-ρ.toReal)^2)⁻¹)) := by
    rw [← he]
    exact tendsto_renewalMassFunction_tail_div_gap_tail q h0 hs (he.trans_lt hρ) hstep hhalf 0
  have hf := (finite_factors p χ hχ hr).1.ne
  have hx := ENNReal.toReal_pos hχ.ne' hf
  have heq : ENNReal.ofReal (χ.toReal * ((1-ρ.toReal)^2)⁻¹) = χ / (1-ρ)^2 := by
    rw [← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (pow_pos (sub_pos.mpr hρ) _),
      ENNReal.ofReal_pow (sub_nonneg.mpr hρ.le), ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal hf,
      ENNReal.ofReal_toReal (hr.trans ENNReal.one_lt_top).ne]
  rw [← heq]
  apply ((ENNReal.continuous_ofReal.tendsto _).comp (hren.const_mul χ.toReal)).congr'
  filter_upwards with n
  obtain ⟨_, hpos, hfin, hm⟩ := htail n
  have hR : 0 < (R n).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  change ENNReal.ofReal (χ.toReal * (T n / Q n)) = _
  have hj : Q n = χ.toReal * (R n).toReal := hm
  rw [hj, ← mul_div_assoc, mul_div_mul_left _ _ hx.ne',
    ENNReal.ofReal_div_of_pos hR, ENNReal.ofReal_toReal hfin.ne, hD]

end
end DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs
