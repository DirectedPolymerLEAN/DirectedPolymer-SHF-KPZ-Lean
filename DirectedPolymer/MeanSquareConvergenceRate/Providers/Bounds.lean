module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import DirectedPolymer.MeanSquareConvergenceRate.Proofs.Bounds

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MeanSquareConvergenceRate.Providers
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
  exact DirectedPolymer.Internal.MeanSquareConvergenceRate.Proofs.normalizedPointToPlane_mean_square_error_two_sided_of_memLp

end
end DirectedPolymer.Internal.MeanSquareConvergenceRate.Providers
