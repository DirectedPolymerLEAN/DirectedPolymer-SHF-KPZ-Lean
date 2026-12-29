module

public import DirectedPolymer.L2AndConcentration.Proofs.ConcentrationTail

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.L2AndConcentration.Providers
public section

theorem log_pointToPlanePartitionFunction_centered_tail_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ρ : ℝ)
  (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν),
  ∃ c : ℝ, 0 < c ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let F : Ω → ℝ := fun η => Real.log
    (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η)) m n hmn x).toReal
  let X : Ω → ℝ := fun η => F η - (∫ ξ, F ξ ∂P)
  Integrable F P ∧
  ∀ ε : ℝ, 0 < ε →
    P.real {η | ((n - m : ℕ) : ℝ) * ε ≤ |X η|} ≤
      2 * Real.exp (-((n - m : ℕ) : ℝ) * c * min (ε ^ 2) ε)
) := by
  exact @DirectedPolymer.Internal.L2AndConcentration.Proofs.log_pointToPlanePartitionFunction_centered_tail_le

end
end DirectedPolymer.Internal.L2AndConcentration.Providers
