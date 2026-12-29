module

public import DirectedPolymer.L2AndConcentration.Proofs.ConcentrationMoment
import DirectedPolymer.FreeEnergy.Proofs.Concentration.Chernoff
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.L2AndConcentration.Proofs
public section

/-- Use the existing two-sided Chernoff estimate on positive durations.
At zero duration the right side is two. -/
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
  intro ν instν β ρ hρ hρ1 hExp hOpp
  obtain ⟨C, hC, hm⟩ := log_pointToPlanePartitionFunction_centered_exponential_moment_le.{u}
    ν β ρ hρ hρ1 hExp hOpp
  refine ⟨min (1 / (4 * C)) (ρ / 4), lt_min (by positivity) (by positivity), ?_⟩
  intro d Ω instΩ p P instP ω hIndep hLaw m n hmn x F X
  obtain ⟨hF, hX⟩ := hm p P ω hIndep hLaw m n hmn x
  refine ⟨hF, ?_⟩
  intro ε hε
  by_cases hlen : n - m = 0
  · refine measureReal_le_one.trans ?_
    norm_num [hlen]
  exact FreeEnergy.Concentration.measureReal_abs_ge_le_of_mgf P X (n - m)
    (Nat.one_le_iff_ne_zero.mpr hlen) ρ C hρ hC hX ε hε

end
end DirectedPolymer.Internal.L2AndConcentration.Proofs
