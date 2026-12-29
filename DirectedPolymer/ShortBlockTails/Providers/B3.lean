module

public import DirectedPolymer.ShortBlockTails.Proofs.Block

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Providers
public section

theorem integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (s k : ℕ) (hfit : m + k * s ≤ N) (Λ : Finset (LatticeSite d))
  (u : ℝ) (hu : 0 < u)
  (ρ : ℝ) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
  (htail : Real.rpow u (-1 - ρ) ≤ P.real {η |
    ENNReal.ofReal u < normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 s (Nat.zero_le _) 0}),
  let walk := Measure.pi (fun _ : Fin (N - m) => p.toMeasure)
  let E := {a : PathIncrements d (N - m) | ∃ i : Fin k,
    pathPosition m N x a ⟨m + i.val * s, Nat.le_add_right _ _,
      by have := Nat.mul_le_mul_right s i.isLt.le; omega⟩ ∉ Λ}
  (∫ η, Real.rpow (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m N hmN x).toReal θ ∂P) ≤
    Real.rpow ((k : ℝ) * (Λ.card : ℝ) / u) (1 - θ) +
    Real.rpow (walk.real E + Real.exp (-(k : ℝ) * Real.rpow u (-ρ))) θ
) := by
  exact @DirectedPolymer.Internal.ShortBlockTails.Proofs.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail

end
end DirectedPolymer.Internal.ShortBlockTails.Providers
