module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultA2
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Positive powers start at one, as in the private Path Overlap Lean project's
StrongDisorderThreshold/EndpointRestart. The one-step bound here is A2. -/
theorem A3 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d) (L : ℕ) (a : ℝ≥0∞) (k : ℕ+),
  let R := fun (L : ℕ) (a : ℝ≥0∞) =>
    P {η | a < normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x}
  (R L a) ^ k.val ≤ R (k.val * L) (a ^ k.val)
) := by
  intro d Ω _ p ν _ β h P _ ω hi hl m x L a k R
  have hpow (n : ℕ) : (R L a) ^ (n+1) ≤ R ((n+1)*L) (a^(n+1)) := by
    induction n with
    | zero => simp only [Nat.zero_add, pow_one, one_mul, le_refl]
    | succ n ih =>
      rw [pow_succ, pow_succ a, Nat.succ_mul]
      exact (mul_le_mul' ih le_rfl).trans
        (A2 p ν β h P ω hi hl m x ((n+1)*L) L (a^(n+1)) a)
  simpa only [PNat.natPred_add_one] using hpow k.natPred

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
