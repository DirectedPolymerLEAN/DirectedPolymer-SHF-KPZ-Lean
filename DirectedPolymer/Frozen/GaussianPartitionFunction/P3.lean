-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Averaged partition functions. Approved 15 December 2026, P3. -/
module

public import DirectedPolymer.RandomEnvironment
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import DirectedPolymer.GaussianPartitionFunction.Providers.P3
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.IsEhrhardType

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open Critical2DKPZ (IsEhrhardType)
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer
public section

theorem normalizedPointToPlanePartitionFunction_averaged_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p π : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (m n : ℕ) (hmn : m ≤ n),
  let W : Ω → ℝ≥0∞ := fun η =>
    ∑' x : LatticeSite d, π x * normalizedPointToPlanePartitionFunction p
      (gaussianReal μ v) β (integrable_exp_mul_gaussianReal β)
      (fun j => ω j η) m n hmn x
  let F : Ω → ℝ := fun η => Real.log (W η).toReal
  AEMeasurable W P ∧ (∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤) ∧
  Integrable (fun η => (W η).toReal) P ∧ (∫ η, (W η).toReal ∂P) = 1 ∧
  IsEhrhardType (P.map F) ∧
  Integrable (fun η => (F η) ^ 2) P ∧
  Var[F; P] ≤ -2 * (∫ η, F η ∂P) ∧
  (∀ q : ℝ, 0 ≤ q →
    Integrable (fun η => (W η).toReal ^ (-q)) P ∧
    Real.log (∫ η, (W η).toReal ^ (-q) ∂P) ≤
      -q * (∫ η, F η ∂P) + q ^ 2 / 2 * Var[F; P]) ∧
  Integrable (fun η => (W η).toReal ^ 2) P ∧
  (∫ η, (W η).toReal ^ 2 ∂P) ≤ Real.exp (((n - m : ℕ) : ℝ) * (v : ℝ) * β ^ 2) ∧
  -2 * (∫ η, F η ∂P) ≤ Real.log (∫ η, (W η).toReal ^ 2 ∂P) ∧
  ∀ q : ℝ, 0 ≤ q → (∫ η, (W η).toReal ^ (-q) ∂P) ≤
    (∫ η, (W η).toReal ^ 2 ∂P) ^ (q * (q + 1) / 2)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.GaussianPartitionFunction.Providers.normalizedPointToPlanePartitionFunction_averaged_gaussian
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
