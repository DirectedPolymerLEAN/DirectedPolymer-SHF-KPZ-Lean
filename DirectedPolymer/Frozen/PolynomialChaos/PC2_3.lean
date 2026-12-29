-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polynomial chaos. Approved 17 December 2026, PC2_3. -/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

public import DirectedPolymer.PolynomialChaos.ChaosMonomial
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos

import DirectedPolymer.PolynomialChaos.Providers.PC2_3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer
public section


theorem HasPolynomialChaos.exists_homogeneous : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X),
  let ψk := fun (k : ℕ) (A : Finset ι) => if A.card = k then ψ A else 0
  ∃ Y : ℕ → Ω → ℝ, (∀ k, HasPolynomialChaos P ξ (ψk k) (Y k)) ∧
    (Y 0 =ᵐ[P] fun _ => ψ ∅) ∧
    HasSum (fun k : ℕ => ∫ η, (Y k η) ^ 2 ∂P) (∫ η, (X η) ^ 2 ∂P) ∧
    (∀ k l, k ≠ l → (∫ η, Y k η * Y l η ∂P) = 0) ∧
    (∀ k, HasSum (fun A => (ψk k A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P))
      (∫ η, (Y k η) ^ 2 ∂P)) ∧
    (∀ K : ℕ, HasSum (fun k => if K < k then ∫ η, (Y k η) ^ 2 ∂P else 0)
      (∫ η, (X η - ∑ k ∈ Finset.range (K + 1), Y k η) ^ 2 ∂P)) ∧
    Tendsto (fun K => eLpNorm (fun η =>
      X η - ∑ k ∈ Finset.range (K + 1), Y k η) 2 P) atTop (𝓝 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolynomialChaos.Providers.PC2_3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
