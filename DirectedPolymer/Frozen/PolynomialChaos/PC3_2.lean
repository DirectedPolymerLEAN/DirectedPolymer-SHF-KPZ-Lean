-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Polynomial chaos. Approved 17 December 2026, PC3_2. -/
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

import DirectedPolymer.PolynomialChaos.Providers.PC3_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer
public section


theorem sum_inclusion_mul_eq_sum_inter : (
∀ {ι : Type uι} [DecidableEq ι] {α : Type uα} {γ : Type uγ}
  (c : α → ℝ) (S : α → Finset ι) (b : γ → ℝ) (T : γ → Finset ι) (r : ι → ℝ)
  (hc : Summable (fun a => |c a| * ∏ i ∈ S a, Real.sqrt (1 + |r i|)))
  (hb : Summable (fun y => |b y| * ∏ i ∈ T y, Real.sqrt (1 + |r i|))),
  let ψ := fun A : Finset ι => ∑' a, if A ⊆ S a then c a else 0
  let φ := fun A : Finset ι => ∑' y, if A ⊆ T y then b y else 0
  let w := fun A => ψ A * φ A * ∏ i ∈ A, r i
  let U := fun z : α × γ => S z.1 ∩ T z.2
  let F := fun z : α × γ => c z.1 * b z.2 * ∏ i ∈ U z, (1 + r i)
  let G := fun (k : ℕ) (z : α × γ) =>
    c z.1 * b z.2 * ∑ A ∈ (U z).powersetCard k, ∏ i ∈ A, r i
  Summable F ∧ HasSum w (∑' z, F z) ∧
  ∀ k : ℕ, Summable (G k) ∧
    HasSum (fun A : Finset ι => if A.card = k then w A else 0) (∑' z, G k z)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PolynomialChaos.Providers.PC3_2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
