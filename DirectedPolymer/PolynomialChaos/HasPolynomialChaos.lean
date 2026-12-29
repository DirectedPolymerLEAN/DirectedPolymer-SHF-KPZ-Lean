module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

public import DirectedPolymer.PolynomialChaos.ChaosMonomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer
public section

@[expose] public def HasPolynomialChaos {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ι → Ω → ℝ) (ψ : Finset ι → ℝ) (X : Ω → ℝ) : Prop :=
  ∃ (hX : MemLp X 2 P) (h : ∀ A, MemLp (chaosMonomial ξ A) 2 P),
    HasSum (fun A => ψ A • (h A).toLp (chaosMonomial ξ A)) (hX.toLp X)

end
end DirectedPolymer
