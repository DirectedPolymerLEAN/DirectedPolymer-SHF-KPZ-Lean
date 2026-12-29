module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer
public section

@[expose] noncomputable def renewalCount
    (n : ℕ) (r : ↥(Finset.Icc (1 : ℕ) n) → ℕ+) : ℕ :=
  (Finset.univ.filter (fun k : ↥(Finset.Icc (1 : ℕ) n) =>
    (∑ j ∈ Finset.univ.filter (fun j : ↥(Finset.Icc (1 : ℕ) n) =>
      j.val ≤ k.val), (r j : ℕ)) ≤ n)).card

end
end DirectedPolymer
