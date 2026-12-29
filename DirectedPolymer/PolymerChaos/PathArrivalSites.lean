module

public import DirectedPolymer.PolynomialChaos
public import DirectedPolymer.RandomEnvironment
public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.ReferenceWalk.PathCollisionLocalTime
public import DirectedPolymer.Renewal.RenewalCount
public import DirectedPolymer.Renewal.RenewalMassFunction
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι
namespace DirectedPolymer
public section

@[expose] public noncomputable def pathArrivalSites {d : ℕ+}
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) (a : PathIncrements d (n - m)) :
    Finset (ℕ+ × LatticeSite d) :=
  Finset.univ.image (fun j : Fin (n - m) =>
    ((⟨m + j.val + 1, Nat.succ_pos _⟩ : ℕ+),
      pathPosition m n x a ⟨m + j.val + 1, by omega, by omega⟩))

end
end DirectedPolymer
