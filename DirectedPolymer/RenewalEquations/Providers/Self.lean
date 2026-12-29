module

public import DirectedPolymer.Renewal.RenewalMassFunction
public import DirectedPolymer.BasicRenewalEstimates.MassFunctionBound
import Mathlib.Tactic

open scoped BigOperators
namespace DirectedPolymer.Internal.RenewalEquations
public section

theorem renewalMassFunction_self : (
∀ (K : ℕ → ℕ+ → ℝ) (m : ℕ),
  renewalMassFunction K m m (Nat.le_refl m) = 1
) :=
by
  intro K m
  exact DirectedPolymer.Internal.BasicRenewal.mass_self K m (Nat.le_refl m)

end
end DirectedPolymer.Internal.RenewalEquations
