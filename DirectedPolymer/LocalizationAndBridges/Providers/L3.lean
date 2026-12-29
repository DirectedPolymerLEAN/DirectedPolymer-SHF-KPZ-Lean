module

public import DirectedPolymer.LocalizationAndBridges.Proofs.Localization

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace DirectedPolymer.Internal.LocalizationAndBridges.Providers
public section

theorem L3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  let r := conditionalOverlap p w m N hmN x hFinite a b hma hab hbN
  let R := expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN
  let μ := polymerMeasure p w m N hmN x hFinite
  (⨆ s : μ.support, r s.val) ^ 2 ≤ R ∧ R ≤ (⨆ s : μ.support, r s.val)
) := @DirectedPolymer.Internal.LocalizationAndBridges.Proofs.L3

end
end DirectedPolymer.Internal.LocalizationAndBridges.Providers
