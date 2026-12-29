module

public import DirectedPolymer

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem zero_duration_pointToPoint {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x y : LatticeSite d) :
    pointToPointPartitionFunction p w m m le_rfl x y =
      if x = y then 1 else 0 := by
  simp only [pointToPointPartitionFunction, pathPosition, tsub_self, Fin.isEmpty_iff,
    Finset.univ_eq_empty, Order.add_one_le_iff, add_lt_iff_neg_left, not_lt_zero,
    ↓reduceIte, Finset.sum_const_zero, add_zero, unnormalizedPolymerWeight,
    referencePathProbability, Finset.prod_empty, pathWeight, add_le_add_iff_right,
    add_le_add_iff_left, Fin.val_fin_le, Finset.sum_empty, ENNReal.ofReal_one,
    mul_one, ENNReal.tsum_const, ENat.card_eq_coe_fintype_card, Fintype.card_unique,
    Nat.cast_one, ENat.toENNReal_one, mul_ite, mul_zero]

theorem zero_duration_pointToPlane {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x : LatticeSite d) :
    pointToPlanePartitionFunction p w m m le_rfl x = 1 := by
  rw [pointToPlanePartitionFunction_eq_tsum]
  simp only [unnormalizedPolymerWeight, referencePathProbability, tsub_self,
    Fin.isEmpty_iff, Finset.univ_eq_empty, Finset.prod_empty, pathWeight,
    ENNReal.ofReal_one, mul_one, ENNReal.tsum_one, ENat.card_eq_coe_fintype_card,
    Fintype.card_unique, Nat.cast_one, ENat.toENNReal_one]

end
end DirectedPolymer.Internal
