module

public import DirectedPolymer.Foundations.PointToPlanePartitionFunctionSum

set_option autoImplicit false

open scoped BigOperators Classical ENNReal

namespace DirectedPolymer

public section

/-- Positive site weights imply a positive total partition function for every reference PMF. -/
theorem pointToPlanePartitionFunction_pos {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    0 < pointToPlanePartitionFunction p w m n hmn x := by
  obtain ⟨u, hu⟩ := p.support_nonempty
  let a : PathIncrements d (n - m) := fun _ => u
  have hRef : 0 < referencePathProbability p a := by
    apply pos_iff_ne_zero.2
    exact Finset.prod_ne_zero_iff.2 (fun _ _ => (p.mem_support_iff u).1 hu)
  have hWeight : 0 < ENNReal.ofReal (pathWeight w m n hmn x a).val :=
    ENNReal.ofReal_pos.2 (pathWeight w m n hmn x a).property
  rw [pointToPlanePartitionFunction_eq_tsum]
  have hTerm : 0 < unnormalizedPolymerWeight p w m n hmn x a :=
    ENNReal.mul_pos_iff.2 ⟨hRef, hWeight⟩
  exact lt_of_lt_of_le hTerm
    (ENNReal.le_tsum (f := fun b : PathIncrements d (n - m) =>
      unnormalizedPolymerWeight p w m n hmn x b) a)

end
end DirectedPolymer
