module

public import DirectedPolymer.FreeEnergy.Proofs.FractionalMoments.LogMomentBound
public import DirectedPolymer.FreeEnergy.Proofs.ExpectedLimit

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology

namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- The countable-support endpoint criterion for strictly negative normalized free energy.
The block estimate uses the argument of Comets--Vargas, arXiv:math/0510525v1,
Section 3, Theorem 3.3; countable sums remain in `ℝ≥0∞`. -/
theorem free_energy_neg_of_endpoint_fractional_moment_sum_lt_one : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P)
  (x : LatticeSite d) (N : ℕ+) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1),
  let A : ℝ≥0∞ := normalizedPointToPointPartitionFunctionMomentSum
    p ν β hExp P ω hLaw x (N : ℕ) γ hγ
  A < 1 →
    ∃ F : ℝ,
      (∀ z : LatticeSite d,
        Tendsto (fun n : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep z n) atTop (nhds F)) ∧
      F ≤ Real.log A.toReal / (γ * (N : ℝ)) ∧ F < 0
) := by
  intro d Ω instΩ p ν instν β hExp hAbs P instP ω hLaw hIndep x N γ hγ hγ1
  dsimp only
  intro hA
  let A := normalizedPointToPointPartitionFunctionMomentSum p ν β hExp P ω hLaw x N γ hγ
  obtain ⟨F, hF, _⟩ := exists_unique_free_energy_limit p ν β hExp hAbs P ω hLaw hIndep
  have hb : F ≤ Real.log A.toReal / (γ * (N : ℝ)) := by
    exact le_of_tendsto_pnat_block_multiples _ F _ N (hF.1 x)
      (fun k => finite_free_energy_block_bound
        p ν β hExp hAbs P ω hLaw hIndep x N k γ hγ hγ1.le hA)
  have hAp := endpoint_moment_sum_pos p ν β hExp hAbs P ω hLaw hIndep x N γ hγ hγ1.le
  have hAf : A ≠ ⊤ := (hA.trans ENNReal.one_lt_top).ne
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hAp.ne' hAf
  have hAr1 : A.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hAf ENNReal.one_ne_top).mpr hA
  refine ⟨F, hF.1, hb, hb.trans_lt ?_⟩
  exact div_neg_of_neg_of_pos (Real.log_neg hAr hAr1)
    (mul_pos hγ (Nat.cast_pos.mpr N.pos))

end
end DirectedPolymer.Internal.FreeEnergy
