module

public import DirectedPolymer.FreeEnergy.LimitProofs.Characterization
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer.Internal.FreeEnergyLimits
public section

theorem original_expected_log_partition_function_tendsto_proof : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hIndep : iIndepFun ω P),
  (∀ (x : LatticeSite d) (N : ℕ+),
    Integrable (fun η => Real.log ((pointToPlanePartitionFunction p
      (gibbsFactor β (fun j => ω j η)) 0 (N : ℕ)
      (Nat.zero_le (N : ℕ)) x).toReal)) P) ∧
  ∀ x : LatticeSite d,
    Tendsto
      (fun N : ℕ+ =>
        (∫ η, Real.log ((pointToPlanePartitionFunction p
          (gibbsFactor β (fun j => ω j η)) 0 (N : ℕ)
          (Nat.zero_le (N : ℕ)) x).toReal) ∂P) / (N : ℝ))
      atTop (nhds (normalizedFreeEnergy p ν β hExp hAbs + cgf id ν β))
) :=
by
  intro d Ω instΩ p ν instν β hExp hAbs P instP ω hLaw hIndep
  have hT := normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
    p ν β hExp hAbs P ω hLaw hIndep
  have hlog (x : LatticeSite d) (N : ℕ+) :
      (fun η => Real.log ((pointToPlanePartitionFunction p
        (gibbsFactor β (fun j => ω j η)) 0 (N : ℕ) (Nat.zero_le _) x).toReal)) =ᵐ[P]
      (fun η => Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le _) x).toReal) + (N : ℝ) * cgf id ν β) := by
    filter_upwards [hT.1] with η hη
    have heq : (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le _) x).toReal =
        Real.exp (-(N : ℝ) * cgf id ν β) *
        (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
          0 (N : ℕ) (Nat.zero_le _) x).toReal := by
      simp only [normalizedPointToPlanePartitionFunction, normalizedPointToPointPartitionFunction,
        pointToPlanePartitionFunction, Nat.sub_zero]
      rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have hwpos := ENNReal.toReal_pos (hη x (N : ℕ)).1.ne' (hη x (N : ℕ)).2.ne
    have hz : (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
        0 (N : ℕ) (Nat.zero_le _) x).toReal ≠ 0 := by
      intro hz
      rw [heq, hz, mul_zero] at hwpos
      exact (lt_irrefl 0) hwpos
    rw [heq, Real.log_mul (Real.exp_pos _).ne' hz, Real.log_exp]
    ring
  have hi (x : LatticeSite d) (N : ℕ+) :
      Integrable (fun η => Real.log ((pointToPlanePartitionFunction p
        (gibbsFactor β (fun j => ω j η)) 0 (N : ℕ) (Nat.zero_le _) x).toReal)) P :=
    ((hT.2 x (N : ℕ)).add (integrable_const _)).congr (hlog x N).symm
  refine ⟨hi, ?_⟩
  intro x
  have hchar := normalizedFreeEnergy_characterization_proof p ν β hExp hAbs P ω hLaw hIndep
  have heqN (N : ℕ+) :
      (∫ η, Real.log ((pointToPlanePartitionFunction p
        (gibbsFactor β (fun j => ω j η)) 0 (N : ℕ) (Nat.zero_le _) x).toReal) ∂P) / (N : ℝ) =
      normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N + cgf id ν β := by
    rw [integral_congr_ae (hlog x N), integral_add (hT.2 x (N : ℕ)) (integrable_const _),
      integral_const, probReal_univ, one_smul, add_div]
    unfold normalizedFiniteFreeEnergy
    congr 1
    have hN : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr N.pos)
    field_simp
  exact ((hchar.1 x).add_const (cgf id ν β)).congr' (Eventually.of_forall fun N => (heqN N).symm)

end
end DirectedPolymer.Internal.FreeEnergyLimits
