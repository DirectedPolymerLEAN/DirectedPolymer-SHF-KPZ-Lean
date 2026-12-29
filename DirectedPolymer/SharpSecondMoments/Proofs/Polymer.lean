module

public import DirectedPolymer.CollisionSecondMoments
import DirectedPolymer.SharpSecondMoments.Proofs.Walk

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.SharpSecondMoments.Proofs
public section

universe u

theorem normalizedPointToPlane_second_moment_limit_and_criterion : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x) ^ 2 ∂P
  let ρ := normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p
  Monotone M ∧ (⨆ n : ℕ, M n) = (1 - ρ)⁻¹ ∧
    Tendsto M atTop (𝓝 (1 - ρ)⁻¹) ∧ ((⨆ n : ℕ, M n) < ⊤ ↔ ρ < 1)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m x M ρ
  -- As in ProbabilityAndPathMarginal, use a single full-measure set for all coordinates.
  let f (j : ℕ+ × LatticeSite d) := (hLaw j).aemeasurable_fst.mk (ω j)
  have heq (j : ℕ+ × LatticeSite d) : ω j =ᵐ[P] f j :=
    (hLaw j).aemeasurable_fst.ae_eq_mk
  have hMeas (j : ℕ+ × LatticeSite d) : Measurable (f j) :=
    (hLaw j).aemeasurable_fst.measurable_mk
  have hI : iIndepFun f P := (iIndepFun_congr heq).mp hIndep
  have hL (j : ℕ+ × LatticeSite d) : IdentDistrib (f j) id P ν :=
    ((IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (heq j)).symm).trans (hLaw j)
  have hcommon : ∀ᵐ η ∂P, ∀ j, ω j η = f j η := ae_all_iff.mpr heq
  let χ := normalizedDisorderWeightVariance ν β hExp
  let C : ℕ → ℝ≥0∞ := fun n =>
      ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
        referencePathProbability p a * referencePathProbability p b *
          (1 + χ) ^ pathCollisionLocalTime n a b
  have hM (n : ℕ) : M n = C n := by
    calc
      _ = ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
          (fun j => f j η) m (m + n) (Nat.le_add_right m n) x) ^ 2 ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hcommon] with η hη
        exact congrArg (fun g => (normalizedPointToPlanePartitionFunction p ν β hExp
          g m (m + n) (Nat.le_add_right m n) x) ^ 2) (funext hη)
      _ = C (m + n - m) :=
        normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment
          p ν β hExp P f hMeas hI hL m (m + n) (Nat.le_add_right m n) x
      _ = C n := congrArg C (Nat.add_sub_cancel_left m n)
  rw [funext hM]
  obtain ⟨hmono, hsup⟩ := referenceWalk_collision_moment_monotone_and_iSup p χ
  refine ⟨hmono, hsup, ?_, ?_⟩
  · exact hsup ▸ tendsto_atTop_iSup hmono
  · rw [hsup, ENNReal.inv_lt_top, tsub_pos_iff_lt]

end
end DirectedPolymer.Internal.SharpSecondMoments.Proofs
