module

public import DirectedPolymer.HigherMoments.Proofs.Critical.ModelComparison
public import DirectedPolymer.HigherMoments.Proofs.Critical.Scalars
public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.WalkPinningCriticalMoment
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.PolymerMomentComparison.Assembly
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.WalkPinningDefinitions
import Mathlib.Tactic.Linarith

/-! Critical higher moments. The pure-walk witnesses are chosen first, before
any disorder law, temperature, realization, starting point, or duration.
The finite density comparison is adapted from the private Path Overlap proofs;
the mathematical methods are Birkner's finite size bias and the critical
walk-pinning estimates of Birkner--Sun and Berger--Toninelli.
The source project and exact source fingerprints accompany the relocated files. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.HigherMoments.Critical
public section

theorem critical_moment_bound : (
∀ (d : ℕ+) (_hd3 : 3 ≤ (d : ℕ)),
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
      normalizedDisorderWeightVariance ν β hExp *
        referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) ≤ 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
        (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
        (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
        Integrable (fun z => Real.rpow
          ((normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
            ν β hExp (fun j => ω j z) m N hmN x).toReal)
          (1 + γ)) P ∧
        (∫ z, Real.rpow
          ((normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
            ν β hExp (fun j => ω j z) m N hmN x).toReal)
          (1 + γ) ∂P) ≤ C
) := by
  intro d hd3
  obtain ⟨γ, hγ, hγ1, C, hC, hWalk⟩ :=
    Source.uniform_walk_pinning_fractional_moment_at_collision_threshold
      (d : ℕ) d.property hd3
  refine ⟨γ, hγ, hγ1, C, hC, ?_⟩
  intro ν _ β hExp hThreshold Ω _ P _ ω hI hLaw m N hmN x
  have hGreen := (Source.Auxiliary.CollisionLibraryComparison.collision_probability_and_green_comparison d).2
  have hVar := Source.Auxiliary.CollisionLibraryComparison.variance_comparison ν β hExp
  rw [hGreen, hVar] at hThreshold
  obtain ⟨hχ, hparam⟩ := threshold_variance_bound
    (Source.normalizedDisorderWeightVariance ν β hExp)
    (Source.walkCollisionGreenFunction d.property)
    (Source.Auxiliary.walkCollisionGreenFunction_toReal_pos d.property hd3) hThreshold
  let shifted : (ℕ+ × LatticeSite d) → Ω → ℝ :=
    fun j z => environmentShift m x (fun k => ω k z) j
  obtain ⟨hShiftI, hShiftLaw⟩ := shifted_iid ν P ω hI hLaw m x
  obtain ⟨hint, hfinite⟩ := Source.Auxiliary.PolymerMomentComparison.normalized_moment_bound
    d.property ν β hExp hχ P shifted hShiftI hShiftLaw (N - m) γ hγ hγ1.le
  have hEq (z : Ω) :
      (normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
        ν β hExp (fun j => ω j z) m N hmN x).toReal =
        Source.normalizedPartitionFunction d.property ν β hExp
          (fun j => shifted j z) (N - m) := by
    rw [simple_partition_eq_source ν β hExp (fun j => ω j z) m N hmN x]
    exact ENNReal.toReal_ofReal (source_normalized_partition_pos ν β hExp _ _).le
  constructor
  · exact hint.congr (.of_forall fun z =>
      congrArg (fun r : ℝ => Real.rpow r (1 + γ)) (hEq z).symm)
  · calc
      _ = (∫ z, Real.rpow
          (Source.normalizedPartitionFunction d.property ν β hExp
            (fun j => shifted j z) (N - m)) (1 + γ) ∂P) :=
        integral_congr_ae (.of_forall fun z =>
          congrArg (fun r : ℝ => Real.rpow r (1 + γ)) (hEq z))
      _ ≤ _ := hfinite
      _ ≤ _ := averaged_moment_mono_variance d.property (N - m)
        ENNReal.toReal_nonneg hparam hγ.le
      _ ≤ C := hWalk (N - m)

end
end DirectedPolymer.Internal.HigherMoments.Critical
