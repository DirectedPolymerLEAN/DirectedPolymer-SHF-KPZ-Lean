module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitPath
public import DirectedPolymer.FreeEnergy.Limits
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
public section

/-- Convexity holds for the original free energy. On a common event
of full measure we may apply the cumulant inequality to all parameters,
and then integrate the resulting inequality at fixed parameters. -/
theorem convexOn_original_finite {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hExp : ∀ t : ℝ, Integrable (fun r : ℝ => Real.exp (t * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    (x : LatticeSite d) (N : ℕ+)
    (hf : ∀ᵐ η ∂P, ∀ β : ℝ,
      pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
        0 N (Nat.zero_le _) x ≠ ∞) :
    ConvexOn ℝ Set.univ (fun t => normalizedFiniteFreeEnergy p ν t
      (hExp t) hAbs P ω hLaw hIndep x N + cgf id ν t) := by
  let Z : ℝ → Ω → ℝ := fun t η => Real.log (pointToPlanePartitionFunction p
    (gibbsFactor t (fun j => ω j η)) 0 N (Nat.zero_le _) x).toReal
  have hi (t : ℝ) : Integrable (Z t) P :=
    (original_expected_log_partition_function_tendsto p ν t (hExp t) hAbs
      P ω hLaw hIndep).1 x N
  have hconv : ConvexOn ℝ Set.univ (fun t => (∫ η, Z t η ∂P) / (N : ℝ)) := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ a b ha hb hab
    have hle : Z (a * s + b * t) ≤ᵐ[P] fun η => a * Z s η + b * Z t η := by
      filter_upwards [hf] with η hη
      exact (convexOn_log_partition p (fun j => ω j η) x N hη).2
        (Set.mem_univ s) (Set.mem_univ t) ha hb hab
    have h := integral_mono_ae (hi _) (((hi s).const_mul a).add ((hi t).const_mul b)) hle
    rw [integral_add' ((hi s).const_mul a) ((hi t).const_mul b),
      integral_const_mul, integral_const_mul] at h
    have hdiv := div_le_div_of_nonneg_right h (Nat.cast_nonneg (N : ℕ) : (0 : ℝ) ≤ _)
    rw [add_div, mul_div_assoc, mul_div_assoc b] at hdiv
    exact hdiv
  exact hconv.congr fun t _ =>
    (normalizedFinite_plus_cgf p ν t (hExp t) hAbs P ω hLaw hIndep x N).symm

theorem differentiableAt_gaussian_cgf (μ : ℝ) (v : ℝ≥0) (β : ℝ) :
    DifferentiableAt ℝ (cgf id (gaussianReal μ v)) β := by
  have he : cgf id (gaussianReal μ v) = fun t => μ * t + (v : ℝ) * t ^ 2 / 2 := by
    funext t
    rw [cgf, mgf_id_gaussianReal, Real.log_exp]
  rw [he]
  fun_prop

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
