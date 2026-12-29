module

public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance

public import DirectedPolymer.Donsker.ReferenceWalkCovariance
public import DirectedPolymer.Donsker.IsBrownianMotionLaw
public import DirectedPolymer.Donsker.Providers.Support.GaussianPaths
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u v w
namespace DirectedPolymer.Internal.Donsker.Proofs
public section

open DirectedPolymer.Internal.Donsker.WalkLimits
open scoped Matrix
noncomputable section
variable {d : ℕ+} {M : Matrix (Coord d) (Coord d) ℝ} {μ : ProbabilityMeasure (Paths d)}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
@[expose] def observe (t : ι → Time) (y : Paths d) : EuclideanSpace ℝ (ι × Coord d) :=
  WithLp.toLp 2 (fun a => y (t a.1) a.2)
@[expose] def fddCov (M : Matrix (Coord d) (Coord d) ℝ) (t : ι → Time) :
    Matrix (ι × Coord d) (ι × Coord d) ℝ :=
  Matrix.of fun a b => min (t a.1).val (t b.1).val * M a.2 b.2

omit [Fintype ι] [DecidableEq ι] in
theorem observe_cont (t : ι → Time) : Continuous (observe (d := d) t) := by
  unfold observe
  refine (PiLp.continuous_toLp 2 _).comp ?_
  fun_prop

omit [DecidableEq ι] in
theorem observe_gaussian (hμ : IsBrownianMotionLaw M μ) (t : ι → Time) :
    HasGaussianLaw (observe t) (μ : Measure (Paths d)) := by
  let S := (Finset.univ : Finset ι)
  let L : (S → Direction d) →L[ℝ] ((ι × Coord d) → ℝ) :=
    { toFun := fun z a => z ⟨a.1, Finset.mem_univ _⟩ a.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  have hh := ((pathGaussian hμ).comp_right t).hasGaussianLaw S
  exact (hh.map L).map_equiv (PiLp.continuousLinearEquiv 2 ℝ _).symm

omit [DecidableEq ι] in
theorem projected_moments (hμ : IsBrownianMotionLaw M μ) (t : ι → Time)
    (u : (ι × Coord d) → ℝ) :
    let Z := fun y : Paths d => ∑ a, u a * y (t a.1) a.2
    (∫ y, Z y ∂(μ : Measure (Paths d))) = 0 ∧
      variance Z (μ : Measure (Paths d)) = u ⬝ᵥ fddCov M t *ᵥ u := by
  let X (a : ι × Coord d) (y : Paths d) := u a * y (t a.1) a.2
  have hX (a) : MemLp (X a) 2 (μ : Measure (Paths d)) :=
    (pointMoments hμ (t a.1) a.2).1.const_mul _
  constructor
  · rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    exact Finset.sum_eq_zero fun i _ => by
      rw [integral_const_mul, (pointMoments hμ _ _).2, mul_zero]
  · rw [← covariance_self (memLp_finsetSum _ (fun i _ => hX i)).aemeasurable, covariance_fun_sum_fun_sum hX hX]
    simp only [X, covariance_const_mul_left, covariance_const_mul_right,
      pathCov hμ, dotProduct, fddCov, Matrix.of_apply, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem fdd (hμ : IsBrownianMotionLaw M μ) (t : ι → Time) :
    (fddCov M t).PosSemidef ∧
      (μ : Measure (Paths d)).map (observe t) = multivariateGaussian 0 (fddCov M t) := by
  have hp : (fddCov M t).PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext a b
      simp only [Matrix.conjTranspose_apply, star_trivial, fddCov, Matrix.of_apply]
      have he : M b.2 a.2 = M a.2 b.2 := by
        simpa using congrFun (congrFun hμ.1.isHermitian.eq a.2) b.2
      rw [min_comm, he]
    · intro u
      rw [star_trivial, ← (projected_moments hμ t u).2]
      exact variance_nonneg _ _
  refine ⟨hp, Measure.ext_of_charFun ?_⟩
  funext u
  rw [(observe_gaussian hμ t).charFun_map_eq, charFun_multivariateGaussian hp]
  have he : (fun y : Paths d => inner ℝ u (observe t y)) =
      fun y : Paths d => ∑ a, u a * y (t a.1) a.2 := by
    funext y
    simp [PiLp.inner_apply,observe,mul_comm]
  have hh := projected_moments hμ t u.ofLp
  simp only [he, hh.1, hh.2, inner_zero_right]
end

end
end DirectedPolymer.Internal.Donsker.Proofs
