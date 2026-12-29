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
public import DirectedPolymer.Donsker.Providers.Support.Independent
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
noncomputable section
variable {d : ℕ+}
theorem indep_limit {p : PMF (LatticeSite d)} {m : ℕ → ℕ} {μ : ProbabilityMeasure (Paths d)}
    (ht : TendstoInDistribution (fun n => path p (m n)) atTop id
      (fun _ => Walk p) (μ : Measure _)) (hm : Tendsto m atTop atTop) :
    HasIndepIncrements (fun t (y : Paths d) => y t) (μ : Measure _) := by
  intro k t hmono
  let g (z : Fin (k+1) → Direction d) (i : Fin k) : EuclideanSpace ℝ (Coord d) :=
    WithLp.toLp 2 (z i.succ - z i.castSucc)
  let X (n : ℕ) (i : Fin k) (b : Path d) := g (fun j => path p (m n) b (mesh (m n) (t j))) i
  let Y (i : Fin k) (y : Paths d) := g (fun j => y (t j)) i
  have cg (i : Fin k) : Continuous (fun z => g z i) :=
    (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  have hl := mesh_eval ht hm t
  have h1 (i : Fin k) : TendstoInDistribution (fun n => X n i) atTop (Y i)
      (fun _ => Walk p) (μ : Measure _) := by
    have aux := hl.continuous_comp (cg i)
    exact aux
  have h2 := hl.continuous_comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi cg))
  have hi (n : ℕ) : iIndepFun (X n) (Walk p) :=
    (indep_mesh p (m n) t hmono).comp (fun _ => WithLp.toLp 2)
      (fun _ => (PiLp.continuous_toLp 2 _).measurable)
  have h : iIndepFun Y (μ : Measure (Paths d)) := by
    apply (iIndepFun_iff_charFun_pi (fun i => (h1 i).aemeasurable_limit)).mpr
    intro u
    have ha := h2.tendsto_charFun u
    have hb := tendsto_finsetProd (Finset.univ : Finset (Fin k))
      (fun i _ => (h1 i).tendsto_charFun (u i))
    apply tendsto_nhds_unique ha
    refine hb.congr (fun n => ?_)
    exact ((iIndepFun_iff_charFun_pi (fun i => (h1 i).forall_aemeasurable n)).mp (hi n) u).symm
  exact h.comp (fun _ => WithLp.ofLp) (fun _ => (PiLp.continuous_ofLp 2 _).measurable)
end

end
end DirectedPolymer.Internal.Donsker.Proofs
