module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitPath
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.OverlapProofs.Bounds
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Score
public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitDerivative
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
open DirectedPolymer.Internal.FreeEnergy DirectedPolymer.Internal.GibbsOverlap
@[expose] public section
noncomputable section

variable {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d) (n : ℕ)
local notation "Env" => ℕ+ × LatticeSite d → ℝ
local notation "Path" => PathIncrements d (n - 0)
local notation "Step" => Fin (n - 0)

variable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (μ : ℝ) (v : ℝ≥0) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
include hIndep hLaw

/-- On a neighborhood of t a single integrable random variable controls the derivative
of the logarithm. This justifies taking that derivative inside the disorder expectation. -/
theorem log_mean_deriv (t : ℝ) :
    HasDerivAt (fun s => ∫ η, Real.log (partition p x n s (fun j => ω j η)).toReal ∂P)
      (∫ η, score p x n t (fun j => ω j η) ∂P) t := by
  let Z := fun (s : ℝ) (η : Ω) => Real.log (partition p x n s (fun j => ω j η)).toReal
  let S := fun (s : ℝ) (η : Ω) => score p x n s (fun j => ω j η)
  have hm : AEMeasurable (fun η j => ω j η) P :=
    AEMeasurable.of_eval (fun j => (hLaw j).aemeasurable_fst)
  let M := |t| + 2
  have hs : {s : ℝ | |s| + 1 < M} ∈ 𝓝 t :=
    (isOpen_lt (continuous_abs.add continuous_const) continuous_const).mem_nhds
      (show |t| + 1 < M by unfold M; linarith)
  have hi := int_log p x n P μ v ω hIndep hLaw
  have hf := ae_every p x n P μ v ω hIndep hLaw
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := Z) (F' := S)
    hs (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t)
    ((meas_score p x n t).comp_aemeasurable hm).aestronglyMeasurable ?_
    (budget_int p x n P μ v ω hIndep hLaw M) ?_).2
  · filter_upwards [hf, (abs_log p x n P μ v ω hIndep hLaw M).1] with η hz ha s h
    exact score_dom p x n M s _ (le_of_lt h) hz ha
      (pathEnergy (fun j => ω j η) x n) (energy_abs x n _)
  · filter_upwards [hf] with η hz s _
    exact log_deriv p x n (fun j => ω j η) hz s

omit hIndep hLaw in
theorem normal_deriv (t : ℝ) :
    HasDerivAt (cgf id (gaussianReal μ v)) (μ + (v : ℝ) * t) t := by
  have h : cgf id (gaussianReal μ v) = fun r : ℝ => μ * r + v * r ^ 2 / 2 :=
    funext fun r => cgf_gaussianReal (μ := μ) (v := v) (by simp) r
  rw [h]
  convert ((hasDerivAt_id' t).const_mul μ).add ((((hasDerivAt_id' t).pow 2).const_mul
    (v : ℝ)).div_const 2) using 1
  ring

end
end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
