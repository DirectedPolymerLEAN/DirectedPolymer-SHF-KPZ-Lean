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
public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.SiteSlice
public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.SiteSum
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

theorem mean_at_meas (hm : ∀ j, Measurable (ω j)) (t : ℝ) (i : Step) :
    (∫ η, scoreAt p x n t i (fun j => ω j η) ∂P) =
      μ + (v : ℝ) * t * (1 - ∫ η, (∑' y, (visit p x n t i y (fun j => ω j η))^2) ∂P) := by
  have hf := ae_every p x n P μ v ω hIndep hLaw
  have ha := (abs_log p x n P μ v ω hIndep hLaw (|t|+1)).1
  have key (z : Env) (hz : ∀ s, partition p x n s z ≠ ∞)
      (hw : partition p x n (|t|+1) (absEnv z) ≠ ∞) :=
    site_sum p x n t z i _ _ (majorant_sum p x n _ _ z (hz t) hw)
      (fun a => path_dom p x n _ t z le_rfl hz hw a _ (energy_term x n z a i))
  refine site_slice p x n P μ v ω hm hIndep hLaw t i (hf.mono (fun _ h => h t))
    _ _ (budget_int p x n P μ v ω hIndep hLaw (|t|+1)) ?_ ?_
  · filter_upwards [hf, ha] with η hz hw
    exact (key _ hz hw).1
  · filter_upwards [hf, ha] with η hz hw
    exact (key _ hz hw).2

theorem mean_at (t : ℝ) (i : Step) :
    (∫ η, scoreAt p x n t i (fun j => ω j η) ∂P) =
      μ + (v : ℝ) * t * (1 - ∫ η, (∑' y, (visit p x n t i y (fun j => ω j η))^2) ∂P) := by
  obtain ⟨f,hm,hi,hl,he⟩ := exists_measurable_iid_version P (gaussianReal μ v) ω hLaw hIndep
  have replace (g : (ℕ+ × LatticeSite d → ℝ) → ℝ) :
      (∫ η, g (fun j => ω j η) ∂P) = ∫ η, g (fun j => f j η) ∂P :=
    integral_congr_ae (he.mono fun _ h => congrArg g (funext h))
  rw [replace (scoreAt p x n t i), replace (fun z => ∑' y, (visit p x n t i y z)^2)]
  exact mean_at_meas p x n P μ v f hi hl hm t i

theorem mean_score (t : ℝ) :
    (∫ η, score p x n t (fun j => ω j η) ∂P) =
      (n : ℝ) * μ + (v : ℝ) * t * ((n : ℝ) -
        ∑ i : Step, ∫ η, (∑' y, (visit p x n t i y (fun j => ω j η))^2) ∂P) := by
  have he : (fun η => score p x n t (fun j => ω j η)) =ᵐ[P]
      fun η => ∑ i : Step, scoreAt p x n t i (fun j => ω j η) := by
    filter_upwards [ae_every p x n P μ v ω hIndep hLaw,
      (abs_log p x n P μ v ω hIndep hLaw (|t|+1)).1] with η hz hw
    exact score_sum p x n t _ hz hw
  rw [integral_congr_ae he, integral_finsetSum _
    (fun i _ => scoreAt_int p x n P μ v ω hIndep hLaw t i)]
  simp_rw [mean_at p x n P μ v ω hIndep hLaw t]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.sub_zero,
    nsmul_eq_mul, mul_one]

end
end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
