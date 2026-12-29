module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.SiteScalar
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import DirectedPolymer.FreeEnergy.Proofs.SpatialLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Integration by parts in one coordinate, using the existing resampling
identity of the library on a singleton. All remaining coordinates are kept
fixed when integrating out the Gaussian variable. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
public section

private theorem site_resample_integral {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ)
    (ω : ι → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
    (j : ι) (hLaw : IdentDistrib (ω j) id P ν)
    (F : (ι → ℝ) → ℝ) (hF : Measurable F)
    (hi : Integrable (fun η => F (fun i => ω i η)) P) :
    (∫ η, F (fun i => ω i η) ∂P) =
      ∫ η, ∫ r, F (Function.update (fun i => ω i η) j r) ∂ν ∂P := by
  have h := (FreeEnergy.identDistrib_resample ({j} : Set ι) hMeas hIndep).comp hF
  refine h.integral_eq.trans ((integral_prod _ (h.integrable_snd hi)).trans ?_)
  apply integral_congr_ae
  refine ae_of_all _ fun η => ?_
  have hh := hLaw.comp (hF.comp (measurable_update (fun i => ω i η) (a := j)))
  refine Eq.trans ?_ hh.integral_eq
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => congrArg F ?_
  funext i
  by_cases hij : i = j
  · subst i
    simp [FreeEnergy.resample]
  · simp [FreeEnergy.resample, hij, Function.update_of_ne]

theorem site_ibp {ι Ω : Type*} [Countable ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : ℝ) (v : ℝ≥0)
    (ω : ι → Ω → ℝ) (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
    (j : ι) (β : ℝ) (Q : (ι → ℝ) → ℝ) (hm : Measurable Q)
    (hb : ∀ z, Q z ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ᵐ η ∂P, let q := fun r => Q (Function.update (fun i => ω i η) j r)
                   ∀ r, HasDerivAt q (β * q r * (1 - q r)) r) :
    (∫ η, (ω j η - μ) * Q (fun i => ω i η) ∂P) =
      (v:ℝ) * β * (∫ η, Q (fun i => ω i η) * (1 - Q (fun i => ω i η)) ∂P) := by
  let X : Ω → ι → ℝ := fun η i => ω i η
  have hX : Measurable X := Measurable.of_eval hMeas
  have hq : Measurable (fun η => Q (X η)) := hm.comp hX
  have hi : Integrable (ω j) P :=
    (hLaw j).integrable_iff.mpr ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp))
  have hbound (η : Ω) : ‖Q (X η)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hb _).1]
    exact (hb _).2
  let L := fun z : ι → ℝ => (z j - μ) * Q z
  let R := fun z : ι → ℝ => Q z * (1 - Q z)
  have hL : Measurable L := ((measurable_pi_apply j).sub_const μ).mul hm
  have hR : Measurable R := hm.mul (measurable_const.sub hm)
  have hl : Integrable (fun η => L (X η)) P :=
    (hi.sub (integrable_const μ)).mul_bdd hq.aestronglyMeasurable (ae_of_all P hbound)
  have hr : Integrable (fun η => R (X η)) P := by
    have hiq : Integrable (fun η => Q (X η)) P :=
      (integrable_const (1:ℝ)).mono' hq.aestronglyMeasurable (ae_of_all P hbound)
    exact ((integrable_const 1).sub hiq).bdd_mul hq.aestronglyMeasurable (ae_of_all P hbound)
  change (∫ η, L (X η) ∂P) = (v:ℝ) * β * (∫ η, R (X η) ∂P)
  have he := site_resample_integral P _ ω hMeas hIndep j (hLaw j)
  rw [he L hL hl, he R hR hr, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hd] with η hη
  have hscalar := site_scalar μ v β (fun r => Q (Function.update (X η) j r))
    (hm.comp (measurable_update (X η) (a := j))) (fun r => hb _) hη
  simpa only [L, R, X, Function.update_self] using hscalar

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
