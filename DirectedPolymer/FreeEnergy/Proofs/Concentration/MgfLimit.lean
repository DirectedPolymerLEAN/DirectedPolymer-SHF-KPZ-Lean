module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- A uniform centered exponential-moment bound passes to an almost-sure limit
when the centering expectations converge. -/
theorem uniform_mgf_le_of_tendsto {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) [NeBot l] [l.IsCountablyGenerated]
    (F : ι → Ω → ℝ) (G : Ω → ℝ)
    (hF : ∀ i, AEMeasurable (F i) P)
    (hlim : ∀ᵐ η ∂P, Tendsto (fun i => F i η) l (nhds (G η)))
    (hmean : Tendsto (fun i => ∫ η, F i η ∂P) l (nhds (∫ η, G η ∂P)))
    (t M : ℝ)
    (hint : ∀ᶠ i in l, Integrable (fun η => Real.exp (t * (F i η - ∫ ξ, F i ξ ∂P))) P)
    (hbound : ∀ᶠ i in l, (∫ η, Real.exp (t * (F i η - ∫ ξ, F i ξ ∂P)) ∂P) ≤ M) :
    Integrable (fun η => Real.exp (t * (G η - ∫ ξ, G ξ ∂P))) P ∧
      (∫ η, Real.exp (t * (G η - ∫ ξ, G ξ ∂P)) ∂P) ≤ M := by
  let Y (i : ι) (η : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (t * (F i η - ∫ ξ, F i ξ ∂P)))
  let Z (η : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (t * (G η - ∫ ξ, G ξ ∂P)))
  have hY (i : ι) : AEMeasurable (Y i) P :=
    (((hF i).sub aemeasurable_const).const_mul t).exp.ennreal_ofReal
  have hZlim : ∀ᵐ η ∂P, Tendsto (fun i => Y i η) l (nhds (Z η)) := by
    filter_upwards [hlim] with η hη
    have hc : Tendsto (fun i => t * (F i η - ∫ ξ, F i ξ ∂P)) l
        (nhds (t * (G η - ∫ ξ, G ξ ∂P))) := tendsto_const_nhds.mul (hη.sub hmean)
    exact (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp hc
  have hG : AEMeasurable G P := aemeasurable_of_tendsto_metrizable_ae l hF hlim
  have hGexp : AEMeasurable (fun η => Real.exp (t * (G η - ∫ ξ, G ξ ∂P))) P :=
    ((hG.sub aemeasurable_const).const_mul t).exp
  have hFatou : (∫⁻ η, Z η ∂P) ≤ liminf (fun i => ∫⁻ η, Y i η ∂P) l := by
    calc
      _ = ∫⁻ η, liminf (fun i => Y i η) l ∂P :=
        lintegral_congr_ae (hZlim.mono (fun _ hη => hη.liminf_eq.symm))
      _ ≤ _ := lintegral_liminf_le' hY
  have hYbound : ∀ᶠ i in l, (∫⁻ η, Y i η ∂P) ≤ ENNReal.ofReal M := by
    filter_upwards [hint, hbound] with i hi hb
    rw [show (∫⁻ η, Y i η ∂P) = ENNReal.ofReal
      (∫ η, Real.exp (t * (F i η - ∫ ξ, F i ξ ∂P)) ∂P) from
      (ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun η => (Real.exp_pos _).le))).symm]
    exact ENNReal.ofReal_le_ofReal hb
  have hlin : (∫⁻ η, Z η ∂P) ≤ ENNReal.ofReal M :=
    hFatou.trans (liminf_le_of_frequently_le' hYbound.frequently)
  have hGI : Integrable (fun η => Real.exp (t * (G η - ∫ ξ, G ξ ∂P))) P :=
    (lintegral_ofReal_ne_top_iff_integrable hGexp.aestronglyMeasurable
      (Eventually.of_forall (fun η => (Real.exp_pos _).le))).mp
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin)
  have hM : 0 ≤ M := by
    obtain ⟨i, hi⟩ := hbound.exists
    exact (integral_nonneg (fun η => (Real.exp_pos _).le)).trans hi
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rw [show (∫⁻ η, Z η ∂P) = ENNReal.ofReal
      (∫ η, Real.exp (t * (G η - ∫ ξ, G ξ ∂P)) ∂P) from
      (ofReal_integral_eq_lintegral_ofReal hGI
        (Eventually.of_forall (fun η => (Real.exp_pos _).le))).symm,
    ENNReal.toReal_ofReal (integral_nonneg (fun η => (Real.exp_pos _).le)),
    ENNReal.toReal_ofReal hM] at hreal
  exact ⟨hGI, hreal⟩

end
end DirectedPolymer.Internal.FreeEnergy
