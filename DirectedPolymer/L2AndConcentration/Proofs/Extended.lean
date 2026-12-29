module
public import DirectedPolymer.L2AndConcentration.Proofs.Martingale
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.L2AndConcentration
public section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem moment_of_finite_version {f : Ω → ℝ} {W : Ω → ℝ≥0∞}
    (hf : AEStronglyMeasurable f P) (he : f =ᵐ[P] fun η => (W η).toReal)
    (hfin : ∀ᵐ η ∂P, W η ≠ ∞) :
    eLpNorm f 2 P ^ 2 = ∫⁻ η, W η ^ 2 ∂P := by
  rw [square_eLpNorm hf]
  apply lintegral_congr_ae
  filter_upwards [he, hfin] with η hη h
  simp only [hη, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h]

/-- The original nonnegative process and its real martingale representative
have the same moments. Finiteness is checked before converting to real values. -/
theorem extended_L2 [IsProbabilityMeasure P] (W : ℕ → Ω → ℝ≥0∞) (L : Ω → ℝ≥0∞)
    {ℱ : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ}
    (hf : Martingale f ℱ P) (hW : ∀ k, f k =ᵐ[P] fun η => (W k η).toReal)
    (hfin : ∀ k, ∀ᵐ η ∂P, W k η ≠ ∞)
    (hl : ∀ᵐ η ∂P, L η ≠ ∞) (hg : AEStronglyMeasurable (fun η => (L η).toReal) P)
    (ht : ∀ᵐ η ∂P, Tendsto (fun k => f k η) atTop (𝓝 (L η).toReal)) :
    let M := fun k => ∫⁻ η, (W k η) ^ 2 ∂P
    let g := fun η => (L η).toReal
    let X := fun k η => (W k η).toReal
    ((⨆ k, M k) < ⊤ ↔
      (∀ k, MemLp (X k) 2 P) ∧ MemLp g 2 P ∧
        Tendsto (fun k => eLpNorm (X k - g) 2 P) atTop (𝓝 0)) ∧
    ((⨆ k, M k) < ⊤ →
      (∫⁻ η, (L η) ^ 2 ∂P) = (⨆ k, M k) ∧
      ∀ k, (∫⁻ η, ENNReal.ofReal ((g η - X k η) ^ 2) ∂P) + M k = (⨆ j, M j)) := by
  intro M g X
  have hm (k : ℕ) : eLpNorm (f k) 2 P ^ 2 = M k :=
    moment_of_finite_version (hf.integrable k).aestronglyMeasurable (hW k) (hfin k)
  have hsup : (⨆ k, eLpNorm (f k) 2 P ^ 2) = ⨆ k, M k := iSup_congr hm
  have hn (k : ℕ) : eLpNorm (f k - g) 2 P = eLpNorm (X k - g) 2 P :=
    eLpNorm_congr_ae ((hW k).sub (EventuallyEq.rfl : g =ᵐ[P] g))
  have hnc : (fun k => eLpNorm (f k - g) 2 P) = (fun k => eLpNorm (X k - g) 2 P) :=
    funext hn
  refine ⟨⟨fun hb => ?_, fun ⟨hx, hg2, hc⟩ => ?_⟩, fun hb => ?_⟩
  · obtain ⟨h1,h2,h3,_⟩ := martingale_L2_limit hf hg ht (hsup.trans_lt hb)
    exact ⟨fun k => (memLp_congr_ae (hW k)).mp (h1 k), h2, hnc ▸ h3⟩
  · rw [← hnc] at hc
    exact hsup.symm.trans_lt (moments_bounded_of_convergence
      (fun k => (memLp_congr_ae (hW k)).mpr (hx k)) hg2 hc)
  · obtain ⟨h1,h2,_,h3,h4⟩ := martingale_L2_limit hf hg ht (hsup.trans_lt hb)
    refine ⟨(moment_of_finite_version hg EventuallyEq.rfl hl).symm.trans (h3.trans hsup),
      fun k => ?_⟩
    have hd : eLpNorm (g - f k) 2 P ^ 2 =
        ∫⁻ η, ENNReal.ofReal ((g η - X k η) ^ 2) ∂P := by
      rw [square_eLpNorm (h2.sub (h1 k)).aestronglyMeasurable]
      apply lintegral_congr_ae
      filter_upwards [hW k] with η hη
      change ENNReal.ofReal ((g η - f k η)^2) = ENNReal.ofReal ((g η - X k η)^2)
      rw [hη]
    rw [← hd, ← hm, ← hsup]
    exact h4 k

end
end DirectedPolymer.Internal.L2AndConcentration
