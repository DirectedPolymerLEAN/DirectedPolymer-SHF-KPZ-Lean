module

public import DirectedPolymer.FreeEnergy.Proofs.Concentration.Convergence
public import DirectedPolymer.FreeEnergy.Proofs.Concentration.PolymerMgf
public import DirectedPolymer.FreeEnergy.Proofs.ExpectedLimit
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology

namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- Combining convergence of means and centered fluctuations gives AE and L1 convergence. -/
theorem ae_L1_tendsto_of_centered {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : Filter ι)
    (H : ι → Ω → ℝ) (hH : ∀ n, Integrable (H n) P) (F : ℝ)
    (hMean : Tendsto (fun n => ∫ η, H n η ∂P) l (nhds F))
    (hCentered : ∀ᵐ η ∂P,
      Tendsto (fun n => H n η - ∫ ξ, H n ξ ∂P) l (nhds 0))
    (hCenteredL1 : Tendsto (fun n => ∫ η, |H n η - ∫ ξ, H n ξ ∂P| ∂P) l (nhds 0)) :
    (∀ᵐ η ∂P, Tendsto (fun n => H n η) l (nhds F)) ∧
      (∀ n, Integrable (fun η => |H n η - F|) P) ∧
      Tendsto (fun n => ∫ η, |H n η - F| ∂P) l (nhds 0) := by
  have hInt (n : ι) : Integrable (fun η => |H n η - F|) P :=
    ((hH n).sub (integrable_const _)).abs
  refine ⟨?_, hInt, ?_⟩
  · filter_upwards [hCentered] with η hη
    simpa only [sub_add_cancel, zero_add] using hη.add hMean
  · have hBound (n : ι) : (∫ η, |H n η - F| ∂P) ≤
        (∫ η, |H n η - ∫ ξ, H n ξ ∂P| ∂P) + |(∫ ξ, H n ξ ∂P) - F| := by
      have hCenterInt : Integrable (fun η => |H n η - ∫ ξ, H n ξ ∂P|) P :=
        ((hH n).sub (integrable_const _)).abs
      have hh := integral_mono (hInt n) (hCenterInt.add (integrable_const _))
        (fun η => abs_sub_le (H n η) (∫ ξ, H n ξ ∂P) F)
      simp only [Pi.add_apply] at hh
      rw [integral_add (f := fun η => |H n η - ∫ ξ, H n ξ ∂P|)
        (g := fun _ => |(∫ ξ, H n ξ ∂P) - F|) hCenterInt (integrable_const _)] at hh
      simpa only [integral_const, probReal_univ, one_smul] using hh
    have hDet : Tendsto (fun n => |(∫ ξ, H n ξ ∂P) - F|) l (nhds 0) := by
      simpa only [sub_self, abs_zero] using (hMean.sub (tendsto_const_nhds (x := F))).abs
    exact squeeze_zero (fun n => integral_nonneg (fun η => abs_nonneg _)) hBound
      (by simpa only [add_zero] using hCenteredL1.add hDet)

/-- The exact approved almost-sure and L1 limit under the smaller opposite exponential moment. -/
theorem exists_unique_free_energy_ae_L1_limit : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν) →
  let H (x : LatticeSite d) (N : ℕ+) (η : Ω) : ℝ :=
    Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le (N : ℕ)) x).toReal) / (N : ℝ)
  ∃! F : ℝ,
    (∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => ∫ η, H x N η ∂P) atTop (nhds F)) ∧
    (∀ᵐ η ∂P, ∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => H x N η) atTop (nhds F)) ∧
    (∀ (x : LatticeSite d) (N : ℕ+),
      Integrable (fun η => |H x N η - F|) P) ∧
    (∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => ∫ η, |H x N η - F| ∂P)
        atTop (nhds (0 : ℝ))) ∧
    β * (∫ r : ℝ, r ∂ν) - cgf id ν β ≤ F ∧ F ≤ 0
) := by
  intro d Ω instΩ p ν instν β hExp hAbs P instP ω hLaw hIndep hOpp
  obtain ⟨δ, hδ, hδ1, hOpp⟩ := hOpp
  dsimp only
  let H (x : LatticeSite d) (N : ℕ+) (η : Ω) :=
    Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le _) x).toReal) / (N : ℝ)
  change ∃! F : ℝ,
    (∀ x : LatticeSite d, Tendsto (fun N : ℕ+ => ∫ η, H x N η ∂P) atTop (nhds F)) ∧
    (∀ᵐ η ∂P, ∀ x : LatticeSite d, Tendsto (fun N : ℕ+ => H x N η) atTop (nhds F)) ∧
    (∀ (x : LatticeSite d) (N : ℕ+), Integrable (fun η => |H x N η - F|) P) ∧
    (∀ x : LatticeSite d, Tendsto (fun N : ℕ+ => ∫ η, |H x N η - F| ∂P) atTop (nhds 0)) ∧
    β * (∫ r : ℝ, r ∂ν) - cgf id ν β ≤ F ∧ F ≤ 0
  obtain ⟨f, hf, hI, hL, heqField⟩ := exists_measurable_iid_version P ν ω hLaw hIndep
  let G (x : LatticeSite d) (n : ℕ) (η : Ω) :=
    Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => f j η) 0 n (Nat.zero_le _) x).toReal)
  let Hf (x : LatticeSite d) (N : ℕ+) (η : Ω) := G x N η / (N : ℝ)
  have hG (x : LatticeSite d) (n : ℕ) : Integrable (G x n) P :=
    (ae_pos_finite_and_integrable_log p ν β hExp hAbs P f hL hI).2 x n
  have hConcentration (x : LatticeSite d) :=
    Concentration.centered_ae_and_L1_tendsto_of_mgf P (G x) (hG x)
      δ (Concentration.liuWatbledSubgaussianConstAt ν β δ) hδ
      (Concentration.liuWatbledSubgaussianConstAt_pos ν β hδ)
      (fun n hn t ht => polymer_centered_mgf p ν β hExp hAbs P f hf hL hI x n hn δ hδ hδ1 hOpp t ht)
  obtain ⟨F, hF, _⟩ := exists_unique_free_energy_limit p ν β hExp hAbs P f hL hI
  have hIntegral (x : LatticeSite d) (N : ℕ+) :
      (∫ η, Hf x N η ∂P) = normalizedFiniteFreeEnergy p ν β hExp hAbs P f hL hI x N := by
    change (∫ η, G x N η / (N : ℝ) ∂P) = (∫ η, G x N η ∂P) / (N : ℝ)
    exact integral_div _ _
  have hMeanf (x : LatticeSite d) :
      Tendsto (fun N : ℕ+ => ∫ η, Hf x N η ∂P) atTop (nhds F) :=
    (hF.1 x).congr' (Eventually.of_forall (fun N => (hIntegral x N).symm))
  have hCenterEq (x : LatticeSite d) (N : ℕ+) (η : Ω) :
      Hf x N η - (∫ ξ, Hf x N ξ ∂P) =
        (G x N η - ∫ ξ, G x N ξ ∂P) / (N : ℝ) := by
    simp only [Hf, integral_div, sub_div]
  have hCenteredf (x : LatticeSite d) : ∀ᵐ η ∂P,
      Tendsto (fun N : ℕ+ => Hf x N η - ∫ ξ, Hf x N ξ ∂P) atTop (nhds 0) := by
    filter_upwards [(hConcentration x).1] with η hη
    exact (hη.comp tendsto_PNat_val_atTop_atTop).congr'
      (Eventually.of_forall (fun N => (hCenterEq x N η).symm))
  have hCenteredL1f (x : LatticeSite d) :
      Tendsto (fun N : ℕ+ => ∫ η, |Hf x N η - ∫ ξ, Hf x N ξ ∂P| ∂P) atTop (nhds 0) := by
    apply ((hConcentration x).2.comp tendsto_PNat_val_atTop_atTop).congr'
    apply Eventually.of_forall
    intro N
    exact integral_congr_ae (Eventually.of_forall (fun η => congrArg abs (hCenterEq x N η).symm))
  have hCompletef (x : LatticeSite d) := ae_L1_tendsto_of_centered P atTop (Hf x)
    (fun N => (hG x N).div_const (N : ℝ)) F (hMeanf x) (hCenteredf x) (hCenteredL1f x)
  have heq : ∀ᵐ η ∂P, ∀ (x : LatticeSite d) (N : ℕ+), H x N η = Hf x N η := by
    filter_upwards [heqField] with η hη
    intro x N
    dsimp only [H, Hf, G]
    rw [funext hη]
  have hMean (x : LatticeSite d) :
      Tendsto (fun N : ℕ+ => ∫ η, H x N η ∂P) atTop (nhds F) := by
    apply (hMeanf x).congr'
    exact Eventually.of_forall (fun N =>
      (integral_congr_ae (heq.mono (fun η hη => hη x N))).symm)
  refine ⟨F, ⟨hMean, ?_, ?_, ?_, hF.2.2.1, hF.2.2.2⟩, ?_⟩
  · filter_upwards [heq, ae_all_iff.mpr (fun x => (hCompletef x).1)] with η hη hηlim
    intro x
    exact (hηlim x).congr' (Eventually.of_forall (fun N => (hη x N).symm))
  · intro x N
    apply ((hCompletef x).2.1 N).congr
    filter_upwards [heq] with η hη
    rw [hη x N]
  · intro x
    apply ((hCompletef x).2.2).congr'
    apply Eventually.of_forall
    intro N
    apply integral_congr_ae
    filter_upwards [heq] with η hη
    rw [hη x N]
  · intro F' hF'
    exact tendsto_nhds_unique (hF'.1 0) (hMean 0)

end
end DirectedPolymer.Internal.FreeEnergy
