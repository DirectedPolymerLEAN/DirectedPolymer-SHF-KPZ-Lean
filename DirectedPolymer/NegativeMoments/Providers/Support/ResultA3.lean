module
public import DirectedPolymer.NegativeMoments.Providers.Support.DownDecay
public import DirectedPolymer.NegativeMoments.Providers.Support.RestartInverse
public import DirectedPolymer.NegativeMoments.Providers.Support.ResultB1
public import DirectedPolymer.StoppedMoments.Providers.Support.CrossingBound
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.StoppedMoments.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  ((⨆ n : ℕ, ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) < ∞ ↔
    ∃ A : ℝ, 1 < A ∧ (∫⁻ ζ, (valueAtFirstCrossing (fun n η => (W n η)⁻¹) (ENNReal.ofReal A) ζ) ^ r ∂P) < 1) ∧
  ((⨆ n : ℕ, ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) < ∞ ↔
    Tendsto (fun A : ℝ => (∫⁻ ζ, (valueAtFirstCrossing (fun n η => (W n η)⁻¹) (ENNReal.ofReal A) ζ) ^ r ∂P)) atTop (𝓝 0))
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x r hr W
  obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let U := fun n : ℕ => fun z => normalizedPointToPlanePartitionFunction p ν β e
    (fun i => f i z) 0 n (Nat.zero_le _) x
  let V := fun n z => (U n z)⁻¹
  let Y := fun n z => (W n z)⁻¹
  let L := fun z => normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => f i z) x
  let θ := fun a : ℝ => ∫⁻ z, valueAtFirstCrossing Y (ENNReal.ofReal a) z ^ r ∂P
  let M := ⨆ n : ℕ, ∫⁻ z, (W n z) ^ (-r) ∂P
  have hw (n) := pointToPlane_first_moment p ν β e P f hm hf hνf 0 n (Nat.zero_le _) x
  have hew : ∀ᵐ z ∂P, ∀ n, W n z = U n z := by
    filter_upwards [he] with z hz
    simp only [W,U,hz,forall_const,eq_self]
  have hev (n) : (∫⁻ z, W n z ^ (-r) ∂P) = ∫⁻ z, V n z ^ r ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hew] with z hz
    dsimp only [V]
    rw [hz n, ENNReal.rpow_neg, ENNReal.inv_rpow]
  have heq (a) : θ a = (∫⁻ z, valueAtFirstCrossing V (ENNReal.ofReal a) z ^ r ∂P) := by
    apply lintegral_congr_ae
    filter_upwards [hew] with z hz
    have he' (n) : Y n z = V n z := congrArg Inv.inv (hz n)
    have hhit : firstCrossingTime Y (ENNReal.ofReal a) z = firstCrossingTime V (ENNReal.ofReal a) z := by
      simp only [firstCrossingTime, hittingAfter, he']
    simp only [valueAtFirstCrossing,Set.indicator,Set.mem_ofPred_eq,stoppedValue,hhit,he']
    split_ifs <;> rfl
  have had : Adapted (disorderFiltration f hm) U :=
    (normalizedPointToPlanePartitionFunction_martingale_property p ν β e P f hm hf hνf x).1
  have hdec (hM : M < ∞) : Tendsto θ atTop (𝓝 0) := by
    have hmart := MartingaleLimits.canonical_real_martingale p ν β e P f hm hf hνf x
    have hlim := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β e P f hm hf hνf x
    have hpos (n) (z) : 0 < U n z := by
      dsimp only [U]
      rw [normalized_pointToPlane_eq]
      exact pointToPlanePartitionFunction_pos _ _ _ _ _ _
    have hI : (∫⁻ z, L z ^ (-r) ∂P) < ∞ := by
      have heL := (B1 p ν β e P f hf hνf x r hr).2.1
      refine heL.symm.trans_lt (lt_of_le_of_lt (iSup_le fun n => ?_) hM)
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (le_iSup
        (fun n => ∫⁻ z, W n z ^ (-r) ∂P) n)
      filter_upwards [hew] with z hz
      exact congrArg (fun a : ℝ≥0∞ => a ^ (-r)) (hz n).symm
    exact (down_decay (W := U) (Z := L) had hmart (fun n => (hw n).1) (fun n => (hw n).2.2)
      hpos (hlim.2.2.2.mono fun _ hz => hz.2) hlim.1 hr hI).congr (fun a => (heq a).symm)
  have hex (h : Tendsto θ atTop (𝓝 0)) : ∃ a : ℝ, 1 < a ∧ θ a < 1 :=
    ((eventually_gt_atTop (1 : ℝ)).and (h.eventually (gt_mem_nhds zero_lt_one))).exists
  have hbound : (∃ a : ℝ, 1 < a ∧ θ a < 1) → M < ∞ := by
    rintro ⟨a,ha,hθ⟩
    let b := ENNReal.ofReal a
    have h1 : 1 ≤ b := (ENNReal.one_lt_ofReal.mpr ha).le
    have h₀ (z) : V 0 z ≤ b := by
      dsimp only [V,U]
      rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_zero_duration, inv_one]
      exact h1
    have hv : Adapted (disorderFiltration f hm) V := fun n => (had n).inv
    have hs : IsStoppingTime (disorderFiltration f hm) (firstCrossingTime V b) :=
      hv.isStoppingTime_hittingAfter measurableSet_Ici
    refine lt_of_le_of_lt (iSup_le ?_) (ENNReal.div_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hr.le (show b ≠ ∞ from ENNReal.ofReal_ne_top)).ne
      (tsub_pos_of_lt hθ).ne')
    intro n
    rw [hev n,heq]
    exact StoppedMoments.Proofs.crossing_bound P V (fun j => (hw j).1.inv) b h₀ r hr
      (fun j => (disorderFiltration f hm).le j _ (hs.measurableSet_eq j))
      (inverse_restart p ν β e r hr P f hf hνf hm x b h1) ((heq a).symm.trans_lt hθ) n
  exact ⟨⟨fun h => hex (hdec h), hbound⟩, ⟨hdec, fun h => hbound (hex h)⟩⟩

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
