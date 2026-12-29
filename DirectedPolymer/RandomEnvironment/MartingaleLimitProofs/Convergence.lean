module

public import DirectedPolymer.RandomEnvironment
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunctionLowerLimit
public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.RealAnalysis

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.MartingaleLimits
public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem canonical_real_martingale {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β*r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) :
    Martingale (fun n : ℕ => fun η : Ω =>
      (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal)
      (disorderFiltration ω hMeas) P := by
  obtain ⟨M, _, hn, _, hmart, heq⟩ :=
    exists_real_martingale_version_normalizedPointToPlanePartitionFunction
      p ν β hExp P ω hMeas hIndep hLaw x
  have had := (normalizedPointToPlanePartitionFunction_martingale_property
    p ν β hExp P ω hMeas hIndep hLaw x).1
  refine hmart.congr (fun n => (had n).ennreal_toReal.stronglyMeasurable) ?_
  intro n
  filter_upwards [heq] with η hη
  rw [← hη n, ENNReal.toReal_ofReal (hn n η)]

theorem extended_limit_facts [IsProbabilityMeasure P]
    (W : ℕ → Ω → ℝ≥0∞) (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (hMeas : ∀ n, Measurable (W n)) (hMean : ∀ n, (∫⁻ η, W n η ∂P) = 1)
    (hMart : Martingale (fun n η => (W n η).toReal) F P) :
    Measurable (fun η => liminf (fun n => W n η) atTop) ∧
    Integrable (fun η => (liminf (fun n => W n η) atTop).toReal) P ∧
    (∫⁻ η, liminf (fun n => W n η) atTop ∂P) ≤ 1 ∧
    ∀ᵐ η ∂P, liminf (fun n => W n η) atTop ≠ ∞ ∧
      Tendsto (fun n => W n η) atTop (𝓝 (liminf (fun n => W n η) atTop)) := by
  let L := fun η => liminf (fun n => W n η) atTop
  have hLm : Measurable L := Measurable.liminf hMeas
  have hLmean : (∫⁻ η, L η ∂P) ≤ 1 := by
    calc
      _ ≤ liminf (fun n => ∫⁻ η, W n η ∂P) atTop := lintegral_liminf_le hMeas
      _ = 1 := by simp only [hMean, liminf_const]
  have hLne : (∫⁻ η, L η ∂P) ≠ ∞ := (hLmean.trans_lt ENNReal.one_lt_top).ne
  have hLf : ∀ᵐ η ∂P, L η ≠ ∞ := (ae_lt_top' hLm.aemeasurable hLne).mono (fun _ h => h.ne)
  have hLi : Integrable (fun η => (L η).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hLm.aemeasurable hLne
  have hWf (n : ℕ) : ∀ᵐ η ∂P, W n η ≠ ∞ := by
    apply (ae_lt_top' (hMeas n).aemeasurable ?_).mono (fun _ h => h.ne)
    rw [hMean n]
    exact ENNReal.one_ne_top
  have hnorm (n : ℕ) : eLpNorm (fun η => (W n η).toReal) 1 P = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm (hMart.integrable n).aestronglyMeasurable]
    calc
      _ = ∫⁻ η, W n η ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hWf n] with η hη
        rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hη]
      _ = 1 := hMean n
  have hconv := hMart.submartingale.ae_tendsto_limitProcess (R := 1)
    (fun n => (hnorm n).le)
  refine ⟨hLm, hLi, hLmean, ?_⟩
  filter_upwards [hLf, hconv, ae_all_iff.mpr hWf] with η hLfin hη hfin
  have hw := ENNReal.tendsto_ofReal hη
  have heq : (fun n => ENNReal.ofReal (W n η).toReal) = (fun n => W n η) :=
    funext (fun n => ENNReal.ofReal_toReal (hfin n))
  rw [heq] at hw
  have hl : L η = ENNReal.ofReal (F.limitProcess (fun n η => (W n η).toReal) P η) :=
    hw.liminf_eq
  refine ⟨hLfin, ?_⟩
  change Tendsto (fun n => W n η) atTop (𝓝 (L η))
  rw [hl]
  exact hw

theorem real_first_moments (W : ℕ → Ω → ℝ≥0∞)
    (hMeas : ∀ n, Measurable (W n)) (hMean : ∀ n, (∫⁻ η, W n η ∂P) = 1) :
    (∀ n, Integrable (fun η => (W n η).toReal) P) ∧
    (∀ n, (∫ η, (W n η).toReal ∂P) = 1) ∧
    (∀ n, ∀ᵐ η ∂P, W n η ≠ ∞) := by
  have hne (n : ℕ) : (∫⁻ η, W n η ∂P) ≠ ∞ := by rw [hMean n]; exact ENNReal.one_ne_top
  have hfin (n : ℕ) : ∀ᵐ η ∂P, W n η ≠ ∞ :=
    (ae_lt_top' (hMeas n).aemeasurable (hne n)).mono (fun _ h => h.ne)
  refine ⟨(fun n => integrable_toReal_of_lintegral_ne_top (hMeas n).aemeasurable (hne n)), ?_, hfin⟩
  intro n
  rw [integral_toReal (hMeas n).aemeasurable ((hfin n).mono (fun _ h => lt_top_iff_ne_top.mpr h)), hMean n]
  rfl

theorem normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  Measurable (fun η : Ω => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) ∧
  Integrable (fun η : Ω => (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal) P ∧
  (∫⁻ η, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x ∂P) ≤ 1 ∧
  ∀ᵐ η ∂P,
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x ≠ ∞ ∧
    Tendsto (fun n : ℕ => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x)
      atTop (𝓝 (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x))
) := by
  intro d Ω _ p ν _ β hExp P _ ω hMeas hIndep hLaw x
  have hm (n : ℕ) := normalizedPointToPlanePartitionFunction_first_moment
    p ν β hExp P ω hMeas hIndep hLaw 0 n (Nat.zero_le n) x
  simpa only [normalizedPointToPlanePartitionFunctionLowerLimit] using
    extended_limit_facts
      (fun n η => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x)
      (disorderFiltration ω hMeas) (fun n => (hm n).1) (fun n => (hm n).2.1)
      (canonical_real_martingale p ν β hExp P ω hMeas hIndep hLaw x)

end
end DirectedPolymer.Internal.MartingaleLimits
