module

public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.Probability.Martingale.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem real_martingale_version {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ q, Measurable (ω q)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ q, IdentDistrib (ω q) id P ν) (x : LatticeSite d) :
    ∃ M : ℕ → Ω → ℝ,
      (∀ n : ℕ, Integrable (M n) P) ∧
      (∀ (n : ℕ) (η : Ω), 0 ≤ M n η) ∧
      (∀ n : ℕ, (∫ η, M n η ∂P) = 1) ∧
      Martingale M (disorderFiltration ω hMeas) P ∧
      ∀ᵐ η ∂P, ∀ n : ℕ,
        ENNReal.ofReal (M n η) = normalizedPointToPlanePartitionFunction p ν β hExp
          (fun q => ω q η) 0 n (Nat.zero_le n) x := by
  let W (n : ℕ) (η : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun q => ω q η) 0 n (Nat.zero_le n) x
  let M (n : ℕ) (η : Ω) : ℝ := (W n η).toReal
  have hMom (n : ℕ) := pointToPlane_first_moment p ν β hExp P ω hMeas hIndep hLaw
    0 n (Nat.zero_le n) x
  have hMeasW (n : ℕ) : Measurable (W n) := (hMom n).1
  have hMeanW (n : ℕ) : (∫⁻ η, W n η ∂P) = 1 := (hMom n).2.1
  have hFin (n : ℕ) : ∀ᵐ η ∂P, W n η ≠ ∞ := (hMom n).2.2
  have hInt (n : ℕ) : Integrable (M n) P := by
    apply integrable_toReal_of_lintegral_ne_top (hMeasW n).aemeasurable
    rw [hMeanW n]
    exact ENNReal.one_ne_top
  have hMean (n : ℕ) : (∫ η, M n η ∂P) = 1 := by
    change (∫ η, (W n η).toReal ∂P) = 1
    rw [integral_toReal (hMeasW n).aemeasurable
      ((hFin n).mono (fun _ h => lt_top_iff_ne_top.mpr h)), hMeanW n]
    rfl
  have hCond := pointToPlane_martingale_property p ν β hExp P ω hMeas hIndep hLaw x
  have hMart : Martingale M (disorderFiltration ω hMeas) P := by
    constructor
    · intro n
      exact (hCond.1 n).ennreal_toReal.stronglyMeasurable
    · intro i n hin
      have hbridge := toReal_condLExp ((disorderFiltration ω hMeas) i)
        (hMeasW n).aemeasurable (show (∫⁻ η, W n η ∂P) ≠ ∞ by
          rw [hMeanW n]; exact ENNReal.one_ne_top)
      exact hbridge.symm.trans ((hCond.2 i n hin).fun_comp ENNReal.toReal)
  refine ⟨M, hInt, (fun _ _ => ENNReal.toReal_nonneg), hMean, hMart, ?_⟩
  have hAll : ∀ᵐ η ∂P, ∀ n : ℕ, W n η ≠ ∞ := ae_all_iff.mpr hFin
  filter_upwards [hAll] with η hη
  intro n
  exact ENNReal.ofReal_toReal (hη n)

end
end DirectedPolymer.Internal
