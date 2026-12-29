module

public import DirectedPolymer.GaussianPartitionFunction.Providers.Support.Mixture
public import DirectedPolymer.GaussianPartitionFunction.Providers.Support.Second
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
public import DirectedPolymer.Frozen.GaussianConvexity.G4
public import DirectedPolymer.Frozen.GaussianConvexity.M1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open Critical2DKPZ (IsEhrhardType)
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianPartitionFunction
public section

/-- Apply the Ehrhard moment bounds to the law of the logarithm. All
conversions of real powers use the same positive, finite event. -/
theorem transfer {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℝ≥0∞) (ha : AEMeasurable W P) (hp : ∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤)
    (hone : (∫ η, (W η).toReal ∂P) = 1)
    (hlaw : IsEhrhardType (P.map fun η => Real.log (W η).toReal)) :
    let F : Ω → ℝ := fun η => Real.log (W η).toReal
    Integrable (fun η => (F η) ^ 2) P ∧
    Var[F; P] ≤ -2 * (∫ η, F η ∂P) ∧
    (∀ q : ℝ, 0 ≤ q →
      Integrable (fun η => (W η).toReal ^ (-q)) P ∧
      Real.log (∫ η, (W η).toReal ^ (-q) ∂P) ≤
        -q * (∫ η, F η ∂P) + q ^ 2 / 2 * Var[F; P]) ∧
    (Integrable (fun η => (W η).toReal ^ 2) P →
      -2 * (∫ η, F η ∂P) ≤ Real.log (∫ η, (W η).toReal ^ 2 ∂P) ∧
      ∀ q : ℝ, 0 ≤ q → (∫ η, (W η).toReal ^ (-q) ∂P) ≤
        (∫ η, (W η).toReal ^ 2 ∂P) ^ (q * (q + 1) / 2)) := by
  let F := fun η => Real.log (W η).toReal
  have hf : AEMeasurable F P := ha.ennreal_toReal.log
  have hpos : ∀ᵐ η ∂P, 0 < (W η).toReal :=
    hp.mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.ne
  have hn : (∫ x, Real.exp x ∂P.map F) = 1 := by
    rw [integral_map hf (by fun_prop)]
    exact (integral_congr_ae (hpos.mono fun _ h => Real.exp_log h)).trans hone
  have hpow (r : ℝ) : ((fun x : ℝ => Real.exp (r * x)) ∘ F) =ᵐ[P]
      fun η => (W η).toReal ^ r := by
    filter_upwards [hpos] with η hη
    simp only [Function.comp_apply, Real.rpow_def_of_pos hη, F, mul_comm r]
  have hmean (r : ℝ) : (∫ x, Real.exp (r * x) ∂P.map F) =
      ∫ η, (W η).toReal ^ r ∂P := by
    rw [integral_map hf (by fun_prop)]
    exact integral_congr_ae (hpow r)
  obtain ⟨hint, hv, hinv, htwo⟩ := isEhrhardType_normalized_moment_bounds (P.map F) hlaw hn
  have hi : (∫ x, x ∂P.map F) = ∫ η, F η ∂P := integral_map hf (by fun_prop)
  have hvar : Var[id; P.map F] = Var[F; P] := variance_map (by fun_prop) hf
  rw [hi, hvar] at hv
  refine ⟨(integrable_map_measure (by fun_prop) hf).mp hint, hv, ?_, ?_⟩
  · intro q hq
    have hq' := integrable_exp_mul_of_isEhrhardType hlaw (neg_nonpos.mpr hq)
    have h := hinv q hq
    rw [hmean, hi, hvar] at h
    exact ⟨((integrable_map_measure (by fun_prop) hf).mp hq').congr (hpow (-q)), h⟩
  · intro hsq
    have heq : ((fun x : ℝ => Real.exp (2 * x)) ∘ F) =ᵐ[P]
        fun η => (W η).toReal ^ 2 := by simpa only [Real.rpow_two] using hpow 2
    have hm2 : (∫ x, Real.exp (2 * x) ∂P.map F) =
        ∫ η, (W η).toReal ^ 2 ∂P := by simpa only [Real.rpow_two] using hmean 2
    obtain ⟨ha', hb⟩ := htwo ((integrable_map_measure (by fun_prop) hf).mpr (hsq.congr heq.symm))
    rw [hm2, hi] at ha'
    refine ⟨by linarith, ?_⟩
    intro q hq
    have h := hb q hq
    rwa [hm2, hmean] at h

theorem averaged_moments : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p π : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hSite : IsEhrhardType (ν.map (fun r => β * r)))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n),
  let W : Ω → ℝ≥0∞ := fun η =>
    ∑' x : LatticeSite d, π x * normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x
  let F : Ω → ℝ := fun η => Real.log (W η).toReal
  Integrable (fun η => (F η) ^ 2) P ∧
  Var[F; P] ≤ -2 * (∫ η, F η ∂P) ∧
  (∀ q : ℝ, 0 ≤ q →
    Integrable (fun η => (W η).toReal ^ (-q)) P ∧
    Real.log (∫ η, (W η).toReal ^ (-q) ∂P) ≤
      -q * (∫ η, F η ∂P) + q ^ 2 / 2 * Var[F; P]) ∧
  ((m = n ∨ Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν) →
    Integrable (fun η => (W η).toReal ^ 2) P ∧
    -2 * (∫ η, F η ∂P) ≤ Real.log (∫ η, (W η).toReal ^ 2 ∂P) ∧
    ∀ q : ℝ, 0 ≤ q → (∫ η, (W η).toReal ^ (-q) ∂P) ≤
      (∫ η, (W η).toReal ^ 2 ∂P) ^ (q * (q + 1) / 2))
) := by
  intro d Ω _ p π ν _ β hExp hSite P _ ω hIndep hLaw m n hmn
  let W := fun η => ∑' x, π x * normalizedPointToPlanePartitionFunction
    p ν β hExp (fun j => ω j η) m n hmn x
  obtain ⟨ha, hp, _, h1, hl⟩ :=
    averaged_law
      p π ν β hExp hSite P ω hIndep hLaw m n hmn
  obtain ⟨hf, hv, hinv, htwo⟩ := transfer P W ha hp h1 hl
  refine ⟨hf, hv, hinv, ?_⟩
  intro ht
  have hsq := (averaged_square p π ν β hExp P ω hIndep hLaw m n hmn ht).1
  exact ⟨hsq, htwo hsq⟩

end
end DirectedPolymer.Internal.GaussianPartitionFunction
