module

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.Visits
import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.A
import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.SiteIBP
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Sum the Gaussian identity at a fixed arrival time. Absolute integrability
of a dominating function for the finite sums permits countably many sites. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
open DirectedPolymer.Internal.GibbsOverlap
public section

private theorem site_sum_integral {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {P : Measure Ω} (F : ι → Ω → ℝ) (U D : Ω → ℝ) (hi : ∀ y, Integrable (F y) P)
    (hD : Integrable D P)
    (hb : ∀ᵐ η ∂P, ∀ S : Finset ι, ‖∑ y ∈ S, F y η‖ ≤ D η)
    (hc : ∀ᵐ η ∂P, HasSum (fun y => F y η) (U η)) :
    HasSum (fun y => ∫ η, F y η ∂P) (∫ η, U η ∂P) := by
  let G := fun (S : Finset ι) η => ∑ y ∈ S, F y η
  have hG (S : Finset ι) : Integrable (G S) P := integrable_finsetSum _ fun y _ => hi y
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := P)
    (F := G) (f := U) (l := atTop) D
    (Eventually.of_forall fun S => (hG S).aestronglyMeasurable)
    (Eventually.of_forall fun S => hb.mono fun _ ha => ha S)
    hD (hc.mono fun _ h => h)
  exact hlim.congr' (Eventually.of_forall fun S => integral_finsetSum S (fun y _ => hi y))

private theorem visit_update_derivative {d : ℕ+} (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (n : ℕ) (β : ℝ) (i : Fin (n - 0)) (y : LatticeSite d)
    (z : ℕ+ × LatticeSite d → ℝ) (hf : partition p x n β z ≠ ∞) :
    let q := fun r => visit p x n β i y (Function.update z (clock n i, y) r)
    ∀ r, HasDerivAt q (β * q r * (1 - q r)) r := by
  intro q
  obtain ⟨hfin, h⟩ := hasDerivAt_polymerVisitProbability_update p β z 0 n (Nat.zero_le _) x
    hf (clock n i) (clock n i).property (arrival n i).property.2 y
  have he : q = fun r =>
      polymerVisitProbability p (gibbsFactor β (Function.update z (clock n i, y) r))
        0 n (Nat.zero_le _) x (hfin r) (arrival n i) y :=
    funext fun r => visit_eq p x n β _ (hfin r) i y
  rw [he]
  exact h

theorem site_slice {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (x : LatticeSite d) (n : ℕ) (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : ℝ) (v : ℝ≥0) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
    (β : ℝ) (i : Fin (n - 0))
    (hf : ∀ᵐ η ∂P, partition p x n β (fun j => ω j η) ≠ ∞)
    (D U : Ω → ℝ) (hi : Integrable D P)
    (hb : ∀ᵐ η ∂P, ∀ S : Finset (LatticeSite d),
       ‖∑ y ∈ S, ω (clock n i,y) η * visit p x n β i y (fun j => ω j η)‖ ≤ D η)
    (hc : ∀ᵐ η ∂P, HasSum (fun y => ω (clock n i,y) η * visit p x n β i y (fun j => ω j η)) (U η)) :
    (∫ η, U η ∂P) = μ + (v:ℝ)*β*(1 - ∫ η, (∑' y, (visit p x n β i y (fun j => ω j η))^2) ∂P) := by
  let X := fun η j => ω j η
  let Q := fun y η => visit p x n β i y (X η)
  let L := fun y η => ω (clock n i,y) η * Q y η
  let S := fun y η => (Q y η)^2
  have hQ (y : LatticeSite d) : Measurable (Q y) :=
    (meas_visit p x n β i y).comp (Measurable.of_eval hMeas)
  have h0 (y : LatticeSite d) (η : Ω) : 0 ≤ Q y η := (visit_bounds p x n β i y (X η)).1
  have h1 (y : LatticeSite d) (η : Ω) : Q y η ≤ 1 := (visit_bounds p x n β i y (X η)).2
  have hn (y : LatticeSite d) (η : Ω) : ‖Q y η‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (h0 y η)]
    exact h1 y η
  have hs (y : LatticeSite d) (η : Ω) : S y η ≤ Q y η := by
    rw [show S y η = Q y η * Q y η from sq _]
    exact mul_le_of_le_one_right (h0 y η) (h1 y η)
  have hiq (y : LatticeSite d) : Integrable (Q y) P :=
    (integrable_const (1:ℝ)).mono' (hQ y).aestronglyMeasurable (ae_of_all P (hn y))
  have hil (y : LatticeSite d) : Integrable (L y) P := by
    have hiw := (hLaw (clock n i,y)).integrable_iff.mpr
      ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp))
    exact hiw.mul_bdd (hQ y).aestronglyMeasurable (ae_of_all P (hn y))
  have his (y : LatticeSite d) : Integrable (S y) P :=
    (hiq y).mono_nonneg ((hQ y).pow_const 2).aestronglyMeasurable
      (ae_of_all P fun η => sq_nonneg (Q y η)) (ae_of_all P (hs y))
  have norm : ∀ᵐ η ∂P, HasSum (fun y => Q y η) 1 := by
    filter_upwards [hf] with η hη
    simp only [Q, X, visit_eq p x n β _ hη]
    have h := visit_normalization p _ 0 n (Nat.zero_le _) x hη (arrival n i)
    exact h.2.1 ▸ h.1.hasSum
  have hbq : ∀ᵐ η ∂P, ∀ A : Finset (LatticeSite d), ‖∑ y ∈ A, Q y η‖ ≤ 1 := by
    filter_upwards [norm] with η hη
    intro A
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun y _ => h0 y η)]
    exact sum_le_hasSum A (fun y _ => h0 y η) hη
  have hbs : ∀ᵐ η ∂P, ∀ A : Finset (LatticeSite d), ‖∑ y ∈ A, S y η‖ ≤ 1 := by
    filter_upwards [norm] with η hη
    intro A
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun y _ => sq_nonneg (Q y η))]
    exact (Finset.sum_le_sum fun y _ => hs y η).trans (sum_le_hasSum A (fun y _ => h0 y η) hη)
  have hcs : ∀ᵐ η ∂P, HasSum (fun y => S y η) (∑' y, S y η) :=
    norm.mono fun η hη => (Summable.of_nonneg_of_le (fun y => sq_nonneg (Q y η))
      (fun y => hs y η) hη.summable).hasSum
  have eQ := site_sum_integral Q (fun _ => 1) _ hiq (integrable_const _) hbq norm
  have eS := site_sum_integral S (fun η => ∑' y, S y η) _ his (integrable_const _) hbs hcs
  have eL := site_sum_integral L U D hil hi hb hc
  rw [integral_const, probReal_univ, one_smul] at eQ
  have e := (eQ.mul_left μ).add ((eQ.sub eS).mul_left ((v:ℝ)*β))
  rw [mul_one] at e
  have ee (y : LatticeSite d) :
      (∫ η, L y η ∂P) = μ * (∫ η, Q y η ∂P) +
      (v:ℝ)*β*((∫ η, Q y η ∂P) - (∫ η, S y η ∂P)) := by
    have h := site_ibp P μ v ω hMeas hIndep hLaw (clock n i,y) β (visit p x n β i y)
      (meas_visit p x n β i y) (visit_bounds p x n β i y)
      (hf.mono fun η hη => visit_update_derivative p x n β i y (X η) hη)
    change (∫ η, (ω (clock n i,y) η - μ) * Q y η ∂P) =
      (v:ℝ)*β*(∫ η, Q y η * (1 - Q y η) ∂P) at h
    have hel (η : Ω) : (ω (clock n i,y) η - μ) * Q y η = L y η - μ * Q y η :=
      sub_mul _ _ _
    have her (η : Ω) : Q y η * (1 - Q y η) = Q y η - S y η := by
      dsimp only [S]
      ring
    simp_rw [hel, her] at h
    rw [integral_sub (hil y) ((hiq y).const_mul μ), integral_const_mul,
      integral_sub (hiq y) (his y)] at h
    exact sub_eq_iff_eq_add'.mp h
  exact eL.unique (e.congr_fun ee)

end
end DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs
