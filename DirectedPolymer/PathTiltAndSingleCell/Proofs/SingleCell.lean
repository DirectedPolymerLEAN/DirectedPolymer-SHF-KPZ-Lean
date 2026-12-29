module

public import DirectedPolymer.CoarseGraining
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.SizeBiasedDisorder
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
Use the translated weight at each starting cell. A single event on the
origin cell gives a two-valued weight. The cost and the weighted expectation
are controlled separately so the threshold is uniform over all models.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer.Internal.PathTiltAndSingleCell.Proofs
public section

theorem normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c) (θ C : ℝ)
  (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C),
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (hAbs : Integrable (fun r : ℝ => |r|) ν)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
      (g : ((ℕ+ × LatticeSite d) → ℝ) → ℝ)
      (hMeas : Measurable g) (hPos : ∀ η, 0 < g η),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
      (∫⁻ η, (ENNReal.ofReal (g η)) ^ (-θ / (1 - θ)) ∂P) ≤ ENNReal.ofReal C →
      (∀ x ∈ coarseLatticeCell l 0,
        (∫⁻ η, ENNReal.ofReal (g η) *
          normalizedPointToPlanePartitionFunction p ν β hExp η
            0 n.val (Nat.zero_le _) x ∂P) ≤ ENNReal.ofReal δ) →
      normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log (1 / 2) / (θ * (n.val : ℝ)) ∧
        normalizedFreeEnergy p ν β hExp hAbs < 0
) := by
  intro d c hc θ C hθ hθ1 hC
  obtain ⟨δ, hδ, hcrit⟩ :=
    normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction
      d c hc θ C hθ hθ1 hC
  refine ⟨δ, hδ, ?_⟩
  intro p hSub ν _ β hExp hAbs l n hn g hg hpos P hcost hsmall
  let ω := fun j (η : (ℕ+ × LatticeSite d) → ℝ) => η j
  have hm : ∀ j, Measurable (ω j) := fun j => measurable_pi_apply j
  have hi : iIndepFun ω P := iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
    (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
  have hl : ∀ j, IdentDistrib (ω j) id P ν := fun j =>
    ⟨(hm j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans Measure.map_id.symm⟩
  let z : LatticeSite d → LatticeSite d := fun i b => (l.val : ℤ) * i b
  let shift := fun i => environmentShift 0 (z i)
  have hs (i) := environmentShift_preserves_iid_law ν P ω hm hi hl 0 (z i)
  have hsMeas (i) : Measurable (shift i) := measurable_pi_iff.mpr (hs i).1
  have hsLaw (i) : IdentDistrib (shift i) id P P := (hs i).2.2.2
  refine hcrit p hSub ν β hExp hAbs l n hn (fun i => g ∘ shift i)
    (fun i => hg.comp (hsMeas i)) (fun i η => hpos (shift i η)) ?_ ?_
  · intro i
    exact ((hsLaw i).comp (hg.ennreal_ofReal.pow_const (-θ / (1 - θ)))).lintegral_eq.trans_le
      hcost
  · intro i x hx
    let y := x - z i
    have hy : y ∈ coarseLatticeCell l 0 := by
      intro b
      obtain ⟨hlo,hhi⟩ := hx b
      rw [mul_add, mul_one] at hhi
      simp only [y, Pi.sub_apply, z, Pi.zero_apply, mul_zero, zero_add, mul_one]
      exact ⟨sub_nonneg.mpr hlo, sub_lt_iff_lt_add.mpr (by rwa [add_comm])⟩
    let W := fun u η => normalizedPointToPlanePartitionFunction p ν β hExp η
      0 n.val (Nat.zero_le _) u
    have hw : Measurable (W y) :=
      (normalized_partitionFunctions_measurable p ν β hExp ω 0 n.val (Nat.zero_le _)
        (fun j _ _ => hm j) y).2
    have heq (η) : W y (shift i η) = W x η := by
      have hxy : z i + y = x := add_sub_cancel _ _
      simpa only [W, shift, zero_add, hxy] using
        (normalizedPartitionFunctions_environmentShift p ν β hExp η 0 (z i)
          0 n.val (Nat.zero_le _) y 0).2
    calc
      _ = ∫⁻ η, ENNReal.ofReal (g (shift i η)) * W y (shift i η) ∂P := by
        apply lintegral_congr
        intro η
        rw [heq]
        rfl
      _ ≤ _ := ((hsLaw i).comp (hg.ennreal_ofReal.mul hw)).lintegral_eq.trans_le
        (hsmall y hy)

theorem normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1),
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (hAbs : Integrable (fun r : ℝ => |r|) ν)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
      (A : Set ((ℕ+ × LatticeSite d) → ℝ)) (hA : MeasurableSet A),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
      P A ≤ ENNReal.ofReal ε →
      (∀ x ∈ coarseLatticeCell l 0,
        sizeBiasedDisorderMeasure p ν β hExp P (fun j η => η j)
          0 n.val (Nat.zero_le _) x Aᶜ ≤ ENNReal.ofReal ε) →
      normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log (1 / 2) / (θ * (n.val : ℝ)) ∧
        normalizedFreeEnergy p ν β hExp hAbs < 0
) := by
  intro d c hc θ hθ hθ1
  obtain ⟨δ,hδ,hcrit⟩ :=
    normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell
      d c hc θ 2 hθ hθ1 (by norm_num)
  let r := min (1 / 2 : ℝ) (δ / 2)
  let s := θ / (1 - θ)
  let ε := min r (r ^ s)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr' : r ≤ 1 / 2 := min_le_left _ _
  have hδ' : r ≤ δ / 2 := min_le_right _ _
  have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr s
  have hε : 0 < ε := lt_min hr hrs
  have hεr : ε ≤ r := min_le_left _ _
  have hεs : ε ≤ r ^ s := min_le_right _ _
  refine ⟨ε, hε, by linarith, ?_⟩
  intro p hSub ν _ β hExp hAbs l n hn A hA P hP htilt
  let g := A.piecewise (fun _ => r) (fun _ => (1 : ℝ))
  have hg : Measurable g := Measurable.piecewise hA measurable_const measurable_const
  have gon (η) (h : η ∈ A) : g η = r := Set.piecewise_eq_of_mem _ _ _ h
  have goff (η) (h : η ∈ Aᶜ) : g η = 1 := Set.piecewise_eq_of_notMem _ _ _ h
  have hpos (η) : 0 < g η := by
    by_cases h : η ∈ A
    · rwa [gon η h]
    · rw [goff η h]
      exact zero_lt_one
  refine hcrit p hSub ν β hExp hAbs l n hn g hg hpos ?_ ?_
  · let f := fun η => ENNReal.ofReal (g η) ^ (-θ / (1 - θ))
    have ha : (∫⁻ η in A, f η ∂P) ≤ 1 := by
      calc
        _ ≤ ∫⁻ _ in A, ENNReal.ofReal ((r ^ s)⁻¹) ∂P := by
          apply setLIntegral_mono' hA
          intro η hη
          dsimp only [f]
          rw [gon η hη, neg_div, ENNReal.ofReal_rpow_of_pos hr, Real.rpow_neg hr.le]
        _ = ENNReal.ofReal ((r ^ s)⁻¹) * P A := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((r ^ s)⁻¹) * ENNReal.ofReal (r ^ s) :=
          mul_le_mul_right (hP.trans (ENNReal.ofReal_le_ofReal hεs)) _
        _ = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hrs.ne', ENNReal.ofReal_one]
    have hb : (∫⁻ η in Aᶜ, f η ∂P) ≤ 1 := by
      calc
        _ ≤ ∫⁻ _ in Aᶜ, (1 : ℝ≥0∞) ∂P := by
          apply setLIntegral_mono' hA.compl
          intro η hη
          dsimp only [f]
          rw [goff η hη, ENNReal.ofReal_one, ENNReal.one_rpow]
        _ ≤ 1 := by rw [setLIntegral_const, one_mul]; exact prob_le_one
    change (∫⁻ η, f η ∂P) ≤ _
    rw [← lintegral_add_compl f hA]
    exact (add_le_add ha hb).trans (by norm_num)
  · intro x hx
    let ω := fun j (η : (ℕ+ × LatticeSite d) → ℝ) => η j
    have hi : iIndepFun ω P := iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
    have hl : ∀ j, IdentDistrib (ω j) id P ν := fun j =>
      ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable,
        (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans Measure.map_id.symm⟩
    let Pt := sizeBiasedDisorderMeasure p ν β hExp P ω 0 n.val (Nat.zero_le _) x
    have ht : IsProbabilityMeasure Pt :=
      (sizeBiasedDisorderMeasure_spec p ν β hExp P ω hi hl 0 n.val (Nat.zero_le _) x).1
    let f := fun η => ENNReal.ofReal (g η)
    have heq := lintegral_sizeBiasedDisorderMeasure p ν β hExp P ω hi hl
      0 n.val (Nat.zero_le _) x f hg.ennreal_ofReal.aemeasurable
    have ha : (∫⁻ η in A, f η ∂Pt) ≤ ENNReal.ofReal r := by
      calc
        _ ≤ ∫⁻ _ in A, ENNReal.ofReal r ∂Pt := by
          apply setLIntegral_mono' hA
          intro η hη
          simp only [f, gon η hη, le_refl]
        _ ≤ _ := by
          rw [setLIntegral_const]
          exact mul_le_of_le_one_right' prob_le_one
    have hb : (∫⁻ η in Aᶜ, f η ∂Pt) ≤ ENNReal.ofReal ε := by
      calc
        _ ≤ ∫⁻ _ in Aᶜ, (1 : ℝ≥0∞) ∂Pt := by
          apply setLIntegral_mono' hA.compl
          intro η hη
          simp only [f, goff η hη, ENNReal.ofReal_one, le_refl]
        _ ≤ _ := by rw [setLIntegral_const, one_mul]; exact htilt x hx
    calc
      _ = ∫⁻ η, f η ∂Pt := (lintegral_congr (fun _ => mul_comm _ _)).trans heq.symm
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal ε := by
        rw [← lintegral_add_compl f hA]
        exact add_le_add ha hb
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add hr.le hε.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)

theorem normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c),
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (hAbs : Integrable (fun r : ℝ => |r|) ν)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
      (A : Set ((ℕ+ × LatticeSite d) → ℝ)) (hA : MeasurableSet A),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
      P A ≤ ENNReal.ofReal ε →
      (∀ x ∈ coarseLatticeCell l 0,
        sizeBiasedDisorderMeasure p ν β hExp P (fun j η => η j)
          0 n.val (Nat.zero_le _) x Aᶜ ≤ ENNReal.ofReal ε) →
      normalizedFreeEnergy p ν β hExp hAbs ≤ -(2 * Real.log 2) / (n.val : ℝ) ∧
        normalizedFreeEnergy p ν β hExp hAbs < 0
) := by
  intro d c hc
  obtain ⟨ε, hε, hε1, hcrit⟩ :=
    normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell
      d c hc (1/2) (by norm_num) (by norm_num)
  refine ⟨ε, hε, hε1, ?_⟩
  intro p hSub ν _ β hExp hAbs l n hn A hA P hP htilt
  obtain ⟨h,hneg⟩ := hcrit p hSub ν β hExp hAbs l n hn A hA hP htilt
  refine ⟨h.trans_eq ?_, hneg⟩
  rw [one_div, Real.log_inv, div_mul_eq_div_div, div_inv_eq_mul]
  ring

end
end DirectedPolymer.Internal.PathTiltAndSingleCell.Proofs
