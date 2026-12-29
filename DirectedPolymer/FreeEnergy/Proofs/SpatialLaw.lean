module

public import DirectedPolymer.FreeEnergy.Proofs.ExpectedLogBounds
public import DirectedPolymer.DisorderPhases
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod

/-! Spatial laws and independent resampling. The resampling argument is adapted
from the local Path Overlap `Internal/IidEnvironment.lean`; no paper module is imported. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergy
@[expose] public section

noncomputable def resample {α J : Type*} (S : Set J) (X : J → α → ℝ) (j : J) (w : α × α) : ℝ :=
  if j ∈ S then X j w.2 else X j w.1

theorem measurable_resample {α J : Type*} [MeasurableSpace α] (S : Set J)
    {X : J → α → ℝ} (hm : ∀ j, Measurable (X j)) (j : J) :
    Measurable (resample S X j) := by
  change Measurable (fun w => resample S X j w)
  by_cases hj : j ∈ S
  · simpa only [resample, ite_eq_left hj, Function.comp_def] using (hm j).comp measurable_snd
  · simpa only [resample, ite_eq_right hj, Function.comp_def] using (hm j).comp measurable_fst

theorem integrable_resample {α J : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (S : Set J)
    {X : J → α → ℝ} (hi : ∀ j, Integrable (X j) P) (j : J) :
    Integrable (resample S X j) (P.prod P) := by
  change Integrable (fun w => resample S X j w) (P.prod P)
  by_cases hj : j ∈ S
  · simpa only [resample, ite_eq_left hj, Function.comp_def] using
      (measurePreserving_snd (μ := P) (ν := P)).integrable_comp (hi j).aestronglyMeasurable
        |>.2 (hi j)
  · simpa only [resample, ite_eq_right hj, Function.comp_def] using
      (measurePreserving_fst (μ := P) (ν := P)).integrable_comp (hi j).aestronglyMeasurable
        |>.2 (hi j)

theorem identDistrib_resample {α J : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (S : Set J) {X : J → α → ℝ} (hm : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) :
    IdentDistrib (fun z j => X j z) (fun w j => resample S X j w) P (P.prod P) := by
  let F (z : α) (j : (Sᶜ : Set J)) := X j.val z
  let G (z : α) (j : S) := X j.val z
  have hF : Measurable F := Measurable.of_eval fun j => hm j.val
  have hG : Measurable G := Measurable.of_eval fun j => hm j.val
  have hind' : IndepFun F G P := hind.indepFun_set _ _ disjoint_compl_left hm
  have hV : Measurable (Prod.map F G) :=
    (hF.comp measurable_fst).prodMk (hG.comp measurable_snd)
  have hDist : IdentDistrib (fun z => (F z, G z)) (Prod.map F G) P (P.prod P) :=
    ⟨(hF.prodMk hG).aemeasurable, hV.aemeasurable,
      (hind'.map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).trans
        (Measure.map_prod_map P P hF hG)⟩
  let join (w : ((Sᶜ : Set J) → ℝ) × (S → ℝ)) (j : J) :=
    if h : j ∈ S then w.2 ⟨j, h⟩ else w.1 ⟨j, h⟩
  have hJoin : Measurable join := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ S
    · simpa only [join, dite_eq_left hj, Function.comp_def] using
        (measurable_pi_apply (⟨j, hj⟩ : S)).comp
          (measurable_snd : Measurable (Prod.snd : ((Sᶜ : Set J) → ℝ) × (S → ℝ) → S → ℝ))
    · simpa only [join, dite_eq_right hj, Function.comp_def] using
        (measurable_pi_apply (⟨j, hj⟩ : (Sᶜ : Set J))).comp
          (measurable_fst : Measurable (Prod.fst : ((Sᶜ : Set J) → ℝ) × (S → ℝ) → (Sᶜ : Set J) → ℝ))
  have h1 : join ∘ (fun z => (F z, G z)) = (fun z j => X j z) := by
    funext z j
    by_cases hj : j ∈ S <;> simp [join, hj, F, G]
  have h2 : join ∘ Prod.map F G = (fun w j => resample S X j w) := by
    funext w j
    by_cases hj : j ∈ S <;> simp [join, resample, hj, F, G]
  rw [← h1, ← h2]
  exact hDist.comp hJoin


/-- Expected logarithms are independent of time and space origins. -/
theorem expected_log_shift_eq {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j))
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m n : ℕ) (x : LatticeSite d) :
    IdentDistrib
      (fun η => Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x).toReal))
      (fun η => Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) 0).toReal)) P P := by
  have hshift := environmentShift_preserves_iid_law ν P ω hMeas hIndep hLaw m x
  have hF : Measurable (fun ξ : (ℕ+ × LatticeSite d) → ℝ =>
      Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp ξ
        0 n (Nat.zero_le n) 0).toReal)) :=
    ((normalized_partitionFunctions_measurable p ν β hExp
      (fun j (ξ : (ℕ+ × LatticeSite d) → ℝ) => ξ j) 0 n (Nat.zero_le n) (fun j _ _ => measurable_pi_apply j) 0).2).ennreal_toReal.log
  have heq :
      (fun η => Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x).toReal)) =
      (fun η => Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (environmentShift m x (fun j => ω j η)) 0 n (Nat.zero_le n) 0).toReal)) := by
    funext η
    have h := (normalizedPartitionFunctions_environmentShift p ν β hExp
      (fun j => ω j η) m x 0 n (Nat.zero_le n) 0 0).2
    simpa only [Nat.add_zero, add_zero] using
      congrArg (fun t : ℝ≥0∞ => Real.log t.toReal) h.symm
  rw [heq]
  exact hshift.2.2.2.comp hF

/-- Spatial stationarity for the exact approved expected free-energy definition. -/
theorem normalizedFiniteFreeEnergy_eq_origin {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    (x : LatticeSite d) (N : ℕ+) :
    normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N =
      normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep 0 N := by
  obtain ⟨f, hMeas, hI, hL, heq⟩ := exists_measurable_iid_version P ν ω hLaw hIndep
  have he (y : LatticeSite d) :
      (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le _) y).toReal) ∂P) =
      (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => f j η) 0 (N : ℕ) (Nat.zero_le _) y).toReal) ∂P) := by
    apply integral_congr_ae
    filter_upwards [heq] with η hη
    rw [show (fun j => ω j η) = (fun j => f j η) from funext hη]
  unfold normalizedFiniteFreeEnergy
  rw [he x, he 0]
  apply congrArg (· / (N : ℝ))
  simpa only [Nat.zero_add] using
    (expected_log_shift_eq p ν β hExp P f hMeas hI hL 0 N x).integral_eq

end
end DirectedPolymer.Internal.FreeEnergy
