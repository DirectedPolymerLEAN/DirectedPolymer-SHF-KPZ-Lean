module

public import DirectedPolymer.GaussianPartitionFunction.Providers.Support.Finite
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open Critical2DKPZ (IsEhrhardType)
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianPartitionFunction
public section

/-- Give each pair of a starting site and a sequence of increments its reference
mass. All terms use a single environment. -/
theorem path_expansion {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p π : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (m n : ℕ) (hmn : m ≤ n) (f : (ℕ+ × LatticeSite d) → Ω → ℝ) :
    let W : Ω → ℝ≥0∞ := fun η =>
      ∑' x : LatticeSite d, π x * normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => f j η) m n hmn x
    ∃ q : PMF (LatticeSite d × PathIncrements d (n - m)),
    ∀ η, W η = ∑' i, q i * ENNReal.ofReal (Real.exp
      (∑ j, (β * f (pathArrival m n hmn i.1 i.2 j) η - cgf id ν β))) := by
  let A := fun i : LatticeSite d × PathIncrements d (n - m) =>
    π i.1 * referencePathProbability p i.2
  have hA : ∑' i, A i = 1 := by
    unfold A
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, referencePathProbability_total, mul_one]
    exact π.tsum_coe
  refine ⟨⟨A, ENNReal.summable.hasSum_iff.mpr hA⟩, ?_⟩
  intro η
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro x
  rw [(normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights
    p ν β hExp (fun j => f j η) m n hmn x x).2, pointToPlanePartitionFunction_eq_tsum,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  rw [Real.exp_sum, unnormalizedPolymerWeight, ← mul_assoc]
  rfl

/-- Normalization and the log law for a jointly measurable version of the field. -/
theorem measurable_field {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p π : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hs : IsEhrhardType (ν.map (fun r => β * r)))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : (ℕ+ × LatticeSite d) → Ω → ℝ) (hf : ∀ j, Measurable (f j))
    (hi : iIndepFun f P) (hl : ∀ j, IdentDistrib (f j) id P ν)
    (m n : ℕ) (hmn : m ≤ n) :
    let W : Ω → ℝ≥0∞ := fun η =>
      ∑' x : LatticeSite d, π x * normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => f j η) m n hmn x
    Measurable W ∧ (∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤) ∧
      (∫⁻ η, W η ∂P) = 1 ∧ IsEhrhardType (P.map fun η => Real.log (W η).toReal) := by
  let Z := fun (x : LatticeSite d) η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => f j η) m n hmn x
  let W := fun η => ∑' x, π x * Z x η
  have hz := normalizedPointToPlanePartitionFunction_first_moment p ν β hExp P f hf hi hl m n hmn
  have hm (x) : Measurable (Z x) := (hz x).1
  have hw : Measurable W := by unfold W; fun_prop
  have hone : (∫⁻ η, W η ∂P) = 1 := by
    unfold W
    rw [lintegral_tsum (f := fun x η => π x * Z x η) (by fun_prop)]
    refine Eq.trans (tsum_congr fun x => ?_) π.tsum_coe
    rw [lintegral_const_mul _ (hm x), show (∫⁻ η, Z x η ∂P) = 1 from (hz x).2.1, mul_one]
  have ht : ∀ᵐ η ∂P, W η < ⊤ := ae_lt_top hw (by rw [hone]; exact ENNReal.one_ne_top)
  refine ⟨hw, ?_, hone, ?_⟩
  · obtain ⟨x, hx⟩ := π.support_nonempty
    filter_upwards [ht] with η hη
    refine ⟨lt_of_lt_of_le ?_ (ENNReal.le_tsum (f := fun y => π y * Z y η) x), hη⟩
    apply ENNReal.mul_pos ((π.mem_support_iff _).mp hx)
    unfold Z
    rw [(normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights
      p ν β hExp (fun j => f j η) m n hmn x x).2]
    exact (pointToPlanePartitionFunction_pos ..).ne'
  · obtain ⟨q, hq⟩ := path_expansion p π ν β hExp m n hmn f
    exact countable_paths hf hi hl β (cgf id ν β) hs q
      (fun i => pathArrival m n hmn i.1 i.2) W hq hw ht

theorem averaged_law : (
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
  AEMeasurable W P ∧ (∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤) ∧
  Integrable (fun η => (W η).toReal) P ∧ (∫ η, (W η).toReal ∂P) = 1 ∧
  IsEhrhardType (P.map F)
) := by
  intro d Ω _ p π ν _ β hExp hSite P _ ω hIndep hLaw m n hmn
  let W := fun (f : (ℕ+ × LatticeSite d) → Ω → ℝ) (η : Ω) =>
    ∑' x, π x * normalizedPointToPlanePartitionFunction p ν β hExp (fun j => f j η) m n hmn x
  obtain ⟨f, hf, hi, hl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hLaw hIndep
  have heq : W ω =ᵐ[P] W f := by
    filter_upwards [he] with η hη
    unfold W
    rw [show (fun j => ω j η) = fun j => f j η from funext hη]
  obtain ⟨hm, hpt, hone, hlog⟩ := measurable_field p π ν β hExp hSite P f hf hi hl m n hmn
  have ha : AEMeasurable (W ω) P := hm.aemeasurable.congr heq.symm
  have hp : ∀ᵐ η ∂P, 0 < W ω η ∧ W ω η < ⊤ := by
    filter_upwards [heq, hpt] with η hη h
    rwa [hη]
  have hew : (∫⁻ η, W ω η ∂P) = 1 := (lintegral_congr_ae heq).trans hone
  refine ⟨ha, hp, integrable_toReal_of_lintegral_ne_top ha ?_, ?_, ?_⟩
  · rw [hew]
    exact ENNReal.one_ne_top
  · rw [integral_toReal ha (hp.mono fun _ h => h.2), hew, ENNReal.toReal_one]
  · have heF : (fun η => Real.log (W ω η).toReal) =ᵐ[P]
        (fun η => Real.log (W f η).toReal) :=
      heq.mono fun _ h => congrArg (fun w : ℝ≥0∞ => Real.log w.toReal) h
    exact (Measure.map_congr heF).symm ▸ hlog

end
end DirectedPolymer.Internal.GaussianPartitionFunction
