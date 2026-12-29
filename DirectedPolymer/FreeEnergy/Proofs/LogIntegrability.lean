module

public import DirectedPolymer.RandomEnvironment
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.Foundations.PointToPlanePartitionFunctionPositive
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology

namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- Replace a countable IID real field by measurable versions on one common full-measure event. -/
theorem exists_measurable_iid_version {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (P : Measure Ω) (ν : Measure ℝ) (ω : ι → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P) :
    ∃ f : ι → Ω → ℝ, (∀ j, Measurable (f j)) ∧
      iIndepFun f P ∧ (∀ j, IdentDistrib (f j) id P ν) ∧
      ∀ᵐ η ∂P, ∀ j, ω j η = f j η := by
  let f (j : ι) := (hLaw j).aemeasurable_fst.mk (ω j)
  have heq (j : ι) : ω j =ᵐ[P] f j := (hLaw j).aemeasurable_fst.ae_eq_mk
  refine ⟨f, fun j => (hLaw j).aemeasurable_fst.measurable_mk,
    (iIndepFun_congr heq).mp hIndep, ?_, ae_all_iff.mpr heq⟩
  intro j
  exact ((IdentDistrib.of_ae_eq (hLaw j).aemeasurable_fst (heq j)).symm).trans (hLaw j)

/-- Logarithm of the strictly positive weight along a fixed finite path. -/
theorem log_normalized_pathWeight {d : ℕ+}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n : ℕ) (x : LatticeSite d)
    (a : PathIncrements d (n - 0)) :
    Real.log (pathWeight (normalizedGibbsFactor ν β hExp ω) 0 n (Nat.zero_le n) x a).val =
      ∑ j : Fin (n - 0),
        (β * ω (pathArrival 0 n (Nat.zero_le n) x a j) - cgf id ν β) := by
  change Real.log (∏ j : Fin (n - 0), Real.exp
    (β * ω (pathArrival 0 n (Nat.zero_le n) x a j) - cgf id ν β)) = _
  rw [Real.log_prod]
  · simp only [Real.log_exp]
  · intro j _
    exact (Real.exp_pos _).ne'

/-- A positive reference path supplies an integrable lower bound for the random logarithm. -/
theorem log_integrable_measurable_field {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j))
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (n : ℕ) :
    (∀ᵐ η ∂P, 0 < normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x ∧
      normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x < ⊤) ∧
    Integrable (fun η => Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal)) P := by
  classical
  let W (η : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 n (Nat.zero_le n) x
  have hm := pointToPlane_first_moment p ν β hExp P ω hMeas hIndep hLaw
    0 n (Nat.zero_le n) x
  have hpos (η : Ω) : 0 < W η := by
    rw [show W η = pointToPlanePartitionFunction p
      (normalizedGibbsFactor ν β hExp (fun j => ω j η)) 0 n (Nat.zero_le n) x from
      normalized_pointToPlane_eq p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le n) x]
    exact pointToPlanePartitionFunction_pos _ _ _ _ _ _
  have hfin : ∀ᵐ η ∂P, W η ≠ ⊤ := hm.2.2
  have hWint : Integrable (fun η => (W η).toReal) P := by
    apply integrable_toReal_of_lintegral_ne_top hm.1.aemeasurable
    rw [hm.2.1]
    exact ENNReal.one_ne_top
  obtain ⟨u, hu⟩ := p.support_nonempty
  let a : PathIncrements d (n - 0) := fun _ => u
  let r : ℝ≥0∞ := referencePathProbability p a
  have hrpos : 0 < r := by
    apply pos_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => (p.mem_support_iff u).mp hu)
  have hrfin : r ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt (ENNReal.le_tsum
      (f := fun b : PathIncrements d (n - 0) => referencePathProbability p b) a)
      (by rw [referencePathProbability_total]; exact ENNReal.one_lt_top))
  have hrreal : 0 < r.toReal := ENNReal.toReal_pos hrpos.ne' hrfin
  let B (η : Ω) := Real.log r.toReal + ∑ j : Fin (n - 0),
    (β * ω (pathArrival 0 n (Nat.zero_le n) x a j) η - cgf id ν β)
  have hcoord (j : ℕ+ × LatticeSite d) : Integrable (ω j) P :=
    (hLaw j).integrable_iff.mpr (hAbs.mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun r : ℝ => le_of_eq (Real.norm_eq_abs r)))
  have hBint : Integrable B P := by
    apply Integrable.add (integrable_const _)
    exact integrable_finsetSum _ (fun j _ => ((hcoord _).const_mul β).sub (integrable_const _))
  have hlower : ∀ᵐ η ∂P, B η ≤ Real.log (W η).toReal := by
    filter_upwards [hfin] with η hη
    let w := (pathWeight (normalizedGibbsFactor ν β hExp (fun j => ω j η))
      0 n (Nat.zero_le n) x a).val
    have hw : 0 < w := (pathWeight (normalizedGibbsFactor ν β hExp (fun j => ω j η))
      0 n (Nat.zero_le n) x a).property
    have hle : r * ENNReal.ofReal w ≤ W η := by
      change unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp
        (fun j => ω j η)) 0 n (Nat.zero_le n) x a ≤ W η
      change _ ≤ normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x
      rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum]
      exact ENNReal.le_tsum a
    have hleReal : r.toReal * w ≤ (W η).toReal := by
      have h := ENNReal.toReal_mono hη hle
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le] using h
    calc
      B η = Real.log (r.toReal * w) := by
        rw [Real.log_mul hrreal.ne' hw.ne']
        exact congrArg (Real.log r.toReal + ·) (log_normalized_pathWeight ν β hExp
          (fun j => ω j η) n x a).symm
      _ ≤ Real.log (W η).toReal := Real.log_le_log (mul_pos hrreal hw) hleReal
  refine ⟨hfin.mono (fun η hη => ⟨hpos η, lt_top_iff_ne_top.mpr hη⟩), ?_⟩
  exact integrable_of_le_of_le hm.1.ennreal_toReal.log.aestronglyMeasurable
    hlower (Eventually.of_forall fun η => Real.log_le_self ENNReal.toReal_nonneg) hBint hWint

/-- The exact approved finiteness and integrability assertion for an AE-measurable IID field. -/
theorem ae_pos_finite_and_integrable_log : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  (∀ᵐ η ∂P, ∀ (x : LatticeSite d) (n : ℕ),
    0 < (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ∧
      (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) < ⊤) ∧
  ∀ (x : LatticeSite d) (n : ℕ),
    Integrable (fun η => Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal)) P
) := by
  intro d Ω instΩ p ν instν β hExp hAbs P instP ω hLaw hIndep
  obtain ⟨f, hMeas, hI, hL, heq⟩ := exists_measurable_iid_version P ν ω hLaw hIndep
  have hnew (x : LatticeSite d) (n : ℕ) :=
    log_integrable_measurable_field p ν β hExp hAbs P f hMeas hI hL x n
  have hall : ∀ᵐ η ∂P, ∀ (x : LatticeSite d) (n : ℕ),
      0 < normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => f j η) 0 n (Nat.zero_le n) x ∧
      normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => f j η) 0 n (Nat.zero_le n) x < ⊤ := by
    apply ae_all_iff.mpr
    intro x
    exact ae_all_iff.mpr (fun n => (hnew x n).1)
  constructor
  · filter_upwards [heq, hall] with η hη hηall
    intro x n
    have hfield : (fun j => ω j η) = (fun j => f j η) := funext hη
    simpa only [hfield] using hηall x n
  · intro x n
    apply (hnew x n).2.congr
    filter_upwards [heq] with η hη
    have hfield : (fun j => ω j η) = (fun j => f j η) := funext hη
    rw [hfield]

end
end DirectedPolymer.Internal.FreeEnergy
