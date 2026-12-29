module

public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FreeEnergy.NormalizedFiniteFreeEnergy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology

namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- Finite Jensen inequality in a form that only takes the logarithm of the final upper bound. -/
theorem sum_weighted_log_le_log {ι : Type*} (S : Finset ι) (w X : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1)
    (hX : ∀ i ∈ S, 0 < X i) (T : ℝ) (hT : (∑ i ∈ S, w i * X i) ≤ T) :
    (∑ i ∈ S, w i * Real.log (X i)) ≤ Real.log T := by
  have hj := convexOn_exp.map_sum_le (t := S) (w := w)
    (p := fun i => Real.log (X i)) hw hs (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  have heq : (∑ i ∈ S, w i * Real.exp (Real.log (X i))) = ∑ i ∈ S, w i * X i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.exp_log (hX i hi)]
  rw [heq] at hj
  have hlog := Real.log_le_log (Real.exp_pos _) (hj.trans hT)
  simpa only [Real.log_exp] using hlog

/-- A countable positive mixture with a common mean logarithm has at least that expected logarithm.
The finite-mixture proof avoids assuming a summability or entropy bound on logarithmic coefficients. -/
theorem expected_log_countable_mixture_ge_ae {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ι → ℝ≥0∞) (hr : (∑' i, r i) = 1)
    (X : ι → Ω → ℝ) (hXpos : ∀ᵐ η ∂P, ∀ i, 0 < X i η)
    (W : Ω → ℝ≥0∞) (hWfin : ∀ᵐ η ∂P, W η ≠ ⊤)
    (hWlower : ∀ᵐ η ∂P, (∑' i, r i * ENNReal.ofReal (X i η)) ≤ W η)
    (hWlog : Integrable (fun η => Real.log (W η).toReal) P)
    (hXlog : ∀ i, Integrable (fun η => Real.log (X i η)) P)
    (c : ℝ) (hXmean : ∀ i, (∫ η, Real.log (X i η) ∂P) = c) :
    c ≤ ∫ η, Real.log (W η).toReal ∂P := by
  classical
  have hrfin (i : ι) : r i ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt (ENNReal.le_tsum i)
      (by rw [hr]; exact ENNReal.one_lt_top))
  have hrreal : (∑' i, (r i).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq hrfin, hr, ENNReal.toReal_one]
  have hfinite (S : Finset ι) :
      (∑ i ∈ S, (r i).toReal) ≤ Real.exp ((∫ η, Real.log (W η).toReal ∂P) - c) := by
    let s : ℝ := ∑ i ∈ S, (r i).toReal
    have hs0 : 0 ≤ s := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    by_cases hs : 0 < s
    · let w (i : ι) := (r i).toReal / s
      have hw (i : ι) (_hi : i ∈ S) : 0 ≤ w i := div_nonneg ENNReal.toReal_nonneg hs.le
      have hsum : (∑ i ∈ S, w i) = 1 := by
        rw [show (∑ i ∈ S, w i) = (∑ i ∈ S, (r i).toReal) / s by
          simp only [w, Finset.sum_div]]
        exact div_self hs.ne'
      let B (η : Ω) := Real.log s + ∑ i ∈ S, w i * Real.log (X i η)
      have hB : Integrable B P := (integrable_const _).add
        (integrable_finsetSum _ (fun i _ => (hXlog i).const_mul (w i)))
      have hLower : ∀ᵐ η ∂P, B η ≤ Real.log (W η).toReal := by
        filter_upwards [hWfin, hXpos, hWlower] with η hη hηpos hηlower
        have hpart : (∑ i ∈ S, (r i).toReal * X i η) ≤ (W η).toReal := by
          have he := (ENNReal.sum_le_tsum S).trans hηlower
          have ht := ENNReal.toReal_mono hη he
          have hf (i : ι) (_hi : i ∈ S) : r i * ENNReal.ofReal (X i η) ≠ ⊤ :=
            ENNReal.mul_ne_top (hrfin i) ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_sum hf] at ht
          simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hηpos _).le] using ht
        have hJ := sum_weighted_log_le_log S w (fun i => X i η) hw hsum
          (fun i _ => hηpos i) ((W η).toReal / s) (by
            have heq : (∑ i ∈ S, w i * X i η) = (∑ i ∈ S, (r i).toReal * X i η) / s := by
              simp only [w, div_mul_eq_mul_div, Finset.sum_div]
            rw [heq]
            exact div_le_div_of_nonneg_right hpart hs.le)
        have hWpos : 0 < (W η).toReal := by
          have he := Real.exp_pos (∑ i ∈ S, w i * Real.log (X i η))
          have hj := convexOn_exp.map_sum_le (t := S) (w := w)
            (p := fun i => Real.log (X i η)) hw hsum (fun _ _ => Set.mem_univ _)
          simp only [smul_eq_mul] at hj
          have ht : 0 < ∑ i ∈ S, w i * X i η := by
            apply lt_of_lt_of_le he
            convert hj using 1
            apply Finset.sum_congr rfl
            intro i hi
            rw [Real.exp_log (hηpos i)]
          have ht' : (∑ i ∈ S, w i * X i η) * s = ∑ i ∈ S, (r i).toReal * X i η := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            dsimp [w]
            field_simp
          exact lt_of_lt_of_le (by rw [← ht']; exact mul_pos ht hs) hpart
        rw [Real.log_div hWpos.ne' hs.ne'] at hJ
        dsimp only [B]
        linarith only [hJ]
      have hMeanB : (∫ η, B η ∂P) = Real.log s + c := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _
          (fun i _ => (hXlog i).const_mul (w i))), integral_const, probReal_univ, one_smul,
          integral_finsetSum _ (fun i _ => (hXlog i).const_mul (w i))]
        simp_rw [integral_const_mul, hXmean]
        rw [← Finset.sum_mul, hsum, one_mul]
      have hMean := integral_mono_ae hB hWlog hLower
      rw [hMeanB] at hMean
      calc
        (∑ i ∈ S, (r i).toReal) = Real.exp (Real.log s) := (Real.exp_log hs).symm
        _ ≤ Real.exp ((∫ η, Real.log (W η).toReal ∂P) - c) :=
          Real.exp_le_exp.mpr (by linarith only [hMean])
    · exact (le_antisymm (le_of_not_gt hs) hs0).trans_le (Real.exp_nonneg _)
  have hle : (1 : ℝ) ≤ Real.exp ((∫ η, Real.log (W η).toReal ∂P) - c) := by
    rw [← hrreal]
    exact Real.tsum_le_of_sum_le (fun _ => ENNReal.toReal_nonneg) hfinite
  have hz := Real.exp_le_exp.mp (show Real.exp 0 ≤ _ from by simpa only [Real.exp_zero] using hle)
  linarith only [hz]

theorem expected_log_countable_mixture_ge {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ι → ℝ≥0∞) (hr : (∑' i, r i) = 1)
    (X : ι → Ω → ℝ) (hXpos : ∀ i η, 0 < X i η)
    (W : Ω → ℝ≥0∞) (hWfin : ∀ᵐ η ∂P, W η ≠ ⊤)
    (hWlower : ∀ η, (∑' i, r i * ENNReal.ofReal (X i η)) ≤ W η)
    (hWlog : Integrable (fun η => Real.log (W η).toReal) P)
    (hXlog : ∀ i, Integrable (fun η => Real.log (X i η)) P)
    (c : ℝ) (hXmean : ∀ i, (∫ η, Real.log (X i η) ∂P) = c) :
    c ≤ ∫ η, Real.log (W η).toReal ∂P := by
  exact expected_log_countable_mixture_ge_ae P r hr X
    (Eventually.of_forall fun η i => hXpos i η) W hWfin
    (Eventually.of_forall hWlower) hWlog hXlog c hXmean

/-- Mean one and real integrability transfer to an AE-measurable IID field. -/
theorem normalized_partition_integrable_mean_one {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    AEMeasurable (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x) P ∧
    Integrable (fun η => (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x).toReal) P ∧
    (∫ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x).toReal ∂P) = 1 := by
  obtain ⟨f, hMeas, hI, hL, heq⟩ := exists_measurable_iid_version P ν ω hLaw hIndep
  have hm := pointToPlane_first_moment p ν β hExp P f hMeas hI hL m n hmn x
  have hw : (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x) =ᵐ[P]
      (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => f j η) m n hmn x) := by
    filter_upwards [heq] with η hη
    exact congrArg (fun z => normalizedPointToPlanePartitionFunction p ν β hExp z m n hmn x)
      (funext hη)
  have ha := hm.1.aemeasurable.congr hw.symm
  have hmean : (∫⁻ η, normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x ∂P) = 1 :=
    (lintegral_congr_ae hw).trans hm.2.1
  have hfin : ∀ᵐ η ∂P, normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x ≠ ⊤ := by
    filter_upwards [hw, hm.2.2] with η hη hηfin
    rwa [hη]
  refine ⟨ha, integrable_toReal_of_lintegral_ne_top ha ?_, ?_⟩
  · rw [hmean]
    exact ENNReal.one_ne_top
  · rw [integral_toReal ha (hfin.mono fun _ h => lt_top_iff_ne_top.mpr h), hmean]
    rfl

/-- Every fixed path has the same expected normalized logarithmic weight. -/
theorem normalized_path_log_integral {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (n : ℕ) (a : PathIncrements d (n - 0)) :
    Integrable (fun η => Real.log (pathWeight (normalizedGibbsFactor ν β hExp
      (fun j => ω j η)) 0 n (Nat.zero_le n) x a).val) P ∧
    (∫ η, Real.log (pathWeight (normalizedGibbsFactor ν β hExp
      (fun j => ω j η)) 0 n (Nat.zero_le n) x a).val ∂P) =
        (n : ℝ) * (β * (∫ r : ℝ, r ∂ν) - cgf id ν β) := by
  have hcoord (j : ℕ+ × LatticeSite d) : Integrable (ω j) P :=
    (hLaw j).integrable_iff.mpr (hAbs.mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun r : ℝ => le_of_eq (Real.norm_eq_abs r)))
  have ht (j : Fin (n - 0)) : Integrable (fun η =>
      β * ω (pathArrival 0 n (Nat.zero_le n) x a j) η - cgf id ν β) P :=
    ((hcoord _).const_mul β).sub (integrable_const _)
  have heq : (fun η => Real.log (pathWeight (normalizedGibbsFactor ν β hExp
      (fun j => ω j η)) 0 n (Nat.zero_le n) x a).val) =
      (fun η => ∑ j : Fin (n - 0),
        (β * ω (pathArrival 0 n (Nat.zero_le n) x a j) η - cgf id ν β)) :=
    funext (fun η => log_normalized_pathWeight ν β hExp (fun j => ω j η) n x a)
  rw [heq]
  constructor
  · exact integrable_finsetSum _ (fun j _ => ht j)
  · rw [integral_finsetSum _ (fun j _ => ht j)]
    have hj (j : Fin (n - 0)) : (∫ η,
        β * ω (pathArrival 0 n (Nat.zero_le n) x a j) η - cgf id ν β ∂P) =
        β * (∫ r : ℝ, r ∂ν) - cgf id ν β := by
      rw [integral_sub ((hcoord _).const_mul β) (integrable_const _), integral_const_mul,
        (hLaw _).integral_eq, integral_const, probReal_univ, one_smul]
      rfl
    simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.sub_zero,
      nsmul_eq_mul]

/-- Expected-log bounds for the actual arbitrary-increment normalized partition function. -/
theorem expected_log_bounds {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    (x : LatticeSite d) (n : ℕ) :
    (n : ℝ) * (β * (∫ r : ℝ, r ∂ν) - cgf id ν β) ≤
      ∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) ∂P ∧
    (∫ η, Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) ∂P) ≤ 0 := by
  have hT := ae_pos_finite_and_integrable_log p ν β hExp hAbs P ω hLaw hIndep
  have hReal := normalized_partition_integrable_mean_one p ν β hExp P ω hLaw hIndep
    0 n (Nat.zero_le n) x
  let W (η : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 n (Nat.zero_le n) x
  have hfin : ∀ᵐ η ∂P, W η ≠ ⊤ := hT.1.mono (fun η hη => (hη x n).2.ne)
  constructor
  · apply expected_log_countable_mixture_ge P
      (fun a : PathIncrements d (n - 0) => referencePathProbability p a)
      (referencePathProbability_total p (n - 0))
      (fun a η => (pathWeight (normalizedGibbsFactor ν β hExp
        (fun j => ω j η)) 0 n (Nat.zero_le n) x a).val)
      (fun a η => (pathWeight (normalizedGibbsFactor ν β hExp
        (fun j => ω j η)) 0 n (Nat.zero_le n) x a).property)
      W hfin ?_ (hT.2 x n)
      (fun a => (normalized_path_log_integral ν β hExp hAbs P ω hLaw x n a).1)
      ((n : ℝ) * (β * (∫ r : ℝ, r ∂ν) - cgf id ν β))
      (fun a => (normalized_path_log_integral ν β hExp hAbs P ω hLaw x n a).2)
    intro η
    change _ ≤ normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x
    rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum]
    exact le_rfl
  · have hle : ∀ᵐ η ∂P, Real.log (W η).toReal ≤ (W η).toReal - 1 := by
      filter_upwards [hT.1] with η hη
      exact Real.log_le_sub_one_of_pos
        (ENNReal.toReal_pos (hη x n).1.ne' (hη x n).2.ne)
    have h := integral_mono_ae (hT.2 x n) (hReal.2.1.sub (integrable_const 1)) hle
    simp only [Pi.sub_apply] at h
    rw [integral_sub hReal.2.1 (integrable_const 1), hReal.2.2,
      integral_const, probReal_univ, one_smul, sub_self] at h
    exact h

/-- The exact approved finite expected free-energy bounds. -/
theorem finite_free_energy_bounds : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  ∀ (x : LatticeSite d) (N : ℕ+),
    β * (∫ r : ℝ, r ∂ν) - cgf id ν β ≤
      normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N ∧
    normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N ≤ 0
) := by
  intro d Ω instΩ p ν instν β hExp hAbs P instP ω hLaw hIndep x N
  have h := expected_log_bounds p ν β hExp hAbs P ω hLaw hIndep x (N : ℕ)
  constructor
  · unfold normalizedFiniteFreeEnergy
    apply (le_div_iff₀ (show (0 : ℝ) < (N : ℝ) from Nat.cast_pos.mpr N.pos)).mpr
    simpa only [mul_comm] using h.1
  · unfold normalizedFiniteFreeEnergy
    exact div_nonpos_of_nonpos_of_nonneg h.2 (Nat.cast_nonneg (N : ℕ))

end
end DirectedPolymer.Internal.FreeEnergy
