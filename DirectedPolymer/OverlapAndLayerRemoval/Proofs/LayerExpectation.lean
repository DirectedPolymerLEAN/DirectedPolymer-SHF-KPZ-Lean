module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.B3
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.Restoration
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.GaussianInterval
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

open FreeEnergy PredictiveOverlapAndSecondMoments

/- Resample just the kth layer using the second copy. Conditional on the
background, the pre-restoration visit probabilities are deterministic. -/
set_option maxHeartbeats 1900000 in
theorem expected_layer_change {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (m n : ℕ) (k : ℕ+) (hmk : m < (k : ℕ)) (hkn : (k : ℕ) ≤ n)
    (ε C : ℝ)
    (hstep : ∀ π : LatticeSite d → ℝ, (∀ i, 0 ≤ π i) → HasSum π 1 →
      let a := fun i ξ => π i * (normalizedDisorderWeight ν β hExp (ω (k,i) ξ)).val
      let Z := fun ξ => ∑' i, a i ξ
      let Q := fun ξ => ∑' i, (a i ξ / Z ξ) ^ 2
      0 ≤ -(∫ ξ, Real.log (Z ξ) ∂P) ∧
      -(∫ ξ, Real.log (Z ξ) ∂P) ≤ ε + C * (∫ ξ, Q ξ ∂P)) :
    let hmn := hmk.le.trans hkn
    let W := fun f => normalizedPointToPlanePartitionFunction p ν β hExp f m n hmn x
    let U := fun f => pointToPlanePartitionFunction p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp f) k) m n hmn x
    let R := fun (f : ℕ+ × LatticeSite d → ℝ) =>
      let w := gibbsFactor β f
      if h : pointToPlanePartitionFunction p w m n hmn x ≠ ∞ then
        expectedIntervalOverlap p w m n hmn x h k k hmk.le le_rfl hkn
      else 0
    let F := fun η j => ω j η
    let Δ := (∫ η, Real.log (U (F η)).toReal ∂P) - ∫ η, Real.log (W (F η)).toReal ∂P
    0 ≤ Δ ∧ Δ ≤ ε + C * ∫ η, R (F η) ∂P := by
  intro hmn W U R F Δ
  obtain ⟨v,hv,hvi,hvl,hvω⟩ := exists_measurable_iid_version P ν ω hl hi
  let S := {j : ℕ+ × LatticeSite d | j.1 = k}
  let T := fun z j => resample S v j z
  have hd : IdentDistrib F T P (P.prod P) :=
    (IdentDistrib.pi (fun j => (hl j).trans (hvl j).symm) hi hvi).trans (identDistrib_resample S hv hvi)
  let L := fun f => Real.log (W f).toReal
  let A := fun η => Real.log (U (F η)).toReal
  have hm : Measurable W :=
    (normalized_partitionFunctions_measurable p ν β hExp
      (fun j (f : ℕ+ × LatticeSite d → ℝ) => f j) m n hmn
      (fun j _ _ => measurable_pi_apply j) x).2
  have hL : IdentDistrib (fun η => L (F η)) (fun z => L (T z)) P (P.prod P) :=
    hd.comp hm.ennreal_toReal.log
  have hR : IdentDistrib (fun η => R (F η)) (fun z => R (T z)) P (P.prod P) :=
    hd.comp (measurable_interval_overlap p (gibbsFactor β)
      (fun j => ((show Measurable (fun f : ℕ+ × LatticeSite d → ℝ => f j) from measurable_pi_apply j).const_mul β).exp) m n hmn x k k hmk.le le_rfl hkn)
  have hWi := segment_moments p ν β hExp hAbs P ω hi hl m n hmn x
  have hUi := expected_log_partitionFunction_without_time_layer_ge ν β hExp hAbs p P ω hi hl x m n k hmk hkn
  have hRi : Integrable (fun η => R (F η)) P :=
    integrable_interval_overlap p P (fun η => gibbsFactor β (F η))
      (fun j => ((hl j).aemeasurable_fst.const_mul β).exp) m n hmn x k k hmk.le le_rfl hkn
  have hG : ∀ᵐ η ∂P, ∀ᵐ ξ ∂P, W (T (η,ξ)) ≠ ∞ := by
    apply Measure.ae_ae_of_ae_prod (p := fun z => W (T z) ≠ ∞)
    exact (hd.comp hm).ae_snd (p := fun r => r ≠ ∞)
      (measurableSet_singleton _).compl (hWi.2.2.1.mono fun _ h => h.2.ne)
  have hLi := hL.integrable_iff.mp hWi.2.2.2
  have hQi := hR.integrable_iff.mp hRi
  let D := fun η => A η - ∫ ξ, L (T (η,ξ)) ∂P
  let B := fun η => ∫ ξ, R (T (η,ξ)) ∂P
  have hD : Integrable D P := hUi.2.1.sub hLi.integral_prod_left
  have hB : Integrable B P := hQi.integral_prod_left
  have hΔ : Δ = ∫ η, D η ∂P := by
    unfold Δ D
    rw [integral_sub (show Integrable A P from hUi.2.1) hLi.integral_prod_left,
      ← integral_prod _ hLi, ← hL.integral_eq]
  have hB' : (∫ η, R (F η) ∂P) = ∫ η, B η ∂P :=
    hR.integral_eq.trans (integral_prod _ hQi)
  have hle : ∀ᵐ η ∂P, 0 ≤ D η ∧ D η ≤ ε + C * B η := by
    filter_upwards [hUi.1,hG,hvω,hLi.prod_right_ae] with η hu hg he hInt
    let w := weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp (F η)) k
    have hf : pointToPlanePartitionFunction p w m n hmn x ≠ ∞ := hu.2.ne
    let π := polymerVisitProbability p w m n hmn x hf ⟨k,hmk.le,hkn⟩
    let a := fun i ξ => π i * (normalizedDisorderWeight ν β hExp (ω (k,i) ξ)).val
    let Z := fun ξ => ∑' i, a i ξ
    let Q := fun ξ => ∑' i, (a i ξ / Z ξ) ^ 2
    have hrow : ∀ᵐ ξ ∂P, A η - L (T (η,ξ)) = -Real.log (Z ξ) ∧ R (T (η,ξ)) = Q ξ := by
      filter_upwards [hg,hvω] with ξ hξ hξv
      have ha : (fun i => π i * (normalizedDisorderWeight ν β hExp (T (η,ξ) (k,i))).val) =
          fun i => a i ξ := by
        funext i
        simp [a,T,resample,S,hξv]
      have h₀ (j : ℕ+ × LatticeSite d) (hj : j.1 ≠ k) : T (η,ξ) j = F η j := by
        simp [T,resample,S,hj,F,he]
      have h := restore_on_background p ν β hExp x m n k hmk hkn (F η) (T (η,ξ)) h₀ hf hξ
      dsimp only at h
      change A η - L (T (η,ξ)) = -Real.log (∑' i, π i * (normalizedDisorderWeight ν β hExp
        (T (η,ξ) (k,i))).val) ∧ R (T (η,ξ)) = ∑' i, (π i * (normalizedDisorderWeight ν β hExp
        (T (η,ξ) (k,i))).val / ∑' j, π j * (normalizedDisorderWeight ν β hExp (T (η,ξ) (k,j))).val)^2 at h
      simp_rw [congrFun ha] at h
      exact h
    have hDη : D η = -(∫ ξ, Real.log (Z ξ) ∂P) := by
      have hrow' := integral_congr_ae (hrow.mono fun _ h => h.1)
      rw [integral_sub (integrable_const _) hInt,integral_const,probReal_univ,one_smul,integral_neg] at hrow'
      exact hrow'
    have hBη : B η = ∫ ξ, Q ξ ∂P := integral_congr_ae (hrow.mono fun _ h => h.2)
    obtain ⟨hs,hsum,hp⟩ := polymerVisitProbability_normalization_and_bounds p w m n hmn x hf ⟨k,hmk.le,hkn⟩
    rw [hDη,hBη]
    exact hstep π (fun i => (hp i).1) (hsum ▸ hs.hasSum)
  rw [hΔ,hB']
  refine ⟨integral_nonneg_of_ae (hle.mono fun _ h => h.1),?_⟩
  have h := integral_mono_ae hD ((integrable_const ε).add (hB.const_mul C)) (hle.mono fun _ h => h.2)
  simpa only [Pi.add_apply, integral_add (integrable_const ε) (hB.const_mul C), integral_const,
    probReal_univ,one_smul,integral_const_mul] using h

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
