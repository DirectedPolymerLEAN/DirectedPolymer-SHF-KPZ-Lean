module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.ResultA4
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Canonical
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

lemma uniform_real_inverse {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν) (q : ℝ) (hq : 0 < q)
    (hn : Integrable (fun y => (normalizedDisorderWeight ν β e y).val ^ (-q)) ν)
    (hs : normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p < 1) :
    ∃ r K : ℝ, 0 < r ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_ : iIndepFun ω P) (_ : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (n : ℕ),
      let W := fun z => normalizedPointToPlanePartitionFunction p ν β e
        (fun j => ω j z) 0 n (Nat.zero_le _) x
      Integrable (fun z => (W z).toReal ^ (-r)) P ∧
        (∫ z, (W z).toReal ^ (-r) ∂P) ≤ K := by
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X := fun j (z : ℕ+ × LatticeSite d → ℝ) => z j
  have hiX : iIndepFun X Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
      (X := fun _ => id) (fun _ => measurable_id)
  have hmX : ∀ j, Measurable (X j) := fun j => measurable_pi_apply j
  have hlX : ∀ j, IdentDistrib (X j) id Q ν := fun j =>
    ⟨(hmX j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans Measure.map_id.symm⟩
  have hw := (normalizedPointToPlane_second_moment_bound_and_weakDisorder
    p ν β e Q X hmX hiX hlX hs 0).2.2
  obtain ⟨r,hr,_,hbound⟩ := (A4 p ν β e Q X hiX hlX 0 q hq hn).mp hw
  let V := fun n z => normalizedPointToPlanePartitionFunction p ν β e
    (fun i => X i z) 0 n (Nat.zero_le _) 0
  let K := ⨆ n, ∫⁻ z, V n z ^ (-r) ∂Q
  refine ⟨r,K.toReal,hr,?_⟩
  intro Ω m P hP ω hi hl x n W
  have hm := (NegativeMoments.Proofs.path_facts p ν β e P ω hi hl x).1 n
  have hv := (NegativeMoments.Proofs.path_facts p ν β e Q X hiX hlX 0).1 n
  have hd : IdentDistrib (fun z => (W z).toReal) (fun z => (V n z).toReal) P Q :=
    ⟨hm.ennreal_toReal,hv.ennreal_toReal,
      (normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean p ν β e P ω hi hl
        0 n (Nat.zero_le _) x).1.symm.trans
      (normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean p ν β e Q X hiX hlX
        0 n (Nat.zero_le _) 0).1⟩
  have hpow := hd.comp (measurable_id.pow_const (-r))
  have hnn : 0 ≤ᵐ[Q] (fun z => (V n z).toReal ^ (-r)) :=
    ae_of_all Q fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hle : (∫⁻ z, ENNReal.ofReal ((V n z).toReal ^ (-r)) ∂Q) ≤ K := by
    refine le_trans (lintegral_mono fun z => ?_) (le_iSup (fun j => ∫⁻ z, V j z ^ (-r) ∂Q) n)
    rw [ENNReal.toReal_rpow]
    exact ENNReal.ofReal_toReal_le
  have hiV : Integrable (fun z => (V n z).toReal ^ (-r)) Q := by
    refine ⟨(hv.ennreal_toReal.pow_const (-r)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hle.trans_lt hbound
  rw [← ofReal_integral_eq_lintegral_ofReal hiV hnn] at hle
  refine ⟨hpow.integrable_iff.mpr hiV,hpow.integral_eq.trans_le ?_⟩
  exact (ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)).symm.trans_le
    (ENNReal.toReal_mono hbound.ne hle)

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
