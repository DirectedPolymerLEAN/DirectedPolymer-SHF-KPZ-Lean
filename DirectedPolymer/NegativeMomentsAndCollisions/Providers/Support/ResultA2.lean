module
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.LowLayer
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.LowScale
public import DirectedPolymer.NegativeMomentsAndCollisions.Providers.Support.RootDrift
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartSetup
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPlanePartitionFunctionZeroDuration
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.NegativeMoments.A3
public import DirectedPolymer.Frozen.NegativeMoments.B1
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
public import DirectedPolymer.Frozen.StoppedMoments.B1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

theorem A2 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν),
  ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (A : ℝ) (hA : 1 < A),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  (∫⁻ ζ, (valueAtFirstCrossing (fun n η => (W n η)⁻¹) (ENNReal.ofReal A) ζ) ^ q ∂P) ≤
    ENNReal.ofReal (C * A ^ (q + 1 / 2))
) := by
  intro ν hν β e q hq hneg
  obtain ⟨K,hK,hstep⟩ := low_layer.{u} ν β e q hq hneg
  refine ⟨(4:ℝ)^q + K, by positivity, ?_⟩
  intro d p Ω m P hP ω hi hl x A hA W
  obtain ⟨f,hm,hf,hfν,he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let V := fun n : ℕ => fun z => normalizedPointToPlanePartitionFunction p ν β e
    (fun j => f j z) 0 n (Nat.zero_le _) x
  let T := fun n z => (V n z).toReal
  let F := disorderFiltration f hm
  let g := (Set.Iic (1/4 : ℝ)).indicator (fun y => y ^ (-q))
  have hg : Measurable g := (measurable_id.pow_const (-q)).indicator measurableSet_Iic
  let Z := fun n z => ENNReal.ofReal (Real.sqrt (T n z))
  let G := fun n z => Z n z * ENNReal.ofReal (g (T (n+1) z / T n z))
  let D := fun n => ENNReal.ofReal K * ∫⁻ z, Z n z ∂P
  have ht (n : ℕ) : Measurable (T n) :=
    (pointToPlane_first_moment p ν β e P f hm hf hfν 0 n (Nat.zero_le _) x).1.ennreal_toReal
  have h0 (z) : (V 0 z).toReal = 1 := by
    dsimp only [V]
    rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_zero_duration, ENNReal.toReal_one]
  obtain ⟨hw,_,hp,_,_,hdata⟩ :=
    EndpointOverlapAndWeakDisorder.past_and_layer p ν β e P f hm hf hfν x
  have hineq (n : ℕ) : (∫⁻ z, G n z ∂P) + D (n+1) ≤ D n := by
    obtain ⟨M,X,U,hM,hFM,hx,hu,hU,hD,_,hZ⟩ := hdata n
    let _ : MeasurableSpace Ω := m
    exact root_drift_bound (F.le n) hM hFM hx hu (hw n) (ht (n+1))
      (hp.mono fun _ h => h n) (hZ.mono fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩)
      g hg (ENNReal.ofReal K) ENNReal.ofReal_ne_top (hstep P (fun i z => U z i) hU hD)
  have hsum (n : ℕ) :
      (∑ j ∈ Finset.range n, ∫⁻ z, G j z ∂P) + D n ≤ ENNReal.ofReal K := by
    induction n with
    | zero => simp [D,Z,T,h0]
    | succ n ih =>
      rw [Finset.sum_range_succ,add_assoc]
      exact (add_le_add_right (hineq n) _).trans ih
  have htot : (∫⁻ z, ∑' j, G j z ∂P) ≤ ENNReal.ofReal K := by
    have hmeas (j) : Measurable (G j) :=
      (ht j).sqrt.ennreal_ofReal.mul (hg.comp ((ht (j+1)).div (ht j))).ennreal_ofReal
    rw [lintegral_tsum (fun j => (hmeas j).aemeasurable)]
    exact ENNReal.tsum_le_of_sum_range_le fun n => (le_self_add).trans (hsum n)
  have ha := zero_lt_one.trans hA
  refine (lintegral_mono_ae (g := fun z => ENNReal.ofReal (A ^ (q + 1/2)) *
    (ENNReal.ofReal ((4:ℝ)^q) + ∑' n, G n z)) ?_).trans ?_
  · filter_upwards [he,hp] with z hz hpos
    have ht' : firstCrossingTime (fun n y => (W n y)⁻¹) (ENNReal.ofReal A) z =
        firstCrossingTime (fun n y => (V n y)⁻¹) (ENNReal.ofReal A) z := by
      simp only [firstCrossingTime, hittingAfter, W, V, hz]
    have heq : valueAtFirstCrossing (fun n y => (W n y)⁻¹) (ENNReal.ofReal A) z =
        valueAtFirstCrossing (fun n y => (V n y)⁻¹) (ENNReal.ofReal A) z := by
      simp only [valueAtFirstCrossing, Set.indicator, Set.mem_ofPred_eq, stoppedValue, ht']
      split_ifs <;> simp [W,V,hz]
    rw [heq]
    exact small_step_series (W := V) hq hA hpos (h0 z)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,
      lintegral_const,measure_univ,mul_one,mul_comm ((4:ℝ)^q + K),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) hK.le]
    exact mul_le_mul_right (add_le_add_right htot _) _

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
