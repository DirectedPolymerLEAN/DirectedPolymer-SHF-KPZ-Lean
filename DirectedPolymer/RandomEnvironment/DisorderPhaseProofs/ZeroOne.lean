module

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.LimitRecursion

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

/-- Independence is unchanged if the second event is replaced almost surely. -/
theorem indep_event_of_ae_eq {Ω : Type*} {F G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hF : F ≤ mΩ) (hG : G ≤ mΩ)
    (hFG : Indep F G P) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet[G] B) (hAB : A =ᵐ[P] B) :
    Indep F (MeasurableSpace.generateFrom {A}) P := by
  apply IndepSets.indep hF (MeasurableSpace.generateFrom_singleton_le hA)
    (@MeasurableSpace.isPiSystem_measurableSet Ω F) (IsPiSystem.singleton A)
    (@MeasurableSpace.generateFrom_measurableSet Ω F).symm rfl
  apply (IndepSets_iff _ _ P).mpr
  intro s t hs ht
  have htA : t = A := Set.mem_singleton_iff.mp ht
  subst t
  calc
    P (s ∩ A) = P (s ∩ B) := measure_congr (ae_eq_set_inter (ae_eq_refl s) hAB)
    _ = P s * P B := (hFG.indepSet_of_measurableSet hs hB).measure_inter_eq_mul
    _ = P s * P A := by rw [measure_congr hAB]

/-- A reference path with positive probability gives a positive point-to-point partition function. -/
theorem exists_reachable_endpoint {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (n : ℕ) (x : LatticeSite d) :
    ∃ y : LatticeSite d, ∀ ω : ℕ+ × LatticeSite d → ℝ,
      0 < normalizedPointToPointPartitionFunction p ν β hExp ω 0 n (Nat.zero_le n) x y := by
  obtain ⟨u, hu⟩ := p.support_nonempty
  let a : PathIncrements d (n - 0) := fun _ => u
  let y := pathPosition 0 n x a ⟨n, Nat.zero_le n, le_rfl⟩
  refine ⟨y, ?_⟩
  intro ω
  rw [normalized_pointToPoint_eq]
  let w := normalizedGibbsFactor ν β hExp ω
  have hRef : 0 < referencePathProbability p a := by
    apply pos_iff_ne_zero.2
    exact Finset.prod_ne_zero_iff.2 (fun _ _ => (p.mem_support_iff u).1 hu)
  have hTerm : 0 < unnormalizedPolymerWeight p w 0 n (Nat.zero_le n) x a :=
    ENNReal.mul_pos_iff.2 ⟨hRef, ENNReal.ofReal_pos.2 (pathWeight w 0 n (Nat.zero_le n) x a).property⟩
  unfold pointToPointPartitionFunction
  have hbound := ENNReal.le_tsum (f := fun b : PathIncrements d (n-0) =>
    if pathPosition 0 n x b ⟨n, Nat.zero_le n, le_rfl⟩ = y then
      unnormalizedPolymerWeight p w 0 n (Nat.zero_le n) x b else 0) a
  simp only [ite_eq_left (show pathPosition 0 n x a ⟨n, Nat.zero_le n, le_rfl⟩ = y from rfl)] at hbound
  exact hTerm.trans_le hbound

variable {d : ℕ+} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)

include hMeas hIndep hLaw

/-- The zero-limit event agrees almost surely with an event after every finite time. -/
theorem lowerLimit_zero_future_event (n : ℕ) (x : LatticeSite d) :
    ∃ B : Set Ω,
      MeasurableSet[⨆ (q : ℕ+ × LatticeSite d) (_ : n < q.1.val),
        MeasurableSpace.comap (ω q) (borel ℝ)] B ∧
      {η | normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0} =ᵐ[P] B := by
  obtain ⟨y, hy⟩ := exists_reachable_endpoint p ν β hExp n x
  let A := {η | normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0}
  let B := {η | normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (environmentShift n 0 (fun j => ω j η)) y = 0}
  have hmB := (lowerLimit_measurable_future p ν β hExp ω n y)
    (measurableSet_singleton (0 : ℝ≥0∞))
  refine ⟨B, hmB, ?_⟩
  have hsub : A ≤ᵐ[P] B := by
    filter_upwards [lowerLimit_recursion_le p ν β hExp P ω hMeas hIndep hLaw n x] with η hη hA
    have hb := (ENNReal.le_tsum (f := fun z =>
      normalizedPointToPointPartitionFunction p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le n) x z *
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
        (environmentShift n 0 (fun j => ω j η)) z) y).trans hη
    rw [hA] at hb
    have he := (mul_eq_zero.mp (le_zero_iff.mp hb)).resolve_left (hy (fun j => ω j η)).ne'
    exact he
  have hdis := (lowerLimit_identDistrib_shift p ν β hExp P ω hMeas hIndep hLaw n 0 y).trans
    (lowerLimit_identDistrib_sites p ν β hExp P ω hMeas hIndep hLaw y x)
  have hprob : P B = P A := hdis.measure_mem_eq (measurableSet_singleton (0 : ℝ≥0∞))
  have hAm : MeasurableSet A :=
    (normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
      p ν β hExp P ω hMeas hIndep hLaw x).1
      (measurableSet_singleton (0 : ℝ≥0∞))
  exact ae_eq_of_ae_subset_of_measure_ge hsub hprob.le hAm.nullMeasurableSet (measure_ne_top P B)

 theorem lowerLimit_zero_one (x : LatticeSite d) :
    P {η | normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0} = 0 ∨
    P {η | normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0} = 1 := by
  let A := {η | normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0}
  let F := disorderFiltration ω hMeas
  let H : MeasurableSpace Ω := ⨆ n : ℕ, F n
  let : MeasurableSpace Ω := mΩ
  have hH : H ≤ mΩ := iSup_le F.le
  have hLm : Measurable[H] (fun η =>
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) := by
    let : MeasurableSpace Ω := H
    apply (lowerLimit_measurable_field p ν β hExp x).comp
    apply Measurable.of_eval
    intro q
    exact (@coordinate_measurable_past d Ω mΩ ω hMeas q.1.val q le_rfl).mono (le_iSup F q.1.val) le_rfl
  have hAH : MeasurableSet[H] A := hLm
    (measurableSet_singleton (0 : ℝ≥0∞))
  have hA : MeasurableSet A := hH A hAH
  have hgen := MeasurableSpace.generateFrom_singleton_le hA
  have hFn (n : ℕ) : Indep (F n) (MeasurableSpace.generateFrom {A}) P := by
    obtain ⟨B, hB, hAB⟩ := lowerLimit_zero_future_event p ν β hExp P ω hMeas hIndep hLaw n x
    apply indep_event_of_ae_eq P (F.le n)
      (iSup_le fun q => iSup_le fun _ => (hMeas q).comap_le)
      (past_future_independent P ω hMeas hIndep n) hA hB hAB
  have hHA : Indep H (MeasurableSpace.generateFrom {A}) P :=
    indep_iSup_of_monotone hFn F.le hgen (fun _ _ h => F.mono h)
  exact measure_eq_zero_or_one_of_indepSet_self
    (hHA.indepSet_of_measurableSet hAH (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton A)))

end
end DirectedPolymer.Internal.DisorderPhases
