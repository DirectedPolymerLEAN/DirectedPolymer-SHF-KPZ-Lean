module

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.ShiftLaw
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PhaseLimits
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

theorem lowerLimit_measurable_field {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun s : ℝ => Real.exp (β * s)) ν) (x : LatticeSite d) :
    Measurable (fun ω : ℕ+ × LatticeSite d → ℝ =>
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp ω x) := by
  unfold normalizedPointToPlanePartitionFunctionLowerLimit
  apply Measurable.liminf
  intro n
  exact (normalized_partitionFunctions_measurable p ν β hExp
    (fun j => fun ω : ℕ+ × LatticeSite d → ℝ => ω j) 0 n (Nat.zero_le n)
    (fun j _ _ => measurable_pi_apply j) x).2

theorem lowerLimit_spatial_shift {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun s : ℝ => Real.exp (β * s)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (z x : LatticeSite d) :
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (environmentShift 0 z ω) x =
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp ω (z + x) := by
  unfold normalizedPointToPlanePartitionFunctionLowerLimit
  apply congrArg (fun f : ℕ → ℝ≥0∞ => liminf f atTop)
  funext n
  simpa only [Nat.zero_add] using
    (normalizedPartitionFunctions_environmentShift_proof p ν β hExp ω 0 z 0 n (Nat.zero_le n) x 0).2

theorem lowerLimit_identDistrib_shift {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun s : ℝ => Real.exp (β * s)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m : ℕ) (z x : LatticeSite d) :
    IdentDistrib (fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m z (fun j => ω j η)) x)
      (fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
        (fun j => ω j η) x) P P := by
  exact (environmentShift_preserves_iid_law_proof ν P ω hMeas hIndep hLaw m z).2.2.2.comp
    (lowerLimit_measurable_field p ν β hExp x)

theorem lowerLimit_identDistrib_sites {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun s : ℝ => Real.exp (β * s)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ j, Measurable (ω j)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x y : LatticeSite d) :
    IdentDistrib
      (fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x)
      (fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) y) P P := by
  have hx := lowerLimit_identDistrib_shift p ν β hExp P ω hMeas hIndep hLaw 0 x 0
  have hy := lowerLimit_identDistrib_shift p ν β hExp P ω hMeas hIndep hLaw 0 y 0
  simp only [lowerLimit_spatial_shift, add_zero] at hx hy
  exact hx.trans hy.symm

theorem disorderPhases_environmentShift_proof : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (m : ℕ) (z y : LatticeSite d),
  (WeakDisorder p ν β hExp P (fun j η => environmentShift m z (fun k => ω k η) j) x ↔
    WeakDisorder p ν β hExp P ω y) ∧
  (StrongDisorder p ν β hExp P (fun j η => environmentShift m z (fun k => ω k η) j) x ↔
    StrongDisorder p ν β hExp P ω y)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hMeas hIndep hLaw x m z y
  have hs := environmentShift_preserves_iid_law_proof ν P ω hMeas hIndep hLaw m z
  have hschar := disorderPhases_iff_lowerLimit_proof p ν β hExp P
    (fun j η => environmentShift m z (fun k => ω k η) j) hs.1 hs.2.1 hs.2.2.1 x
  have hochar := disorderPhases_iff_lowerLimit_proof p ν β hExp P ω hMeas hIndep hLaw y
  have hdis := (lowerLimit_identDistrib_shift p ν β hExp P ω hMeas hIndep hLaw m z x).trans
    (lowerLimit_identDistrib_sites p ν β hExp P ω hMeas hIndep hLaw x y)
  have hpos : (∀ᵐ η ∂P, 0 < normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m z (fun j => ω j η)) x) ↔
      (∀ᵐ η ∂P, 0 < normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) y) :=
    ⟨fun h => hdis.ae_snd (measurableSet_lt measurable_const measurable_id) h,
      fun h => hdis.symm.ae_snd (measurableSet_lt measurable_const measurable_id) h⟩
  have hzero : (∀ᵐ η ∂P, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m z (fun j => ω j η)) x = 0) ↔
      (∀ᵐ η ∂P, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) y = 0) :=
    ⟨fun h => hdis.ae_snd (measurableSet_eq_fun measurable_id measurable_const) h,
      fun h => hdis.symm.ae_snd (measurableSet_eq_fun measurable_id measurable_const) h⟩
  exact ⟨hschar.1.trans (hpos.trans hochar.1.symm), hschar.2.trans (hzero.trans hochar.2.symm)⟩

end
end DirectedPolymer.Internal.DisorderPhases
