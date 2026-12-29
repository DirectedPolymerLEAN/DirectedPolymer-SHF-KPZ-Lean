module

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.ZeroOne
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.ConditionalLimit

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

theorem disorder_zero_one_law_proof : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  (P {η : Ω | normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0} = 0 ∨
   P {η : Ω | normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0} = 1) ∧
  (WeakDisorder p ν β hExp P ω x ∨ StrongDisorder p ν β hExp P ω x) ∧
  ¬ (WeakDisorder p ν β hExp P ω x ∧ StrongDisorder p ν β hExp P ω x)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hMeas hIndep hLaw x
  have hz := lowerLimit_zero_one p ν β hExp P ω hMeas hIndep hLaw x
  have hchar := disorderPhases_iff_lowerLimit_proof p ν β hExp P ω hMeas hIndep hLaw x
  refine ⟨hz, ?_, ?_⟩
  · rcases hz with hzero | hone
    · apply Or.inl
      apply hchar.1.mpr
      rw [ae_iff]
      simpa only [not_lt, le_zero_iff] using hzero
    · apply Or.inr
      apply hchar.2.mpr
      have hm := (normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
        p ν β hExp P ω hMeas hIndep hLaw x).1
      apply (ae_iff_measure_eq (hm (measurableSet_singleton (0 : ℝ≥0∞))).nullMeasurableSet).mpr
      simpa only [measure_univ, Set.mem_singleton_iff] using hone
  · rintro ⟨hw, hs⟩
    obtain ⟨η, hp, he⟩ := ((hchar.1.mp hw).and (hchar.2.mp hs)).exists
    exact hp.ne' he

theorem disorderPhases_iff_uniformIntegrable_proof : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  (WeakDisorder p ν β hExp P ω x ↔
    UniformIntegrable (fun n : ℕ => fun η : Ω => (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) 1 P) ∧
  (StrongDisorder p ν β hExp P ω x ↔
    ¬ UniformIntegrable (fun n : ℕ => fun η : Ω => (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) 1 P)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hMeas hIndep hLaw x
  have hd := disorder_zero_one_law_proof p ν β hExp P ω hMeas hIndep hLaw x
  have hwui := weakDisorder_uniformIntegrable p ν β hExp P ω hMeas hIndep hLaw x
  have hsnu (hs : StrongDisorder p ν β hExp P ω x) :=
    (normalizedPointToPlanePartitionFunction_strong_disorder_consequences
      p ν β hExp P ω hMeas hIndep hLaw x hs).1
  constructor
  · exact ⟨hwui, fun hui => hd.2.1.resolve_right (fun hs => hsnu hs hui)⟩
  · exact ⟨hsnu, fun hnu => hd.2.1.resolve_left (fun hw => hnu (hwui hw))⟩

end
end DirectedPolymer.Internal.DisorderPhases
