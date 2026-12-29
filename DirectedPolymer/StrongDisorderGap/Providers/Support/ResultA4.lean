module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultA3
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartWindow
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartScales
import Mathlib.Tactic
public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- The geometric iteration follows Li, Sun, Wei and Zhang, Appendix A,
lines 2544–2603. Adapted from the private Path Overlap Lean project's
StrongDisorderThreshold/ShortBlockTail for shifted, extended-valued suprema. -/
theorem A4 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d)
  (_hTail : ∀ ρ : ℝ, 0 < ρ → ∀ U : ℝ, ∃ u : ℝ, 1 < u ∧ U ≤ u ∧
    ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
      P {η | ENNReal.ofReal u < ⨆ L : ℕ,
        normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x}),
  HasLogarithmicShortBlockTail p ν β hExp P ω
) := by
  intro d Ω _ p ν _ β h P _ ω hi hl m x hTail ρ hρ
  obtain ⟨v, hv, _, htail⟩ := hTail (ρ/4) (div_pos hρ (by norm_num)) 2
  have hv0 : 0 < v := zero_lt_one.trans hv
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.rpow v (-1 - ρ/2))
  have hstrict : a < ENNReal.ofReal (Real.rpow v (-1 - ρ/4)) := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg hv0.le _)).2
    exact Real.rpow_lt_rpow_of_exponent_lt hv (by linarith only [hρ])
  have horigin : a < P {η | ENNReal.ofReal v < ⨆ L : ℕ,
      normalizedPointToPointPartitionFunctionSupremum p ν β h (fun j => ω j η) 0 L 0} :=
    (hstrict.trans_le htail).trans_eq
      (((restart_all_endpoints_law p ν β h P ω hi hl m x).trans
        (restart_all_endpoints_law p ν β h P ω hi hl 0 0).symm).measure_mem_eq
        (s := Set.Ioi (ENNReal.ofReal v)) measurableSet_Ioi)
  obtain ⟨L, hL⟩ := restart_positive_window p ν β h P ω (ENNReal.ofReal v) a horigin
  obtain ⟨C, hC, U₀, _, hU₀, hscales⟩ := exists_short_block_scales ρ v L hρ hv
  refine ⟨C, hC, U₀, hU₀, ?_⟩
  intro u hu
  obtain ⟨k, hku, hklog, hktail⟩ := hscales u hu
  have hk := (pow_le_pow_left' hL k.val).trans
    (A3 p ν β h P ω hi hl 0 0 L.val (ENNReal.ofReal v) k)
  have ha : a ^ k.val = ENNReal.ofReal (Real.rpow v (-(k.val : ℝ) * (1 + ρ/2))) := by
    have hpow : (Real.rpow v (-1 - ρ/2)) ^ k.val =
        Real.rpow v (-(k.val : ℝ) * (1 + ρ/2)) := by
      simp only [Real.rpow_eq_pow]
      rw [← Real.rpow_mul_natCast hv0.le]
      congr 1
      ring
    have hvn : 0 ≤ Real.rpow v (-1 - ρ/2) := Real.rpow_nonneg hv0.le _
    exact (ENNReal.ofReal_pow hvn k.val).symm.trans (congrArg ENNReal.ofReal hpow)
  rw [ha] at hk
  let N : ℕ+ := ⟨k.val * L.val, Nat.mul_pos k.property L.property⟩
  have hlevel : ENNReal.ofReal u ≤ ENNReal.ofReal v ^ k.val :=
    (ENNReal.ofReal_le_ofReal hku.le).trans_eq (ENNReal.ofReal_pow hv0.le k.val)
  have hlarge : ENNReal.ofReal (Real.rpow v (-(k.val : ℝ) * (1 + ρ/2))) ≤
      P {η | ENNReal.ofReal u <
        normalizedPointToPointPartitionFunctionSupremum p ν β h (fun j => ω j η) 0 N.val 0} :=
    hk.trans (measure_mono (fun _ hη => hlevel.trans_lt hη))
  obtain ⟨s, hs, htime⟩ := restart_positive_time p ν β h P ω N u
    (Real.rpow v (-(k.val : ℝ) * (1 + ρ/2))) (hU₀.trans_le hu) hlarge
  have hsr : (s.val : ℝ) ≤ ((k.val * L.val : ℕ) : ℝ) :=
    Nat.cast_le.mpr hs
  refine ⟨s, hsr.trans hklog, (ENNReal.ofReal_le_ofReal hktail).trans ?_⟩
  simpa only [N, PNat.mk_coe, Nat.cast_mul] using htime

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
