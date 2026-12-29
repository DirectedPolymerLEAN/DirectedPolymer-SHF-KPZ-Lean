module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import DirectedPolymer.EntropyCriteria.Providers.Support.SpineGrowth
public import DirectedPolymer.EntropyCriteria.Providers.Support.SpinePath
public import DirectedPolymer.EntropyCriteria.Providers.Support.SpineCoupling
public import DirectedPolymer.EntropyCriteria.Providers.Support.SpineEvents
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

theorem B3 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)
  (c : ℝ) (_hc : 0 < c)
  (_hGap : referenceWalkIncrementEntropy p + ENNReal.ofReal c <
    InformationTheory.klDiv (ν.tilted (fun r => β * r)) ν),
  let W := fun (N : ℕ) (η : Ω) => normalizedPointToPlanePartitionFunction
    p ν β hExp (fun j => ω j η) 0 N (Nat.zero_le N) x
  let Ptilde := fun N : ℕ => sizeBiasedDisorderMeasure
    p ν β hExp P ω 0 N (Nat.zero_le N) x
  Tendsto (fun N => Ptilde N {η | ENNReal.ofReal (Real.exp (c * N)) < W N η})
    atTop (𝓝 1)
) := by
  intro d Ω _ p ν _ β e P _ ω hi hl x c hc hgap W Ptilde
  let μ := ν.tilted (fun r => β * r)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (f := fun r => β * r) e
  let Q := (Measure.infinitePi (fun _ : ℕ => p.toMeasure)).prod
    (P.prod (Measure.infinitePi (fun _ : ℕ+ => μ)))
  let Y := fun (N : ℕ) (z : (ℕ → LatticeSite d) × Ω × (ℕ+ → ℝ)) =>
    spineEnvironment 0 N (Nat.zero_le _) x (fun i => z.1 i.val)
      (fun j => ω j z.2.1) z.2.2
  let E := fun (N : ℕ) => {w | ENNReal.ofReal (Real.exp (c * N)) <
    normalizedPointToPlanePartitionFunction p ν β e w 0 N (Nat.zero_le _) x}
  have ha : ∀ᵐ z ∂Q, ∀ᶠ N in atTop, z ∈ Y N ⁻¹' E N := by
    obtain ⟨f,hf,h⟩ := spine_growth p ν β e P c hc hgap
    filter_upwards [h] with z hz
    filter_upwards [hz.2] with N hN
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
      (Real.exp_lt_exp.mpr hN))
      (spine_single_path p ν β e x f hf z.1 hz.1 z.2.2 (fun j => ω j z.2.1) N)
  refine (spine_event_probability Q (fun N => Y N ⁻¹' E N) ha).congr' ?_
  refine Eventually.of_forall fun N => ?_
  have hm : MeasurableSet (E N) :=
    measurableSet_lt measurable_const (normalized_partitionFunctions_measurable
      p ν β e (fun j (w : ℕ+ × LatticeSite d → ℝ) => w j) 0 N (Nat.zero_le N)
      (fun j _ _ => measurable_pi_apply j) x).2
  exact (spine_field_law p ν β e P ω hi hl x N).measure_mem_eq hm

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
