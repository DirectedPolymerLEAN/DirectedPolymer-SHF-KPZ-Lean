module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultC1
public import DirectedPolymer.PolymerComparisons.Providers.Support.CrossingRatio
public import DirectedPolymer.PolymerComparisons.Providers.Support.TruncatedMean
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem C2 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x)
  (N : ℕ) (a : ℝ≥0∞) (ha : 0 < a) (ha' : a < ∞),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let c := ∫⁻ ζ, min (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x) 1 ∂P
  0 < c ∧ c ≤ 1 ∧
    P {ζ | ∃ m : ℕ, m ≤ N ∧ a < W m ζ} ≤
      (2 / c) * P {ζ | a * c / 2 < W N ζ}
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x hw N a ha ha' W c
  obtain ⟨f, hm, hf, hν', he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have hw' := (CriticalInverseTemperature.phases_congr p ν β e P ω f he x).1.mp hw
  let V (n : ℕ) (ζ : Ω) := normalizedPointToPlanePartitionFunction p ν β e
    (fun j => f j ζ) 0 n (Nat.zero_le _) x
  have heV : ∀ᵐ ζ ∂P, ∀ n : ℕ, W n ζ = V n ζ := by
    filter_upwards [he] with ζ hz n
    simp only [W,V,hz]
  have hc : c = ∫⁻ ζ, min (normalizedPointToPlanePartitionFunctionLowerLimit p ν β e
      (fun j => f j ζ) x) 1 ∂P := by
    apply lintegral_congr_ae
    filter_upwards [he] with ζ hz
    simp only [hz]
  have hb := truncated_mean_bound p ν β e P f hm hf hν' x hw'
  dsimp only at hb
  rw [← hc] at hb
  obtain ⟨hc0,hc1,hb⟩ := hb
  refine ⟨hc0,hc1,?_⟩
  have h1 : P {ζ | ∃ j ≤ N, a < W j ζ} = P {ζ | ∃ j ≤ N, a < V j ζ} := by
    apply measure_congr
    filter_upwards [heV] with ζ hz
    simp only [hz]
  have h2 : P {ζ | a*c/2 < W N ζ} = P {ζ | a*c/2 < V N ζ} := by
    apply measure_congr
    filter_upwards [heV] with ζ hz
    simp only [hz]
  rw [h1,h2]
  let F := disorderFiltration f hm
  have had : ∀ k : ℕ, Measurable[F k] (V k) :=
    (normalizedPointToPlanePartitionFunction_martingale_property p ν β e P f hm hf hν' x).1
  have hV (k : ℕ) : ∀ᵐ ζ ∂P, V k ζ ≠ ∞ :=
    (normalizedPointToPlanePartitionFunction_first_moment p ν β e P f hm hf hν'
      0 k (Nat.zero_le _) x).2.2
  have hN := (had N).mono (F.le N) le_rfl
  refine first_crossing_bound P F (fun k => {ζ | a < V k ζ})
    (fun k => measurableSet_lt measurable_const (had k)) _ (measurableSet_lt measurable_const hN)
    N (2/c) ?_
  intro k hk A hmA hA
  let g (w : ℝ) := -min w 1
  have hg : ConvexOn ℝ (Set.Ioi 0) g :=
    ((concaveOn_id (convex_Ioi (0:ℝ))).inf (concaveOn_const 1 (convex_Ioi _))).neg
  obtain ⟨hpr, _, hint, _⟩ := plane_law_facts p ν β e (N-k)
  have hg' : Integrable g (normalizedPointToPlanePartitionFunctionLaw p ν β e (N-k)) :=
    (hint.inf (integrable_const 1)).neg
  obtain ⟨hgi,hge⟩ := C1 p ν β e P f hf hν' hm x k N hk g hg hg'
  refine crossing_ratio P (F.le k) (V k) (V N) (hV k) (hV N) hN a c ha ha' hc0 hc1
    A hmA hA _ (fun _ => rfl) hgi ?_
  filter_upwards [hge] with ζ hζ
  refine hζ.trans ?_
  dsimp only [g]
  rw [integral_neg]
  exact neg_le_neg (hb _)

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
