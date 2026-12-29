module

public import DirectedPolymer.InfiniteVolume
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

public import DirectedPolymer.InvariancePrinciple.ReferenceWalkIncrementLaw
public import DirectedPolymer.InvariancePrinciple.WeightedPathExpectation
public import DirectedPolymer.InvariancePrinciple.PolymerExpectation
public import DirectedPolymer.InvariancePrinciple.RescaledWalkPath
public import DirectedPolymer.InvariancePrinciple.Providers.Support.MeanTransfer
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

theorem C1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let R := referenceWalkIncrementLaw p
  ∀ {E : Type v} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : ℕ → (ℕ → LatticeSite d) → E) (hX : ∀ n, Measurable (X n))
    (hLimit : ∀ f : E →ᵇ ℝ, Tendsto (fun n => ∫ b, f (X n b) ∂R)
      atTop (𝓝 (∫ y, f y ∂μ)))
    (hReplace : ∀ m : ℕ, TendstoInMeasure (R.prod R)
      (fun n z => dist (X n z.1) (X n (fun i => if i < m then z.2 i else z.1 i))) atTop (fun _ => 0))
    (f : E →ᵇ ℝ),
    let Y := fun n N η => polymerExpectation p (w η) x N (fun b => f (X n b))
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
      Integrable (Y n N) P ∧ (∫ η, |Y n N η - (∫ y, f y ∂μ)| ∂P) < ε) ∧
    TendstoInMeasure P (fun n => Y n n) atTop (fun _ => ∫ y, f y ∂μ)
) := by
  intro d p ν _ β e Ω _ P _ ω hi hl x hw w R E _ _ _ _ _ μ _ X hx hlim hr f Y
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  let F := fun n b => f (X n b)
  let b := fun n => ∫ a, F n a ∂R
  let c := ∫ z, f z ∂μ
  have hF (n) : Measurable (F n) := f.continuous.measurable.comp (hx n)
  have hb : ∃ C : ℝ, ∀ n z, |F n z| ≤ C :=
    ⟨‖f‖,fun n z => by rw [← Real.norm_eq_abs];exact f.norm_coe_le_norm _⟩
  have ha := B3 p ν β e P ω hi hl x hw F hF hb
    (fun m => replacement_for_test p μ X hx f m hlim (hr m))
  have hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
      Integrable (Y n N) P ∧ (∫ η, |Y n N η - c| ∂P) < ε := by
    intro ε he
    filter_upwards [ha (ε/2) (half_pos he),
      (Metric.tendsto_nhds.mp (hlim f)) (ε/2) (half_pos he)] with n hn ht
    intro N hN
    obtain ⟨iy,hy⟩ := hn N hN
    have ht' : |b n - c| < ε/2 := by rwa [← Real.dist_eq]
    refine ⟨iy,?_⟩
    have hle : (∫ η, |Y n N η - c| ∂P) ≤
        ∫ η, |Y n N η - b n| + |b n - c| ∂P :=
      integral_mono (iy.sub (integrable_const c)).abs
        (((iy.sub (integrable_const (b n))).abs).add (integrable_const _))
        (fun η => abs_sub_le _ _ _)
    erw [integral_add (iy.sub (integrable_const _)).abs (integrable_const _),
      integral_const,probReal_univ, one_smul] at hle
    exact hle.trans_lt ((add_lt_add hy ht').trans_eq (add_halves ε))
  refine ⟨hs,?_⟩
  have iY (n) : Integrable (Y n n) P := by
    obtain ⟨ha,hi',hp,hm⟩ := site_weights ν β e P ω hi hl
    have H := A2 p P _ ha hi' hp hm x n
    have ig : Integrable (F n) R := test_integrable f (hx n)
    have iF := (H (F n) ig (hF n)).2.1
    have iZ := (H (fun _ => 1) (integrable_const _) measurable_const).2.1
    refine Integrable.of_bound (iF.aemeasurable.div iZ.aemeasurable).aestronglyMeasurable ‖f‖ ?_
    filter_upwards [A4 p ν β e P ω hi hl x, (H (F n) ig (hF n)).1,
      (H (fun _ => 1) (integrable_const _) measurable_const).1] with η h h1 h2
    let L := along x n (w η)
    have hz : 0 < ∫ z, 1 * L z ∂R := (h n).1
    change ‖(∫ z, F n z * L z ∂R) / (∫ z, 1 * L z ∂R)‖ ≤ ‖f‖
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hz,div_le_iff₀ hz,← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono h1.abs (h2.const_mul _) ?_)
    intro z
    have nn : 0 ≤ L z := Finset.prod_nonneg fun _ _ =>
      (normalizedGibbsFactor ν β e (fun j => ω j η) _).property.le
    change |F n z * L z| ≤ ‖f‖ * (1 * L z)
    rw [abs_mul,abs_of_nonneg nn,one_mul,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) nn
  exact (from_mean P _ c iY (fun ε he => (hs ε he).mono fun n hn => (hn n le_rfl).2)).2

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
