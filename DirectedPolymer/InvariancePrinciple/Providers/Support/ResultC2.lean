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
public import DirectedPolymer.InvariancePrinciple.Providers.Support.PrefixLimit
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InvariancePrinciple.Proofs
public section

theorem C2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let R := referenceWalkIncrementLaw p
  ∀ {E : Type v} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : ℕ → (ℕ → LatticeSite d) → E) (hX : ∀ n, Measurable (X n))
    (hLimit : ∀ f : E →ᵇ ℝ, Tendsto (fun n => ∫ b, f (X n b) ∂R)
      atTop (𝓝 (∫ y, f y ∂μ)))
    (hReplace : ∀ m : ℕ, TendstoInMeasure (R.prod R)
      (fun n z => dist (X n z.1) (X n (fun i => if i < m then z.2 i else z.1 i))) atTop (fun _ => 0))
    (hPrefix : ∀ n b b', (∀ i, i < n → b i = b' i) → X n b = X n b')
    (κ : Kernel Ω (ℕ → LatticeSite d)) [IsMarkovKernel κ]
    (hκ : ∀ᵐ η ∂P, ∀ (n : ℕ) (a : PathIncrements d (n - 0)),
      κ η {b | ∀ i : Fin (n - 0), b i.val = a i} =
        infiniteVolumePolymerPrefixProbability p ν β hExp (fun j => ω j η)
          0 n (Nat.zero_le _) x a)
    (f : E →ᵇ ℝ),
    let Y := fun n η => ∫ b, f (X n b) ∂κ η
    Tendsto (fun n => ∫ η, |Y n η - (∫ y, f y ∂μ)| ∂P) atTop (𝓝 0) ∧
    TendstoInMeasure P Y atTop (fun _ => ∫ y, f y ∂μ)
) := by
  intro d p ν _ β e Ω _ P _ ω hi hl x hw R E _ _ _ _ _ μ _ X hx hlim hr hc κ _ hκ f Y
  let F := fun n b => f (X n b)
  let w := fun η j => (normalizedGibbsFactor ν β e (fun i => ω i η) j).val
  let T := fun n N η => polymerExpectation p (w η) x N (F n)
  let c := ∫ z, f z ∂μ
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  have hF (n) : Measurable (F n) := f.continuous.measurable.comp (hx n)
  have hb (n b) : |F n b| ≤ ‖f‖ := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
  have iY (n) : Integrable (Y n) P := by
    refine Integrable.of_bound ((hF n).stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun η => ?_)
    have h : ‖∫ b, F n b ∂κ η‖ ≤ ∫ _ : ℕ → LatticeSite d, ‖f‖ ∂κ η :=
      (norm_integral_le_integral_norm _).trans (integral_mono (test_integrable f (hx n)).norm
        (integrable_const _) (fun b => f.norm_coe_le_norm _))
    simpa using h
  refine from_mean P Y c iY ?_
  intro ε he
  filter_upwards [(C1 p ν β e P ω hi hl x hw μ X hx hlim hr f).1 (ε/2) (half_pos he)] with n hn
  have hT : ∀ᵐ η ∂P, (∀ k, |T n (n+k) η| ≤ ‖f‖) ∧
      Tendsto (fun k => T n (n+k) η) atTop (𝓝 (Y n η)) := by
    obtain ⟨ha,hi',hp,hm⟩ := site_weights ν β e P ω hi hl
    have H := A2 p P _ ha hi' hp hm x
    have hu := ae_all_iff.mpr fun N => (H N (fun _ => 1) (integrable_const _) measurable_const).1
    have ig : Integrable (F n) R := test_integrable f (hx n)
    have hv := ae_all_iff.mpr fun N => (H N _ ig (hF n)).1
    filter_upwards [A4 p ν β e P ω hi hl x,hκ,hu,hv,
      ae_tendsto_polymerPrefixProbability_totalVariation p ν β e P ω hi hl x hw]
      with η h hK h1 h2 ht
    refine transfer_prefix p x n (w η) (fun _ =>
      (normalizedGibbsFactor ν β e (fun i => ω i η) _).property.le) (fun N => (h N).1)
      (F n) h2 h1 (fun b b' hbb => congrArg f (hc n b b' hbb))
      (κ η) (test_integrable f (hx n)) ‖f‖ (hb n) ?_
    refine (ht n).congr' (Eventually.of_forall fun k => ?_)
    have ha := (h (n+k)).2.2 n (Nat.le_add_right n k)
    let a₀ : PathIncrements d (n - 0) := fun _ => 0
    have hf := (ha a₀).choose
    dsimp only
    rw [dite_eq_left hf]
    apply tsum_congr
    intro a
    unfold cyl w
    rw [hK n a, (ha a).choose_spec]
  have hD : Tendsto (fun k => ∫ η, |T n (n+k) η - c| ∂P) atTop
      (𝓝 (∫ η, |Y n η - c| ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ + |c|) (fun k =>
      (((hn (n+k) (Nat.le_add_right n k)).1.sub (integrable_const c)).abs.aestronglyMeasurable))
      (integrable_const _) ?_ ?_
    · intro k
      filter_upwards [hT] with η ht
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add_left (ht.1 k) _)
    · filter_upwards [hT] with η ht using (ht.2.sub_const c).abs
  exact (le_of_tendsto hD (Eventually.of_forall fun k => (hn (n+k) (Nat.le_add_right n k)).2.le)).trans_lt
    (half_lt_self he)

end
end DirectedPolymer.Internal.InvariancePrinciple.Proofs
