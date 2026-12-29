module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.MeshIndex
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.MeshScale
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.MeshLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open DirectedPolymer.Internal.InvariancePrinciple.Proofs

variable {d : ℕ+}

lemma meshMapDirac {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (K : X × ℝ → X) (hK : Continuous K)
    (h1 : ∀ x, K (x,1) = x)
    {ν : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {r : ℕ → ℝ}
    (hν : Tendsto ν atTop (𝓝 μ)) (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun j => (ν j).map (fun x => K (x,r j))) atTop (𝓝 μ) := by
  have ht : Tendsto (fun j => ((ν j).prod (diracProba (r j))).map K) atTop
      (𝓝 ((μ.prod (diracProba 1)).map K)) :=
    (ProbabilityMeasure.continuous_map hK).continuousAt.tendsto.comp
      (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
        (hν.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hr)))
  have he (A : ProbabilityMeasure X) (s : ℝ) :
      (A.prod (diracProba s)).map K = A.map (fun x => K (x,s)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      ProbabilityMeasure.toMeasure_map]
    change Measure.map K ((A : Measure X).prod (Measure.dirac s)) = _
    rw [Measure.prod_dirac,Measure.map_map hK.measurable (by fun_prop)]
    rfl
  simp only [he,h1] at ht
  have hi : μ.map (fun x => x) = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]; exact Measure.map_id
  rwa [hi] at ht

lemma meshTransfer (c : Fin d.val → ℝ) (a : ℕ) (ha : 0 < a)
    (Q : ℕ → ProbabilityMeasure (ℕ → LatticeSite d))
    (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1,Fin d.val → ℝ))
    (h : ∀ j N : ℕ → ℕ, Tendsto j atTop atTop →
      Tendsto (fun n => (Q (N n)).map
        (rescaledWalkPath c (fun l => Real.sqrt l) ((j n + 1)^a))) atTop (𝓝 μ)) :
    ∀ N : ℕ → ℕ, Tendsto (fun n => (Q (N n)).map
      (rescaledWalkPath c (fun l => Real.sqrt l) n)) atTop (𝓝 μ) := by
  intro N
  obtain ⟨j,hj,hu,hr⟩ := meshIndex a ha
  let K := fun z : C(Set.Icc (0 : ℝ) 1,Fin d.val → ℝ) × ℝ => meshScale (d := d) z.2 z.1
  have ht := meshMapDirac K meshScale_continuous meshScale_one (h j N hj) hr
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0, hr.eventually (lt_mem_nhds
    (show (1/2 : ℝ) < 1 by norm_num))] with n hn hn'
  let r : ℝ := (n : ℝ) / ↑((j n + 1)^a)
  have hk : Measurable (fun x => K (x,r)) :=
    meshScale_continuous.measurable.comp (measurable_id.prodMk measurable_const)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hk (path_measurable _ _ _)]
  congr 1
  funext b
  exact meshScale_path c hn (hu n) (le_of_lt hn') b

lemma meshUniform (f : ℕ → ℕ → ℝ) (l : ℝ)
    (h : ∀ N : ℕ → ℕ, Tendsto (fun n => f n (N n)) atTop (𝓝 l)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N → |f n N - l| < ε := by
  intro ε hε
  classical
  let T (n : ℕ) := ∃ N, ¬ |f n N - l| < ε
  let N := fun n => if t : T n then t.choose else 0
  filter_upwards [(Metric.tendsto_nhds.mp (h N)) ε hε] with n hn
  rw [Real.dist_eq] at hn
  intro m _
  by_contra hbad
  have ht : T n := ⟨m,hbad⟩
  simp only [N,dite_eq_left ht] at hn
  exact ht.choose_spec hn

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
