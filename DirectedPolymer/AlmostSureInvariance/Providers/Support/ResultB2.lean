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
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultB1
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.MeshAbstract
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.MeshReplacement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open DirectedPolymer.Internal.InvariancePrinciple.Proofs

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let W := fun (n : ℕ) η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
  let Wlim := fun η =>
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
  (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ m : ℕ+,
      (∫⁻ η, ENNReal.ofReal |W (m : ℕ) η - Wlim η| ∂P) ≤
        ENNReal.ofReal (C * Real.rpow (m : ℝ) (-a))) →
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw (referenceWalkCovariance p h₂) μ),
    ∀ᵐ η ∂P, ∀ f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
        |polymerExpectation p (w η) x N
          (fun b => f (rescaledWalkPath c (fun j => Real.sqrt j) n b)) -
          (∫ y, f y ∂(μ : Measure _))| < ε
) := by
  intro d p h₂ ν instν β hExp Ω ms P instP ω hIndep hLaw x W Wlim hRate w c μ hμ
  obtain ⟨a,C,ha,hC,hg⟩ := hRate
  obtain ⟨k,hk⟩ := exists_nat_gt (1/a)
  have hka : 1 < (k:ℝ)*a := (div_lt_iff₀ ha).mp hk
  have hw : ∀ᵐ η ∂P, ∀ N, 0 < weightedPathExpectation p (w η) x N (fun _ => 1) := by
    filter_upwards [weightedPathExpectation_one_and_polymerExpectation_cylinder p ν β hExp P ω
      hIndep hLaw x] with η h
    exact fun N => (h N).1
  apply meshAbstract P p x w (fun η j =>
    (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).property.le) hw c (2*k+4) (by omega) μ
  rintro F hf ⟨L,hL⟩
  let X := rescaledWalkPath c (fun j => Real.sqrt j)
  let u := fun n : ℕ => (n+1)^(2*k+4)
  let G := fun (n : ℕ) b => F (X (u n) b)
  have hm : ∀ n, Measurable (G n) := fun n =>
    hL.continuous.measurable.comp (path_measurable c _ _)
  have hb : ∃ B : ℝ, ∀ n b, |G n b| ≤ B := ⟨1,fun n b => by
    change |F _| ≤ _
    rw [abs_of_nonneg (hf _).1]
    exact (hf _).2⟩
  let g := fun m : ℕ => ∫⁻ η, ENNReal.ofReal |W m η - Wlim η| ∂P
  have ht := DirectedPolymer.Internal.AlmostSureInvariance.Proofs.B1 p ν β hExp P ω hIndep hLaw x G hm hb (fun n => (n+1)^k)
    (meshSeries (g:=g) hC.le hka hg) (meshReplacement p h₂ c k F hL)
  let : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  have hd : TendstoInDistribution (rescaledWalkPath c (fun j => Real.sqrt j))
      atTop id (fun _ => referenceWalkIncrementLaw p) (μ : Measure _) := by
    exact rescaledWalkPath_tendstoInDistribution p h₂ μ hμ
  have hh := (tendstoInDistribution_iff_forall_integral_rclike_tendsto
    ℝ hd.forall_aemeasurable hd.aemeasurable_limit).mp hd
  let f : C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ) →ᵇ ℝ :=
    { toFun := F
      continuous_toFun := hL.continuous
      map_bounded' := ⟨1,fun x y => by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hf x).1,(hf x).2,(hf y).1,(hf y).2]⟩ }
  have hu : Tendsto u atTop atTop :=
    (tendsto_pow_atTop (by omega : 2*k+4 ≠ 0)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht] with η hη
  intro j N hj
  have h1 : Tendsto (fun n => ∫ b, G (j n) b ∂referenceWalkIncrementLaw p) atTop
      (𝓝 (∫ y, F y ∂(μ : Measure _))) := (hh f).comp (hu.comp hj)
  have h0 : Tendsto (fun n => polymerExpectation p (w η) x (N n) (G (j n)) -
      (∫ b, G (j n) b ∂referenceWalkIncrementLaw p)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hj.eventually (hη ε hε)] with n hn
    rw [Real.dist_eq, sub_zero]
    exact hn (N n)
  have hs := h0.add h1
  simp only [sub_add_cancel, zero_add] at hs
  exact hs

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
