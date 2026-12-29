module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import DirectedPolymer.EntropyCriteria.Providers.Support.SpineLaw
public import DirectedPolymer.EntropyCriteria.Providers.Support.SpineTruncation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

lemma spine_growth {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (c : ℝ) (hc : 0 < c) (hgap : referenceWalkIncrementEntropy p + ENNReal.ofReal c <
      InformationTheory.klDiv (ν.tilted (fun r => β * r)) ν) :
    let Q := (Measure.infinitePi (fun _ : ℕ => p.toMeasure)).prod
      (P.prod (Measure.infinitePi (fun _ : ℕ+ => ν.tilted (fun r => β * r))))
    ∃ f : ℝ → ℝ, (∀ r, f r ≤ β * r - cgf id ν β) ∧
      ∀ᵐ z ∂Q, (∀ i, p (z.1 i) ≠ 0) ∧ ∀ᶠ n : ℕ in atTop,
        c * n < (∑ i ∈ Finset.range n, Real.log (p (z.1 i)).toReal) +
          (∑ i ∈ Finset.range n, f (z.2.2 ⟨i+1, Nat.succ_pos i⟩)) := by
  intro Q
  let μ := ν.tilted (fun r => β * r)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (f := fun r => β * r) e
  let H := referenceWalkIncrementEntropy p
  have hH : H < ∞ := lt_of_le_of_lt le_self_add (hgap.trans_le le_top)
  have hg : ENNReal.ofReal (H.toReal + c) < InformationTheory.klDiv μ ν := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hc.le, ENNReal.ofReal_toReal hH.ne]
    exact hgap
  obtain ⟨f,hm,hi,hf,hb⟩ := spine_log_weight ν β e _ hg
  refine ⟨f,hf,?_⟩
  have hgap' : c < -H.toReal + ∫ r, f r ∂μ := by
    change H.toReal + c < ∫ r, f r ∂μ at hb
    linarith only [hb]
  obtain ⟨hiX, hX⟩ := spine_log_mass p hH
  have h1 := spine_strong_law p.toMeasure id Function.injective_id _
    (measurable_of_countable _) hiX
  rw [hX] at h1
  let σ : ℕ → ℕ+ := fun i => ⟨i+1, Nat.succ_pos i⟩
  have hs : Function.Injective σ := fun i j h =>
    Nat.succ.inj (congrArg PNat.val h)
  have h2 := spine_strong_law μ σ hs f hm hi
  let A := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  let B := Measure.infinitePi (fun _ : ℕ+ => μ)
  have ha : QuasiMeasurePreserving Prod.fst Q A := Measure.quasiMeasurePreserving_fst
  have hb' : QuasiMeasurePreserving (fun z => z.2.2) Q B :=
    Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
  filter_upwards [ha.ae (spine_positive_masses p), ha.ae h1, hb'.ae h2] with z hz h₁ h₂
  refine ⟨hz,?_⟩
  filter_upwards [(h₁.add h₂).eventually (lt_mem_nhds hgap'), eventually_gt_atTop 0] with n hn hp
  change c < _ / (n : ℝ) + _ / (n : ℝ) at hn
  rw [← add_div] at hn
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hp)).mp hn

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
