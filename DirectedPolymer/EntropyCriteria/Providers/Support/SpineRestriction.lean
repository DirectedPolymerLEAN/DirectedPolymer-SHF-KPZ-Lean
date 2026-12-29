module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

lemma spine_restrict_law {d : ℕ+} {A Ω U : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace U]
    (p : PMF (LatticeSite d)) (R : Measure A) [IsProbabilityMeasure R]
    (N : ℕ) (M : Measure Ω)
    (Y : PathIncrements d N × A → U) (X : Ω → U)
    (h : IdentDistrib Y X ((Measure.pi (fun _ : Fin N => p.toMeasure)).prod R) M) :
    IdentDistrib (fun z : (ℕ → LatticeSite d) × A => Y ((fun i => z.1 i.val), z.2)) X
      ((Measure.infinitePi (fun _ : ℕ => p.toMeasure)).prod R) M := by
  let A₁ := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  let A₂ := Measure.pi (fun _ : Fin N => p.toMeasure)
  let cut := fun (z : ℕ → LatticeSite d) (i : Fin N) => z i.val
  have hcut : MeasurePreserving cut A₁ A₂ := by
    refine ⟨Measurable.of_eval fun i => measurable_pi_apply i.val, ?_⟩
    unfold A₂
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => p.toMeasure)
      (f := fun i : Fin N => i.val) Fin.val_injective
  have hm := hcut.prod (MeasurePreserving.id R)
  refine ⟨h.aemeasurable_fst.comp_quasiMeasurePreserving hm.quasiMeasurePreserving,
    h.aemeasurable_snd, ?_⟩
  change Measure.map (Y ∘ Prod.map cut id) (A₁.prod R) = _
  have hmap : AEMeasurable Y (Measure.map (Prod.map cut id) (A₁.prod R)) := by
    rw [hm.map_eq]
    exact h.aemeasurable_fst
  rw [← hmap.map_map_of_aemeasurable hm.aemeasurable, hm.map_eq]
  exact h.map_eq

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
