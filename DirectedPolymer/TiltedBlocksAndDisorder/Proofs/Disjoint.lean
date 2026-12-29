module

public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Process.Basic
import DirectedPolymer.Spine.Proofs.BlockLaw

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w z
namespace DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
public section

/-- Test finite subcollections of the processes. The selected pairs
of a block and a site map injectively to the original coordinates. -/
theorem iIndepFun_of_disjoint_coordinate_sets : (
∀ {ι : Type u} {κ : Type v} {Ω : Type w} [MeasurableSpace Ω]
  {E : Type z} [MeasurableSpace E] (P : Measure Ω)
  (X : ι → Ω → E) (hIndep : iIndepFun X P)
  (hMeas : ∀ j, AEMeasurable (X j) P)
  (B : κ → Set ι) (hB : Pairwise (fun i j => Disjoint (B i) (B j))),
  iIndepFun (fun i η (j : ↥(B i)) => X j.val η) P
) := by
  intro ι κ Ω _ E _ P X hi hm B hd
  refine iIndepFun.iIndepFun_process₀ (X := fun i (j : ↥(B i)) => X j.val)
    (fun _ j => hm j.val) ?_
  intro I J
  let e : (Σ i : ↥I, ↥(J i)) → ι := fun p => p.2.val.val
  have he : Function.Injective e := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    change a.val.val = b.val.val at hab
    have h : i = j := by
      by_contra hne
      have dis := hd (show i.val ≠ j.val from fun q => hne (Subtype.ext q))
      exact Set.disjoint_left.mp dis a.val.property (hab.symm ▸ b.val.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext hab))
  have ind := hi.precomp he
  exact Spine.Proofs.independentRows (f := fun p => X (e p)) (fun p => hm (e p)) ind
    (κ := fun i : ↥I => ↥(J i)) (fun i j => Sigma.mk i j) (fun _ _ h => h)

end
end DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs
