module

public import DirectedPolymer.TiltedBlocksAndDisorder.Proofs.Disjoint

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w z
namespace DirectedPolymer.Internal.TiltedBlocksAndDisorder.Providers
public section

theorem iIndepFun_of_disjoint_coordinate_sets : (
∀ {ι : Type u} {κ : Type v} {Ω : Type w} [MeasurableSpace Ω]
  {E : Type z} [MeasurableSpace E] (P : Measure Ω)
  (X : ι → Ω → E) (hIndep : iIndepFun X P)
  (hMeas : ∀ j, AEMeasurable (X j) P)
  (B : κ → Set ι) (hB : Pairwise (fun i j => Disjoint (B i) (B j))),
  iIndepFun (fun i η (j : ↥(B i)) => X j.val η) P
) := by
  exact @DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs.iIndepFun_of_disjoint_coordinate_sets

end
end DirectedPolymer.Internal.TiltedBlocksAndDisorder.Providers
