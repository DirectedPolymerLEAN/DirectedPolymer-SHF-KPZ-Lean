-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Probability.Independence.Basic

import DirectedPolymer.TiltedBlocksAndDisorder.Providers.A3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w z
namespace DirectedPolymer
public section

theorem iIndepFun_of_disjoint_coordinate_sets : (
∀ {ι : Type u} {κ : Type v} {Ω : Type w} [MeasurableSpace Ω]
  {E : Type z} [MeasurableSpace E] (P : Measure Ω)
  (X : ι → Ω → E) (hIndep : iIndepFun X P)
  (hMeas : ∀ j, AEMeasurable (X j) P)
  (B : κ → Set ι) (hB : Pairwise (fun i j => Disjoint (B i) (B j))),
  iIndepFun (fun i η (j : ↥(B i)) => X j.val η) P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.TiltedBlocksAndDisorder.Providers.iIndepFun_of_disjoint_coordinate_sets
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
