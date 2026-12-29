-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.EnvironmentTilts
public import DirectedPolymer.Spine

import DirectedPolymer.TiltedBlocksAndDisorder.Providers.A2

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
public section

theorem identDistrib_block_pathTiltedDisorderMeasure : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (a : PathIncrements d (N - m)) (B : Finset (ℕ+ × LatticeSite d)),
  let X := fun η (j : ↥B) => ω j.val η
  let Q := P.withDensity (fun η => ENNReal.ofReal
    (finiteEnvironmentTiltDensity (fun _ : ↥B => ν)
      (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m N hmN x a))
      (fun _ => β)
      (fun _ _ => hExp) (X η)))
  Set.InjOn (fun j : ↥B => j.val.1)
    (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m N hmN x a) : Set ↥B) ∧
    IsProbabilityMeasure Q ∧
    IdentDistrib X X (pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a) Q
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.TiltedBlocksAndDisorder.Providers.identDistrib_block_pathTiltedDisorderMeasure
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
