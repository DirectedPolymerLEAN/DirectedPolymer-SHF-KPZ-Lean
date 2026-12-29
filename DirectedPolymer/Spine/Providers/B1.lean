module

public import DirectedPolymer.Spine.Proofs.Blocks

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v
namespace DirectedPolymer.Internal.Spine.Providers
public section

theorem iIndepFun_and_identDistrib_spineBlock : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  {ι : Type v} (r s : ι → ℕ)
  (hmr : ∀ i, m ≤ r i) (hrs : ∀ i, r i + s i ≤ N)
  (hdisj : Pairwise fun i j =>
    Disjoint (Set.Ioc (r i) (r i + s i)) (Set.Ioc (r j) (r j + s j))),
  let J := sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  let Z := fun (i : ι) (z : PathIncrements d (N - m) × Ω) =>
    spineBlock m N x z.1 (fun j => ω j z.2) (r i) (s i) (hmr i) (hrs i)
  iIndepFun Z J ∧ ∀ i,
    IdentDistrib (Z i)
      (fun z : PathIncrements d (s i) × Ω =>
        spineBlock 0 (s i) 0 z.1 (fun j => ω j z.2) 0 (s i)
          (Nat.zero_le _) (by omega))
      J (sizeBiasedPathDisorderMeasure p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0)
) := by
  exact @DirectedPolymer.Internal.Spine.Proofs.iIndepFun_and_identDistrib_spineBlock

end
end DirectedPolymer.Internal.Spine.Providers
