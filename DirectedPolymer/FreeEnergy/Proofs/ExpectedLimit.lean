module

public import DirectedPolymer.FreeEnergy.Proofs.Superadditivity
public import DirectedPolymer.FreeEnergy.Proofs.Expected.PositiveSuperadditiveLimit

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergy
public section

/-- The exact approved common expected limit, with its finite bounds and supremum property. -/
theorem exists_unique_free_energy_limit : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  ∃! F : ℝ,
    (∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N)
        atTop (nhds F)) ∧
    (∀ (x : LatticeSite d) (N : ℕ+), normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N ≤ F) ∧
    β * (∫ r : ℝ, r ∂ν) - cgf id ν β ≤ F ∧ F ≤ 0
) := by
  intro d Ω instΩ p ν instν β hExp hAbs P instP ω hLaw hIndep
  let a (N : ℕ+) := normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep 0 N
  have hb (N : ℕ+) := finite_free_energy_bounds p ν β hExp hAbs P ω hLaw hIndep 0 N
  obtain ⟨F, hlim, hle, hlo, hhi⟩ := exists_limit_of_superadditive_pnat_bounds a
    (β * (∫ r : ℝ, r ∂ν) - cgf id ν β) 0 (fun N => (hb N).1) (fun N => (hb N).2)
    (finite_free_energy_superadditive p ν β hExp hAbs P ω hLaw hIndep 0)
  have heq (x : LatticeSite d) (N : ℕ+) :
      normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N = a N :=
    normalizedFiniteFreeEnergy_eq_origin p ν β hExp hAbs P ω hLaw hIndep x N
  refine ⟨F, ⟨?_, ?_, hlo, hhi⟩, ?_⟩
  · intro x
    exact hlim.congr' (Eventually.of_forall (fun N => (heq x N).symm))
  · intro x N
    exact (heq x N).trans_le (hle N)
  · intro G hG
    exact tendsto_nhds_unique (hG.1 0) hlim

end
end DirectedPolymer.Internal.FreeEnergy
