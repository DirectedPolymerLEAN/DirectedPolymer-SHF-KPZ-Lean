module

public import DirectedPolymer.HigherMoments.Proofs.UniformIntegrability
public import DirectedPolymer.DisorderPhases
import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.HigherMoments
public section

theorem higher_moment_weakDisorder
    {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (q : ℝ) (hq : 1 < q)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ N : ℕ, (∫⁻ z,
      (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j z) 0 N (Nat.zero_le N) x) ^ q ∂P) ≤ C) :
    WeakDisorder p ν β hExp P ω x := by
  obtain ⟨f, hf, hfi, hfl, heq⟩ :=
    FreeEnergy.exists_measurable_iid_version P ν ω hLaw hIndep
  let W (N : ℕ) (z : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => f j z) 0 N (Nat.zero_le N) x
  have hW (N : ℕ) : Measurable (W N) :=
    (normalizedPointToPlanePartitionFunction_first_moment p ν β hExp P f hf hfi hfl
      0 N (Nat.zero_le N) x).1
  have hWbound (N : ℕ) : (∫⁻ z, W N z ^ q ∂P) ≤ C := by
    apply le_trans _ (hbound N)
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [heq] with z hz
    simp only [W, funext hz]
  have hui : UniformIntegrable (fun N z => (W N z).toReal) 1 P := by
    apply absolute_moments_uniformIntegrable P _
      (fun N => (hW N).ennreal_toReal.aestronglyMeasurable) q hq C hC
    intro N
    apply le_trans (lintegral_mono fun z => ?_) (hWbound N)
    rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (zero_lt_one.trans hq).le
  have hw := (disorderPhases_iff_uniformIntegrable p ν β hExp P f hf hfi hfl x).1.mpr hui
  unfold WeakDisorder at hw ⊢
  filter_upwards [heq, hw] with z hz hwz
  simpa only [funext hz] using hwz

end
end DirectedPolymer.Internal.HigherMoments
