module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.GaussianFreeEnergyOverlap.Proofs.LimitPath
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2
@[expose] public section


open DirectedPolymer.Internal.GaussianFreeEnergyOverlap.Proofs

/-- Adapt the library's proof in GaussianFreeEnergyOverlap.Proofs.LimitConvex.
Only the two endpoints and their convex combination need finite exponential
moments. Use Scott Armstrong's cumulant convexity on its integrability set. -/
lemma originalFiniteConvex : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
  (x : LatticeSite d) (N : ℕ+)
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
  (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
  let t := a * β₁ + b * β₂
  let e : Integrable (fun r : ℝ => Real.exp (t * r)) ν :=
    convex_integrableExpSet (X := id) (μ := ν) (x := β₁) (y := β₂)
      hExp₁ hExp₂ ha hb hab
  let F := fun (β : ℝ) (eβ : Integrable (fun r : ℝ => Real.exp (β * r)) ν) =>
    normalizedFiniteFreeEnergy p ν β eβ hAbs P ω hLaw hIndep x N
  F t e + cgf id ν t ≤
    a * (F β₁ hExp₁ + cgf id ν β₁) + b * (F β₂ hExp₂ + cgf id ν β₂)
) := by
  intro d Ω _ p ν _ hAbs P _ ω hLaw hIndep x N s t es et a b ha hb hab r er F
  have hid : Integrable (fun z : ℝ => z) ν :=
    (integrable_norm_iff measurable_id.aestronglyMeasurable).mp
      (by simpa only [id_eq, Real.norm_eq_abs] using hAbs)
  let Z (v : ℝ) (η : Ω) := pointToPlanePartitionFunction p
    (gibbsFactor v (fun j => ω j η)) 0 N (Nat.zero_le _) x
  let L (v : ℝ) (η : Ω) := Real.log (Z v η).toReal
  have hL (v : ℝ) (ev : Integrable (fun z : ℝ => Real.exp (v * z)) ν) :
      (∀ᵐ η ∂P, Z v η ≠ ⊤) ∧ Integrable (L v) P := by
    have h := log_pointToPlanePartitionFunction_centered_eq_normalized p ν v ev
      (hid.const_mul v) P ω hIndep hLaw 0 N (Nat.zero_le _) x
    exact ⟨h.1.mono (fun _ hη => hη.2.1.ne), h.2.1⟩
  have hs := hL s es
  have ht := hL t et
  have hr := hL r er
  have hle : L r ≤ᵐ[P] fun η => a * L s η + b * L t η := by
    filter_upwards [hs.1, ht.1, hr.1] with η hηs hηt hηr
    let ξ := fun j => ω j η
    have h1 := partition_mgf p ξ x N s hηs
    have h2 := partition_mgf p ξ x N t hηt
    have h3 := partition_mgf p ξ x N r hηr
    have hconv := Critical2DKPZ.GaussianConvexity.convexOn_cgf_integrableExpSet
      (FreeEnergy.referenceIncrementDistribution p N).toMeasure (pathEnergy ξ x N)
    change Real.log (Z r η).toReal ≤ a * Real.log (Z s η).toReal + b * Real.log (Z t η).toReal
    unfold Z
    rw [h3.2, h1.2, h2.2]
    exact hconv.2 (x := s) (y := t) h1.1 h2.1 ha hb hab
  have h := integral_mono_ae hr.2 ((hs.2.const_mul a).add (ht.2.const_mul b)) hle
  rw [integral_add' (hs.2.const_mul a) (ht.2.const_mul b),
    integral_const_mul, integral_const_mul] at h
  have hdiv := div_le_div_of_nonneg_right h (Nat.cast_nonneg (N : ℕ) : (0 : ℝ) ≤ _)
  rw [add_div, mul_div_assoc, mul_div_assoc b] at hdiv
  unfold F
  rw [normalizedFinite_plus_cgf, normalizedFinite_plus_cgf, normalizedFinite_plus_cgf]
  exact hdiv

end
end DirectedPolymer.Internal.FreeEnergyAndL2
