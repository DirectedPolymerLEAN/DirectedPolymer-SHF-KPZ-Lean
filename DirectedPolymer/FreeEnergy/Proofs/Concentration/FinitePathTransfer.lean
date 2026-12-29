module

public import DirectedPolymer.FreeEnergy.Proofs.Concentration.CanonicalField
import Mathlib.Tactic

/-! Transfer and deterministic normalization of finite-path concentration.
The adopted concentration theorem retains its DeepMind/Apache source record in
`Concentration.FinitePaths`; the transfer and normalization proofs here are local. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergy
@[expose] public section

/-- A finite-path logarithmic partition function on the positive-time field carrier. -/
noncomputable def finiteFieldLogPartition {d : ℕ+} {n : ℕ}
    (S : Finset (Fin n → LatticeSite d)) (w : (Fin n → LatticeSite d) → ℝ)
    (β : ℝ) (ξ : (ℕ+ × LatticeSite d) → ℝ) : ℝ :=
  Real.log (∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n,
    ξ (⟨i.val + 1, Nat.succ_pos _⟩, γ i)))

@[fun_prop] theorem finiteFieldLogPartition_measurable {d : ℕ+} {n : ℕ}
    (S : Finset (Fin n → LatticeSite d)) (w : (Fin n → LatticeSite d) → ℝ) (β : ℝ) :
    Measurable (finiteFieldLogPartition S w β) := by
  unfold finiteFieldLogPartition
  fun_prop

/-- The actual IID field and canonical product field give the same finite-path log law. -/
theorem identDistrib_finiteFieldLogPartition {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    {n : ℕ} (S : Finset (Fin n → LatticeSite d))
    (w : (Fin n → LatticeSite d) → ℝ) (β : ℝ) :
    IdentDistrib (fun η => finiteFieldLogPartition S w β (fun j => ω j η))
      (Concentration.finitePathLogPartition S w β) P (concentrationEnvironmentLaw ν) :=
  (identDistrib_concentration_field ν P ω hLaw hIndep).comp
    (finiteFieldLogPartition_measurable S w β)

/-- Finite-path logarithmic integrability requires only the absolute disorder mean. -/
theorem integrable_finiteFieldLogPartition {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    {n : ℕ} (S : Finset (Fin n → LatticeSite d))
    (w : (Fin n → LatticeSite d) → ℝ)
    (hw : ∀ γ ∈ S, 0 ≤ w γ) (hwSum : ∑ γ ∈ S, w γ = 1) (β : ℝ) :
    Integrable (fun η => finiteFieldLogPartition S w β (fun j => ω j η)) P :=
  (identDistrib_finiteFieldLogPartition ν P ω hLaw hIndep S w β).integrable_iff.mpr
    (Concentration.integrable_finitePathLogPartition_of_abs hAbs S hw hwSum β)

/-- The adopted smaller-opposite-moment concentration estimate on the actual IID field. -/
theorem finite_field_centered_mgf {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β δ : ℝ)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hOpp : Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    {n : ℕ} (S : Finset (Fin n → LatticeSite d))
    (w : (Fin n → LatticeSite d) → ℝ)
    (hw : ∀ γ ∈ S, 0 ≤ w γ) (hwSum : ∑ γ ∈ S, w γ = 1)
    (t : ℝ) (ht : |t| ≤ δ / 2) :
    let F (η : Ω) := finiteFieldLogPartition S w β (fun j => ω j η)
    Integrable (fun η => Real.exp (t * (F η - ∫ ξ, F ξ ∂P))) P ∧
      (∫ η, Real.exp (t * (F η - ∫ ξ, F ξ ∂P)) ∂P) ≤
        Real.exp ((n : ℝ) * Concentration.liuWatbledSubgaussianConstAt ν β δ * t ^ 2) := by
  have h := Concentration.integral_exp_mul_sub_finitePathLogPartition_le_at
    hAbs hδ0 hδ1 hExp hOpp S hw hwSum t ht
  exact centered_mgf_of_identDistrib P (concentrationEnvironmentLaw ν) _ _
    (identDistrib_finiteFieldLogPartition ν P ω hLaw hIndep S w β) t _ h.1 h.2

/-- Normalizing finite path probabilities and multiplying all path weights by a fixed exponential
only adds a deterministic constant to the logarithm. -/
theorem finite_partial_log_eq_shift {d : ℕ+} {n : ℕ}
    (q : PMF (Fin n → LatticeSite d)) (S : Finset (Fin n → LatticeSite d))
    (hs : 0 < ∑ γ ∈ S, (q γ).toReal) (β c : ℝ)
    (ξ : (ℕ+ × LatticeSite d) → ℝ) :
    Real.log (∑ γ ∈ S, (q γ).toReal * Real.exp
      (β * ∑ i : Fin n, ξ (⟨i.val + 1, Nat.succ_pos _⟩, γ i) - c)) =
      Real.log (∑ γ ∈ S, (q γ).toReal) - c +
        finiteFieldLogPartition S (fun γ => (q γ).toReal / (∑ γ ∈ S, (q γ).toReal)) β ξ := by
  classical
  let s : ℝ := ∑ γ ∈ S, (q γ).toReal
  let w (γ : Fin n → LatticeSite d) := (q γ).toReal / s
  have hwsum : (∑ γ ∈ S, w γ) = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, div_self hs.ne']
  have hw (γ : Fin n → LatticeSite d) (_hγ : γ ∈ S) : 0 ≤ w γ :=
    div_nonneg ENNReal.toReal_nonneg hs.le
  let A : ℝ := ∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n,
    ξ (⟨i.val + 1, Nat.succ_pos _⟩, γ i))
  have hApos : 0 < A := Concentration.sum_mul_exp_pos S hw hwsum _
  have heq : (∑ γ ∈ S, (q γ).toReal * Real.exp
      (β * ∑ i : Fin n, ξ (⟨i.val + 1, Nat.succ_pos _⟩, γ i) - c)) =
      s * Real.exp (-c) * A := by
    rw [show A = _ from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    rw [Real.exp_sub, Real.exp_neg]
    dsimp only [w]
    field_simp [show s ≠ 0 from hs.ne']
  rw [heq, Real.log_mul (mul_pos hs (Real.exp_pos _)).ne' hApos.ne',
    Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp]
  rfl

/-- Centered concentration of finite partial normalized path sums, uniformly in the finite set. -/
theorem normalized_finite_partial_mgf {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β δ : ℝ)
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hOpp : Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
    {n : ℕ} (q : PMF (Fin n → LatticeSite d))
    (S : Finset (Fin n → LatticeSite d)) (hs : 0 < ∑ γ ∈ S, (q γ).toReal)
    (t : ℝ) (ht : |t| ≤ δ / 2) :
    let F (η : Ω) := Real.log (∑ γ ∈ S, (q γ).toReal * Real.exp
      (β * ∑ i : Fin n, ω (⟨i.val + 1, Nat.succ_pos _⟩, γ i) η - (n : ℝ) * cgf id ν β))
    Integrable F P ∧
      Integrable (fun η => Real.exp (t * (F η - ∫ ξ, F ξ ∂P))) P ∧
      (∫ η, Real.exp (t * (F η - ∫ ξ, F ξ ∂P)) ∂P) ≤
        Real.exp ((n : ℝ) * Concentration.liuWatbledSubgaussianConstAt ν β δ * t ^ 2) := by
  classical
  intro F
  let s : ℝ := ∑ γ ∈ S, (q γ).toReal
  let w (γ : Fin n → LatticeSite d) := (q γ).toReal / s
  let B : ℝ := Real.log s - (n : ℝ) * cgf id ν β
  let G (η : Ω) := finiteFieldLogPartition S w β (fun j => ω j η)
  have hwsum : (∑ γ ∈ S, w γ) = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, div_self hs.ne']
  have hw (γ : Fin n → LatticeSite d) (_hγ : γ ∈ S) : 0 ≤ w γ :=
    div_nonneg ENNReal.toReal_nonneg hs.le
  have hG : Integrable G P :=
    integrable_finiteFieldLogPartition ν hAbs P ω hLaw hIndep S w hw hwsum β
  have hshift (η : Ω) : F η = B + G η :=
    finite_partial_log_eq_shift q S hs β ((n : ℝ) * cgf id ν β) (fun j => ω j η)
  have hFi : Integrable F P := ((integrable_const B).add hG).congr
    (Eventually.of_forall (fun η => (hshift η).symm))
  have hMean : (∫ η, F η ∂P) = B + ∫ η, G η ∂P := by
    simp_rw [hshift]
    rw [integral_add (integrable_const B) hG, integral_const, probReal_univ, one_smul]
  have hcenter : (fun η => Real.exp (t * (F η - ∫ ξ, F ξ ∂P))) =
      (fun η => Real.exp (t * (G η - ∫ ξ, G ξ ∂P))) := by
    funext η
    rw [hshift, hMean]
    apply congrArg Real.exp
    apply congrArg (t * ·)
    ring
  have h := finite_field_centered_mgf ν β δ hAbs hExp hOpp hδ0 hδ1 P ω hLaw hIndep
    S w hw hwsum t ht
  rw [hcenter]
  exact ⟨hFi, h.1, h.2⟩

end
end DirectedPolymer.Internal.FreeEnergy
