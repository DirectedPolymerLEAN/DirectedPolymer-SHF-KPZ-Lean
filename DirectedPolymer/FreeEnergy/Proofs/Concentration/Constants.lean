/-
Adapted from google-deepmind/formal-papers, commit
91adefe6461210c45db016e24d90cbff62062886,
PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean.
Apache-2.0; see docs/SOURCES.md for the license and
source record. Mathematical argument: Liu–Watbled (2009).
Changes: split into four modules; internal local namespace; expose proof
helpers across those modules; retain the smaller opposite-parameter theorem.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod


open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace DirectedPolymer.Internal.FreeEnergy.Concentration
@[expose] public section

section Definitions

/-- Log-partition function of a finite-support path measure `(S, w)` on `Fin n → V` evaluated in
a space-time environment `ω : ℕ → V → ℝ` at inverse temperature `β : ℝ`:
`log (∑ γ ∈ S, w γ * exp (β * ∑ i : Fin n, ω (i.1 + 1) (γ i)))`. -/
noncomputable def finitePathLogPartition {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (β : ℝ) (ω : ℕ → V → ℝ) : ℝ :=
  Real.log (∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, ω (i.1 + 1) (γ i)))

/-- Definitional expansion of `finitePathLogPartition`. -/
theorem finitePathLogPartition_def {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (β : ℝ) (ω : ℕ → V → ℝ) :
    finitePathLogPartition S w β ω =
      Real.log (∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, ω (i.1 + 1) (γ i))) := by
  rfl

/-- Uniform single-slice mean bound `max (|β| * ∫ |r| dν) |log (∫ exp(β r) dν)|` depending only
on `ν` and `β`. -/
noncomputable def liuWatbledMeanBound (ν : Measure ℝ) (β : ℝ) : ℝ :=
  max (|β| * ∫ r, |r| ∂ν) |Real.log (∫ r, Real.exp (β * r) ∂ν)|

/-- Definitional expansion of `liuWatbledMeanBound`. -/
theorem liuWatbledMeanBound_def (ν : Measure ℝ) (β : ℝ) :
    liuWatbledMeanBound ν β =
      max (|β| * ∫ r, |r| ∂ν) |Real.log (∫ r, Real.exp (β * r) ∂ν)| := by
  rfl

/-- `liuWatbledMeanBound ν β` is nonnegative. -/
theorem liuWatbledMeanBound_nonneg (ν : Measure ℝ) (β : ℝ) :
    0 ≤ liuWatbledMeanBound ν β :=
  le_max_of_le_right (abs_nonneg _)

/-- Subgaussian variance proxy constant `C_δ(ν, β)` in the one-sided Liu–Watbled exponential moment
bound `𝔼[exp(t (F - 𝔼[F]))] ≤ exp(n * C_δ(ν, β) * t^2)` for `|t| ≤ δ / 2` and `0 < δ ≤ 1`. -/
noncomputable def liuWatbledSubgaussianConstAt (ν : Measure ℝ) (β δ : ℝ) : ℝ :=
  (8 / δ ^ 2) * Real.exp (δ * liuWatbledMeanBound ν β) *
    (1 + (∫ r, Real.exp (β * r) ∂ν) + ∫ r, Real.exp ((-δ * β) * r) ∂ν)

/-- Definitional expansion of `liuWatbledSubgaussianConstAt`. -/
theorem liuWatbledSubgaussianConstAt_def (ν : Measure ℝ) (β δ : ℝ) :
    liuWatbledSubgaussianConstAt ν β δ =
      (8 / δ ^ 2) * Real.exp (δ * liuWatbledMeanBound ν β) *
        (1 + (∫ r, Real.exp (β * r) ∂ν) + ∫ r, Real.exp ((-δ * β) * r) ∂ν) := by
  rfl

/-- `liuWatbledSubgaussianConstAt ν β δ` is strictly positive whenever `0 < δ`. -/
theorem liuWatbledSubgaussianConstAt_pos (ν : Measure ℝ) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < liuWatbledSubgaussianConstAt ν β δ := by
  rw [liuWatbledSubgaussianConstAt_def]
  have h1 : 0 ≤ ∫ r, Real.exp (β * r) ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have h2 : 0 ≤ ∫ r, Real.exp ((-δ * β) * r) ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  positivity

/-- Explicit exponential decay rate `c_δ(ν, β) = min (1 / (4 * C_δ(ν, β))) (δ / 4)` in the
one-sided Liu–Watbled concentration inequality. -/
noncomputable def liuWatbledConstantAt (ν : Measure ℝ) (β δ : ℝ) : ℝ :=
  min (1 / (4 * liuWatbledSubgaussianConstAt ν β δ)) (δ / 4)

/-- Definitional expansion of `liuWatbledConstantAt`. -/
theorem liuWatbledConstantAt_def (ν : Measure ℝ) (β δ : ℝ) :
    liuWatbledConstantAt ν β δ =
      min (1 / (4 * liuWatbledSubgaussianConstAt ν β δ)) (δ / 4) := by
  rfl

/-- `liuWatbledConstantAt ν β δ` is strictly positive whenever `0 < δ`. -/
theorem liuWatbledConstantAt_pos (ν : Measure ℝ) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < liuWatbledConstantAt ν β δ := by
  rw [liuWatbledConstantAt_def]
  have hC := liuWatbledSubgaussianConstAt_pos ν β hδ
  exact lt_min (by positivity) (by positivity)

/-- Subgaussian variance proxy constant `C(ν, β)` in the Liu–Watbled exponential moment bound
`𝔼[exp(t (F - 𝔼[F]))] ≤ exp(n * C(ν, β) * t^2)` for `|t| ≤ 1/4`. -/
noncomputable def liuWatbledSubgaussianConst (ν : Measure ℝ) (β : ℝ) : ℝ :=
  32 * Real.exp (liuWatbledMeanBound ν β / 2) *
    (2 + (∫ r, Real.exp (β * r) ∂ν) + ∫ r, Real.exp ((-β) * r) ∂ν)

/-- Definitional expansion of `liuWatbledSubgaussianConst`. -/
theorem liuWatbledSubgaussianConst_def (ν : Measure ℝ) (β : ℝ) :
    liuWatbledSubgaussianConst ν β =
      32 * Real.exp (liuWatbledMeanBound ν β / 2) *
        (2 + (∫ r, Real.exp (β * r) ∂ν) + ∫ r, Real.exp ((-β) * r) ∂ν) := by
  rfl

/-- `liuWatbledSubgaussianConst ν β` is strictly positive for every measure `ν` and `β : ℝ`. -/
theorem liuWatbledSubgaussianConst_pos (ν : Measure ℝ) (β : ℝ) :
    0 < liuWatbledSubgaussianConst ν β := by
  rw [liuWatbledSubgaussianConst_def]
  have h1 : 0 ≤ ∫ r, Real.exp (β * r) ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have h2 : 0 ≤ ∫ r, Real.exp ((-β) * r) ∂ν := integral_nonneg fun _ ↦ Real.exp_nonneg _
  positivity

/-- Explicit exponential decay rate `c(ν, β) = min (1 / (4 * C(ν, β))) (1 / 8)` in the
Liu–Watbled concentration inequality. -/
noncomputable def liuWatbledConstant (ν : Measure ℝ) (β : ℝ) : ℝ :=
  min (1 / (4 * liuWatbledSubgaussianConst ν β)) (1 / 8)

/-- Definitional expansion of `liuWatbledConstant`. -/
theorem liuWatbledConstant_def (ν : Measure ℝ) (β : ℝ) :
    liuWatbledConstant ν β = min (1 / (4 * liuWatbledSubgaussianConst ν β)) (1 / 8) := by
  rfl

/-- `liuWatbledConstant ν β` is strictly positive for every measure `ν` and `β : ℝ`. -/
theorem liuWatbledConstant_pos (ν : Measure ℝ) (β : ℝ) :
    0 < liuWatbledConstant ν β := by
  rw [liuWatbledConstant_def]
  have hC := liuWatbledSubgaussianConst_pos ν β
  exact lt_min (by positivity) (by norm_num)

/-- At `β = 0`, `finitePathLogPartition S w 0 ω = log (∑ γ ∈ S, w γ)`. -/
@[simp]
theorem finitePathLogPartition_zero {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (ω : ℕ → V → ℝ) :
    finitePathLogPartition S w 0 ω = Real.log (∑ γ ∈ S, w γ) := by
  simp [finitePathLogPartition]

/-- At `β = 0`, `liuWatbledMeanBound ν 0 = 0` for any probability measure `ν`. -/
@[simp]
theorem liuWatbledMeanBound_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    liuWatbledMeanBound ν 0 = 0 := by
  simp [liuWatbledMeanBound]

/-- At `β = 0`, `liuWatbledSubgaussianConst ν 0 = 128` for any probability measure `ν`. -/
@[simp]
theorem liuWatbledSubgaussianConst_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    liuWatbledSubgaussianConst ν 0 = 128 := by
  simp [liuWatbledSubgaussianConst]; norm_num

/-- At `β = 0`, `liuWatbledConstant ν 0 = 1 / 512` for any probability measure `ν`. -/
@[simp]
theorem liuWatbledConstant_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    liuWatbledConstant ν 0 = 1 / 512 := by
  simp [liuWatbledConstant]; norm_num

end Definitions

end
end DirectedPolymer.Internal.FreeEnergy.Concentration
