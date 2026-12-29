module

public import DirectedPolymer.CoarseGraining.Proofs.OneBlock

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CoarseGraining.Proofs
public section

variable {Ω S : Type*} [MeasurableSpace Ω] [Countable S] {ι : Type u} [Countable ι]

/-- Integrate over a single fresh block for a fixed distribution of incoming mass. -/
theorem cell_sum_step (P : Measure Ω) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (cell : S → ι) (b : S → ℝ≥0∞) (W : S → S → Ω → ℝ≥0∞)
    (hW : ∀ x y, Measurable (W x y))
    (g : ι → Ω → ℝ) (hg : ∀ i, Measurable (g i)) (hpos : ∀ i η, 0 < g i η)
    (C : ι → ℝ≥0∞) (a : ι → ι → ℝ≥0∞) (q : ℝ≥0∞)
    (hc : ∀ i, (∫⁻ η, ENNReal.ofReal (g i η) ^ (-θ / (1 - θ)) ∂P) ≤ C i)
    (ha : ∀ x j, (∫⁻ η, ENNReal.ofReal (g (cell x) η) *
      (∑' y : {y // cell y = j}, W x y.val η) ∂P) ≤ a (cell x) j)
    (hr : ∀ i, C i ^ (1 - θ) * (∑' j, a i j ^ θ) ≤ q) :
    (∫⁻ η, ∑' j, (∑' y : {y // cell y = j}, ∑' x, b x * W x y.val η) ^ θ ∂P) ≤
      (∑' i, (∑' x : {x // cell x = i}, b x.val) ^ θ) * q := by
  let Y (x : S) (j : ι) (η : Ω) := ∑' y : {y // cell y = j}, W x y.val η
  let V (i j : ι) (η : Ω) := ∑' x : {x // cell x = i}, b x.val * Y x.val j η
  let B (i : ι) := ∑' x : {x // cell x = i}, b x.val
  have hY (x : S) (j : ι) : Measurable (Y x j) :=
    Measurable.tsum fun y => hW x y.val
  have hV (i j : ι) : Measurable (V i j) :=
    Measurable.tsum fun x => measurable_const.mul (hY x.val j)
  have he (η : Ω) (j : ι) :
      (∑' y : {y // cell y = j}, ∑' x, b x * W x y.val η) = ∑' i, V i j η := by
    rw [ENNReal.tsum_comm]
    refine Eq.trans ?_ (ENNReal.tsum_fiberwise (fun x => b x * Y x j η) cell).symm
    exact tsum_congr fun _ => ENNReal.tsum_mul_left
  have hij (i j : ι) :
      (∫⁻ η, V i j η ^ θ ∂P) ≤ (B i ^ θ * C i ^ (1 - θ)) * a i j ^ θ := by
    refine weighted_mixture P θ hθ hθ1 (g i) (hg i) (hpos i) (C i) (a i j)
      (fun x : {x // cell x = i} => b x.val) (fun x => Y x.val j)
      (fun x => hY x.val j) (hc i) ?_
    intro x
    have h := ha x.val j
    rw [x.property] at h
    exact h
  calc
    _ ≤ ∫⁻ η, ∑' i, ∑' j, V i j η ^ θ ∂P := by
      apply lintegral_mono
      intro η
      dsimp only
      rw [ENNReal.tsum_comm (f := fun i j => V i j η ^ θ)]
      refine ENNReal.tsum_le_tsum fun j => ?_
      rw [he η j]
      exact FreeEnergy.rpow_tsum_le _ θ hθ hθ1.le
    _ = ∑' i, ∫⁻ η, ∑' j, V i j η ^ θ ∂P :=
      lintegral_tsum fun i => (Measurable.tsum fun j => (hV i j).pow_const θ).aemeasurable
    _ ≤ ∑' i, B i ^ θ * q := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      calc
        _ = ∑' j, ∫⁻ η, V i j η ^ θ ∂P :=
          lintegral_tsum fun j => ((hV i j).pow_const θ).aemeasurable
        _ ≤ ∑' j, (B i ^ θ * C i ^ (1 - θ)) * a i j ^ θ :=
          ENNReal.tsum_le_tsum (hij i)
        _ ≤ _ := by
          rw [ENNReal.tsum_mul_left, mul_assoc]
          exact mul_le_mul' le_rfl (hr i)
    _ = _ := ENNReal.tsum_mul_right

end
end DirectedPolymer.Internal.CoarseGraining.Proofs
