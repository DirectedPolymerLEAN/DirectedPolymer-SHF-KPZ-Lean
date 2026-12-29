module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


/-- Summing over the arrival site preserves the total mass of the step kernel. -/
theorem endpoint_convolution_sum {G : Type} [AddCommGroup G] (r f : G → ℝ)
    (hr : ∀ z, 0 ≤ r z) (hf : ∀ z, 0 ≤ f z) (sr : Summable r) (sf : Summable f) :
    HasSum (fun y => ∑' z, r z * f (y-z)) ((∑' z, r z) * ∑' z, f z) := by
  let g (z y : G) := r z * f (y-z)
  have nn (z y) : 0 ≤ g z y := mul_nonneg (hr z) (hf _)
  have row (z) : HasSum (g z) (r z * ∑' i, f i) :=
    (((Equiv.subRight z).hasSum_iff (f := f)).mpr sf.hasSum).mul_left (r z)
  have hsum : HasSum (fun z => ∑' y, g z y) ((∑' z, r z) * ∑' z, f z) := by
    simpa only [fun z => (row z).tsum_eq] using sr.hasSum.mul_right (∑' z, f z)
  have prod : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg (f := Function.uncurry g) (fun z => nn z.1 z.2)).2
      ⟨fun z => (row z).summable, hsum.summable⟩
  have flip := ((Equiv.prodComm G G).summable_iff (f := Function.uncurry g)).mpr prod
  have s : Summable (fun y => ∑' z, g z y) :=
    ((summable_prod_of_nonneg (f := fun z : G × G => g z.2 z.1)
      (fun z => nn z.2 z.1)).mp flip).2
  exact s.hasSum_iff.mpr (prod.tsum_comm.trans hsum.tsum_eq)

/-- For a fixed arrival site, the square of the mixture lies between
the sum of the diagonal terms and the mixture of squares. -/
theorem endpoint_convolution_square {G : Type} [AddCommGroup G] (r f : G → ℝ)
    (hr : ∀ z, 0 ≤ r z ∧ r z ≤ 1) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (sf : HasSum f 1) (y : G) :
    let Z := ∑' z, r z * f (y-z)
    (∑' z, r z ^ 2 * f (y-z) ^ 2) ≤ Z ^ 2 ∧
      Z ^ 2 ≤ ∑' z, r z ^ 2 * f (y-z) := by
  intro Z
  let w (z : G) := f (y-z)
  have sw : HasSum w 1 := ((Equiv.subLeft y).hasSum_iff (f := f)).mpr sf
  have hw (z) : 0 ≤ w z := (hf _).1
  have h (z) : 0 ≤ r z * w z := mul_nonneg (hr z).1 (hw z)
  have s : Summable (fun z => r z * w z) :=
    Summable.of_nonneg_of_le h (fun z => mul_le_of_le_one_left (hw z) (hr z).2) sw.summable
  have sup (z) : r z * w z ≤ Z := s.le_tsum z (fun i _ => h i)
  constructor
  · have hd (z) : r z ^ 2 * w z ^ 2 ≤ r z * w z * Z := by
      rw [← mul_pow, sq]
      exact mul_le_mul_of_nonneg_left (sup z) (h z)
    have sd := Summable.of_nonneg_of_le (fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hd (s.mul_right Z)
    exact (sd.tsum_le_tsum hd (s.mul_right Z)).trans_eq
      ((s.hasSum.mul_right Z).tsum_eq.trans (sq Z).symm)
  · have hs : Summable (fun z => r z ^ 2 * w z) :=
      Summable.of_nonneg_of_le (fun z => mul_nonneg (sq_nonneg _) (hw z))
        (fun z => mul_le_of_le_one_left (hw z) (pow_le_one₀ (hr z).1 (hr z).2)) sw.summable
    have hlin := (s.hasSum.mul_left (2 * Z)).sub (sw.mul_left (Z ^ 2))
    have hle := hlin.summable.tsum_le_tsum (fun z => by
      change 2 * Z * (r z * w z) - Z ^ 2 * w z ≤ r z ^ 2 * w z
      nlinarith only [mul_nonneg (sq_nonneg (r z - Z)) (hw z)]) hs
    rw [hlin.tsum_eq] at hle
    change 2 * Z * Z - Z ^ 2 * 1 ≤ _ at hle
    convert hle using 1
    ring

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
