module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.Limits
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open DisorderPhases
/-- Square of the normalized point-to-point weight times an observable
of the independent environment strictly after time n. -/
lemma squareContinuation {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (n : ℕ) (F : (ℕ+ × LatticeSite d → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    Measurable (fun η => ∑' y, normalizedPointToPointPartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le _) x y ^ 2 *
      F (environmentShift n (y-x) (fun j => ω j η))) ∧
    (∫⁻ η, ∑' y, normalizedPointToPointPartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le _) x y ^ 2 *
      F (environmentShift n (y-x) (fun j => ω j η)) ∂P) =
      (∑' y, ∫⁻ η, normalizedPointToPointPartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le _) x y ^ 2 ∂P) *
        ∫⁻ η, F (fun j => ω j η) ∂P := by
  let A := (disorderFiltration ω hm) n
  let B : MeasurableSpace Ω := ⨆ (q : ℕ+ × LatticeSite d) (_ : n < q.1.val),
    MeasurableSpace.comap (ω q) (borel ℝ)
  let : MeasurableSpace Ω := mΩ
  have hA : A ≤ mΩ := (disorderFiltration ω hm).le n
  have hB : B ≤ mΩ := iSup_le fun q => iSup_le fun _ => (hm q).comap_le
  have hab : Indep A B P := past_future_independent P ω hm hi n
  let X (y : LatticeSite d) (η : Ω) := normalizedPointToPointPartitionFunction p ν β hExp
    (fun q => ω q η) 0 n (Nat.zero_le n) x y ^ 2
  let Y (y : LatticeSite d) (η : Ω) := F (environmentShift n (y-x) (fun j => ω j η))
  let c := ∫⁻ η, F (fun j => ω j η) ∂P
  have hX (y : LatticeSite d) : Measurable[A] (X y) :=
    ((partitionFunctions_measurable_past p ν β hExp ω hm 0 n (Nat.zero_le n) x).1 y).pow_const 2
  have hY (y : LatticeSite d) : Measurable[B] (Y y) := by
    let : MeasurableSpace Ω := B
    refine hF.comp (Measurable.of_eval fun j => ?_)
    change Measurable (ω (⟨n+j.1.val, lt_of_lt_of_le j.1.property (Nat.le_add_left _ _)⟩,
      y-x+j.2))
    apply Measurable.of_comap_le
    exact le_iSup_of_le (⟨n+j.1.val, lt_of_lt_of_le j.1.property (Nat.le_add_left _ _)⟩,
      y-x+j.2) (le_iSup_of_le (Nat.lt_add_of_pos_right j.1.property) le_rfl)
  have hmean (y : LatticeSite d) : (∫⁻ η, Y y η ∂P) = c :=
    ((environmentShift_preserves_iid_law ν P ω hm hi hl n (y-x)).2.2.2.comp hF).lintegral_eq
  have hprod (y : LatticeSite d) : (∫⁻ η, X y η * Y y η ∂P) =
      (∫⁻ η, X y η ∂P) * c := by
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      hA hB hab (hX y) (hY y), hmean]
  refine ⟨Measurable.tsum (fun y => (((hX y).mono hA le_rfl).mul ((hY y).mono hB le_rfl))), ?_⟩
  calc
    _ = ∑' y, ∫⁻ η, X y η * Y y η ∂P :=
      lintegral_tsum (fun y => (((hX y).mono hA le_rfl).mul
        ((hY y).mono hB le_rfl)).aemeasurable)
    _ = ∑' y, (∫⁻ η, X y η ∂P) * c := tsum_congr hprod
    _ = _ := ENNReal.tsum_mul_right

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
