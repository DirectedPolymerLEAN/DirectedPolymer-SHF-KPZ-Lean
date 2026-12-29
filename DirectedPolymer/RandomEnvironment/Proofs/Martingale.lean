module

public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.RandomEnvironment.DisorderFiltration
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer.Internal
public section

theorem normalized_concatenation {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n)
    (x : LatticeSite d) :
    normalizedPointToPlanePartitionFunction p ν β hExp ω m n (hmk.trans hkn) x =
      ∑' z : LatticeSite d,
        normalizedPointToPointPartitionFunction p ν β hExp ω m k hmk x z *
          normalizedPointToPlanePartitionFunction p ν β hExp ω k n hkn z := by
  simp_rw [normalized_pointToPlane_eq, normalized_pointToPoint_eq]
  exact pointToPlanePartitionFunction_concatenation p (normalizedGibbsFactor ν β hExp ω)
    m k n hmk hkn x

theorem coordinate_measurable_past {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ q, Measurable (ω q))
    (n : ℕ) (q : ℕ+ × LatticeSite d) (hqn : q.1.val ≤ n) :
    Measurable[(disorderFiltration ω hMeas) n] (ω q) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le q (le_iSup_of_le hqn le_rfl)

theorem partitionFunctions_measurable_past {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hMeas : ∀ q, Measurable (ω q))
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    (∀ y, Measurable[(disorderFiltration ω hMeas) n] (fun η =>
      normalizedPointToPointPartitionFunction p ν β hExp (fun q => ω q η) m n hmn x y)) ∧
    Measurable[(disorderFiltration ω hMeas) n] (fun η =>
      normalizedPointToPlanePartitionFunction p ν β hExp (fun q => ω q η) m n hmn x) := by
  exact @normalized_partitionFunctions_measurable d Ω ((disorderFiltration ω hMeas) n)
    p ν _ β hExp ω m n hmn (fun q _ hqn => coordinate_measurable_past ω hMeas n q hqn) x

theorem pointToPlane_martingale_property {d : ℕ+} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ q, Measurable (ω q)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ q, IdentDistrib (ω q) id P ν) (x : LatticeSite d) :
    (∀ n : ℕ, Measurable[(disorderFiltration ω hMeas) n] (fun η =>
      normalizedPointToPlanePartitionFunction p ν β hExp (fun q => ω q η) 0 n (Nat.zero_le n) x)) ∧
    ∀ i n : ℕ, i ≤ n →
      condLExp ((disorderFiltration ω hMeas) i) P
        (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
          (fun q => ω q η) 0 n (Nat.zero_le n) x) =ᵐ[P]
        (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
          (fun q => ω q η) 0 i (Nat.zero_le i) x) := by
  have hA (n : ℕ) : Measurable[(disorderFiltration ω hMeas) n] (fun η =>
      normalizedPointToPlanePartitionFunction p ν β hExp (fun q => ω q η) 0 n (Nat.zero_le n) x) :=
    (partitionFunctions_measurable_past p ν β hExp ω hMeas 0 n (Nat.zero_le n) x).2
  refine ⟨hA, ?_⟩
  intro i n hin
  let F := (disorderFiltration ω hMeas) i
  let G : MeasurableSpace Ω := ⨆ (q : ℕ+ × LatticeSite d) (_ : i < q.1.val),
    MeasurableSpace.comap (ω q) (borel ℝ)
  let : MeasurableSpace Ω := mΩ
  have hF : F ≤ mΩ := (disorderFiltration ω hMeas).le i
  have hG : G ≤ mΩ :=
    iSup_le fun q => iSup_le fun _ => (hMeas q).comap_le
  have hFG : Indep F G P := by
    exact indep_iSup_of_disjoint
      (fun q : ℕ+ × LatticeSite d => (hMeas q).comap_le) hIndep.iIndep
      (S := {q : ℕ+ × LatticeSite d | q.1.val ≤ i})
      (T := {q : ℕ+ × LatticeSite d | i < q.1.val})
      (Set.disjoint_left.mpr (by
        intro q hle hlt
        change q.1.val ≤ i at hle
        change i < q.1.val at hlt
        exact (Nat.not_lt_of_ge hle) hlt))
  let X (z : LatticeSite d) (η : Ω) := normalizedPointToPointPartitionFunction p ν β hExp
    (fun q => ω q η) 0 i (Nat.zero_le i) x z
  let Y (z : LatticeSite d) (η : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun q => ω q η) i n hin z
  have hX (z : LatticeSite d) : Measurable[F] (X z) :=
    (partitionFunctions_measurable_past p ν β hExp ω hMeas 0 i (Nat.zero_le i) x).1 z
  have hY (z : LatticeSite d) : Measurable[G] (Y z) := by
    apply (@normalized_partitionFunctions_measurable d Ω G p ν _ β hExp ω i n hin ?_ z).2
    intro q hiq _
    exact Measurable.of_comap_le (le_iSup_of_le q (le_iSup_of_le hiq le_rfl))
  have hset (s : Set Ω) (hs : MeasurableSet[F] s) :
      (∫⁻ η in s, normalizedPointToPlanePartitionFunction p ν β hExp
        (fun q => ω q η) 0 n (Nat.zero_le n) x ∂P) =
      ∫⁻ η in s, normalizedPointToPlanePartitionFunction p ν β hExp
        (fun q => ω q η) 0 i (Nat.zero_le i) x ∂P := by
    have hs0 : MeasurableSet s := hF s hs
    have hprod (z : LatticeSite d) : (∫⁻ η in s, X z η * Y z η ∂P) =
        ∫⁻ η in s, X z η ∂P := by
      rw [← lintegral_indicator hs0, ← lintegral_indicator hs0]
      simp_rw [Set.indicator_mul_left]
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        hF hG hFG ((hX z).indicator hs) (hY z)]
      rw [(pointToPlane_first_moment p ν β hExp P ω hMeas hIndep hLaw i n hin z).2.1,
        mul_one, lintegral_indicator hs0]
    calc
      _ = ∫⁻ η in s, ∑' z : LatticeSite d, X z η * Y z η ∂P := by
        apply lintegral_congr
        intro η
        exact normalized_concatenation p ν β hExp (fun q => ω q η) 0 i n (Nat.zero_le i) hin x
      _ = ∑' z : LatticeSite d, ∫⁻ η in s, X z η * Y z η ∂P :=
        lintegral_tsum (μ := P.restrict s) (fun z => (((hX z).mono hF le_rfl).mul
          ((hY z).mono hG le_rfl)).aemeasurable.restrict)
      _ = ∑' z : LatticeSite d, ∫⁻ η in s, X z η ∂P := tsum_congr hprod
      _ = ∫⁻ η in s, ∑' z : LatticeSite d, X z η ∂P :=
        (lintegral_tsum (μ := P.restrict s) (fun z => ((hX z).mono hF le_rfl).aemeasurable.restrict)).symm
      _ = _ := rfl
  exact (ae_eq_condLExp hF P _ (hA i) (fun s hs => (hset s hs).symm)).symm

end
end DirectedPolymer.Internal
