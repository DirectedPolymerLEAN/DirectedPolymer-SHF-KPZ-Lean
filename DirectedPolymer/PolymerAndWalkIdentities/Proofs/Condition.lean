module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Cut
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

variable {d : ℕ+}

theorem segment_eq (m s n : ℕ) (hms : m ≤ s) (hsn : s ≤ n)
    (q : PathIncrements d (n-m)) :
    (pathSegmentIncrements m n m s le_rfl hms hsn q,
      pathSegmentIncrements m n s n hms hsn le_rfl q) = cut d m s n hms hsn q := by
  obtain ⟨ha,hb,_⟩ := cutFacts (PMF.pure (0 : LatticeSite d)) (fun _ => ⟨1,one_pos⟩)
    m s n hms hsn 0 q
  refine Prod.ext (funext fun i => ?_) (funext fun j => (hb j).symm)
  rw [ha]
  simp [pathSegmentIncrements]

theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p w m N hmN x v ≠ ∞)
    (s : ℕ) (hms : m ≤ s) (hsN : s ≤ N) (y : LatticeSite d)
    (A : Set (PathIncrements d (s - m))),
  let μ := polymerMeasureWithTerminalCondition p w m N hmN x v hp hf
  let E := {a | pathPosition m N x a ⟨s, hms, hsN⟩ = y ∧
    pathSegmentIncrements m N m s le_rfl hms hsN a ∈ A}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hpos : 0 < partitionFunctionWithTerminalCondition p w s N hsN y v)
      (hfin : partitionFunctionWithTerminalCondition p w s N hsN y v ≠ ∞),
      PMF.map (pathSegmentIncrements m N s N hms hsN le_rfl) (μ.filter E h) =
        polymerMeasureWithTerminalCondition p w s N hsN y v hpos hfin
) := by
  intro d p w m n hmn x v hp hf s hms hsn y A μ E
  let e := cut d m s n hms hsn
  let f := pin p w m s hms x y
  let g := raw p w v s n hsn y
  let F := raw p w v m n hmn x
  have fac (q) : E.indicator F q = A.indicator f (e q).1 * g (e q).2 := by
    have eq : (pathSegmentIncrements m n m s le_rfl hms hsn q) = (e q).1 :=
      congrArg Prod.fst (segment_eq m s n hms hsn q)
    have he : q ∈ E ↔ pathPosition m n x q ⟨s,hms,hsn⟩ = y ∧ (e q).1 ∈ A := by
      simp only [E,Set.mem_ofPred_eq,eq]
    by_cases ha : (e q).1 ∈ A
    · simp only [Set.indicator, he, ha, and_true, ↓reduceIte]
      exact rawCut p w v m s n hms hsn x y q
    · rw [Set.indicator_of_notMem ha,zero_mul,
        Set.indicator_of_notMem (fun h => ha ((he.mp h).2))]
  unfold μ
  rw [rawLaw]
  intro h
  obtain ⟨hg,hh,he⟩ := conditioningCut e F E h (A.indicator f) g fac
  have hp' : 0 < partitionFunctionWithTerminalCondition p w s n hsn y v :=
    pos_iff_ne_zero.mpr ((rawTotal p w v s n hsn y).symm.trans_ne hg)
  have hf' := (rawTotal p w v s n hsn y).symm.trans_ne hh
  refine ⟨hp',hf',?_⟩
  have eq : pathSegmentIncrements (d := d) m n s n hms hsn le_rfl = fun q => (e q).2 :=
    funext fun q => congrArg Prod.snd (segment_eq m s n hms hsn q)
  rw [eq,rawLaw]
  exact he

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p w m N hmN x v ≠ ∞)
    (s : ℕ) (hms : m ≤ s) (hsN : s ≤ N) (y : LatticeSite d)
    (A : Set (PathIncrements d (N - s))),
  let μ := polymerMeasureWithTerminalCondition p w m N hmN x v hp hf
  let E := {a | pathPosition m N x a ⟨s, hms, hsN⟩ = y ∧
    pathSegmentIncrements m N s N hms hsN le_rfl a ∈ A}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hpos : 0 < pointToPointPartitionFunction p w m s hms x y)
      (hfin : pointToPointPartitionFunction p w m s hms x y ≠ ∞),
      PMF.map (pathSegmentIncrements m N m s le_rfl hms hsN) (μ.filter E h) =
        pointToPointPolymerMeasure p w m s hms x y hpos hfin
) := by
  intro d p w m n hmn x v hp hf s hms hsn y A μ E
  let e := cut d m s n hms hsn
  let f := pin p w m s hms x y
  let g := raw p w v s n hsn y
  let F := raw p w v m n hmn x
  have fac (q) : E.indicator F q = A.indicator g (e q).2 * f (e q).1 := by
    have eq : (pathSegmentIncrements m n s n hms hsn le_rfl q) = (e q).2 :=
      congrArg Prod.snd (segment_eq m s n hms hsn q)
    have he : q ∈ E ↔ pathPosition m n x q ⟨s,hms,hsn⟩ = y ∧ (e q).2 ∈ A := by
      simp only [E,Set.mem_ofPred_eq,eq]
    by_cases ha : (e q).2 ∈ A
    · rw [mul_comm]; simp only [Set.indicator, he, ha, and_true, ↓reduceIte]
      exact rawCut p w v m s n hms hsn x y q
    · rw [Set.indicator_of_notMem ha,zero_mul,
        Set.indicator_of_notMem (fun h => ha ((he.mp h).2))]
  unfold μ
  rw [rawLaw]
  intro h
  obtain ⟨hg,hh,he⟩ := conditioningCut (e.trans (Equiv.prodComm _ _)) F E h
    (A.indicator g) f fac
  refine ⟨pos_iff_ne_zero.mpr hg,hh,?_⟩
  have eq : pathSegmentIncrements (d := d) m n m s le_rfl hms hsn = fun q => (e q).1 :=
    funext fun q => congrArg Prod.fst (segment_eq m s n hms hsn q)
  rw [eq]
  exact he

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
