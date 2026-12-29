module

public import DirectedPolymer.RandomEnvironment.SpineBlock
public import DirectedPolymer.RandomEnvironment.SpineSites
public import DirectedPolymer.SizeBiasedPathDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.Spine.Proofs
@[expose] public section

variable {d : ℕ+} {m N r s : ℕ}

def stepIndex (hmr : m ≤ r) (hrs : r + s ≤ N) (i : Fin s) : Fin (N - m) :=
  ⟨r - m + i.val, by omega⟩

def steps (hmr : m ≤ r) (hrs : r + s ≤ N) (a : PathIncrements d (N - m)) :
    PathIncrements d s := fun i => a (stepIndex hmr hrs i)

def shiftedSite (r : ℕ) (y : LatticeSite d) (j : Fin s × LatticeSite d) :
    ℕ+ × LatticeSite d :=
  (⟨r + j.1.val + 1, Nat.succ_pos _⟩, y + j.2)

theorem stepIndex_injective {ι : Type v} (r s : ι → ℕ)
    (hm : ∀ i, m ≤ r i) (hn : ∀ i, r i + s i ≤ N)
    (hd : Pairwise fun i j =>
      Disjoint (Set.Ioc (r i) (r i + s i)) (Set.Ioc (r j) (r j + s j))) :
    Function.Injective (fun z : Σ i, Fin (s i) => stepIndex (hm z.1) (hn z.1) z.2) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hij : r i - m + u.val = r j - m + v.val := congrArg Fin.val h
  have mi := hm i
  have mj := hm j
  by_cases e : i = j
  · subst j
    have : u = v := Fin.ext (by omega)
    subst v
    rfl
  · exact (Set.disjoint_left.mp (hd e)
      (show r i + u.val + 1 ∈ Set.Ioc (r i) (r i+s i) from ⟨by omega, by omega⟩) ⟨by omega, by omega⟩).elim

theorem shiftedSite_injective (r : ℕ) (y : LatticeSite d) :
    Function.Injective (shiftedSite (s := s) r y) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ h
  have e : r + i.val + 1 = r + j.val + 1 := congrArg (fun a => a.1.val) h
  exact Prod.ext (Fin.ext (by dsimp; omega)) (add_left_cancel (congrArg Prod.snd h))

theorem disjointSite_injective {ι : Type v} (r s : ι → ℕ) (y : ι → LatticeSite d)
    (hd : Pairwise fun i j =>
      Disjoint (Set.Ioc (r i) (r i + s i)) (Set.Ioc (r j) (r j + s j))) :
    Function.Injective (fun z : Σ i, Fin (s i) × LatticeSite d =>
      shiftedSite (r z.1) (y z.1) z.2) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hij : r i + u.1.val + 1 = r j + v.1.val + 1 := congrArg (fun a => a.1.val) h
  by_cases e : i = j
  · subst j
    have : u = v := shiftedSite_injective (r i) (y i) h
    subst v
    rfl
  · exact (Set.disjoint_left.mp (hd e)
      (show r i + u.1.val + 1 ∈ Set.Ioc (r i) (r i+s i) from ⟨by omega, by omega⟩) ⟨by omega, by omega⟩).elim

theorem stepPosition (x : LatticeSite d) (a : PathIncrements d (N - m))
    (hm : m ≤ r) (hn : r + 1 ≤ N) :
    pathPosition m N x a ⟨r+1, by omega, hn⟩ =
      pathPosition m N x a ⟨r, hm, by omega⟩ + a ⟨r-m, by omega⟩ := by
  let j : Fin (N-m) := ⟨r-m, by omega⟩
  have split (i : Fin (N-m)) :
      (if m + i.val + 1 ≤ r + 1 then a i else 0) =
      (if m + i.val + 1 ≤ r then a i else 0) + (if i = j then a i else 0) := by
    have hj : j.val = r-m := rfl
    split_ifs <;> first | omega | simp
  change x + (∑ i : Fin (N-m), if m + i.val + 1 ≤ r + 1 then a i else 0) =
    x + (∑ i : Fin (N-m), if m + i.val + 1 ≤ r then a i else 0) + a j
  simp only [split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (add_assoc _ _ _).symm

theorem position_shift (x : LatticeSite d) (a : PathIncrements d (N - m))
    (hmr : m ≤ r) (hrs : r+s ≤ N) (j : ℕ) (hj : j ≤ s) :
    pathPosition m N x a ⟨r+j, by omega, by omega⟩ =
      pathPosition m N x a ⟨r, hmr, by omega⟩ +
        pathPosition 0 s 0 (steps hmr hrs a) ⟨j, Nat.zero_le _, hj⟩ := by
  induction j with
  | zero =>
    have e : pathPosition 0 s 0 (steps hmr hrs a) ⟨0, Nat.zero_le _, hj⟩ = 0 := by
      simp [pathPosition]
    rw [e, add_zero (pathPosition _ _ _ _ _)]
    rfl
  | succ j ih =>
    erw [stepPosition x a (r := r+j) (by omega) (by omega),
        stepPosition 0 (steps hmr hrs a) (r := j) (by omega) hj,
        ih (by omega), add_assoc]
    congr 2
    unfold steps
    congr 1
    apply Fin.ext
    simp only [stepIndex]
    omega

theorem mem_spineSites_iff (x : LatticeSite d) (a : PathIncrements d (N - m))
    (hmN : m ≤ N) (n : ℕ+) (z : LatticeSite d) (lo : m < n.val) (hi : n.val ≤ N) :
    (n,z) ∈ spineSites m N hmN x a ↔
      pathPosition m N x a ⟨n.val,lo.le,hi⟩ = z := by
  rw [spineSites, Finset.mem_image]
  constructor
  · rintro ⟨i, _, h⟩
    have e : m + i.val + 1 = n.val := congrArg (fun t => t.1.val) h
    exact (congrArg (pathPosition m N x a)
      (Subtype.ext e.symm)).trans (congrArg Prod.snd h)
  · intro h
    let i : Fin (N-m) := ⟨n.val-m-1, by omega⟩
    have e : m + i.val + 1 = n.val := by dsimp [i]; omega
    exact ⟨i, Finset.mem_univ _, Prod.ext (Subtype.ext e)
      ((congrArg (pathPosition m N x a) (Subtype.ext e)).trans h)⟩

theorem site_shift_iff (x : LatticeSite d) (a : PathIncrements d (N - m))
    (hmN : m ≤ N) (hmr : m ≤ r) (hrs : r+s ≤ N) (j : Fin s × LatticeSite d) :
    shiftedSite r (pathPosition m N x a ⟨r, hmr, by omega⟩) j ∈ spineSites m N hmN x a ↔
    shiftedSite 0 0 j ∈ spineSites 0 s (Nat.zero_le _) 0 (steps hmr hrs a) := by
  unfold shiftedSite
  refine (mem_spineSites_iff x a hmN _ _ (by dsimp; omega) (by dsimp; omega)).trans ?_
  refine Iff.trans ?_ (mem_spineSites_iff 0 (steps hmr hrs a) (Nat.zero_le _) _ _
    (by dsimp; omega) (by dsimp; omega)).symm
  have eq := position_shift x a hmr hrs (j.1.val+1) j.1.isLt
  simp only [zero_add]
  erw [eq, add_right_inj]
  rfl
end
end DirectedPolymer.Internal.Spine.Proofs
