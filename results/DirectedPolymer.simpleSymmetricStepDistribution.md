# Definition 1.15 · Simple symmetric increment law

[Numbered index](../numbers.html#n1.15) · [DP, Definition 1.15]

Reader’s guide · Paths and partition functions · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.FiniteVolume
#check DirectedPolymer.simpleSymmetricStepDistribution
```

[Dependency map](../maps/DirectedPolymer.simpleSymmetricStepDistribution.html) · [Text](../maps/DirectedPolymer.simpleSymmetricStepDistribution.md) · [Data](../maps/DirectedPolymer.simpleSymmetricStepDistribution.json)

## Mathematical statement

**Assumptions**

A Gibbs factor uses a real field. The two finiteness results require a step distribution of finite support, without any integrability assumption on the environment.

The simple symmetric step law is uniform over the nearest neighbours of the origin.

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- Finite support is sufficient for these finiteness results. The positivity statement for the free endpoint uses a weaker assumption.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.ReferenceWalk.SimpleSymmetric

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FiniteVolume
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def simpleSymmetricStepDistribution (d : ℕ+) : PMF (LatticeSite d) := by
  classical
  let step (u : Fin (d : ℕ) × Bool) : LatticeSite d :=
    fun k => if k = u.1 then (if u.2 then (1 : ℤ) else -1) else 0
  let neighbours : Finset (LatticeSite d) := Finset.univ.image step
  have hInjective : Function.Injective step := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hij : i = j := by
      by_contra hij
      have hcoord := congrFun h i
      cases b <;> cases c <;> simp [step, hij] at hcoord
    subst j
    have hcoord := congrFun h i
    cases b <;> cases c <;> simp_all [step]
  have hCard : neighbours.card = 2 * (d : ℕ) := by
    change (Finset.univ.image step).card = 2 * (d : ℕ)
    rw [Finset.card_image_of_injective _ hInjective]
    simp [Nat.mul_comm]
  have hNeighbours (z : LatticeSite d) :
      (∑ i : Fin (d : ℕ), (z i).natAbs) = 1 ↔ z ∈ neighbours := by
    constructor
    · intro hnorm
      have hexists : ∃ i, z i ≠ 0 := by
        by_contra h
        have hzero (i : Fin (d : ℕ)) : z i = 0 := by
          by_contra hi
          exact h ⟨i, hi⟩
        simp [hzero] at hnorm
      obtain ⟨i, hi⟩ := hexists
      have hle : (z i).natAbs ≤ 1 := by
        calc
          (z i).natAbs ≤ ∑ j : Fin (d : ℕ), (z j).natAbs :=
            Finset.single_le_sum (f := fun k : Fin (d : ℕ) => (z k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          _ = 1 := hnorm
      have hpos : 0 < (z i).natAbs := Int.natAbs_pos.2 hi
      have hone : (z i).natAbs = 1 := by omega
      have hother (j : Fin (d : ℕ)) (hji : j ≠ i) : z j = 0 := by
        have herase := Finset.sum_erase_add Finset.univ
          (fun k : Fin (d : ℕ) => (z k).natAbs) (Finset.mem_univ i)
        have hsum : ∑ k ∈ Finset.univ.erase i, (z k).natAbs = 0 := by omega
        have hjle : (z j).natAbs ≤ ∑ k ∈ Finset.univ.erase i, (z k).natAbs :=
          Finset.single_le_sum (f := fun k : Fin (d : ℕ) => (z k).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
        exact Int.natAbs_eq_zero.1 (by omega)
      have hsign : z i = 1 ∨ z i = -1 :=
        (Int.natAbs_eq_natAbs_iff (a := z i) (b := 1)).1 hone
      rcases hsign with hpositive | hnegative
      · refine Finset.mem_image.2 ⟨(i, true), Finset.mem_univ _, ?_⟩
        funext j
        by_cases hji : j = i
        · subst j; simp [step, hpositive]
        · simp [step, hji, hother j hji]
      · refine Finset.mem_image.2 ⟨(i, false), Finset.mem_univ _, ?_⟩
        funext j
        by_cases hji : j = i
        · subst j; simp [step, hnegative]
        · simp [step, hji, hother j hji]
    · intro hz
      obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.1 hz
      cases b <;> simp [step, apply_ite]
  refine PMF.ofFinset
    (fun z : LatticeSite d => if (∑ i : Fin (d : ℕ), (z i).natAbs) = 1 then
      ((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹ else 0)
    neighbours ?_ ?_
  · calc
      (∑ z ∈ neighbours, if (∑ i : Fin (d : ℕ), (z i).natAbs) = 1 then
          ((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹ else 0) =
          ∑ _z ∈ neighbours, ((2 * (d : ℕ) : ℕ) : ℝ≥0∞)⁻¹ := by
            apply Finset.sum_congr rfl
            intro z hz
            rw [ite_eq_left ((hNeighbours z).2 hz)]
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hCard]
        exact ENNReal.mul_inv_cancel
          (by
            rw [Nat.cast_ne_zero]
            exact Nat.mul_ne_zero (by decide) (Nat.ne_of_gt d.property))
          (ENNReal.natCast_ne_top _)
  · intro z hz
    rw [ite_eq_right (fun h => hz ((hNeighbours z).1 h))]
```

## Related results

- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · Paths and partition functions
- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · Paths and partition functions
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · Paths and partition functions
- [Theorem 1.16 · Finiteness of the point-to-plane partition function for finitely supported steps](../results/DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support.md) · Paths and partition functions
- [Theorem 17.26 · Covariance for simple symmetric walk](../results/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md) · Invariance principles and Brownian motion
- [Theorem 17.27 · Donsker’s theorem for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md) · Invariance principles and Brownian motion
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria

## Cite this result

[DP, Definition 1.15] · `\cite[Definition~1.15]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 1.15 in the bibliography](../bibliography.html?q=1.15)

- [Erik Bates · Introduction, p. 1, and §1.1, (1.1), p. 2 (Bat18)](../bibliography.html#Bat18-sd)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · §1, p. 705 (CSY03)](../bibliography.html#CSY03-sa)
- [Francis Comets, Nobuo Yoshida · §§ 1–2 · (1.1)–(1.3) (CY06)](../bibliography.html#d-model)
- [Path Overlap submission · Section 1.1, p. 2, and the proof of (3.15), p. 13 (MS)](../bibliography.html#ms-ref-1-15)

Comets and Yoshida give the familiar simple walk model. The exponential representation and its finite-duration bounds here should be read with the stated assumptions on the step law and the field.

Li, Sun, Wei and Zhang, submission copy, Section 1.1, p. 2, and the proof of (3.15), p. 13. The simple symmetric walk gives each nearest-neighbour increment the same probability. The proof averages over these increments after removing a layer.

**Convention** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Model background** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · Introduction, p. 1, and §1.1, (1.1), p. 2 · arXiv 1708.03713v4 · Introduction, p. 1, and §1.1, (1.1), p. 2 · The model starts on p. 2 in both versions. The journal continues the definitions on p. 3.

Bates includes simple random walk in a larger class. The uniform probabilities for the nearest neighbours are specified explicitly by Comets, Shiga and Yoshida.

**Earlier simple walk comparison** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text

§1, p. 705

The walk starts at the origin by default and assigns equal probability to each of the nearest neighbours.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

## Lean implementation

The finite-path construction uses Mathlib probability mass functions and extended nonnegative sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.simpleSymmetricStepDistribution.json)
