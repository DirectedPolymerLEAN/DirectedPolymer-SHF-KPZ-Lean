# Definition 17.6 · Weighted expectation of a function of the full increment sequence

[Numbered index](../numbers.html#n17.6) · [DP, Definition 17.6]

Reader’s guide · Invariance principles and Brownian motion · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.weightedPathExpectation
```

[Dependency map](../maps/DirectedPolymer.weightedPathExpectation.html) · [Text](../maps/DirectedPolymer.weightedPathExpectation.md) · [Data](../maps/DirectedPolymer.weightedPathExpectation.json)

## Mathematical statement

**Assumptions**

Fix a step law, start, duration, real site weights and a real-valued function of the increment sequence.

Integrate a function of the entire increment sequence under the reference law after multiplying by the site weights at arrivals 1 through N from x.

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.

## Scope

- This definition takes a real integral before normalization. The weights may have either sign. Check integrability when using an integral identity.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.InvariancePrinciple.WeightedPathExpectation

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def weightedPathExpectation {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) (N : ℕ)
    (F : (ℕ → LatticeSite d) → ℝ) : ℝ :=
  ∫ b, F b * ∏ j : Fin N, w (⟨j.val + 1, Nat.succ_pos _⟩,
    x + ∑ i ∈ Finset.range (j.val + 1), b i) ∂referenceWalkIncrementLaw p
```

## Related results

- [Definition 17.5 · Centered and rescaled path with linear interpolation](../results/DirectedPolymer.rescaledWalkPath.md) · Invariance principles and Brownian motion
- [Definition 17.7 · Normalized weighted expectation of a function of the increments](../results/DirectedPolymer.polymerExpectation.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Definition 17.6] · `\cite[Definition~17.6]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 17.6 in the bibliography](../bibliography.html?q=17.6)

- [Francis Comets, Nobuo Yoshida · § 5 · (5.1) (CY06)](../bibliography.html#d-walk)
- [Hubert Lacoin · §§1.1–1.2, (1.1)–(1.3), pp. 1–2 (Lac25)](../bibliography.html#Lac25-sc)

Lacoin and Comets and Yoshida compare polymer and reference paths. These definitions describe the reference product measure, interpolation, centering and normalization used for that comparison.

**Path convention** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · §§1.1–1.2, (1.1)–(1.3), pp. 1–2 · arXiv 2410.07068v2 · §1.1 and §1.2, p. 1 · The journal numbers equations by section. The path topology is unchanged.

Lacoin uses a simple symmetric walk with nonnegative, independent, identically distributed mean-one weights. The horizon determines which layers are weighted. General increments require centering when the walk has drift.

**Convention** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

Theorem 5.1, (5.2) and Remark 5.1, p. 1759

Check the simple symmetric reference law and the moment assumptions before transferring a result.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Lacoin · Berger · Comets and Yoshida**. Transferring reference walk limits. Lacoin, journal, Theorem 1.1, Proposition 1.2 and Lemma 2.1, pp. 2–4 · Berger, Theorem 2.24 and Lemma 2.25, printed p. 36 (PDF pp. 40–41, including the proof). See Assumption 2.23 · Comets and Yoshida, Theorem 5.1, (5.2)–(5.3), p. 1759. Comparison from the recorded source review. Lacoin bounds the mean absolute discrepancy uniformly over fixed future events and terminal times. The suprema in (1.7) come after expectation. His almost sure conclusion concerns a subsequence. The general transfer uses the stated replacement hypothesis and a reference limit in the given topology.

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

- Q. Berger · [Random polymers in random environment: an introduction to disordered systems](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Lecture notes of 16 April 2026](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Passage](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf#page=40)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Lean implementation

The product correlation estimate uses the general Harris inequality retained from Critical2DKPZ, with earlier Lattice-Probability credit to Ahmed Bou-Rabee and the formal-math contributors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weightedPathExpectation.json)
