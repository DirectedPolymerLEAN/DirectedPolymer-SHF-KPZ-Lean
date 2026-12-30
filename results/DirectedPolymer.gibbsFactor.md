# Definition 1.14 · Gibbs weight at a single site

[Numbered index](../numbers.html#n1.14) · [DP, Definition 1.14]

Reader’s guide · Paths and partition functions · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer
#check DirectedPolymer.gibbsFactor
```

[Dependency map](../maps/DirectedPolymer.gibbsFactor.html) · [Text](../maps/DirectedPolymer.gibbsFactor.md) · [Data](../maps/DirectedPolymer.gibbsFactor.json)

## Mathematical statement

**Assumptions**

A Gibbs factor uses a real field. The two finiteness results require a step distribution of finite support, without any integrability assumption on the environment.

At a site z and positive time k, the Gibbs factor is exp(βω(k,z)). Any real inverse temperature β and real disorder values give finite strictly positive weights.

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- Finite support is sufficient for these finiteness results. The positivity statement for the free endpoint uses a weaker assumption.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Foundations.GibbsFactor

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def gibbsFactor {d : ℕ+} (β : ℝ)
    (ω : ℕ+ × LatticeSite d → ℝ) : ℕ+ × LatticeSite d → {r : ℝ // 0 < r} :=
  fun j => ⟨Real.exp (β * ω j), Real.exp_pos _⟩
```

## Related results

- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · Paths and partition functions
- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · Paths and partition functions
- [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · Paths and partition functions

## Cite this result

[DP, Definition 1.14] · `\cite[Definition~1.14]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 1.14 in the bibliography](../bibliography.html?q=1.14)

- [Erik Bates · §1.1, (1.1), p. 2, and the partition function on p. 3 (Bat18)](../bibliography.html#Bat18-sa)
- [Francis Comets, Nobuo Yoshida · §§ 1–2 · (1.1)–(1.3) (CY06)](../bibliography.html#d-model)
- [Path Overlap submission · Equations (1.3), (2.5) and (3.2), pp. 2, 8 and 11 (MS)](../bibliography.html#ms-ref-1-14)

Comets and Yoshida give the familiar simple walk model. The exponential representation and its finite-duration bounds here should be read with the stated assumptions on the step law and the field.

Li, Sun, Wei and Zhang, submission copy, Equations (1.3), (2.5) and (3.2), pp. 2, 8 and 11. The Gibbs factor in the one-site calculation is unnormalized. The normalized weight in Section 3 includes the annealed correction and requires admissibility.

**Convention** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Path and weight convention** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §1.1, (1.1), p. 2, and the partition function on p. 3 · arXiv 1708.03713v4 · §1.1, (1.1) and the definitions following it, p. 2 · The model starts on p. 2 in both versions. The journal continues the definitions on p. 3.

Bates weights arrivals from time one through the terminal time with exponential factors at positive inverse temperature. The starting site carries no weight. His partition function sums over the endpoint. The library also treats general positive site weights and arbitrary starting times.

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

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.gibbsFactor.json)
