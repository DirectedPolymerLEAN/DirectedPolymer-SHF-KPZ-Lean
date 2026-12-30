# Definition 1.3 · Normalized partition function with a free endpoint

[Numbered index](../numbers.html#n1.3) · [DP, Definition 1.3]

Reader’s guide · Paths and partition functions · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedPointToPlanePartitionFunction
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction.json)

## Mathematical statement

**Assumptions**

For the normalized quantities assume that the single-site exponential moment is finite at the real parameter β. The annealed quantity itself allows infinity.

For a free endpoint use the factor exp(−(n − m)λ(β)) on the interval from m to n. Equivalently, average the product of normalized arrival weights over the walk.

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.

## Scope

- Normalization is by the mean weight per step. It does not condition the underlying walk to reach a particular site.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.RandomEnvironment
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def normalizedPointToPlanePartitionFunction {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) : ℝ≥0∞ :=
  ∑' y : LatticeSite d, normalizedPointToPointPartitionFunction p ν β hExp ω m n hmn x y
```

## Related results

- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · Paths and partition functions
- [Theorem 1.58 · Mean of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_mean_one.md) · Paths and partition functions
- [Theorem 1.59 · Partition functions with normalized site weights](../results/DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights.md) · Paths and partition functions
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · Paths and partition functions
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · Convex order and disorder phases

## Cite this result

[DP, Definition 1.3] · `\cite[Definition~1.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 1.3 in the bibliography](../bibliography.html?q=1.3)

- [Erik Bates · §1.1, pp. 2–3, including (1.1) and the definitions before (1.2) (Bat18)](../bibliography.html#Bat18-sb)
- [Francis Comets, Nobuo Yoshida · §§ 1–2 · (1.1)–(1.3) (CY06)](../bibliography.html#d-model)

These are the normalization conventions used in comparing the simple walk and general walk formulations. Only the arrivals after the start carry weights.

**Convention** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Normalization** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §1.1, pp. 2–3, including (1.1) and the definitions before (1.2) · arXiv 1708.03713v4 · §1.1, (1.1) and the definitions following it, p. 2 · The model starts on p. 2 in both versions. The journal continues the definitions on p. 3.

Bates uses the unnormalized partition function. His annealed free energy is the one-site log moment generating function. For the library normalization, subtract this quantity from the exponent at every arrival. This also works for a prescribed endpoint.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

## Lean implementation

The library implements the normalization and constructs a real martingale using Mathlib.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlanePartitionFunction.json)
