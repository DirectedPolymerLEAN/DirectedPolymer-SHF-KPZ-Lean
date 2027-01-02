# Definition 1.10 · Partition function with a fixed endpoint

[Numbered index](../numbers.html#n1.10) · [DP, Definition 1.10]

Reader’s guide · Paths and partition functions · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer
#check DirectedPolymer.pointToPointPartitionFunction
```

[Dependency map](../maps/DirectedPolymer.pointToPointPartitionFunction.html) · [Text](../maps/DirectedPolymer.pointToPointPartitionFunction.md) · [Data](../maps/DirectedPolymer.pointToPointPartitionFunction.json)

## Mathematical statement

**Assumptions**

The endpoint is fixed for the point-to-point function and unrestricted for the point-to-plane function. Use finite positive site weights.

Sum the unnormalized masses of all paths starting at x at time m that end at y at time n. This keeps the probability of reaching y in the sum. When m = n the result is one if x = y and zero otherwise.

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- A fixed endpoint can be unreachable. To divide by the free partition function in a probability law, its finiteness is required.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Foundations.PointToPointPartitionFunction

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def pointToPointPartitionFunction {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d) : ℝ≥0∞ :=
  ∑' a : PathIncrements d (n - m),
    if pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y then
      unnormalizedPolymerWeight p w m n hmn x a else 0
```

## Related results

- [Theorem 1.16 · Finiteness of the point-to-plane partition function for finitely supported steps](../results/DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support.md) · Paths and partition functions
- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Theorem 6.12 · Reachable endpoints and positivity of the partition function](../results/DirectedPolymer.pointToPointPartitionFunction_pos_iff.md) · Visits and overlap
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · Paths and partition functions

## Cite this result

[DP, Definition 1.10] · `\cite[Definition~1.10]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 1.10 in the bibliography](../bibliography.html?q=1.10)

- [Erik Bates · §1.1, (1.1), p. 2, and the partition function on p. 3, with (2.3), p. 10 (Bat18)](../bibliography.html#Bat18-sc)
- [Philippe Carmona, Yueyun Hu · Lemma 3.1 and the proof of Proposition 1.4 (CH02)](../bibliography.html#CH02-r1)
- [Francis Comets, Vincent Vargas · Equations (2.1)–(2.3) (CV06)](../bibliography.html#CV06-r1)
- [Path Overlap submission · Equation (1.1), p. 2 (MS)](../bibliography.html#ms-ref-1-10)

Comets and Vargas split the polymer at an intermediate time. The countable path sum and normalization used here also cover arbitrary increment probabilities. A fixed endpoint and a free endpoint give different partition functions.

Li, Sun, Wei and Zhang, submission copy, Equation (1.1), p. 2. The endpoint indicator selects paths ending at the given site. Their reference probabilities still include the cost of reaching that site.

**Convention** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=4) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

**Point-to-point comparison** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §1.1, (1.1), p. 2, and the partition function on p. 3, with (2.3), p. 10 · arXiv 1708.03713v4 · §1.1, (1.1) and the definitions following it, p. 2 and §2.1, (2.3), p. 9 · The model starts on p. 2 in both versions. The journal continues the definitions on p. 3.

The endpoint contribution in (2.3) restricts the ordinary path sum to a given site. The library allows the starting site, starting time and positive weights to vary. An unreachable endpoint has mass zero.

**Earlier result for Gaussian disorder** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf#page=10)

(3.1)–(3.2), p. 439, Lemma 3.1, (3.3), and proof of Proposition 1.4, p. 440

For simple symmetric walk and standard Gaussian disorder, Carmona and Hu split the unnormalized sum at an intermediate endpoint. They use concavity of the logarithm and independence of the next block to obtain superadditivity. Bates explicitly cites p. 440 in the proof of Lemma 2.2.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

## Lean implementation

The finite-path construction uses Mathlib probability mass functions and extended nonnegative sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.pointToPointPartitionFunction.json)
