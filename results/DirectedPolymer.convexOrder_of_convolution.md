# Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws

[Numbered index](../numbers.html#n11.13) · [DP, Theorem 11.13]

Reader’s guide · Convex order and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B4
#check DirectedPolymer.convexOrder_of_convolution
```

[Dependency map](../maps/DirectedPolymer.convexOrder_of_convolution.html) · [Text](../maps/DirectedPolymer.convexOrder_of_convolution.md) · [Data](../maps/DirectedPolymer.convexOrder_of_convolution.json)

## Mathematical statement

**Assumptions**

Use independent site disorder and admissible temperatures for each of the models being compared.

Convolving the increment law with a second probability distribution decreases the normalized partition function law in convex order at every duration.

## Comparison with the literature

**Corresponding formulation**

This is Junk’s convolution comparison in convex order. Averaging over an independent extra walk decreases expectations of convex functions.

[Compare by topic](../comparisons.html#n11.13)

## Setting and notation

- A smaller law in convex order has smaller or equal expectation for every admissible convex function. The two means agree.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The comparisons are between distributions at a common fixed duration and do not require a coupling of the two environments.
- Compare Junk, Theorem 3.1 and Corollary 3.2, for convolution of the step law.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerComparisons.B4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem convexOrder_of_convolution : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (q : PMF (LatticeSite d)) (N : ℕ),
  ConvexOrder (normalizedPointToPlanePartitionFunctionLaw
    (p.bind (fun x => q.map (fun y => x + y))) ν β hExp N)
    (normalizedPointToPlanePartitionFunctionLaw p ν β hExp N)
)
```

## Related results

- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · Convex order and disorder phases
- [Theorem 11.12 · Convex order from normalized site weights to normalized partition functions](../results/DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md) · Convex order and disorder phases
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.15 · Comparison of normalized free energies by convex order](../results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.18 · Comparison of integrability exponents by convex order](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.14 · Conditional expectation of a convex function of the partition function ratio](../results/DirectedPolymer.condExp_convex_ratio_le.md) · Convex order and disorder phases
- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · Convex order and disorder phases
- [Definition 11.10 · Law of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md) · Convex order and disorder phases

## Cite this result

[DP, Theorem 11.13] · `\cite[Theorem~11.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 11.13 in the bibliography](../bibliography.html?q=11.13)

- [Stefan Junk · Theorem 1 and Corollaries 1–2 (Jun20)](../bibliography.html#Jun20-r1)

Junk compares partition functions when the second walk adds independent increments to the first. Averaging over the extra displacement makes the partition function less variable in convex order.

**Comparison of walk laws** · Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · Published text · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1)

Published version · Definitions 3–4, p. 98, Theorem 1 and Corollary 1, p. 99, §4.1 and Corollary 2, (4.3), pp. 100–101 · arXiv 1811.03684v1 · Theorem 3.1 and Corollary 3.2, pp. 5–6, §4.1 and Corollary 4.2, (4.3), pp. 6–7 · Theorem 3.1 and Corollaries 3.2 and 4.2 became Theorem 1 and Corollaries 1 and 2. In §4.1 the published site variable is the nonnegative weight itself. The preprint adds one to the site variable.

An independent additional walk gives the convolution of the increment laws. The conditional expectation in (3.1) increases expectations of concave functions. Equivalently, at each duration the convolved walk gives the smaller law in convex order. The later negative moment assumption (4.4) is unnecessary.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

Realize each convolved step as the sum of two independent steps. For a fixed second path, translate each time layer by its displacement at that time. The translated field has the original law. Averaging over the second path and using concavity of truncation gives the convex order comparison.

## Lean implementation

The implementation combines Mathlib convexity with local partition function and conditional expectation arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.convexOrder_of_convolution.json)
