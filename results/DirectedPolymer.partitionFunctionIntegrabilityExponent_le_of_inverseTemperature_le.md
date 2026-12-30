# Theorem 11.19 · Integrability exponent as a function of inverse temperature

[Numbered index](../numbers.html#n11.19) · [DP, Theorem 11.19]

Reader’s guide · Convex order and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerComparisons.C7
#check DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le
```

[Dependency map](../maps/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.html) · [Text](../maps/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.md) · [Data](../maps/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.json)

## Mathematical statement

Compare two nonnegative inverse temperatures in increasing order. Fix both the step law and the disorder law. Finiteness of the exponential moment at the larger inverse temperature implies finiteness at the smaller one. The integrability exponent is nonincreasing in nonnegative inverse temperature.

## Comparison with the literature

**Corresponding formulation**

Junk and Lacoin state the monotonicity and credit Comets and Yoshida. The library compares each power by convex order before passing to the exponent.

[Compare by topic](../comparisons.html#n11.19)

## Setting and notation

- The inverse temperature varies. The two partition function laws being compared are defined on their respective canonical product environments.

## Scope

- The supremum over orders defining the exponent uses uniform bounds over all finite durations. Its endpoint need not satisfy such a bound.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerComparisons.C7

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerComparisons.C7
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  partitionFunctionIntegrabilityExponent p ν β₂ hExp₂ ≤
    partitionFunctionIntegrabilityExponent p ν β₁ hExp₁
)
```

## Related results

- [Theorem 11.18 · Comparison of integrability exponents by convex order](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · Convex order and disorder phases
- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · Convex order and disorder phases
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · Convex order and disorder phases

## Cite this result

[DP, Theorem 11.19] · `\cite[Theorem~11.19]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 11.19 in the bibliography](../bibliography.html?q=11.19)

- [Francis Comets, Nobuo Yoshida · Theorem 3.2 and Lemma 3.3 (CY06)](../bibliography.html#r-temp)
- [Stefan Junk · Equation (4) (Jun25)](../bibliography.html#Jun25-r1)
- [Stefan Junk, Hubert Lacoin · Equation (2.6) and the following paragraph (JL25)](../bibliography.html#JL25-r1)

Junk and Lacoin state monotonicity after (2.6) and credit Comets and Yoshida, Lemma 3.3. The library compares powers by convex order and then takes suprema. The infimum convention gives the same threshold.

**Integrability exponent** · Stefan Junk, Hubert Lacoin · [The Tail Distribution of the Partition Function for Directed Polymers in the Weak Disorder Phase](https://doi.org/10.1007/s00220-025-05246-0) · [Communications in Mathematical Physics 406(3) (2025), article 48](https://doi.org/10.1007/s00220-025-05246-0) · Published text · [arXiv 2405.04335v3](https://arxiv.org/pdf/2405.04335v3)

Published version · Moment hypothesis (2.3), p. 3. Definition (2.6) and the following paragraph, p. 4 · arXiv 2405.04335v3 · (2.3) and (2.6) with the following paragraph, p. 3 · The relevant equation numbers agree. Page references differ.

For monotonicity the paper cites Comets and Yoshida, Lemma 3.3. It assumes finite exponential moments at all nonnegative parameters. For two fixed nonnegative inverse temperatures the library only requires finiteness at the larger one, with the walk and disorder laws fixed.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

Lemma 3.3, p. 1754 and proof of Theorem 3.2, p. 1755

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Definition of the integrability exponent** · Stefan Junk · [Fluctuations of partition functions of directed polymers in weak disorder beyond the L²-phase](https://doi.org/10.1214/24-AOP1716) · [The Annals of Probability 53(2) (2025), 557–596](https://doi.org/10.1214/24-AOP1716) · Published text · [arXiv 2202.02907v3](https://arxiv.org/pdf/2202.02907v3)

Published version · (4), p. 559 · arXiv 2202.02907v3 · (4), p. 2 · Equation (4) has the same definition in both editions. The subsequent discussion of positive moments is separate.

The cited equation defines the exponent. The comparison between two temperatures uses an additional convex order argument with the walk and disorder laws fixed.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

The exponential moment at the larger inverse temperature also gives the one at the smaller nonnegative inverse temperature. At every duration the law of the normalized partition function increases in convex order as the inverse temperature increases. The comparison of integrability exponents reverses this order.

## Lean implementation

The implementation combines Mathlib convexity with local partition function and conditional expectation arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.json)
