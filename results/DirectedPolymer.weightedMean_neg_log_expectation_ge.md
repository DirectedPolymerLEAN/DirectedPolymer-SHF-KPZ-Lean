# Theorem 4.32 · Lower bound on minus the expected logarithm of a weighted mean

[Numbered index](../numbers.html#n4.32) · [DP, Theorem 4.32]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.weightedMean_neg_log_expectation_ge
```

[Dependency map](../maps/DirectedPolymer.weightedMean_neg_log_expectation_ge.html) · [Text](../maps/DirectedPolymer.weightedMean_neg_log_expectation_ge.md) · [Data](../maps/DirectedPolymer.weightedMean_neg_log_expectation_ge.json)

## Mathematical statement

Write Z = ∑ᵢ πᵢYᵢ on a countable index set. The deterministic coefficients are nonnegative and sum to one. The Yᵢ are independent, almost surely positive, integrable and of mean one. Their laws may differ. For a common B ≥ 1, each Yᵢ² and each (max(0,−log Yᵢ))² is integrable with expectation at most B. In addition assume E[max(0,Yᵢ − 1)] ≥ a > 0 for every i. −E[log Z] ≥ (a²/4) ∑ᵢ πᵢ².

## Comparison with the literature

**Different setting**

The logarithmic lower bound permits different laws but requires a positive lower bound on the expected positive part of the excess above one for every weight.

[Comets, Shiga and Yoshida (2003) · Lemma 3.1](https://doi.org/10.3150/bj/1066223275)

The cited lemma assumes finitely many identically distributed weights. For this lower bound their laws may vary. In addition to the common moment bounds, the expected positive part of the excess above one must be bounded away from zero uniformly over the weights.

[Compare by topic](../comparisons.html#n4.32)

## Setting and notation

- The index set may be finite or countably infinite. The coefficients are deterministic.

## Scope

- The displayed constant is explicit and uniform over the index set, the laws and the probabilities under these hypotheses.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PredictiveOverlapAndSecondMoments.A2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem weightedMean_neg_log_expectation_ge : (
∀ (a B : ℝ) (ha : 0 < a) (hB : 1 ≤ B)
  {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (Y : ι → Ω → ℝ) (hIndep : iIndepFun Y P)
  (hPos : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
  (hInt : ∀ i, Integrable (Y i) P) (hMean : ∀ i, (∫ η, Y i η ∂P) = 1)
  (hY2 : ∀ i, Integrable (fun η => Y i η ^ 2) P)
  (hB2 : ∀ i, (∫ η, Y i η ^ 2 ∂P) ≤ B)
  (hLog2 : ∀ i, Integrable (fun η => (max 0 (-Real.log (Y i η))) ^ 2) P)
  (hBL : ∀ i, (∫ η, (max 0 (-Real.log (Y i η))) ^ 2 ∂P) ≤ B)
  (haY : ∀ i, a ≤ ∫ η, max 0 (Y i η - 1) ∂P),
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  (a ^ 2 / 4) * (∑' i, π i ^ 2) ≤ -(∫ η, Real.log (Z η) ∂P)
)
```

## Related results

- [Theorem 4.31 · Bounds on the first two moments of minus the logarithm of a weighted mean](../results/DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.md) · Second moments and convergence
- [Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · Second moments and convergence
- [Theorem 4.34 · Uniform bounds on free energy via predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.32] · `\cite[Theorem~4.32]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For the logarithmic lower bound with independent weights of possibly different laws and a common nondegeneracy bound we use [DP, Theorem 4.32]. Compare Comets, Shiga and Yoshida (2003, Lemma 3.1).

~~~tex
For the logarithmic lower bound with independent weights of possibly different laws and a common nondegeneracy bound we use~\cite[Theorem~4.32]{DirectedPolymer010}. Compare Comets, Shiga and Yoshida~\cite[Lemma 3.1]{CometsShigaYoshida2003}.
~~~

[Paper and library BibTeX](../citations/theorem-4.32.bib)

## Mathematical sources

[Find Theorem 4.32 in the bibliography](../bibliography.html?q=4.32)

- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Lemma 3.1 (CSY03)](../bibliography.html#CSY03-r6)

Comets, Shiga and Yoshida predict the next endpoint before adding its weights. Their logarithmic comparison motivates the estimates here. Check the moment assumptions for each direction and the interval of temperatures for a common constant.

**Weighted sums and logarithms** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · Lemma 3.1, (3.1)–(3.3), p. 711, and (3.8)–(3.11), pp. 712–713 · author manuscript dated 24 July 2002 · Lemma 2.1, (2.1)–(2.3), p. 7, and (2.8)–(2.11), p. 9 · The results and estimates have moved to Sections 2 and 3 of the journal article. The overlap still uses the weights through the preceding time.

Lemma 3.1 uses a finite family of independent, identically distributed positive nonconstant mean-one variables with finite third moment and square-integrable logarithm. The countable estimates, changed moment assumptions and any uniformity in temperature must be checked separately.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets, T. Shiga and N. Yoshida**. Directed polymers in a random environment: path localization and strong disorder. Bernoulli 9(4) · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · Lemma 3.1 and (3.8)–(3.11), pp. 711–713. Pilot comparison. The lemma treats a finite family of independent identically distributed positive, nonconstant mean-one variables, with a finite third moment and square-integrable log. The proof relates the predictable log decrement to an overlap before the new layer. The countable estimates with possibly different laws, the explicit lower bound and uniform interval comparison require additional arguments. In (2.1) the weights run through the previous time. Theorem 2.1 uses this prediction in (2.2)–(2.3).

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

## Proof idea

Quantify the gap in Jensen’s inequality using the positive deviations of the independent variables.

## Lean implementation

These proofs are part of the library. The polymer application uses earlier library results on endpoint probabilities and free energy.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weightedMean_neg_log_expectation_ge.json)
