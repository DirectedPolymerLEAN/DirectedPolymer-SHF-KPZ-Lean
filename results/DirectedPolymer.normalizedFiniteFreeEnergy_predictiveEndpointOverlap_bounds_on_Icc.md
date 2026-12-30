# Theorem 4.34 · Uniform bounds on free energy via predictive overlap

[Numbered index](../numbers.html#n4.34) · [DP, Theorem 4.34]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc
```

[Dependency map](../maps/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.html) · [Text](../maps/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md) · [Data](../maps/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.json)

## Mathematical statement

Assume ν is nonconstant. Fix a closed interval with endpoints 0 < β_min ≤ β_max. Require finite E[exp(2β_max ω)] and finite E[(max(0,−ω))²]. The single-site disorder has finite first absolute moment. For each β in the closed interval the weights are defined, each predictive overlap is integrable and c A_N ≤ −F_N ≤ C A_N for every N ≥ 1.

## Comparison with the literature

**Uniformity · Different setting**

The constants for the two bounds work on a whole closed interval of positive inverse temperatures, uniformly over positive durations. The cited one-step estimate has its own moment assumptions.

[Comets, Shiga and Yoshida (2003) · Lemma 3.1 and equations (3.8)–(3.11)](https://doi.org/10.3150/bj/1066223275)

Comets, Shiga and Yoshida give the comparison for a weighted mean under their moment hypotheses. Here the constants in both free energy bounds work for all positive durations and the entire specified interval. The exponential moment is imposed at twice the upper endpoint and the negative part of the disorder has finite second moment.

[Compare by topic](../comparisons.html#n4.34)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- At each β in the stated interval, normalize exp(βω) by its expectation. The theorem supplies finiteness of that expectation.
- From time zero at x, W_N is the free partition function with normalized arrival weights. F_N = E[log W_N]/N. A_N averages the expected predictive overlaps at steps 1 through N, for N ≥ 1.
- For each step convolve the previous endpoint law with p, then sum its squared probabilities before weighting the new layer. Lean uses zero on the exceptional event that the previous partition function is infinite.

## Scope

- The positive constants depend only on ν and the two endpoints. They apply simultaneously to all temperatures in this interval, dimensions, step laws, fields with this law, starting sites and positive lengths. The positive lower endpoint matters.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PredictiveOverlapAndSecondMoments.A6

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hNonconstant : ∀ b : ℝ, ¬ (∀ᵐ r ∂ν, r = b))
  (βMin βMax : ℝ) (hPos : 0 < βMin) (hInterval : βMin ≤ βMax)
  (hTwo : Integrable (fun r : ℝ => Real.exp ((2 * βMax) * r)) ν)
  (hNeg : Integrable (fun r : ℝ => (max 0 (-r)) ^ 2) ν),
  ∃ hAbs : Integrable (fun r : ℝ => |r|) ν,
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ β ∈ Set.Icc βMin βMax, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (N : ℕ+),
  let I : ℕ → Ω → ℝ := fun k η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 k (Nat.zero_le k) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (k + 1) (Nat.zero_lt_succ k) x h
    else 0
  let A : ℝ := (∑ k ∈ Finset.range (N : ℕ), ∫ η, I k η ∂P) / (N : ℝ)
  let F := normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N
  (∀ k, Integrable (I k) P) ∧ c * A ≤ -F ∧ -F ≤ C * A
)
```

## Related results

- [Theorem 4.32 · Lower bound on minus the expected logarithm of a weighted mean](../results/DirectedPolymer.weightedMean_neg_log_expectation_ge.md) · Second moments and convergence
- [Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · Second moments and convergence
- [Theorem 4.3 · Uniform second-moment bounds at small inverse temperature](../results/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.34] · `\cite[Theorem~4.34]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For bounds in terms of predictive overlap uniform on the specified closed interval of positive inverse temperatures, see [DP, Theorem 4.34]. Compare Comets, Shiga and Yoshida (2003, Lemma 3.1 and equations (3.8)–(3.11)).

~~~tex
For bounds in terms of predictive overlap uniform on the specified closed interval of positive inverse temperatures, see~\cite[Theorem~4.34]{DirectedPolymer010}. Compare Comets, Shiga and Yoshida~\cite[Lemma 3.1 and equations (3.8)--(3.11)]{CometsShigaYoshida2003}.
~~~

[Paper and library BibTeX](../citations/theorem-4.34.bib)

## Mathematical sources

[Find Theorem 4.34 in the bibliography](../bibliography.html?q=4.34)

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

Write Y for the normalized site weight. The two moment assumptions give common integrable bounds for its square and the square of the negative part of its logarithm. The expectation of the positive part of Y − 1 is continuous in the inverse temperature and strictly positive at each point of the closed interval. Its minimum is therefore positive. The same constants in the predictive overlap comparison now work throughout the interval and for every positive duration.

## Lean implementation

These proofs are part of the library. The polymer application uses earlier library results on endpoint probabilities and free energy.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.json)
