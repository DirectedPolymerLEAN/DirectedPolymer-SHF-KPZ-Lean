# Definition 4.27 · Predictive endpoint distribution

[Numbered index](../numbers.html#n4.27) · [DP, Definition 4.27]

Reader’s guide · Second moments and convergence · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.predictiveEndpointProbability
```

[Dependency map](../maps/DirectedPolymer.predictiveEndpointProbability.html) · [Text](../maps/DirectedPolymer.predictiveEndpointProbability.md) · [Data](../maps/DirectedPolymer.predictiveEndpointProbability.json)

## Mathematical statement

**Assumptions**

Use the finite partition function through n − 1 and the fixed weights in the setting.

Before using the weights at time n, the predicted probability π(y) is the sum of μ(z)p(y − z) over all z.

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- Fix positive weights, a site x and times m < n. The free partition function from (m,x) through n − 1 must be finite. Write μ for the endpoint law at n − 1. The prediction π is μ convolved with one increment of law p, before the weights at n.

## Scope

- The weights can be deterministic.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointProbability

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def predictiveEndpointProbability {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m < n) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m (n - 1)
      (Nat.le_sub_one_of_lt hmn) x ≠ ∞) (y : LatticeSite d) : ℝ :=
  ∑' z : LatticeSite d, polymerVisitProbability p w m (n - 1)
    (Nat.le_sub_one_of_lt hmn) x hFinite
    ⟨n - 1, Nat.le_sub_one_of_lt hmn, le_rfl⟩ z * (p (y - z)).toReal
```

## Related results

- [Theorem 6.1 · Predictive and endpoint overlap at successive times](../results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md) · Visits and overlap
- [Definition 4.28 · Predictive endpoint overlap](../results/DirectedPolymer.predictiveEndpointOverlap.md) · Second moments and convergence
- [Theorem 4.29 · Normalization of the predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md) · Second moments and convergence
- [Theorem 4.30 · Partition function ratio after adding one layer](../results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md) · Second moments and convergence

## Cite this result

[DP, Definition 4.27] · `\cite[Definition~4.27]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 4.27 in the bibliography](../bibliography.html?q=4.27)

- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · (2.1), p. 708, and (3.7)–(3.11), pp. 712–713 (CSY03)](../bibliography.html#CSY03-sf)

Comets, Shiga and Yoshida predict the next endpoint before adding its weights. Their logarithmic comparison motivates the estimates here. Check the moment assumptions for each direction and the interval of temperatures for a common constant.

**Prediction convention** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (2.1), p. 708, and (3.7)–(3.11), pp. 712–713 · author manuscript dated 24 July 2002 · (1.11), p. 4, and (2.8)–(2.11), p. 9 · The results and estimates have moved to Sections 2 and 3 of the journal article. The overlap still uses the weights through the preceding time.

The two paths use the environment only through the preceding time. Each takes one reference step to predict its next position. This differs from weighting that last layer before computing the endpoint law.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**F. Comets, T. Shiga and N. Yoshida**. Directed polymers in a random environment: path localization and strong disorder. Bernoulli 9(4) · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · Lemma 3.1 and (3.8)–(3.11), pp. 711–713. Pilot comparison. The lemma treats a finite family of independent identically distributed positive, nonconstant mean-one variables, with a finite third moment and square-integrable log. The proof relates the predictable log decrement to an overlap before the new layer. The countable estimates with possibly different laws, the explicit lower bound and uniform interval comparison require additional arguments. In (2.1) the weights run through the previous time. Theorem 2.1 uses this prediction in (2.2)–(2.3).

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

## Construction

Convolve the endpoint law with one step of the walk.

## Lean implementation

The prediction and comparison proofs use earlier library results on endpoints and free energy.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.predictiveEndpointProbability.json)
