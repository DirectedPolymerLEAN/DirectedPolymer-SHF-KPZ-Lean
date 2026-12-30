# Theorem 16.8 · Decomposition of the limiting partition function at an intermediate time

[Numbered index](../numbers.html#n16.8) · [DP, Theorem 16.8]

Reader’s guide · Infinite-volume polymer measures · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts. Weak disorder is unnecessary for this decomposition.

Almost surely, simultaneously for all starts (m,x) and n ≥ m, W_(m,∞)(x) is the sum over y of the normalized point-to-point partition function to (n,y) times W_(n,∞)(y). This identity holds even without weak disorder.

## Comparison with the literature

**Uniformity · Different setting**

Earlier decompositions at a fixed intermediate time involve finitely many reachable sites. Here the sum may be countably infinite, and one event works for every start and split in a fixed model.

[Carmona and Hu (2002) · equation (5.5)](https://doi.org/10.1007/s004400200213)

Carmona and Hu already split at any fixed intermediate time for simple symmetric walk in standard Gaussian disorder. They assume a positive limit in this argument. Cosco, Seroussi and Zeitouni also use a finite sum on locally finite graphs. Here the sum can run over infinitely many sites. Weak disorder is unnecessary, and one event of probability one works for all starting times, sites and splitting times in a fixed model.

**Outstanding reference question**

- Earlier finite sums are explicit. Priority for the simultaneous identity with arbitrary lattice increments remains unverified.
- The passage in Cosco, Seroussi and Zeitouni was checked in arXiv 2010.09503v1. Check the journal numbering before citing the published passage.

[Compare by topic](../comparisons.html#n16.8)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- For the infinite-volume polymer use weak disorder. The decomposition of the limiting partition function itself precedes division by a positive limit.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InfiniteVolume.A1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  ∀ᵐ η ∂P,
    let ξ := fun j => ω j η
    let W := normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ
    ∀ (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
      W m x = ∑' y : LatticeSite d,
        normalizedPointToPointPartitionFunction p ν β hExp ξ m n hmn x y * W n y
)
```

## Related results

- [Definition 16.7 · Finite-volume initial segment probabilities](../results/DirectedPolymer.polymerPrefixProbability.md) · Infinite-volume polymer measures
- [Theorem 16.9 · One-step transitions in infinite volume](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md) · Infinite-volume polymer measures
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · Infinite-volume polymer measures
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · Infinite-volume polymer measures
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · Infinite-volume polymer measures

## Cite this result

[DP, Theorem 16.8] · `\cite[Theorem~16.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For decomposition of the limiting partition function at all finite intermediate times, allowing infinitely many intermediate sites, we use [DP, Theorem 16.8]. Compare the finite sum under the positive-limit hypothesis in Carmona and Hu (2002, equation (5.5)).

~~~tex
For decomposition of the limiting partition function at all finite intermediate times, allowing infinitely many intermediate sites, we use~\cite[Theorem~16.8]{DirectedPolymer010}. Compare the finite sum under the positive-limit hypothesis in Carmona and Hu~\cite[equation (5.5)]{CarmonaHu2002}.
~~~

[Paper and library BibTeX](../citations/theorem-16.8.bib)

## Mathematical sources

[Find Theorem 16.8 in the bibliography](../bibliography.html?q=16.8)

- [Philippe Carmona, Yueyun Hu · Proposition 5.1, equations (5.1)–(5.2) and (5.5) (CH02)](../bibliography.html#CH02-r2)
- [Francis Comets, Nobuo Yoshida · § 2 · (2.3)–(2.4) (CY06)](../bibliography.html#shift)
- [Clément Cosco, Inbar Seroussi, Ofer Zeitouni · Proof of Proposition 1.2, equations (25)–(27) (CSZ21)](../bibliography.html#CSZ21-r1)

For each fixed split, Fatou’s lemma bounds the sum of the products by the limiting partition function. The means agree by translation invariance, independence across the split, Tonelli’s theorem and the mean-one property at finite times. Both means are finite, so equality holds almost surely. Intersect the countably many events for a fixed model to obtain one event for all starting times, starting sites and splitting times.

**One-step recursion** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

(2.3)–(2.4), p. 1751, before Proposition 3.1

The finite and limiting one-step recursions hold for simple walk. Weak disorder is not needed for (2.4). With infinitely many possible intermediate sites the limiting equality needs justification. The later construction of the infinite-volume probability law has additional requirements.

**Split at an arbitrary fixed time** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf#page=15)

Proof of Proposition 5.1, (5.5), p. 445

Carmona and Hu split at a fixed time for simple symmetric walk in standard Gaussian disorder under the positive-limit hypothesis. Multiplying the endpoint probabilities by the partition function through that time gives the normalized point-to-point weights. Only finitely many sites are reachable.

**Fixed split on a locally finite graph** · Clément Cosco, Inbar Seroussi, Ofer Zeitouni · [Directed Polymers on Infinite Graphs](https://doi.org/10.1007/s00220-021-04034-w) · [Communications in Mathematical Physics 386(1) (2021), 395–432](https://doi.org/10.1007/s00220-021-04034-w) · [Passage checked in arXiv 2010.09503v1](https://arxiv.org/pdf/2010.09503v1)

Assumption 1.1, p. 3, and proof of Proposition 1.2, (25)–(27), p. 14 · Page and equation numbers refer to arXiv 2010.09503v1. The journal locations have not been checked.

The authors allow graphs beyond the lattice and assume all positive exponential moments. Each site has finitely many possible next sites. The limit in (26) therefore involves a finite sum at each fixed splitting time. Equation (27) uses it for the zero-one conclusion.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages. Earlier finite sums are explicit. Priority for the simultaneous identity with arbitrary lattice increments remains unverified.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida**. Infinite-volume polymers. Comets and Yoshida, (2.3)–(2.4), p. 1751, (4.1)–(4.3), p. 1756, Proposition 4.3 and (4.7), pp. 1757–1758. Comparison from the recorded source review. The paper treats simple symmetric walk with stronger moment hypotheses. The uniform prefix estimate and the results on late meetings involve further arguments.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Proof idea

For a fixed finite terminal time, split the partition function into a sum over the walk’s possible positions at the intermediate time. Restrict this sum to finitely many sites, let the terminal time tend to infinity and then take the supremum over finite sets of sites. This bounds the sum with limiting continuation weights by the limiting partition function. Independence of the two time intervals, translation invariance and the mean-one identity for the first interval give equal finite expectations on the two sides. Hence equality holds almost surely. Shift the starting time and intersect the countably many events for the choices of times and sites.

## Lean implementation

The construction adapts Etienne Marion’s Mathlib measurability argument for trajectory laws. The library supplies the countable path, renewal and overlap steps.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/infinite.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.json)
