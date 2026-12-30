# Definition 6.19 · Removal of one time layer

[Numbered index](../numbers.html#n6.19) · [DP, Definition 6.19]

Reader’s guide · Visits and overlap · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.OverlapAndLayerRemoval
#check DirectedPolymer.weightWithoutTimeLayer
```

[Dependency map](../maps/DirectedPolymer.weightWithoutTimeLayer.html) · [Text](../maps/DirectedPolymer.weightWithoutTimeLayer.md) · [Data](../maps/DirectedPolymer.weightWithoutTimeLayer.json)

## Mathematical statement

**Assumptions**

Fix any positive weights and a positive integer time.

At positive time k replace every site weight by one. At all other times keep the original weight. The number and order of the walk increments stay fixed.

## Setting and notation

- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- For a fixed terminal time N, the visit probability at a time j ≤ N uses the polymer law up to N. An interval from a to b includes both endpoints.

## Scope

- The walk still takes its step at that time. This entry defines an operation. It supplies no estimate on its own.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.OverlapAndLayerRemoval
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def weightWithoutTimeLayer {d : ℕ+}
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (k : ℕ+) :
    ℕ+ × LatticeSite d → {r : ℝ // 0 < r} :=
  fun j => if j.1 = k then ⟨1, zero_lt_one⟩ else w j
```

## Related results

- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · Paths and partition functions
- [Theorem 4.24 · Exponential moment bound near zero for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le.md) · Second moments and convergence

## Cite this result

[DP, Definition 6.19] · `\cite[Definition~6.19]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 6.19 in the bibliography](../bibliography.html?q=6.19)

- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Proposition 2.5, p. 710, and §6, pp. 720–721 (CSY03)](../bibliography.html#CSY03-sh)
- [Quansheng Liu, Frédérique Watbled · Lemma 6.4, removal of a layer (LW09)](../bibliography.html#LW09-r3)
- [Path Overlap submission · Lemma 3.3 and Remark 3.4 (MS)](../bibliography.html#PO-Lemma-3-3-and-Remark-3-4)

The layer removal step is part of the martingale argument in Liu and Watbled. A path uses one site in the removed layer. Restoring the layer therefore amounts to taking a weighted mean.

Li, Sun, Wei and Zhang, submission copy, Proof of Lemma 3.3, before (3.15) and in (3.17), pp. 13–14. A missing layer contributes the factor one, including removal of its normalization. The original path still takes a step at that time.

**Removal of a layer** · Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · Published text · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1)

Published version · Proof of Lemma 6.4, (6.13)–(6.16), pp. 3121–3122 · arXiv 0812.1719v1 · Proof of Lemma 6.4, (6.12) and the following weighted sum, p. 17 · The logarithmic ratio in preprint (6.12) is (6.14) in print.

The factor at one arrival time is omitted, while all steps of the walk are retained. Restoring the layer gives a probability-weighted sum of its site weights. The earlier proof of Comets, Shiga and Yoshida also removes a layer.

**Earlier simple walk comparison** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text

Proposition 2.5, p. 710, and §6, pp. 720–721

The proof removes the time layer in a martingale difference and restores it by a weighted sum. The comparison here is the removal step.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**Q. Liu and F. Watbled**. Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment. Stochastic Processes and their Applications 119 · Theorem 1.4, p. 3105 · Theorem 6.1, (6.4)–(6.5), p. 3120 · Lemma 6.4 and proof, pp. 3121–3122. Pilot comparison. For simple random walk, Liu and Watbled remove one time layer to bound a conditional exponential moment. In print, (6.9) is the martingale decomposition and (6.10) is the conditional estimate. The paper assumes the full two-sided moment. The library allows a smaller exponent in the opposite direction. The maximum bound follows by summing over signs and intervals.

- Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1) · [Passage](https://doi.org/10.1016/j.spa.2009.05.001)

## Lean implementation

This definition belongs to the library’s work on time layers. Compare the distinct role of omission in the cited concentration proof.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/overlap.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weightWithoutTimeLayer.json)
