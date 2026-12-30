# Definition 7.25 · Sites visited by the distinguished path

[Numbered index](../numbers.html#n7.25) · [DP, Definition 7.25]

Reader’s guide · Changes of measure and coarse graining · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.spineSites
```

[Dependency map](../maps/DirectedPolymer.spineSites.html) · [Text](../maps/DirectedPolymer.spineSites.md) · [Data](../maps/DirectedPolymer.spineSites.json)

## Mathematical statement

**Assumptions**

The distinguished reference path is called the spine. Its sites are indexed by the times of arrival, excluding the starting site. Take the prescribed independent inputs for the probabilistic construction.

The spine sites are the space-time locations of the distinguished path at times m + 1 through N. A return to the same spatial site at a later time gives a different coordinate.

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.

## Scope

- A distributional assertion about the field concerns its coordinates. It makes no claim about additional randomness on its probability space.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.RandomEnvironment.SpineSites

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Spine
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def spineSites {d : ℕ+} (m N : ℕ) (hmN : m ≤ N)
    (x : LatticeSite d) (a : PathIncrements d (N - m)) :
    Finset (ℕ+ × LatticeSite d) :=
  Finset.univ.image fun i : Fin (N - m) =>
    ((⟨m + i.val + 1, Nat.succ_pos _⟩ : ℕ+),
      pathPosition m N x a ⟨m + i.val + 1, by omega, by omega⟩)
```

## Related results

- [Theorem 5.7 · Independence and one-site laws after tilting](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · Free energy and critical points
- [Definition 7.22 · Joint measure of the path and environment under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure.md) · Changes of measure and coarse graining
- [Theorem 7.42 · Marginal law under a tilt along a path](../results/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.md) · Changes of measure and coarse graining
- [Definition 7.26 · Tilting the field along a fixed path](../results/DirectedPolymer.pathTiltedDisorderMeasure.md) · Changes of measure and coarse graining

## Cite this result

[DP, Definition 7.25] · `\cite[Definition~7.25]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 7.25 in the bibliography](../bibliography.html?q=7.25)

- [Matthias Birkner · Lemma 1, p. 24 (Bir04)](../bibliography.html#Bir04-sd)
- [Stefan Junk, Hubert Lacoin · §3.3, Lemma 3.3, p. 97 (JL26a)](../bibliography.html#JL26a-sg)
- [Path Overlap submission · Proof of Proposition 1.1 after (A.7), p. 30 (MS)](../bibliography.html#ms-ref-2-21)

Junk and Lacoin describe the field tilted along an independent reference path. The library separates the path marginal, the environmental marginal and the conditional law of the tilted coordinates.

Li, Sun, Wei and Zhang, submission copy, Proof of Proposition 1.1 after (A.7), p. 30. The paper invokes Birkner’s change of measure along a path. The definition lists the arrival sites together with their times. A return to the same spatial site uses a new disorder coordinate.

**Convention** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

§3.3, Lemma 3.3, p. 97

The construction replaces disorder along one independent reference path.

**Proof method** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=3)

Lemma 1, p. 24

The path replacement gives the law of the biased field. Conditional independence concerns the field given the path.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**M. Birkner**. A condition for weak disorder for directed polymers in random environment. Electronic Communications in Probability 9 (2004), 22–25 · p. 23, discussion following Proposition 1 and p. 24, Lemma 1 · DOI 10.1214/ECP.v9-1104. Comparison with the journal article. For a transient difference walk, the paragraph after Proposition 1 gives the ordinary second-moment criterion in terms of positive-time meetings. Proposition 1 itself conditions on one of the two walks and gives a sufficient condition for weak disorder. Birkner uses a translation-invariant irreducible walk and assumes all real exponential moments of the disorder are finite. If the normalized weight is constant, the second moment is one even for a recurrent difference walk. Lemma 1 constructs the size-biased partition function in distribution by replacing weights along one reference path. Statements about the joint law of the path and the entire field require further arguments.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Lean implementation

The library uses finite tilts, product measures, independent blocks and earlier free-energy estimates. The source notes distinguish the companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.spineSites.json)
