# Theorem 7.29 · Joint mass of a path and a disorder event under size bias

[Numbered index](../numbers.html#n7.29) · [DP, Theorem 7.29]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod
```

[Dependency map](../maps/DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.html) · [Text](../maps/DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.md) · [Data](../maps/DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.json)

## Mathematical statement

**Assumptions**

The distinguished reference path is called the spine. Its sites are indexed by the times of arrival, excluding the starting site. Take the prescribed independent inputs for the probabilistic construction.

The joint mass of a fixed path and a measurable disorder event equals the reference path probability times the event’s mass under the tilt along that path. The identity includes paths of probability zero.

## Comparison with the literature

**Deduction**

Conditional on the sampled path, independent mean-one weights give the tilted field law and preserve the reference path marginal.

[Compare by topic](../comparisons.html#n7.29)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.

## Scope

- A distributional assertion about the field concerns its coordinates. It makes no claim about additional randomness on its probability space.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.Spine.SizeBiasedPathDisorderMeasureApplySingletonProd

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Spine
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem sizeBiasedPathDisorderMeasure_apply_singleton_prod : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (a : PathIncrements d (N - m)) (E : Set Ω) (hE : MeasurableSet E),
  sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x ({a} ×ˢ E) =
    referencePathProbability p a *
      pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a E
)
```

## Related results

- [Theorem 5.7 · Independence and one-site laws after tilting](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · Free energy and critical points
- [Definition 7.22 · Joint measure of the path and environment under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure.md) · Changes of measure and coarse graining
- [Theorem 7.42 · Marginal law under a tilt along a path](../results/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.md) · Changes of measure and coarse graining
- [Definition 7.28 · A block viewed from the current path position](../results/DirectedPolymer.spineBlock.md) · Changes of measure and coarse graining
- [Theorem 7.30 · Independence of site variables under a path tilt](../results/DirectedPolymer.pathTiltedDisorderMeasure_spec.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.29] · `\cite[Theorem~7.29]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.29 in the bibliography](../bibliography.html?q=7.29)

- [Matthias Birkner · Lemma 1, p. 24 (Bir04)](../bibliography.html#Bir04-sd)
- [Stefan Junk, Hubert Lacoin · §3.3, Lemma 3.3, p. 97 (JL26a)](../bibliography.html#JL26a-sg)

The path replacement comparison identifies a marginal law. Here summing over paths recovers the biased field. Integrating over the field retains the reference path probability because the fixed path uses independent layers of mean-one weights.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

§3.3, Lemma 3.3, p. 97

The construction replaces disorder along one independent reference path.

**Proof method** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=3)

Lemma 1, p. 24

The path replacement gives the law of the biased field. Conditional independence concerns the field given the path.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**M. Birkner**. A condition for weak disorder for directed polymers in random environment. Electronic Communications in Probability 9 (2004), 22–25 · p. 23, discussion following Proposition 1 and p. 24, Lemma 1 · DOI 10.1214/ECP.v9-1104. Comparison with the journal article. For a transient difference walk, the paragraph after Proposition 1 gives the ordinary second-moment criterion in terms of positive-time meetings. Proposition 1 itself conditions on one of the two walks and gives a sufficient condition for weak disorder. Birkner uses a translation-invariant irreducible walk and assumes all real exponential moments of the disorder are finite. If the normalized weight is constant, the second moment is one even for a recurrent difference walk. Lemma 1 constructs the size-biased partition function in distribution by replacing weights along one reference path. Statements about the joint law of the path and the entire field require further arguments.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Restrict the sum defining the joint law to a single path. Factor out its reference probability. The remaining integral is the mass of the event under the tilt along that path. No division by the path probability is needed.

## Lean implementation

The library uses finite tilts, product measures, independent blocks and earlier free-energy estimates. The source notes distinguish the companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.json)
