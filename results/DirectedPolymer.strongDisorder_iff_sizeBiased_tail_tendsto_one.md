# Theorem 10.11 · Strong disorder and divergence in probability of Wₙ under size bias

[Numbered index](../numbers.html#n10.11) · [DP, Theorem 10.11]

Reader’s guide · Collision and entropy criteria · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.EntropyCriteria.A3
#check DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one
```

[Dependency map](../maps/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.html) · [Text](../maps/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md) · [Data](../maps/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

Fix a starting site and an admissible inverse temperature in an independent, identically distributed environment. Strong disorder holds exactly when, for every fixed L > 0, the probability that W exceeds L under the law biased by W tends to one as the horizon tends to infinity.

## Comparison with the literature

**Corresponding formulation**

Viveros assumes an almost sure limit. Here martingale convergence supplies it. Requiring the tail condition at every positive threshold removes the distinction between strict and non-strict cutoffs.

[Compare by topic](../comparisons.html#n10.11)

## Setting and notation

- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- The bias at time N has density W at that horizon. For the entropy criterion the relative entropy is that of the tilted one-site law with respect to the original law.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.EntropyCriteria.A3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.EntropyCriteria.A3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem strongDisorder_iff_sizeBiased_tail_tendsto_one : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let W := fun (N : ℕ) (η : Ω) => normalizedPointToPlanePartitionFunction
    p ν β hExp (fun j => ω j η) 0 N (Nat.zero_le N) x
  let Ptilde := fun N : ℕ => sizeBiasedDisorderMeasure
    p ν β hExp P ω 0 N (Nat.zero_le N) x
  StrongDisorder p ν β hExp P ω x ↔
  (∀ L : ℝ, 0 < L →
    Tendsto (fun N => Ptilde N {η | ENNReal.ofReal L < W N η}) atTop (𝓝 1))
)
```

## Related results

- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · Collision and entropy criteria
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Definition 10.10 · Entropy of the increment distribution](../results/DirectedPolymer.referenceWalkIncrementEntropy.md) · Collision and entropy criteria
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria

## Cite this result

[DP, Theorem 10.11] · `\cite[Theorem~10.11]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 10.11 in the bibliography](../bibliography.html?q=10.11)

- [Stefan Junk, Hubert Lacoin · §3.3, Lemma 3.3, p. 97 (JL26a)](../bibliography.html#JL26a-sg)
- [Hubert Lacoin · Propositions 2.3 and 4.2(i) (Lac12)](../bibliography.html#Lac12-r1)
- [Roberto Viveros · Lemma 3.1 (Viv23)](../bibliography.html#Viv23-r2)

Viveros assumes an almost sure limit in the published lemma. Without that hypothesis the tail criterion under size bias for positive mean-one variables characterizes convergence to zero in probability. Here the martingale converges almost surely. Testing every positive threshold makes strict and non-strict cutoffs equivalent.

**Earlier criterion under size bias** · Roberto Viveros · [Directed polymer for very heavy tailed random walks](https://doi.org/10.1214/22-aap1821) · [The Annals of Applied Probability 33(1) (2023), 490–506](https://doi.org/10.1214/22-aap1821) · Published text · [arXiv 2003.14280v1](https://arxiv.org/pdf/2003.14280v1)

Published version · Lemma 3.1, (52)–(54), p. 499, and reference [14], p. 505 · arXiv 2003.14280v1 · §3.1, Lemma 3.1, (3.3)–(3.5), p. 10 · The journal explicitly assumes that an almost sure limit exists. The general sequence statement in arXiv v1 omits this assumption.

Viveros cites Lacoin’s Proposition 4.2 in oriented percolation. The journal assumes an almost sure limit and uses a non-strict tail event. Varying the positive threshold reconciles the two cutoff conventions.

**Earlier implication** · Hubert Lacoin · [Existence of an intermediate phase for oriented percolation](https://doi.org/10.1214/ejp.v17-1761) · [Electronic Journal of Probability 17 (2012), paper 41, 1–17](https://doi.org/10.1214/ejp.v17-1761) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1761/1761-10188-1-PB.pdf#page=11) · [arXiv 1201.4552v3](https://arxiv.org/pdf/1201.4552v3)

Published version · Proposition 2.3, p. 4, and Proposition 4.2(i), (4.4)–(4.5), pp. 11–12 · arXiv 1201.4552v3 · §4, Proposition 4.2(i), (4.4)–(4.5), pp. 10–11 · The proposition keeps its number. The assertion about convergence in law also appears after (4.1).

In oriented percolation the normalized count is a martingale with an almost sure limit. Escape under size bias forces this limit to vanish. For the reverse implication use bounded convergence for each truncated first moment.

**Background** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

§3.3, Lemma 3.3, p. 97

The spine representation provides context for the change of law. The tail criterion can be proved directly.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Viveros · Comets · Lacoin**. Entropy, size bias and strong disorder. Viveros, Theorem 1.2, (13), p. 493, and Lemma 3.1, p. 499 · math/0603390v1, Proposition 5.1 (5.24) and proof, pp. 14–16 · Lacoin, journal, Propositions 4.1–4.2, pp. 11–12. Comparison from the recorded source review. Viveros uses the full step law in (13) and (65), including negative jumps and holding steps. Comets proves negative normalized free energy under the strict entropy inequality in the stable domain of attraction with all exponential moments. The library obtains strong disorder using relative entropy at the chosen parameter. The relative entropy may be infinite. The published size-biased criterion assumes an almost sure limit, which the polymer martingale has.

- Roberto Viveros · [Directed polymer for very heavy tailed random walks](https://doi.org/10.1214/22-aap1821) · [The Annals of Applied Probability 33(1) (2023), 490–506](https://doi.org/10.1214/22-aap1821) · [arXiv 2003.14280v1](https://arxiv.org/pdf/2003.14280v1) · [Passage](https://doi.org/10.1214/22-aap1821)

- Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1) · [Passage](https://arxiv.org/pdf/math/0603390v1#page=14)

- Hubert Lacoin · [Existence of an intermediate phase for oriented percolation](https://doi.org/10.1214/ejp.v17-1761) · [Electronic Journal of Probability 17 (2012), paper 41, 1–17](https://doi.org/10.1214/ejp.v17-1761) · [arXiv 1201.4552v3](https://arxiv.org/pdf/1201.4552v3) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1761/1761-10188-1-PB.pdf) · [Passage](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1761/1761-10188-1-PB.pdf#page=11)

## Proof idea

Strong disorder is equivalent to the mean of the normalized partition function truncated at one tending to zero. Under size bias, the probability of a value at most a fixed positive level is the original first moment restricted to this event. It is bounded by a constant depending on the level times the truncated mean. Conversely, split the truncated mean at a large level. The part below or at the level tends to zero by the size-biased hypothesis, and the part above it is at most the reciprocal of the level.

## Lean implementation

The proof uses the library’s size-biased measure, truncated first moment criterion and martingale limit.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/phases-more.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.json)
