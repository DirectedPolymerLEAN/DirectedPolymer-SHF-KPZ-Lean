# Theorem 10.2 · Entropy criterion for strong disorder

[Numbered index](../numbers.html#n10.2) · [DP, Theorem 10.2]

Reader’s guide · Collision and entropy criteria · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.EntropyCriteria.B4
#check DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv
```

[Dependency map](../maps/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.html) · [Text](../maps/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · [Data](../maps/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.json)

## Mathematical statement

**Assumptions**

Assume a finite exponential moment at β. The entropy of the increment distribution must be strictly smaller than the relative entropy of the tilted law.

Assume the disorder has a finite exponential moment at the chosen inverse temperature. If the entropy of one increment is strictly smaller than the relative entropy of the tilted disorder law with respect to the original disorder law, then strong disorder holds at the given inverse temperature.

## Comparison with the literature

**Different hypotheses or conclusions**

The entropy comparison uses the relative entropy of the tilted law, even if infinite. The conclusion is strong disorder. A negative free energy conclusion needs a separate argument.

**Outstanding reference question**

- Check the passage in the published edition before quoting its numbering there.

[Compare by topic](../comparisons.html#n10.2)

## Setting and notation

- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- The bias at time N has density W at that horizon. For the entropy criterion the relative entropy is that of the tilted one-site law with respect to the original law.
- The relative entropy uses the exponential tilt at the specified β. This implication alone does not assert a negative free energy.
- Viveros, Theorem 1.2, and Comets, Proposition 5.1, are comparisons for the entropy criterion. This formulation allows an arbitrary step law.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.EntropyCriteria.B4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.EntropyCriteria.B4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem strongDisorder_of_incrementEntropy_lt_klDiv : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)
  (_hEntropy : referenceWalkIncrementEntropy p <
    InformationTheory.klDiv (ν.tilted (fun r => β * r)) ν),
  StrongDisorder p ν β hExp P ω x
)
```

## Related results

- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.11 · Strong disorder and divergence in probability of Wₙ under size bias](../results/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md) · Collision and entropy criteria
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · Martingales and disorder phases

## Cite this result

[DP, Theorem 10.2] · `\cite[Theorem~10.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 10.2 in the bibliography](../bibliography.html?q=10.2)

- [Matthias Birkner · Lemma 1, p. 24 (Bir04)](../bibliography.html#Bir04-sd)
- [Francis Comets · Proposition 5.1 (Com07)](../bibliography.html#Com07-r1)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Theorem 2.3(a) (CSY03)](../bibliography.html#CSY03-r4)
- [Hubert Lacoin · §4.1, (4.1)–(4.3) and Proposition 4.1, p. 11 (Lac12)](../bibliography.html#Lac12-sa)
- [Roberto Viveros · Theorem 1.2 and Proposition 3.2 (Viv23)](../bibliography.html#Viv23-r1)

Viveros uses one sampled path under a change of measure to compare the entropy of a step with the gain from tilting the disorder. The library uses relative entropy directly, even when it is infinite. The comparison is strict and gives strong disorder. Comets obtains a free energy conclusion under additional hypotheses.

**Entropy criterion and proof** · Roberto Viveros · [Directed polymer for very heavy tailed random walks](https://doi.org/10.1214/22-aap1821) · [The Annals of Applied Probability 33(1) (2023), 490–506](https://doi.org/10.1214/22-aap1821) · Published text · [arXiv 2003.14280v1](https://arxiv.org/pdf/2003.14280v1)

Published version · (1), p. 491, (5), p. 492, Theorem 1.2, (13), p. 493, and Proposition 3.2, (60)–(65), p. 500 · arXiv 2003.14280v1 · (1.1), p. 2, (1.5), p. 3, Theorem 1.2, (1.13), p. 4, and Proposition 3.2, (3.10)–(3.16), pp. 11–12 · Both editions use the full step law for the theorem and for the expectation. The intermediate sum in (60), formerly (3.10), runs only over positive integers.

Viveros assumes symmetric heavy-tailed jumps on the integers and exponential moments of the disorder at every real parameter. The proof keeps one sampled path and uses the full entropy in (13) and (65). The library allows arbitrary lattice increments and uses relative entropy at a single admissible parameter, even at a boundary of the moment domain.

**Entropy and the free energy** · Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [Passage checked in arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1)

pp. 5, 7 and 14–16 · (2.4), Proposition 5.1 (5.24) and its proof · Use the numbering of arXiv math/0603390v1 only. The published passage remains to be checked.

Comets assumes a walk in the domain of attraction of a full-dimensional stable law and nonconstant disorder with all exponential moments. The strict entropy inequality gives negative normalized free energy by fractional moments. With these moments the relative entropy of the tilt is βλ′(β) − λ(β). The library proves strong disorder by a change of measure at a single admissible β, even for infinite relative entropy.

**Proof method** · Hubert Lacoin · [Existence of an intermediate phase for oriented percolation](https://doi.org/10.1214/ejp.v17-1761) · [Electronic Journal of Probability 17 (2012), paper 41, 1–17](https://doi.org/10.1214/ejp.v17-1761) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1761/1761-10188-1-PB.pdf#page=11) · [arXiv 1201.4552v3](https://arxiv.org/pdf/1201.4552v3)

Published version · §4.1, (4.1)–(4.3) and Proposition 4.1, p. 11 · arXiv 1201.4552v3 · §4, size biasing, p. 10 · The construction appears on p. 10 in the preprint and p. 11 in the article.

Lacoin opens the edges of a sampled path in oriented percolation. He credits Birkner’s polymer argument. This comparison concerns the change of law only.

**Earlier polymer argument** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=3)

Lemma 1, p. 24

Replace the weights along an independent walk by weights with the size-biased law. Birkner identifies the resulting partition function in distribution. The entropy comparison requires a further argument.

**Earlier special case** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text

(1.9), p. 707, Theorem 2.3(a), p. 709, and §4.2, pp. 715–716

For the simple symmetric walk the step entropy is the logarithm of twice the dimension. Equation (1.9) includes equality for strong disorder. Theorem 2.3(a) uses a strict inequality and all real exponential moments to give exponential decay by a fractional moment argument. The library conclusion is strong disorder under more general hypotheses. The change of measure is a separate argument.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Viveros · Comets · Lacoin**. Entropy, size bias and strong disorder. Viveros, Theorem 1.2, (13), p. 493, and Lemma 3.1, p. 499 · math/0603390v1, Proposition 5.1 (5.24) and proof, pp. 14–16 · Lacoin, journal, Propositions 4.1–4.2, pp. 11–12. Comparison from the recorded source review. Viveros uses the full step law in (13) and (65), including negative jumps and holding steps. Comets proves negative normalized free energy under the strict entropy inequality in the stable domain of attraction with all exponential moments. The library obtains strong disorder using relative entropy at the chosen parameter. The relative entropy may be infinite. The published size-biased criterion assumes an almost sure limit, which the polymer martingale has.

- Roberto Viveros · [Directed polymer for very heavy tailed random walks](https://doi.org/10.1214/22-aap1821) · [The Annals of Applied Probability 33(1) (2023), 490–506](https://doi.org/10.1214/22-aap1821) · [arXiv 2003.14280v1](https://arxiv.org/pdf/2003.14280v1) · [Passage](https://doi.org/10.1214/22-aap1821)

- Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1) · [Passage](https://arxiv.org/pdf/math/0603390v1#page=14)

- Hubert Lacoin · [Existence of an intermediate phase for oriented percolation](https://doi.org/10.1214/ejp.v17-1761) · [Electronic Journal of Probability 17 (2012), paper 41, 1–17](https://doi.org/10.1214/ejp.v17-1761) · [arXiv 1201.4552v3](https://arxiv.org/pdf/1201.4552v3) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1761/1761-10188-1-PB.pdf) · [Passage](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1761/1761-10188-1-PB.pdf#page=11)

## Proof idea

Choose a positive growth rate smaller than the entropy gap. Realize the size-biased law by tilting the disorder along a reference walk. Apply the strong law to the log step probabilities and a suitable integrable lower bound on the log weights. With probability tending to one, the contribution of this one path grows at least exponentially at the chosen rate. The normalized partition function therefore exceeds every fixed positive level with probability tending to one under size bias. This implies strong disorder.

## Lean implementation

The library uses its size-biased environment law and a spine coupling. The entropy definition uses Mathlib’s negative x log x function.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/phases-more.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.json)
