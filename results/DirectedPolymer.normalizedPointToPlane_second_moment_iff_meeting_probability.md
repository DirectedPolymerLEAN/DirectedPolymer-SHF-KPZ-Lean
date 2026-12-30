# Theorem 1.50 · Second-moment criterion via the meeting probability

[Numbered index](../numbers.html#n1.50) · [DP, Theorem 1.50]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.json)

## Mathematical statement

**Assumptions**

Take the independent field with common law ν and a finite exponential moment at β. Use the same starting time and site for all durations. Write π(p) for the probability that two independent walks with step law p, both starting at the origin, meet again at a strictly positive time.

Write σ(β)² for the variance of a normalized site weight, allowing infinity. For a fixed starting time and site the second moments of the normalized partition function are bounded over all durations exactly when σ(β)² = 0 or (1 + σ(β)²)π(p) < 1. Zero variance gives a constant normalized partition function even in the recurrent case. Infinite variance precludes the bound.

## Comparison with the literature

**Weaker assumptions · Different setting**

Birkner assumes all exponential moments. Here constant normalized weights are handled even when a further meeting is certain, and infinite variance is allowed in the criterion.

[Birkner (2004) · paragraph after Proposition 1, p. 23](https://doi.org/10.1214/ecp.v9-1104)

Birkner assumes all exponential moments and an irreducible walk. Here the variance of a normalized weight may be infinite. If it vanishes, even a recurrent difference walk gives bounded second moments. Otherwise the strict inequality is decisive.

**Outstanding reference question**

- Birkner gives the usual strict inequality. Historical priority for its first formulation is unverified.

[Compare by topic](../comparisons.html#n1.50)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- For two independent copies of the reference walk, rⱼ is the probability of a meeting at time j. G sums rⱼ over j ≥ 1 and excludes time zero. The variance of Y is σ(β)².

## Scope

- Keep zero variance separate when π(p) = 1. Otherwise an algebraic cancellation at the recurrent endpoint can give the wrong criterion.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PolymerAndWalkIdentities.C8

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_second_moment_iff_meeting_probability : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x) ^ 2 ∂P
  let V := normalizedDisorderWeightVariance ν β hExp
  (⨆ n : ℕ, M n) < ∞ ↔ V = 0 ∨ (1 + V) * referenceWalkMeetingProbability p < 1
)
```

## Related results

- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence
- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · Paths and partition functions
- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · Paths and partition functions
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · Second moments and convergence
- [Theorem 1.51 · Second-moment criterion via exponential moments](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.50] · `\cite[Theorem~1.50]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For the criterion that also covers constant normalized weights and recurrent walks, see [DP, Theorem 1.50]. Compare the return criterion in Birkner (2004, paragraph after Proposition 1, p. 23).

~~~tex
For the criterion that also covers constant normalized weights and recurrent walks, see~\cite[Theorem~1.50]{DirectedPolymer010}. Compare the return criterion in Birkner~\cite[paragraph after Proposition 1, p. 23]{Birkner2004}.
~~~

[Paper and library BibTeX](../citations/theorem-1.50.bib)

## Mathematical sources

[Find Theorem 1.50 in the bibliography](../bibliography.html?q=1.50)

- [Matthias Birkner · Model and (1)–(2), p. 22, and the paragraph following Proposition 1, p. 23 (Bir04)](../bibliography.html#Bir04-sb)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · (1.7)–(1.8) and the following discussion, p. 707 (CSY03)](../bibliography.html#CSY03-sb)
- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, and the discussion immediately after (4) (JL26a)](../bibliography.html#JL26a-sa)
- [Yakov G. Sinai · Definition of the meeting sum, p. 174, (1) and Theorem 1, p. 175, and proof, p. 176 (Sin95)](../bibliography.html#Sin95-sa)

Birkner states the ordinary return-probability criterion after Proposition 1. Sinai gives the geometric series for simple walk. Neither comparison assigns historical priority. Here a constant normalized weight also works when another meeting is certain.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(4), pp. 89–91, and the discussion immediately after (4)

The threshold is a supremum defined with a non-strict inequality. The fixed-parameter calculation uses a strict inequality, except that a constant normalized weight always has bounded second moments. The library allows restricted exponential moment domains.

**Earlier argument** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf)

Definition of the meeting sum, p. 174, (1) and Theorem 1, p. 175, and proof, p. 176

Sinai uses two independent simple walks, sums over positive meeting times and obtains a convergent geometric series under a strict inequality. Converting the sum to the probability of another meeting gives the return formulation.

**Earlier criterion in terms of the return probability** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf)

Model and (1)–(2), p. 22, and the paragraph following Proposition 1, p. 23

Birkner counts meetings at positive times and gives a strict logarithmic criterion for bounded second moments. The walk is irreducible and translation invariant and the disorder has all exponential moments. The ordinary criterion after the proposition uses two independent walks. Proposition 1 itself conditions on one walk. Here constant weights are separated explicitly, including recurrent walks.

**Strict second-moment condition for simple symmetric walk** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (1.7)–(1.8) and the following discussion, p. 707 · author manuscript dated 24 July 2002 · (1.7)–(1.8) and the following discussion, p. 3 · The cited discussion is on p. 707 in the journal and p. 3 in the author manuscript.

For simple symmetric walk in dimension at least three with nonconstant disorder and all exponential moments, (1.8) and the following paragraph identify the strict second-moment condition. Their q is the probability of no positive return. The return probability 1 − q equals the probability of a further meeting of two independent walks started together. Pair successive steps of the simple walk and use the fact that returns occur only at even times. The authors cite Song and Zhou for sufficiency and discuss Bolthausen and Sinai.

**Source status** · Birkner gives the usual strict inequality. Historical priority for its first formulation is unverified.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is our Wₙ times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

**M. Birkner**. A condition for weak disorder for directed polymers in random environment. Electronic Communications in Probability 9 (2004), 22–25 · p. 23, discussion following Proposition 1 and p. 24, Lemma 1 · DOI 10.1214/ECP.v9-1104. Comparison with the journal article. For a transient difference walk, the paragraph after Proposition 1 gives the ordinary second-moment criterion in terms of positive-time meetings. Proposition 1 itself conditions on one of the two walks and gives a sufficient condition for weak disorder. Birkner uses a translation-invariant irreducible walk and assumes all real exponential moments of the disorder are finite. If the normalized weight is constant, the second moment is one even for a recurrent difference walk. Lemma 1 constructs the size-biased partition function in distribution by replacing weights along one reference path. Statements about the joint law of the path and the entire field require further arguments.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Start with the criterion in terms of the variance of one normalized weight and the expected number of positive-time meetings. Treat zero variance separately. Otherwise substitute the geometric sum for the meeting count, with divergence when a further meeting is certain.

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.json)
