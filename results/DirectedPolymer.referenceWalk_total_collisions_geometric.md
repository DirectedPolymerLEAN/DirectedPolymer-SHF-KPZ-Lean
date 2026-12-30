# Theorem 1.48 · Distribution of the total number of meetings

[Numbered index](../numbers.html#n1.48) · [DP, Theorem 1.48]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalk_total_collisions_geometric
```

[Dependency map](../maps/DirectedPolymer.referenceWalk_total_collisions_geometric.html) · [Text](../maps/DirectedPolymer.referenceWalk_total_collisions_geometric.md) · [Data](../maps/DirectedPolymer.referenceWalk_total_collisions_geometric.json)

## Mathematical statement

**Assumptions**

Both walks start at the origin. Write π(p) for the probability of another meeting at a strictly positive time.

For two independent sequences of independent steps of law p, the total count is measurable. For every integer k ≥ 0 the probability of at least k meetings is π(p)ᵏ. If π(p) < 1 the count has the geometric law on the nonnegative integers with probability (1 − π(p))π(p)ᵏ at k. If π(p) = 1 the count is infinite almost surely.

## Comparison with the literature

**Choice of convention**

The geometric law counts meetings after time zero. Comets and Liu include the initial meeting, which shifts the count by one.

[Compare by topic](../comparisons.html#n1.48)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- Meetings concern the two walks at the same time. A further meeting excludes the start.

## Scope

- When π(p) = 1 the total count is infinite almost surely. The definition of G excludes the initial meeting.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PolymerAndWalkIdentities.C6

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalk_total_collisions_geometric : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  let P : Measure (ℕ → LatticeSite d) := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  let L := fun z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d) =>
    ⨆ n : ℕ, (pathCollisionLocalTime n (fun i => z.1 i.val) (fun i => z.2 i.val) : ℝ≥0∞)
  Measurable L ∧
  (∀ k : ℕ, P.prod P {z | (k : ℝ≥0∞) ≤ L z} = referenceWalkMeetingProbability p ^ k ∧
    P.prod P {z | L z = (k : ℝ≥0∞)} =
      referenceWalkMeetingProbability p ^ k * (1 - referenceWalkMeetingProbability p)) ∧
  P.prod P {z | L z = ∞} = if referenceWalkMeetingProbability p = 1 then 1 else 0
)
```

## Related results

- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · Paths and partition functions
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · Second moments and convergence
- [Theorem 4.12 · Exact limit of the collision generating function](../results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md) · Second moments and convergence
- [Theorem 1.47 · Limiting tail probabilities for the number of meetings](../results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md) · Paths and partition functions
- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.48] · `\cite[Theorem~1.48]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.48 in the bibliography](../bibliography.html?q=1.48)

- [Matthias Birkner · Proposition 1 and following paragraph, p. 23, and (4)–(5) (Bir04)](../bibliography.html#Bir04-sa)
- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (8) and (10), pp. 314–315 (CL17)](../bibliography.html#CL17-sa)

The geometric series comes from successive returns to the common site of the difference walk. Comets and Liu count the meeting at the initial time. Birkner’s conditional comparison has a different conditioning law.

**Comparison** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=2)

Proposition 1 and following paragraph, p. 23, and (4)–(5)

The conditional criterion and the ordinary second-moment criterion have different hypotheses.

**Simple walk comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (8) and (10), pp. 314–315 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

For simple symmetric walk in dimension at least three the difference of two independent walks has the law of one walk at even times. The initial meeting is certain. Subtract it to count only positive-time meetings. For general increments use the difference walk.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**M. Birkner**. A condition for weak disorder for directed polymers in random environment. Electronic Communications in Probability 9 (2004), 22–25 · p. 23, discussion following Proposition 1 and p. 24, Lemma 1 · DOI 10.1214/ECP.v9-1104. Comparison with the journal article. For a transient difference walk, the paragraph after Proposition 1 gives the ordinary second-moment criterion in terms of positive-time meetings. Proposition 1 itself conditions on one of the two walks and gives a sufficient condition for weak disorder. Birkner uses a translation-invariant irreducible walk and assumes all real exponential moments of the disorder are finite. If the normalized weight is constant, the second moment is one even for a recurrent difference walk. Lemma 1 constructs the size-biased partition function in distribution by replacing weights along one reference path. Statements about the joint law of the path and the entire field require further arguments.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is our Wₙ times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

For each fixed count, the event of reaching it is the increasing union of the corresponding events over finite horizons. Pass to the limit in their probabilities. Consecutive tails give the finite masses and the limit of the tails gives the mass at infinity.

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalk_total_collisions_geometric.json)
