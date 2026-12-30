# Theorem 3.8 · Weak disorder at zero inverse temperature

[Numbered index](../numbers.html#n3.8) · [DP, Theorem 3.8]

Reader’s guide · Martingales and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.CriticalInverseTemperature
#check DirectedPolymer.weakDisorder_zero
```

[Dependency map](../maps/DirectedPolymer.weakDisorder_zero.html) · [Text](../maps/DirectedPolymer.weakDisorder_zero.md) · [Data](../maps/DirectedPolymer.weakDisorder_zero.json)

## Mathematical statement

**Assumptions**

Fix arbitrary step and disorder laws and any field on a probability space.

At β = 0 every normalized site weight equals one, so weak disorder holds for every walk and starting site. This statement allows an arbitrary disorder field, even without independence or identical distributions.

## Comparison with the literature

**Deduction**

At inverse temperature zero every normalized site weight equals one.

[Compare by topic](../comparisons.html#n3.8)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- Weak disorder means an almost surely positive finite limit from time zero at the indicated site. Strong disorder means the limit is zero almost surely.

## Scope

- At zero the normalized weights are identically one. No separate law or measurability assumption on the coordinates is needed.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.CriticalInverseTemperature.B2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.CriticalInverseTemperature
```

## Specialize weak disorder to zero inverse temperature

Here the field can be arbitrary. There is no need to provide an independence proof.

```lean
import DirectedPolymer.CriticalInverseTemperature

open MeasureTheory DirectedPolymer

example {d : ℕ+} {Ω : Type} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ) :
    ∀ x, WeakDisorder p ν 0 (by simp) P ω x := by
  exact weakDisorder_zero p ν P ω
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem weakDisorder_zero : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (x : LatticeSite d),
  WeakDisorder p ν 0 (by simp) P ω x
)
```

## Related results

- [Theorem 5.31 · Free energy at inverse temperature zero](../results/DirectedPolymer.normalizedFreeEnergy_zero.md) · Free energy and critical points
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · Martingales and disorder phases
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · Martingales and disorder phases
- [Theorem 5.2 · Zero normalized free energy up to the critical point](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · Free energy and critical points
- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · Free energy and critical points
- [Theorem 3.7 · Reduction of both disorder phases to the origin in the product environment](../results/DirectedPolymer.disorderPhases_iff_canonical.md) · Martingales and disorder phases
- [Theorem 3.9 · Weak disorder at lower inverse temperatures](../results/DirectedPolymer.weakDisorder_of_inverseTemperature_le.md) · Martingales and disorder phases

## Cite this result

[DP, Theorem 3.8] · `\cite[Theorem~3.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 3.8 in the bibliography](../bibliography.html?q=3.8)

- [Francis Comets, Nobuo Yoshida · Theorem 1.1 (CY06)](../bibliography.html#thm-1-1)
- [Francis Comets, Nobuo Yoshida · Theorem 3.2 (CY06)](../bibliography.html#thm-3-2)
- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)

Passing to the product environment uses equality of field laws. At zero inverse temperature the normalized weights equal one identically. These elementary reductions precede the phase comparison.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

Theorem 3.2, pp. 1753–1754, Lemma 3.3, p. 1754, and the argument on p. 1755

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

The product of the weights is one on every path and the reference law has total mass one.

## Lean implementation

Earlier companion arguments on one crossing and finite products informed the monotonicity proof.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/phases.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weakDisorder_zero.json)
