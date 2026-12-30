# Theorem 5.31 · Free energy at inverse temperature zero

[Numbered index](../numbers.html#n5.31) · [DP, Theorem 5.31]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.normalizedFreeEnergy_zero
```

[Dependency map](../maps/DirectedPolymer.normalizedFreeEnergy_zero.html) · [Text](../maps/DirectedPolymer.normalizedFreeEnergy_zero.md) · [Data](../maps/DirectedPolymer.normalizedFreeEnergy_zero.json)

## Mathematical statement

**Assumptions**

Take a fixed step law and integrable disorder. Use real β in the domain of finite exponential moments. For monotonicity both inverse temperatures are nonnegative.

For every increment law and integrable disorder law the normalized free energy at inverse temperature zero is zero.

## Comparison with the literature

**Deduction**

Translation and the normalization reduce these claims to the common law of the field and the value of the weights at zero.

[Compare by topic](../comparisons.html#n5.31)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- Use the characterization alongside the definition. The random logarithm requires an additional opposite exponential moment for the stated convergence theorem.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FreeEnergyLimits.Zero

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergy.Limits
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFreeEnergy_zero : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν),
  normalizedFreeEnergy p ν 0
    (by simpa only [zero_mul, Real.exp_zero] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) ν)) hAbs = 0
)
```

## Related results

- [Theorem 3.8 · Weak disorder at zero inverse temperature](../results/DirectedPolymer.weakDisorder_zero.md) · Martingales and disorder phases
- [Definition 5.20 · Normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy.md) · Free energy and critical points
- [Theorem 5.25 · Common limit of the expected logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_limit.md) · Free energy and critical points
- [Theorem 5.39 · Continuity and uniform convergence of free energies](../results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md) · Free energy and critical points
- [Theorem 5.30 · Almost sure and mean convergence to normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md) · Free energy and critical points
- [Theorem 5.32 · Monotonicity of normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.31] · `\cite[Theorem~5.31]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.31 in the bibliography](../bibliography.html?q=5.31)

- [Erik Bates · §1.1, p. 3, and proof of Proposition 2.4, p. 12 (Bat18)](../bibliography.html#Bat18-sj)
- [Francis Comets, Nobuo Yoshida · Equation (3.8) and Theorem 3.2(b) (CY06)](../bibliography.html#r-energy)

Compare the free energy and monotonicity statements of Bates and of Comets and Yoshida. Subtracting the one-site log moment changes the free energy. The step law, the sign of the parameter and the integrability assumptions are specified in each statement.

**Value at zero** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §1.1, p. 3, and proof of Proposition 2.4, p. 12 · arXiv 1708.03713v4 · §1.1, p. 2, and proof of Proposition 2.4, p. 10 · Proposition 2.4 is on p. 11 in print. The argument begins on p. 10 of the preprint.

At inverse temperature zero the normalized partition function is one. The formula also supplies the zero value used to start the comparison in the proof.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

Check the simple symmetric reference law and the moment assumptions before transferring a result.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

## Proof idea

At inverse temperature zero the log moment generating function is zero. The lower and upper bounds on the normalized free energy then coincide at zero.

## Lean implementation

The library uses earlier concentration arguments adapted from Google DeepMind’s formal-papers project and its own work on countable endpoint sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFreeEnergy_zero.json)
