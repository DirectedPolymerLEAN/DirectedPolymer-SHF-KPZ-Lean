# Theorem 5.33 · Limit of the unnormalized free energy

[Numbered index](../numbers.html#n5.33) · [DP, Theorem 5.33]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.original_expected_log_partition_function_tendsto
```

[Dependency map](../maps/DirectedPolymer.original_expected_log_partition_function_tendsto.html) · [Text](../maps/DirectedPolymer.original_expected_log_partition_function_tendsto.md) · [Data](../maps/DirectedPolymer.original_expected_log_partition_function_tendsto.json)

## Mathematical statement

**Assumptions**

Take a fixed step law and integrable disorder. Use real β in the domain of finite exponential moments. For monotonicity both inverse temperatures are nonnegative.

For integrable disorder at admissible β the logarithm of the original partition function is integrable at each starting site and positive duration. As the duration grows, its expectation per step tends to the normalized free energy plus the one-site logarithmic moment λ(β).

## Comparison with the literature

**Choice of convention · Manuscript comparison**

Keep the limiting free energy before normalization separate from the value after subtracting the one-site log moment.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n5.33)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- F(β) denotes normalized limiting free energy. The unnormalized limit includes λ(β). The phase threshold is β_(c) and the second-moment threshold is β₂.

## Scope

- Use the characterization alongside the definition. The random logarithm requires an additional opposite exponential moment for the stated convergence theorem.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FreeEnergyLimits.OriginalExpectedLimit

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FreeEnergy.Limits
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem original_expected_log_partition_function_tendsto : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hIndep : iIndepFun ω P),
  (∀ (x : LatticeSite d) (N : ℕ+),
    Integrable (fun η => Real.log ((pointToPlanePartitionFunction p
      (gibbsFactor β (fun j => ω j η)) 0 (N : ℕ)
      (Nat.zero_le (N : ℕ)) x).toReal)) P) ∧
  ∀ x : LatticeSite d,
    Tendsto
      (fun N : ℕ+ =>
        (∫ η, Real.log ((pointToPlanePartitionFunction p
          (gibbsFactor β (fun j => ω j η)) 0 (N : ℕ)
          (Nat.zero_le (N : ℕ)) x).toReal) ∂P) / (N : ℝ))
      atTop (nhds (normalizedFreeEnergy p ν β hExp hAbs + cgf id ν β))
)
```

## Related results

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · Paths and partition functions
- [Definition 5.20 · Normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy.md) · Free energy and critical points
- [Theorem 5.25 · Common limit of the expected logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_limit.md) · Free energy and critical points
- [Theorem 5.39 · Continuity and uniform convergence of free energies](../results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md) · Free energy and critical points
- [Theorem 5.32 · Monotonicity of normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.33] · `\cite[Theorem~5.33]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.33 in the bibliography](../bibliography.html?q=5.33)

- [Erik Bates · §2.1, (2.1), Lemma 2.2, (2.2), and proof, pp. 9–10 (Bat18)](../bibliography.html#Bat18-sh)
- [Francis Comets, Nobuo Yoshida · Equation (3.8) and the discussion below it (CY06)](../bibliography.html#limits)
- [Path Overlap submission · Equations (1.5) and (1.8)–(1.9), pp. 2–3 (MS)](../bibliography.html#ms-ref-5-33)

Compare the free energy and monotonicity statements of Bates and of Comets and Yoshida. Subtracting the one-site log moment changes the free energy. The step law, the sign of the parameter and the integrability assumptions are specified in each statement.

Li, Sun, Wei and Zhang, submission copy, Equations (1.5) and (1.8)–(1.9), pp. 2–3. Adding the annealed free energy recovers the limiting expected logarithm per step of the original partition function. This assertion concerns expectations.

**Expected free energy** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §2.1, (2.1), Lemma 2.2, (2.2), and proof, pp. 9–10 · arXiv 1708.03713v4 · §1.1, p. 2, and §2.1, (2.1), Lemma 2.2, (2.2) and proof, pp. 7–9 · Section 2.1 occupies pp. 9–10 in print and pp. 7–9 in the preprint.

The limit of the expected logarithm per step is its supremum. Bates uses exponential moments at both signs. The library assumes integrable disorder and the chosen exponential moment. It also handles shifts of the starting site and comparison between realizations.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

## Proof idea

Taking the logarithm changes the deterministic normalization into an additive term proportional to the duration. Restore that term, divide by the duration and apply convergence of the normalized expectations.

## Lean implementation

The library uses earlier concentration arguments adapted from Google DeepMind’s formal-papers project and its own work on countable endpoint sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.original_expected_log_partition_function_tendsto.json)
