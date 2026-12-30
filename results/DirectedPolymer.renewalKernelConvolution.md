# Definition 9.4 · Convolution with a prescribed number of gaps

[Numbered index](../numbers.html#n9.4) · [DP, Definition 9.4]

Reader’s guide · Renewal equations and second moments · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.Renewal
#check DirectedPolymer.renewalKernelConvolution
```

[Dependency map](../maps/DirectedPolymer.renewalKernelConvolution.html) · [Text](../maps/DirectedPolymer.renewalKernelConvolution.md) · [Data](../maps/DirectedPolymer.renewalKernelConvolution.json)

## Mathematical statement

**Assumptions**

A kernel gives a real weight for each starting time and positive integer gap. Fix m ≤ n and the number of gaps k.

Sum products of gap weights over paths from m to n with a fixed number of strictly positive gaps. With no gaps the weight is one precisely when m = n.

## Setting and notation

- A positive gap r takes the starting time m to m + r. Homogeneous weights depend only on r. Renewal mass includes the empty sequence at zero elapsed time.

## Scope

- An exponential tilt before normalization multiplies individual factors. The kernel may depend on the starting time.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Renewal.KernelConvolution

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Renewal
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
@[expose] noncomputable def renewalKernelConvolution
    (K : ℕ → ℕ+ → ℝ) : ℕ → (m n : ℕ) → m ≤ n → ℝ
  | 0, m, n, _ => if m = n then 1 else 0
  | k + 1, m, n, hmn =>
      ∑ j : Fin (n - m),
        K m ⟨j.val + 1, Nat.succ_pos j.val⟩ *
          renewalKernelConvolution K k (m + (j.val + 1)) n (by omega)
```

## Related results

- [Definition 9.1 · Renewal mass between two times](../results/DirectedPolymer.renewalMassFunction.md) · Renewal equations and second moments
- [Definition 9.6 · Normalization of exponentially tilted gap weights](../results/DirectedPolymer.exponentiallyTiltedRenewalKernel.md) · Renewal equations and second moments
- [Theorem 9.27 · Renewal equation at the last gap](../results/DirectedPolymer.renewalMassFunction_eq_sum_last_gap.md) · Renewal equations and second moments
- [Theorem 9.5 · Effect of exponential tilting on convolution](../results/DirectedPolymer.renewalKernelConvolution_exp_tilt.md) · Renewal equations and second moments

## Cite this result

[DP, Definition 9.4] · `\cite[Definition~9.4]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 9.4 in the bibliography](../bibliography.html?q=9.4)

- [Matthias Birkner, Rongfeng Sun · (4.8)–(4.9), p. 429, and Proposition A.1, p. 440 (BS10)](../bibliography.html#BS10-sc)
- [S. P. Lalley · §1 and §4.1, equation (13), PDF pp. 1 and 6 (Lal)](../bibliography.html#Lal-sa)

Lalley discusses the ordinary renewal equation. Here the gap weights can have total mass below one and can be tilted. The term at zero is separated from positive gaps when summing the renewal mass.

**Convention** · S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf)

§1 and §4.1, equation (13), PDF pp. 1 and 6

The starting comparison uses an ordinary renewal law. A kernel of total mass below one requires a separate bound.

**Convention** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

(4.8)–(4.9), p. 429, and Proposition A.1, p. 440

The paper uses a renewal estimate in a pinning model. The present convolution or mass identity uses its own gap weights and includes the empty sequence at the starting time.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**S. P. Lalley**. Renewal Theory. University of Chicago notes · §1 and §4.1, equation (13), PDF pp. 1 and 6. Passage checked. The scalar renewal equation convolves a forcing term and a homogeneous interarrival law on positive gaps. Compare the first-gap decomposition. The library also admits dependence on the starting time, defective kernels, comparison inequalities and an explicit finite partial-sum bound. These require additional arguments.

- S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [Passage](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf#page=6)

**M. Birkner and R. Sun**. Annealed vs Quenched Critical Points for a Random Walk Pinning Model. Journal, (4.8)–(4.9), p. 429, (4.14), p. 430, (4.16)–(4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441. Passage checked. Birkner and Sun use a change of law in (4.14). Formula (4.17) counts positive renewal times. Proposition A.1 counts the renewal at zero too. For penalty a this multiplies the transform by exp(−a). That factor tends to one for the decreasing penalties in the proposition. The library also gives explicit finite-time bounds. The paper assumes mass asymptotic to a constant times r⁻². The library also handles a quadratic upper bound. The continuous version is outside this comparison.

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

## Lean implementation

Several convolution and tilt arguments adapt Google DeepMind’s formal-papers project. The source notes distinguish adaptations from later uses.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/renewals.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.renewalKernelConvolution.json)
