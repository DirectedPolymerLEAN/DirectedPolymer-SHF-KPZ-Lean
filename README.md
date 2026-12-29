# Directed Polymer, SHF and KPZ

*A mathematical library formalized in Lean*

[Getting started](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/getting-started.html) · [Browse the 19 topics](docs/guide/INDEX.md) · [Numbered results and Lean sources](docs/INDEX.md) · [Guide for AI assistants](docs/guide/AGENT-GUIDE.md)

The library helps researchers find a mathematical result, check its assumptions and reuse its Lean proof. This edition covers directed polymers in random environments. It includes 423 theorems, 93 definitions and two abbreviations. Results on the stochastic heat flow (SHF) and the Kardar–Parisi–Zhang (KPZ) equation are planned for later editions.

## Find a result

Open the [reader’s guide](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/) or browse the [text index](docs/guide/INDEX.md). To read offline, extract the [guide for version 0.1.0](https://github.com/DirectedPolymerLEAN/DirectedPolymer-SHF-KPZ-Lean/releases/download/v0.1.0/directedpolymer-shf-kpz-guide-v0.1.0.zip) and open `index.html` in the extracted folder. Search by mathematical phrase, number or Lean name. For example, [Theorem 4.1](docs/guide/results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) gives the sharp second-moment criterion. The starting time and site are fixed. The bound is uniform over all durations.

Read the assumptions and the [comparison with the literature](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/comparisons.html#n4.1). The [dependency map](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/maps/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.html) shows how the result is proved and where it is used. To use the result in Lean, the import on the page suffices. There is no need to copy its proof or import every result in the diagram.

## Use the library

For version 0.1.0, clone the tagged release and enter its directory.

~~~sh
git clone --branch v0.1.0 --single-branch https://github.com/DirectedPolymerLEAN/DirectedPolymer-SHF-KPZ-Lean.git
cd DirectedPolymer-SHF-KPZ-Lean
~~~

Use the version of Lean specified in [lean-toolchain](lean-toolchain) and the dependencies fixed in the [Lake manifest](lake-manifest.json). This edition uses Lean 4.35.0. Install the specified toolchain. From the library root, run the following command with access to the pinned packages.

~~~sh
lake --no-cache build
~~~

In a Lean file in the project, try

~~~lean
module
import DirectedPolymer.SharpSecondMoments

#check DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion
~~~

The first command in the file selects Lean’s module system. The last asks Lean to display the theorem’s type. Compare it with the hypotheses you can prove in your application.

For a separate project, use the same toolchain and Mathlib revision. In `lakefile.toml`, add the following dependency. Check that the version tag resolves to the commit recorded for the release.

~~~toml
[[require]]
name = "directed_polymer"
git = "https://github.com/DirectedPolymerLEAN/DirectedPolymer-SHF-KPZ-Lean.git"
rev = "v0.1.0"
~~~

The release tag selects the version. Keep the resolved commit in your Lake manifest. The root import `DirectedPolymer` alone gives access to 12 of the 518 indexed names. Use the recommended import for each result. Implementation details outside the index can change.

See the [checking instructions](docs/CHECKS.md) and the [Full Path Overlap companion](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/v1.0.0/README.md) for an application.

## Cite the result

*Directed Polymer, SHF and KPZ*, version 0.1.0 (DOI `10.5281/zenodo.25719403`).

Cite the mathematical sources and state which version of the result you use. When referring to the formalization, cite *Directed Polymer, SHF and KPZ* with its version and include the numbered reference, for example [DP, Theorem 4.1]. Give the exact Lean name when it helps identify a step in a proof.

[Software citation](CITATION.cff) · [BibTeX](docs/guide/citations/library.bib) · [Credits](CREDITS.md) · [Proof sources](docs/SOURCES.md) · [Upstream notices](docs/NOTICES.md)

Retain the [complete ATLAS text](docs/verification/donsker-v1/ATLAS-LICENSE), including the opening statement about uses involving machine learning models.

## Contribute

See [how to contribute](CONTRIBUTING.md) for corrections and proposed results. The [contributor instructions](contributing/README.md) and [completed example for Theorem 4.1](contributing/result-example.json) show how to describe a change and its sources. An AI assistant can use the [structured catalogue](docs/guide/catalogue.json) and the [guide for AI assistants](docs/guide/AGENT-GUIDE.md).


[Licensing and credits](LICENSING.md)
