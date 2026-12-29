# Directed Polymer, SHF and KPZ

**Founder and initial software author — Rongfeng Sun.**

Rongfeng Sun initiated the library, selected the results and mathematical conventions, reviewed the proposed formulations and directed the development and verification of the Lean code. The library began with applications to the joint work of Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang on full-path overlap.

## Mathematical and software contributions

Credit for the mathematics belongs to the authors of the cited results. When using a result, cite the original source. When relying on this implementation, cite the [library version](CITATION.cff) and numbered result. Include the Lean name for the formal proof.

The library draws on earlier Lean work in the Path Overlap project. It uses Lean and Mathlib, and includes adaptations from Google DeepMind’s formal-papers and Scott Armstrong’s Critical2DKPZ formalization. The invariance principle uses adaptations of the ATLAS development by Meta Platforms, Inc. and affiliates, credited upstream to AutoformBot. Keep the [full licence and prefatory statement](docs/verification/donsker-v1/ATLAS-LICENSE) with these files. The [notice index](docs/NOTICES.md) identifies the retained texts. See [source notes and notices](docs/SOURCES.md) for the affected components, inherited work, mathematical references, adaptations and requested citations. Please retain the component credits and notices.

Scott Armstrong’s workflow informed the separation of statement review, approval, proof development and verification. OpenAI research and coding assistants contributed mathematical ideas, Lean statements and proofs, testing, documentation and separate automated reviews. Those reviews are distinct from independent human peer review.

## Stewardship

The founding credit records how the library began. Later releases should credit their contributors and identify current maintainers separately. Future updates depend on the availability of willing maintainers.

The companion repository is named `Full-Path-Overlap-Lean`. Historical source comments mentioning `Path-Overlap-Lean` identify the original project in which some proofs were developed. The library builds independently.
