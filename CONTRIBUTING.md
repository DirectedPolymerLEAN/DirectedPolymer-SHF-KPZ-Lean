# Contributing to Directed Polymer, SHF and KPZ

You can suggest a correction or an additional search phrase without installing Lean. Give the version, the result number or page, the wording that causes difficulty and your proposed change. For example, use “Theorem 4.1” rather than a screenshot alone. Keep 4.1 and 4.10 distinct.

## Proposing a theorem or definition

1. Explain the mathematical question and a use for the result. State the hypotheses, the conclusion and which parameters can vary. For convergence, specify the mode and the topology where appropriate.
2. Search the [guide](docs/guide/INDEX.md), Lean and Mathlib for related results. Give the original source, the edition you checked and the precise location. Explain any difference in assumptions or conclusion. Identify indirect references and unresolved questions.
3. Distinguish the source of the mathematics, the proof method and the source of any implementation you reuse. Include revisions, adaptations, acknowledgements, applicable notices and any relevant AI assistance. Keep unpublished work, correspondence and material without permission to share out of public submissions.
4. If you include Lean code, give a small example using the recommended import. Identify the toolchain and dependencies you used. Describe what compiled, what axioms you checked and which mathematical claims remain to be reviewed. Leave existing statements, numbers, names and citations stable. Ask the maintainers about substantive changes before replacing any existing result.

For a worked example see the [contribution form for Theorem 4.1](contributing/result-example.json). The proposed extra name is illustrative. The current theorem already proves that conclusion. The [contributor instructions](contributing/README.md) include an optional form, offline checks and directions for maintainers. Use trusted tools outside the copy you are examining.

## Integration review

A maintainer should verify the source comparison, mathematical meaning, proof, implementation credit and permissions. Check effects on existing users, examples, dependency maps, search, citations and accessibility. Use the [reader checks](docs/CHECKS.md) alongside Lean verification. A contribution form alone cannot establish mathematical correctness or permission to distribute the work.
