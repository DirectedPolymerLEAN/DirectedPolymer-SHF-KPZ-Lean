# Checking a contribution to Directed Polymer, SHF and KPZ

Use this folder to check a short suggestion or compare a proposed change with a numbered edition. A report about a typo can be one paragraph. The form is optional. Please do not include private arguments, local file paths, correspondence or material you lack permission to share.

You need Python 3.9 or later with its standard library. The commands work offline and do not invoke Lean, Lake, Git or a browser. Use the tools from a trusted edition, outside the copy you are checking. Keep check.py and check_reader_guide.py together. Use a checker for this edition. It checks the complete library title in the register, bibliography and result records. Start in this folder.

## Suggest a search phrase or correction

The [example](search-example.json) suggests a search phrase for Theorem 4.1. Try the first command without downloading any library files. The next two check how the tools handle valid and invalid forms, dependency paths and example commands.

~~~sh
python3 -IB check.py form search-example.json
python3 -IB test_forms.py
python3 -IB test_paths.py
~~~

Copy the example to a new file and use your edition and result number. Keep the number inside quotation marks. For instance, "4.10" and "4.1" identify different theorems. For a correction, change the kind to "correction" and replace the phrase field with proposed_change. Explain what the reader would misunderstand and why your wording helps.

~~~json
{
  "kind": "correction",
  "edition": "0.1.0",
  "number": "4.1",
  "proposed_change": "Identify the two starting parameters in the summary.",
  "reason": "I would like to see which parameters stay fixed when the duration varies."
}
~~~

This is an illustration of the format. It makes no claim that the current entry contains an error. A suggested search phrase may already have been incorporated in your edition.

To check the edition and number against an unpacked library, substitute its directory below. If a filename is missing, supply the path to your copy of the JSON form. Relative paths start from the directory where you run the command.

~~~sh
python3 -IB check.py form my-suggestion.json --library /path/to/library
~~~

An exact duplicate search phrase for the same result stops the check. A change of capitalization, spacing or Unicode spelling can produce a warning. Try both phrases in the website search. The warning is advisory because the website also handles mathematical notation and synonyms.

## Propose a theorem or definition

For an initial suggestion, describe the statement or construction, a use case and the relevant literature. You can ask for help preparing the formalization. For a complete technical proposal, copy [the template](result-template.json), fill in all applicable information and run the form command. The empty template deliberately fails until completed. Leave the number to the maintainers.

### Worked example

[The completed form](result-example.json) illustrates a request for a separate Lean name for the last conclusion of Theorem 4.1. It is an exercise. The proposed name has no associated implementation. The existing theorem already supplies the equivalence, as the example on its page shows.

For a fixed starting time and site, take the second moment of the normalized partition function with free endpoint at each duration. These moments are bounded uniformly over durations if and only if σ(β)² G < 1. Here σ(β)² is the variance of a normalized site weight. The collision Green function G excludes the initial meeting. The form gives the hypotheses and the convention when a factor is infinite.

The form distinguishes what the contributor read in Theorem 4.1 from what the guide reports about Song and Zhou. It records the proof method separately from the software credit and explicitly leaves the Lean application and permission review outstanding. Use the first command with the tools alone. Use the second with the edition in the form.

~~~sh
python3 -IB check.py form result-example.json
python3 -IB check.py form result-example.json --library /path/to/library
~~~

### What to include

- Give the hypotheses, notation, parameter ranges and an example. In a limit or bound, distinguish what varies, what stays fixed and where the conclusion is uniform. Explain a boundary case. For a definition, describe its type, meaning and intended use.
- Identify the original result and the edition you read. Give a precise locator and explain what that passage establishes. Prefer the published citation when available. If you only checked a preprint, give its version and its own numbering. Identify indirect evidence, doubts and corrections. Compare the assumptions and conclusions separately. Explain any additional argument behind a stronger result.
- Distinguish the source of the mathematics, the proof method and the software implementation. Document earlier implementations, conversions, versions, adaptations, credit, notices and permission questions. If a field is inapplicable, explain why. Discuss unresolved rights privately before sharing material. A scholarly question requires an answer from a reviewer.
- Give the fully qualified Lean name, import and a small application. Include the actual declaration and supporting files separately when appropriate. State what you checked and what remains to be verified. Identify affected consumers and any changes to dependencies, notation, instances or simplification rules.

Use a qualified declaration name such as `DirectedPolymer.LatticeSite` in the lean_name field. In the import field give just the module name. Both `DirectedPolymer` and `DirectedPolymer.SharpSecondMoments` are valid module names. A particular declaration may need a more specific import.

Without a library the checker can inspect only the form. With a library it flags names already in the numbered index and names found in recorded dependency and shared proof paths, including some internal helpers. A name missing from both lists may still be taken. Ask a technical maintainer to check name availability in Lean and compile an actual application through the advertised import.

If an attribution or permission question is sensitive, keep the details out of a public submission. Use a verified private contact provided by the maintainers. If none is available, keep the material private until a channel is confirmed.

## Compare unpacked copies

Use a clean copy of the accepted library as the first directory and a separate proposed copy as the second. Both must contain the Lean sources, dependency files, checks/sources.json, checks/imports.json, checks/reader.json and the numbered guide in docs/guide. The format requires a register, result pages, source records, comparisons, citations and dependency maps. Earlier unnumbered guides cannot be checked this way. Put the proposal and any file list outside both directories.

~~~sh
python3 -IB check.py inspect /path/to/library
python3 -IB check.py compare /path/to/library /path/to/proposed
python3 -IB check.py compare /path/to/library /path/to/proposed --files changed.json
~~~

The optional file list is a JSON array of paths relative to the project root, for example ["README.md"]. Include added and deleted files and both sides of a rename. The comparison reads both trees and checks the list in both directions. Top-level .git and .lake directories are excluded. Other links and special files are refused. The checker is intended for unpacked local copies. Inspect untrusted material in isolation.

| Exit | Meaning | Next step |
| --- | --- | --- |
| 0 | The requested structural check completed, or the compared file trees agree. | Retain the scope of the check when reporting the result. |
| 1 | A required input is missing or inconsistent, or the change needs separate authorization. | Resolve the stated issue. If source files differ from the recorded inventory, ask a technical maintainer to review the changes. Preserve the original records. |
| 2 | A completed comparison found differences that require review. | Explain the changes. Include affected entries, exact evidence and remaining questions. |
| 64 | The command could not start because an argument was missing or incorrect. | Run `python3 -IB check.py --help` or add `--help` after the command name, then retry. |

The checker compares the registered sources, declarations as text, reported axiom sets, advertised imports, guide records, stable citations, bibliography, machine-readable search metadata and dependency paths. It identifies changes to outstanding source questions individually. Checks for local addresses cover only a few familiar patterns. Review confidentiality separately.

Each dependency path occurs in two maps. For instance, Theorem 4.1 lists Abbreviation 1.5 among its dependencies, and the map for 1.5 lists 4.1 among its users. The checker compares every name and whether each step is recorded in the type, the body or both. It also compares alternative paths and both paths to a shared proof. On a disagreement, inspect the two numbered maps and regenerate them from the checked Lean records. Matching copies can share an error.

An authorized maintainer still needs to assess mathematical correctness and credit, check permissions, reproduce the generated files, run the actual browser and search checks, and verify every relevant formalization and downstream application. A change to a supporting proof can affect a theorem whose statement has stayed fixed. Preserve the old number and page if a different mathematical claim is introduced under a new identity. No local command accepts a contribution or authorizes publication.
