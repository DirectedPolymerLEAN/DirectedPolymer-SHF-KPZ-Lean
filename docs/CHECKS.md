# Checking the library and companion

[Library](../README.md) · [Reader’s guide](guide/INDEX.md) · [Companion](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/v1.0.0/README.md)

Use Python 3.9 or later. Start in a clean copy of the project whose checker you are running. Before a reader check, build the pinned sources as described in that project’s README.

## Library

Run the following from the library root. The first command verifies the recorded inputs and prints the plan without running Lean. The next two check all 518 names after importing the recommended modules together. The last checks individual modules in separate Lean processes and takes longer.

~~~sh
python3 -B checks/verify_imports.py --check-inputs
python3 -B checks/verify_imports.py
python3 -B checks/verify_imports.py --module
python3 -B checks/verify_imports.py --module --each-import
~~~

There are 194 distinct imports and 1,051 [pairs of imports and declared names](../checks/imports.json). A result can be available through more than one import. The [reader inventory](../checks/reader.json) gives one recommendation for each declaration.

## Companion and joint checks

Run the companion checks from the companion root. Lake installs the library in `.lake/packages/directed_polymer`. Keep that Git checkout in place, with its own `.git` directory. Even if you check only the companion, the checker verifies the library location and the exact revision in the companion’s Lake manifest. A symbolic link to a checkout elsewhere will fail this check.

To check both projects, pass the `checks` directory of that same checkout to `--library-checks`. This option tells the checker where to read the records. Lake still chooses the library.

~~~sh
LIBRARY_CHECKS="$PWD/.lake/packages/directed_polymer/checks"
python3 -B checks/verify_imports.py --library-checks "$LIBRARY_CHECKS"
python3 -B checks/verify_imports.py --library-checks "$LIBRARY_CHECKS" --module
python3 -B checks/verify_imports.py --library-checks "$LIBRARY_CHECKS" --paper-first
python3 -B checks/verify_imports.py --library-checks "$LIBRARY_CHECKS" --paper-first --module
~~~

These runs cover 719 declarations. The option `--paper-first` reverses the order of the imports. The option `--module` checks the imports as they appear in a Lean file beginning with `module`. Use `--check-inputs` to inspect a plan without invoking Lean.

## What a successful check establishes

The checker compares the listed source files and configuration with the recorded inputs. It does not look for extra files or independently verify compiled files. Start from a clean build so that the imports refer to the intended sources. Each Lean run must resolve all the requested names and report the recorded axiom set for each. The only permitted axioms are `Classical.choice`, `propext` and `Quot.sound`.

For a mathematical application, compare the exact statement with the hypotheses you can establish. The reader check does not verify that comparison. Checking the imported statements, applying theorems, replaying proofs in the kernel and comparing with the paper are separate tasks. Internal helper names may change between versions.
