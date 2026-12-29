# Earlier software and retained notices

[Credits](../CREDITS.md) · [Source notes and revisions](SOURCES.md) · [Guide to the mathematics](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/sources.html)

This library retains the original terms and attribution records of the following components. These records establish the origin of earlier work. They give no new licence for the pair.

## Invariance principle

The scalar proof draws on the [ATLAS implementation](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Probability/Donsker.lean) by Meta Platforms, Inc. and affiliates. The [upstream description](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/README.md) credits AutoformBot. The adaptations appear in [Common](../DirectedPolymer/Donsker/Providers/Support/Common.lean), [Scalar](../DirectedPolymer/Donsker/Providers/Support/Scalar.lean), [Blocks](../DirectedPolymer/Donsker/Providers/Support/Blocks.lean) and [Tight](../DirectedPolymer/Donsker/Providers/Support/Tight.lean). The opening comments and source notes describe changes.

Keep the [entire upstream file](verification/donsker-v1/ATLAS-LICENSE). Before the Apache 2.0 text it includes a statement about intended use in training, fine-tuning, distilling, evaluating or otherwise developing machine learning models. Consult that statement before considering such uses. The reader’s guide provides an index for finding mathematical results.

## Other retained texts

| Component | Files supplied |
| --- | --- |
| Mathlib | [Library copy](upstream/Mathlib/LICENSE) and [companion copy](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/v1.0.0/docs/upstream/Mathlib/LICENSE) |
| Google DeepMind formal-papers | [Earlier work](upstream/formal-papers/LICENSE), [concentration](verification/free-energy-v2-reuse/LICENSE.upstream.Apache-2.0.txt) and [convex order](review-packets/polymer-comparisons-v1-2026-12-18/PaperLib-LICENSE.txt) |
| Critical2DKPZ | [Licence](upstream/Critical2DKPZ/LICENSE) and [citation](upstream/Critical2DKPZ/CITATION.cff) |
| Gaussian convexity | [Provider licence](../DirectedPolymer/GaussianConvexity/LICENSE), [statement licence](../DirectedPolymer/Frozen/GaussianConvexity/LICENSE), [retained component licence](../DirectedPolymer/GaussianConvexity/Critical2DKPZ/LICENSE) and [citation](../DirectedPolymer/GaussianConvexity/Critical2DKPZ/CITATION.cff) |
| Gaussian covariance | [Licence](../DirectedPolymer/GaussianCovariance/Critical2DKPZ/LICENSE) and [citation](../DirectedPolymer/GaussianCovariance/Critical2DKPZ/CITATION.cff) |
| Gaussian partition function | [Licence](../DirectedPolymer/GaussianPartitionFunction/Critical2DKPZ/LICENSE) and [citation](../DirectedPolymer/GaussianPartitionFunction/Critical2DKPZ/CITATION.cff) |

For the concentration proofs called Layer and Product, the licence location gives the upstream terms. See the [source notes](SOURCES.md) for the source revision, proof method and local adaptations.

## Work shared between projects

Source headers mentioning earlier Path Overlap work refer to the companion by Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang. Historical filenames and fingerprints identify earlier versions. The source notes explain how the renewal argument, the higher moment proofs and the uniform integrability estimates were adapted. A mathematical citation, a proof idea and an implementation credit can have different authors. Retain all three where applicable.
