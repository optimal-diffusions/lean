# Third-party source used by this companion

- The 17 files under [MarkovSemigroups](../../SqrtDiffusion/External/MarkovSemigroups/) derive from Michael R. Douglas's [Markov semigroups project](https://github.com/mrdouglasny/markov-semigroups/tree/acf649108ea2222f4a8544a2782f448cb502492a). The included license, port manifest, source headers and upstream notices describe the changes. References in upstream comments to its own working documents are preserved.
- [GammaBeta](../../SqrtDiffusion/Simulation/GammaBeta.lean) and three Gaussian integration/polynomial files in [Channel](../../SqrtDiffusion/Channel/) adapt portions of [OpenAI's math repository](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a). Their source headers identify the exact upstream paths and changes. The corresponding Apache 2.0 notices remain in the two `Upstream` directories.
- [SharedEndpointTransport](../../SqrtDiffusion/Simulation/SharedEndpointTransport.lean) adapts a rectangle proof by Floris van Doorn (2020) from the [pinned Mathlib source](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Constructions/Pi.lean); see the original source header and [Mathlib license](LICENSE.mathlib).
- Other Mathlib and Lean package dependencies are fetched by Lake at the locked revisions. Compiled dependencies are not redistributed here.

The third-party notices apply to the corresponding third-party code; they do not state a license for the authors' other files.
