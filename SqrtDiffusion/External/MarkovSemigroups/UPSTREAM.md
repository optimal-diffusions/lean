# Attributed Markov semigroup proof subset

Copyright Michael R. Douglas, 2026. Apache-2.0; see LICENSE and source headers.

Upstream: https://github.com/mrdouglasny/markov-semigroups
Revision: acf649108ea2222f4a8544a2782f448cb502492a
Original pins: Lean v4.30.0, Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f.

Selected the 17-file direct import closure of GaussianFin.stdGaussianFin_isHypercontractive. Internal import paths are relocated under SqrtDiffusion.External; original declaration namespaces are retained. The final concrete hypercontractivity statement and other public mathematical statements are retained, except for the necessary measurable-premise correction to the low-level `integral_abs_eq_eLpNorm_one_toReal` helper documented in the port note. The local subset removes three unused abstract axioms and three wrappers that depend on them from Abstract/Hypercontractivity.lean. Subsequent edits repair compatibility with this project's unchanged pins.

The companion audit checks the listed upper-bound declarations; it makes no claim about other upstream results.
