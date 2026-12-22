import DiffusionLower.Revision20261203.CompactIntrinsicEndpoint
import DiffusionLower.Revision20261203.CompactFullField
import DiffusionLower.Revision20261203.AmbientEndpoint
import DiffusionLower.Revision20261203.IntrinsicForwardAccuracy
import DiffusionLower.Revision20261203.FullRangeDivergences
import DiffusionLower.Main.RevisedAmbientAccuracy

/-!
# December 3 lower-bound revision

Additive entry point for the ambient Theorem 4.4 and the compact Lemma 5.2
score-accuracy lower bounds, including the simultaneous score regularity
restriction and the full-information forms. It also exports the full-accuracy
query lower bounds of Theorem 4.5, Section 5.1 and Proposition B.3. The earlier
`DiffusionLower.Revised` entry point is unchanged; preprocessing is separate.
-/
