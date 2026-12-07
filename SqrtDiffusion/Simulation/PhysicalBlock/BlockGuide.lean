import SqrtDiffusion.Simulation.PhysicalTimeSubdivisionProgram

/-!
# The block guide is the physical reference mean

Frozen source `top_down_proof.tex`, SHA256
491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f, lines
2633–2664: on a block starting at absolute physical time `a` in state `x`, the
sampler re-centres the guide to the conditional reference mean
`gamma (a + u) + e^{-alpha u} (x - gamma a)`. This file records that
`blockGuide` is exactly `referenceMean` between the absolute times `a` and
`a + u`, and supplies the joint measurability of the re-centred guide in the
block parameters `(a, x)` and the local time.

No law, accuracy or cost claim is made here.
-/

noncomputable section

open MeasureTheory Set

namespace SqrtDiffusion.Simulation.PhysicalTime

open OneCoin (E)

/-- The re-centred block guide is the physical reference mean from the block's
absolute starting time `a` to the absolute time `a + u`. -/
theorem blockGuide_eq_referenceMean (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d)
    (a : ℝ) (x : E d) (u : ℝ) :
    blockGuide d alpha gamma a x u = referenceMean d alpha gamma a (a + u) x := by
  simp [blockGuide, referenceMean, damping]

/-- Absolute-time form: the guide read at absolute time `t` is the reference mean
from `(a, x)` to `t`. -/
theorem blockGuide_sub_eq_referenceMean (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d)
    (a : ℝ) (x : E d) (t : ℝ) :
    blockGuide d alpha gamma a x (t - a) = referenceMean d alpha gamma a t x := by
  rw [blockGuide_eq_referenceMean, add_sub_cancel]

/-- Re-centring at the block's own starting point is the identity on the guide. -/
@[simp] theorem blockGuide_self (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d) (a u : ℝ) :
    blockGuide d alpha gamma a (gamma a) u = gamma (a + u) := by
  simp [blockGuide]

/-- Joint measurability of the re-centred guide in the block parameters `(a, x)`
and the local time. -/
theorem measurable_blockGuide (d : ℕ) (alpha : ℝ) {gamma : ℝ → E d}
    (hgamma : Measurable gamma) :
    Measurable (fun p : (ℝ × E d) × ℝ => blockGuide d alpha gamma p.1.1 p.1.2 p.2) := by
  unfold blockGuide
  exact (hgamma.comp (measurable_fst.fst.add measurable_snd)).add
    (((measurable_const.mul measurable_snd).exp).smul
      (measurable_fst.snd.sub (hgamma.comp measurable_fst.fst)))

/-- Composite form of the previous lemma along measurable parameter maps. -/
theorem measurable_blockGuide_comp {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (alpha : ℝ)
    {gamma : ℝ → E d} (hgamma : Measurable gamma) {a u : Ω → ℝ} {x : Ω → E d}
    (ha : Measurable a) (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun w => blockGuide d alpha gamma (a w) (x w) (u w)) :=
  (measurable_blockGuide d alpha hgamma).comp ((ha.prodMk hx).prodMk hu)

/-- A measurable guide stays measurable after block re-centring. -/
theorem measurable_blockGuide_time (d : ℕ) (alpha : ℝ) {gamma : ℝ → E d}
    (hgamma : Measurable gamma) (a : ℝ) (x : E d) :
    Measurable (blockGuide d alpha gamma a x) :=
  measurable_blockGuide_comp d alpha hgamma measurable_const measurable_const measurable_id

end SqrtDiffusion.Simulation.PhysicalTime
