import SqrtDiffusion.Algorithm.V3ClaimAWireParams
import SqrtDiffusion.Parameters.V3ArithCount

/-!
# The table of the constants with the lower bounds of the corrector proof

`EarlyChoiceV3A` extends `EarlyChoiceV3` by the lower bounds that Claim A (`prop:corrector`) needs, in the order of choice of
`app:parameters`: `C_clip ≥ clipMin` (the clipping comparison; chosen before `C_{𝔏₂}`, a stronger statement than the
document's order), the constants `C_A ≥ 27/16`, `C_a ≥ 9` of `eq:local-error`, and `max (36 K_r) (300 K_r') (2 C_clip) ≤ C_{𝔏₁}`
(a lower bound on the last constant).  `EarlyChoiceV3A.ofEarly` builds it over every T5 table.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Parameters.V3Arith SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLParamTable SqrtDiffusion.Algorithm.DirectApprox.SchedExists

/-- The v3 table with the lower bounds of the corrector proof. -/
structure EarlyChoiceV3A extends EarlyChoiceV3 where
  hCA : 27 / 16 ≤ P.CA
  hCaloc : 9 ≤ P.Caloc
  hClip : clipMin ≤ c0.Cclip
  hCL1A : max (36 * Kr) (max (300 * Kr2) (2 * c0.Cclip)) ≤ (c3 c0 A X).CL1

namespace EarlyChoiceV3A
variable (T : EarlyChoiceV3A)

theorem c_Cclip : T.c.Cclip = T.c0.Cclip := by
  show (c3 T.c0 T.A T.X).Cclip = _
  simp [c3, c2, c1, calibrateDirectFineResidual, calibrateDirectCoarseResidual, calibrateCoarseTrajectory,
    calibratePrecorrector, calibrateFullReservation, calibrateRetained, preC]

/-- The extra hypotheses `ClipHyp` of the parameter verification hold for every problem data and schedule. -/
theorem clipHyp (data : ProblemData) (sched : ReferenceSchedule T.c data) : ClipHyp (T.S data sched) where
  hcm := T.hcm
  hCm := T.hCm
  hClip := by
    show clipMin ≤ T.c.Cclip
    rw [T.c_Cclip]; exact T.hClip
  hCL1 := by
    show max (36 * Kr) (max (300 * Kr2) (2 * T.c.Cclip)) ≤ T.c.CL1
    rw [T.c_Cclip]; exact T.hCL1A

end EarlyChoiceV3A

section Exists
variable (T0 : EarlyChoice)

/-- **The table with the lower bounds of the corrector proof over every T5 table**: raise `C_clip` to `clipMin`, set
`C_A = 27/16`, `C_a = 9`, and raise the base of `C_{𝔏₁}`. -/
def EarlyChoiceV3A.ofEarly : EarlyChoiceV3A :=
  let Cc := max T0.c0.Cclip clipMin
  let c0' : Constants :=
    { T0.c0 with
      Cclip := Cc
      CL1 := max T0.c0.CL1 (max (36 * Kr) (max (300 * Kr2) (2 * Cc)))
      Cclip_pos := lt_of_lt_of_le T0.c0.Cclip_pos (le_max_left _ _)
      one_le_CL1 := T0.c0.one_le_CL1.trans (le_max_left _ _) }
  let T1 : EarlyChoice := T0.withBase c0' (T0.hCL1.trans (le_max_left _ _))
  let P : V3Consts :=
    { cv := T1.X.κ / 32000, CA := 27 / 16, Caloc := 9, Cx := 1, Ctv := 1
      cv_pos := by have := T1.X.κ_pos; positivity
      CA_nonneg := by norm_num
      Caloc_nonneg := by norm_num
      one_le_Cx := le_rfl
      one_le_Ctv := le_rfl }
  let V := EarlyChoiceV3.ofEarlyWith T1 P le_rfl 1 one_pos
  { toEarlyChoiceV3 := V
    hCA := le_rfl
    hCaloc := le_rfl
    hClip := (le_max_right _ _)
    hCL1A := by
      have h1 : c0'.CL1 ≤ V.c0.CL1 := le_max_left _ _
      have h2 := c3_CL1_ge_base V.c0 V.A V.X
      have h3 : V.c0.Cclip = Cc := rfl
      show max (36 * Kr) (max (300 * Kr2) (2 * V.c0.Cclip)) ≤ _
      rw [h3]
      exact (le_max_right _ _ : max (36 * Kr) (max (300 * Kr2) (2 * Cc)) ≤ c0'.CL1).trans (h1.trans h2) }

end Exists

end SqrtDiffusion.Algorithm.V3ClaimAWire
