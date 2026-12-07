import SqrtDiffusion.Predictor.DirectResidual.DirResExtension
import SqrtDiffusion.Predictor.DirectResidual.DirResAnalytic
import SqrtDiffusion.Predictor.DirectResidual.DirResStartup
import SqrtDiffusion.Predictor.DirectResidual.DirResCoarse
import SqrtDiffusion.Predictor.DirectResidual.DirResNodal
import SqrtDiffusion.Predictor.DirectResidual.DirResFine
import SqrtDiffusion.Predictor.DirectResidual.DirResProgram

/-!
# Direct residual of the computed candidate (T5 item 8), umbrella module

See `docs/implementation/T5-direct-residual.md`.  The analytic extension of the residual of the computed coarse
candidate (`hanal` of `lem:residual-validation`), the startup residual with the computed cache, soundness and
completeness of residual validation for the computed coarse candidate, the nodal data bound, the transfer of the
exact-score residual, the single-panel fine residual, and the bridge to the stored candidate of the executed program.
-/
