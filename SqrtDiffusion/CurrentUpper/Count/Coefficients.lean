import SqrtDiffusion.CurrentUpper.Count.TraceBudget
import SqrtDiffusion.Algorithm.DigestionOuterConfidence

/-! The query coefficient is fixed by the table before confidence or problem data. -/
namespace SqrtDiffusion.CurrentUpper.Count
open SqrtDiffusion.Algorithm.Digestion

theorem sourceQueryCoefficient_install (table : FixedTableConstants) (C ds ε δ η : ℝ) :
    sourceQueryCoefficient (table.install C ds ε δ η)=table.countReserve := rfl

end SqrtDiffusion.CurrentUpper.Count
