import SqrtDiffusion.Diffusion.ForcingRestriction
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Full sup-norm continuity and Borel measurability of interval restriction -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set
variable {E : Type*} [NormedAddCommGroup E]

 theorem forcingRestriction_lipschitz {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    LipschitzWith 1 (forcingRestriction (E := E) hac hdb) := by
  apply LipschitzWith.of_dist_le_mul
  intro w v
  simp only [dist_eq_norm,NNReal.coe_one,one_mul]
  have heq : forcingRestriction hac hdb w - forcingRestriction hac hdb v =
      forcingRestriction hac hdb (w-v) := rfl
  rw [heq]
  exact forcingRestriction_norm_le hac hdb (w-v)

 theorem continuous_forcingRestriction {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    Continuous (forcingRestriction (E := E) hac hdb) :=
  (forcingRestriction_lipschitz hac hdb).continuous

 theorem measurable_forcingRestriction {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    Measurable (forcingRestriction (E := E) hac hdb) :=
  (continuous_forcingRestriction hac hdb).measurable

end SqrtDiffusion.Diffusion
