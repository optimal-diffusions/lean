import SqrtDiffusion.CurrentUpper.SourceFiniteTape
import SqrtDiffusion.Algorithm.DigestionNativeKernelLaw
import Mathlib.Probability.Independence.InfinitePi

/-! Native physical node tapes project to exactly the chronological paid
finite Gaussian tape used by the source predictor. Unused startup entries
are discarded without a conditional-independence premise. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceNativeNoiseProjection (m NP : ℕ) (noise : ℕ → X) : Fin NP → X:=
  fun j => noise (m+j.val)

theorem measurable_sourceNativeNoiseProjection (m NP : ℕ) :
    Measurable (sourceNativeNoiseProjection (d:=d) m NP) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem sourceNativeNoiseProjection_law (m NP : ℕ) :
    (nativeNodalLaw d).map (sourceNativeNoiseProjection m NP)=
      Measure.pi (fun _ : Fin NP => stdGaussian X) := by
  have hinj : Function.Injective (fun j : Fin NP => m+j.val):=by
    intro i j hij
    apply Fin.ext
    exact Nat.add_left_cancel hij
  have hbase : iIndepFun (fun (i : ℕ) (omega : ℕ → X) => omega i) (nativeNodalLaw d):=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hind:=hbase.precomp hinj
  have he:=hind.map_fun_eq_pi_map (fun j => (measurable_pi_apply (m+j.val)).aemeasurable)
  change (nativeNodalLaw d).map (fun noise (j : Fin NP) => noise (m+j.val))=_
  simpa only [nativeNodalLaw,Measure.infinitePi_map_eval] using he

end SqrtDiffusion.CurrentUpper
