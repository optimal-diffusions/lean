import SqrtDiffusion.CurrentMatching.ExactPosteriorPair
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! A genuine jointly measurable finite iid posterior-draw kernel and its
single-coordinate/pair marginals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.ExactPosteriorPair
variable {H U : Type*} [MeasurableSpace H] [MeasurableSpace U] [Nonempty U] [StandardBorelSpace U]

def draw (κ : Kernel H U) [IsMarkovKernel κ] : H × unitInterval → U :=
  Function.uncurry κ.exists_measurable_map_eq_unitInterval.choose

theorem measurable_draw (κ : Kernel H U) [IsMarkovKernel κ] : Measurable (draw κ) :=
  κ.exists_measurable_map_eq_unitInterval.choose_spec.1

theorem draw_law (κ : Kernel H U) [IsMarkovKernel κ] (h : H) :
    (volume : Measure unitInterval).map (fun w => draw κ (h,w)) = κ h :=
  κ.exists_measurable_map_eq_unitInterval.choose_spec.2 h

def powerSample (κ : Kernel H U) [IsMarkovKernel κ] (J : ℕ) (p : H × (Fin J → unitInterval)) : Fin J → U :=
  fun i => draw κ (p.1,p.2 i)

theorem measurable_powerSample (κ : Kernel H U) [IsMarkovKernel κ] (J : ℕ) : Measurable (powerSample κ J) :=
  Measurable.of_eval fun i => (measurable_draw κ).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

def powerKernel (κ : Kernel H U) [IsMarkovKernel κ] (J : ℕ) : Kernel H (Fin J → U) :=
  ((Kernel.id : Kernel H H) ×ₖ Kernel.const H (Measure.pi (fun _ : Fin J => (volume : Measure unitInterval)))).map
    (powerSample κ J)

instance powerKernel_markov (κ : Kernel H U) [IsMarkovKernel κ] (J : ℕ) : IsMarkovKernel (powerKernel κ J) :=
  Kernel.IsMarkovKernel.map _ (measurable_powerSample κ J)

theorem powerKernel_apply (κ : Kernel H U) [IsMarkovKernel κ] (J : ℕ) (h : H) :
    powerKernel κ J h = Measure.pi (fun _ : Fin J => κ h) := by
  rw [powerKernel,Kernel.map_apply _ (measurable_powerSample κ J),Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map (measurable_powerSample κ J) measurable_prodMk_left]
  change (Measure.pi (fun _ : Fin J => (volume : Measure unitInterval))).map
    (fun w i => draw κ (h,w i)) = _
  have hm : Measurable (fun w : unitInterval => draw κ (h,w)) := (measurable_draw κ).comp measurable_prodMk_left
  rw [Measure.pi_map_pi (fun _ => hm.aemeasurable)]
  simp_rw [draw_law]

theorem powerKernel_eval (κ : Kernel H U) [IsMarkovKernel κ] (J : ℕ) (i : Fin J) :
    (powerKernel κ J).map (fun u => u i) = κ := by
  apply Kernel.ext
  intro h
  rw [Kernel.map_apply _ (measurable_pi_apply i),powerKernel_apply]
  exact (measurePreserving_eval (fun _ : Fin J => κ h) i).map_eq

theorem powerKernel_pair (κ : Kernel H U) [IsMarkovKernel κ] (J : ℕ) (i j : Fin J) (hij : i ≠ j) :
    (powerKernel κ J).map (fun u => (u i,u j)) = κ ×ₖ κ := by
  apply Kernel.ext
  intro h
  rw [Kernel.map_apply _ ((measurable_pi_apply i).prodMk (measurable_pi_apply j)),powerKernel_apply,Kernel.prod_apply]
  have hIndep := iIndepFun_pi (μ:=fun _ : Fin J => κ h) (X:=fun _ => id) (fun _ => aemeasurable_id)
  have hp := (hIndep.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  simpa only [(measurePreserving_eval (fun _ : Fin J => κ h) i).map_eq,
    (measurePreserving_eval (fun _ : Fin J => κ h) j).map_eq] using hp

end SqrtDiffusion.CurrentMatching.ExactPosteriorPair
