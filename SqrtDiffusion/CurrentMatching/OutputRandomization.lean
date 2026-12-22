import DiffusionLower.Model.Measurability
import SqrtDiffusion.CurrentMatching.KernelSemantics

/-! Independent output randomization preserves every oracle evaluation and
stopping decision, including infinite query counts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.OutputRandomization
variable {Ω G Q R O Y : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
  [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O] [MeasurableSpace Y]

def append (A : DiffusionLower.Algorithm Ω Q R O) (F : O × G → Y) (hF : Measurable F) :
    DiffusionLower.Algorithm (Ω × G) Q R Y where
  query n w r := A.query n w.1 r
  stop n w r := A.stop n w.1 r
  out n w r := F (A.out n w.1 r,w.2)
  measurable_query n := (A.measurable_query n).comp (measurable_fst.fst.prodMk measurable_snd)
  measurable_stop n := (A.measurable_stop n).comp (measurable_fst.fst.prodMk measurable_snd)
  measurable_out n := hF.comp (((A.measurable_out n).comp
    (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)

theorem append_transcript (A : DiffusionLower.Algorithm Ω Q R O) (F : O × G → Y) (hF : Measurable F)
    (f : Q → R) (w : Ω × G) (n : ℕ) :
    (append A F hF).transcript f w n = A.transcript f w.1 n := rfl

theorem append_active (A : DiffusionLower.Algorithm Ω Q R O) (F : O × G → Y) (hF : Measurable F)
    (f : Q → R) (w : Ω × G) (n : ℕ) :
    (append A F hF).Active f w n ↔ A.Active f w.1 n := Iff.rfl

theorem append_queryCount (A : DiffusionLower.Algorithm Ω Q R O) (F : O × G → Y) (hF : Measurable F)
    (f : Q → R) (w : Ω × G) : (append A F hF).queryCount f w = A.queryCount f w.1 := rfl

theorem append_halts (A : DiffusionLower.Algorithm Ω Q R O) (F : O × G → Y) (hF : Measurable F)
    (f : Q → R) (w : Ω × G) : (append A F hF).Halts f w ↔ A.Halts f w.1 := Iff.rfl

theorem append_result (A : DiffusionLower.Algorithm Ω Q R O) (F : O × G → Y) (hF : Measurable F)
    (f : Q → R) (w : Ω × G) : (append A F hF).result f w = F (A.result f w.1,w.2) := rfl

def kernel (ν : Measure G) (F : O × G → Y) (_hF : Measurable F) : Kernel O Y :=
  ((Kernel.id : Kernel O O).prod (Kernel.const O ν)).map F

instance (ν : Measure G) [IsProbabilityMeasure ν] (F : O × G → Y) (hF : Measurable F) :
    IsMarkovKernel (kernel ν F hF) := Kernel.IsMarkovKernel.map _ hF

theorem kernel_apply (ν : Measure G) [SFinite ν] (F : O × G → Y) (hF : Measurable F) (o : O) :
    kernel ν F hF o = ν.map (fun g => F (o,g)) := by
  rw [kernel,Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map hF measurable_prodMk_left]
  rfl

theorem kernel_comp (μ : Measure O) [SFinite μ] (ν : Measure G) [SFinite ν]
    (F : O × G → Y) (hF : Measurable F) :
    kernel ν F hF ∘ₘ μ = (μ.prod ν).map F := by
  ext s hs
  rw [Measure.bind_apply hs (kernel ν F hF).aemeasurable,Measure.map_apply hF hs,
    Measure.prod_apply (hF hs)]
  apply lintegral_congr
  intro o
  have hsec : Measurable (fun g : G => F (o,g)) := hF.comp measurable_prodMk_left
  rw [kernel_apply,Measure.map_apply hsec hs]
  rfl

theorem append_output_law (A : DiffusionLower.Algorithm Ω Q R O)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure G) [IsProbabilityMeasure ν]
    (F : O × G → Y) (hF : Measurable F) (f : Q → R) (hf : Measurable f) :
    (μ.prod ν).map ((append A F hF).result f) = kernel ν F hF ∘ₘ μ.map (A.result f) := by
  rw [kernel_comp]
  have hmap := Measure.map_prod_map μ ν (A.measurable_result' hf) measurable_id
  rw [Measure.map_id] at hmap
  rw [hmap,Measure.map_map hF ((A.measurable_result' hf).prodMap measurable_id)]
  rfl

theorem append_count_law (A : DiffusionLower.Algorithm Ω Q R O)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure G) [IsProbabilityMeasure ν]
    (F : O × G → Y) (hF : Measurable F) (f : Q → R) (hf : Measurable f) :
    (∫⁻ w, (append A F hF).queryCount f w ∂μ.prod ν) = ∫⁻ w, A.queryCount f w ∂μ := by
  classical
  have hm : Measurable (A.queryCount f) := Measurable.tsum
    (fun n => measurable_const.ite (A.measurableSet_active' hf n) measurable_const)
  simp only [append_queryCount]
  have hprod : Measurable (fun w : Ω × G => A.queryCount f w.1) := hm.comp measurable_fst
  rw [lintegral_prod _ hprod.aemeasurable]
  simp

theorem append_terminates_iff (A : DiffusionLower.Algorithm Ω Q R O)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure G) [IsProbabilityMeasure ν]
    (F : O × G → Y) (hF : Measurable F) (f : Q → R) (hf : Measurable f) :
    (∀ᵐ w ∂μ.prod ν, (append A F hF).Halts f w) ↔ ∀ᵐ w ∂μ, A.Halts f w := by
  have h : (∀ᵐ w ∂(μ.prod ν).map Prod.fst, A.Halts f w) ↔
      ∀ᵐ w ∂μ.prod ν, A.Halts f w.1 :=
    ae_map_iff measurable_fst.aemeasurable (A.measurableSet_halts' hf)
  simpa only [Measure.map_fst_prod,measure_univ,one_smul,append_halts] using h.symm

end SqrtDiffusion.CurrentMatching.OutputRandomization
