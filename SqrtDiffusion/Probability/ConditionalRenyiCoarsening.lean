import Mathlib.Probability.Kernel.CondDistrib
import SqrtDiffusion.Probability.FiniteHistoryRenyi
import SqrtDiffusion.Probability.RenyiDistance
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin
/-- Mixing target rows against a common reference law preserves the order-two
bound. This will be applied to the actual conditional law of a raw prefix given
its finite observed history, not to an invented independent prefix law. -/
theorem kernel_mixture_renyi_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (Q : Measure β) [IsProbabilityMeasure Q] (ε : ℝ)
    (hlocal : ∀ᵐ a ∂μ, κ a ≪ Q ∧
      Integrable (fun b => (((κ a).rnDeriv Q b).toReal)^2) Q ∧
      Real.log (∫ b, (((κ a).rnDeriv Q b).toReal)^2 ∂Q) ≤ ε) :
    (κ ∘ₘ μ) ≪ Q ∧
    Integrable (fun b => (((κ ∘ₘ μ).rnDeriv Q b).toReal)^2) Q ∧
    Real.log (∫ b, (((κ ∘ₘ μ).rnDeriv Q b).toReal)^2 ∂Q) ≤ ε := by
  have hj := likelihoodSquare_compProd_le μ μ κ (Kernel.const α Q)
    Measure.AbsolutelyContinuous.rfl (hlocal.mono fun _ h => h.1) (ENNReal.ofReal (Real.exp ε))
    (hlocal.mono fun a h => likelihoodSquare_le_exp_of_renyi (κ a) Q h.1 ε h.2.1 h.2.2)
  have hself : (∫⁻ a, (μ.rnDeriv μ a)^2 ∂μ) = 1 := by
    calc
      _ = ∫⁻ _ : α, (1:ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [μ.rnDeriv_self] with a ha
        simp only [ha,one_pow]
      _ = 1 := by simp
  have hb := likelihoodSquare_renyi_le (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const α Q) hj.1 ε
    (by simpa only [hself,mul_one] using hj.2)
  have hm := renyi_map_le (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const α Q) hj.1 Prod.snd measurable_snd hb.1
  have hp : (μ ⊗ₘ κ).map Prod.snd = κ ∘ₘ μ := Measure.snd_compProd μ κ
  have hq : (μ ⊗ₘ Kernel.const α Q).map Prod.snd = Q := by
    rw [Measure.compProd_const]
    simp
  rw [hp,hq] at hm
  exact ⟨hm.1,hm.2.1,hm.2.2.trans hb.2⟩
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace SqrtDiffusion.Simulation.OneCoin
/-- Coarsening a genuine prefix through its conditional distribution preserves
an almost-everywhere local Renyi bound when the reference row depends only on
the observed summary. Exceptional target-null prefixes are integrated out. -/
theorem conditional_mixture_renyi_le {α β γ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsProbabilityMeasure μ] (h : α → γ) (hh : Measurable h)
    (κ : Kernel α β) [IsMarkovKernel κ] (η : Kernel γ β) [IsMarkovKernel η]
    (ε : ℝ)
    (hlocal : ∀ᵐ a ∂μ, κ a ≪ η (h a) ∧
      Integrable (fun b => (((κ a).rnDeriv (η (h a)) b).toReal)^2) (η (h a)) ∧
      Real.log (∫ b, (((κ a).rnDeriv (η (h a)) b).toReal)^2 ∂η (h a)) ≤ ε) :
    ∀ᵐ y ∂μ.map h,
      let P := (κ ∘ₖ condDistrib id h μ) y
      P ≪ η y ∧ Integrable (fun b => ((P.rnDeriv (η y) b).toReal)^2) (η y) ∧
        Real.log (∫ b, ((P.rnDeriv (η y) b).toReal)^2 ∂η y) ≤ ε := by
  let τ := condDistrib id h μ
  have hcomp : τ ∘ₘ (μ.map h) = μ := by
    simpa only [Measure.map_id] using condDistrib_comp_map (μ := μ) hh.aemeasurable aemeasurable_id
  have hgood : ∀ᵐ y ∂μ.map h, ∀ᵐ a ∂τ y,
      κ a ≪ η (h a) ∧
      Integrable (fun b => (((κ a).rnDeriv (η (h a)) b).toReal)^2) (η (h a)) ∧
      Real.log (∫ b, (((κ a).rnDeriv (η (h a)) b).toReal)^2 ∂η (h a)) ≤ ε := by
    apply Measure.ae_ae_of_ae_compProd (μ := μ.map h) (κ := τ)
      (p := fun q : γ × α => κ q.2 ≪ η (h q.2) ∧
        Integrable (fun b => (((κ q.2).rnDeriv (η (h q.2)) b).toReal)^2) (η (h q.2)) ∧
        Real.log (∫ b, (((κ q.2).rnDeriv (η (h q.2)) b).toReal)^2 ∂η (h q.2)) ≤ ε)
    apply ae_of_ae_map (μ := (μ.map h) ⊗ₘ τ) (f := Prod.snd)
      (p := fun a => κ a ≪ η (h a) ∧
        Integrable (fun b => (((κ a).rnDeriv (η (h a)) b).toReal)^2) (η (h a)) ∧
        Real.log (∫ b, (((κ a).rnDeriv (η (h a)) b).toReal)^2 ∂η (h a)) ≤ ε)
      measurable_snd.aemeasurable
    change ∀ᵐ a ∂((μ.map h) ⊗ₘ τ).snd, _
    rw [Measure.snd_compProd,hcomp]
    exact hlocal
  have hsupp : ∀ᵐ y ∂μ.map h, ∀ᵐ a ∂τ y, h a = y := by
    have hm : MeasurableSet {q : γ × α | h q.2 = q.1} :=
      measurableSet_eq_fun (hh.comp measurable_snd) measurable_fst
    apply (Measure.ae_compProd_iff hm).mp
    rw [show (μ.map h) ⊗ₘ τ = μ.map (fun a => (h a,a)) from
      compProd_map_condDistrib hh.aemeasurable aemeasurable_id]
    apply (ae_map_iff (hh.prodMk measurable_id).aemeasurable hm).mpr
    exact Eventually.of_forall fun _ => rfl
  filter_upwards [hgood,hsupp] with y hy hs
  have hl : ∀ᵐ a ∂τ y, κ a ≪ η y ∧
      Integrable (fun b => (((κ a).rnDeriv (η y) b).toReal)^2) (η y) ∧
      Real.log (∫ b, (((κ a).rnDeriv (η y) b).toReal)^2 ∂η y) ≤ ε := by
    filter_upwards [hy,hs] with a ha he
    rwa [he] at ha
  simpa only [Kernel.comp_apply] using kernel_mixture_renyi_le (τ y) κ (η y) ε hl
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace SqrtDiffusion.Simulation.OneCoin
/-- Disintegration followed by a transition retains the exact coarsened joint law. -/
theorem coarsened_compProd {α β γ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [IsProbabilityMeasure μ] (h : α → γ) (hh : Measurable h)
    (κ : Kernel α β) [IsMarkovKernel κ] :
    (μ.map h) ⊗ₘ (κ ∘ₖ condDistrib id h μ) =
      (μ ⊗ₘ κ).map (fun q => (h q.1,q.2)) := by
  let τ := condDistrib id h μ
  have hj : (μ.map h) ⊗ₘ τ = μ.map (fun a => (h a,a)) :=
    compProd_map_condDistrib hh.aemeasurable aemeasurable_id
  ext s hs
  have hm : Measurable (fun q : γ × α => κ q.2 (Prod.mk q.1 ⁻¹' s)) := by
    exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.snd measurable_snd)
      ((measurable_fst.fst.prodMk measurable_snd) hs)
  rw [Measure.compProd_apply hs]
  simp_rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs)]
  rw [← Measure.lintegral_compProd hm,hj]
  rw [lintegral_map hm (show Measurable (fun a => (h a,a)) from hh.prodMk measurable_id)]
  have hg : Measurable (fun q : α × β => (h q.1,q.2)) :=
    (hh.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hg hs, Measure.compProd_apply (hg hs)]
  rfl
/-- Actual conditional laws obey coarsening through their genuine disintegration. -/
theorem condDistrib_coarsen {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → α) (Y : Ω → β) (h : α → γ)
    (hX : Measurable X) (hY : Measurable Y) (hh : Measurable h) :
    condDistrib Y (h ∘ X) ν =ᵐ[ν.map (h ∘ X)]
      (condDistrib Y X ν) ∘ₖ condDistrib id h (ν.map X) := by
  apply condDistrib_ae_eq_of_measure_eq_compProd (hh.comp hX).aemeasurable hY.aemeasurable
  rw [← Measure.map_map hh hX,coarsened_compProd (ν.map X) h hh,
    compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
  rw [Measure.map_map (show Measurable (fun q : α × β => (h q.1,q.2)) from
    (hh.comp measurable_fst).prodMk measurable_snd) (hX.prodMk hY)]
  rfl
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace SqrtDiffusion.Simulation.OneCoin
/-- A target-prefix local bound transfers to the actual conditional endpoint law
at a measurable coarsening of that prefix. -/
theorem condDistrib_coarsen_renyi_le {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → α) (Y : Ω → β) (h : α → γ)
    (hX : Measurable X) (hY : Measurable Y) (hh : Measurable h)
    (η : Kernel γ β) [IsMarkovKernel η] (ε : ℝ)
    (hlocal : ∀ᵐ a ∂ν.map X,
      (condDistrib Y X ν) a ≪ η (h a) ∧
      Integrable (fun b => ((((condDistrib Y X ν) a).rnDeriv (η (h a)) b).toReal)^2)
        (η (h a)) ∧
      Real.log (∫ b, ((((condDistrib Y X ν) a).rnDeriv (η (h a)) b).toReal)^2
        ∂η (h a)) ≤ ε) :
    ∀ᵐ y ∂ν.map (h ∘ X),
      (condDistrib Y (h ∘ X) ν) y ≪ η y ∧
      Integrable (fun b => ((((condDistrib Y (h ∘ X) ν) y).rnDeriv (η y) b).toReal)^2)
        (η y) ∧
      Real.log (∫ b, ((((condDistrib Y (h ∘ X) ν) y).rnDeriv (η y) b).toReal)^2
        ∂η y) ≤ ε := by
  have hb := conditional_mixture_renyi_le (ν.map X) h hh (condDistrib Y X ν) η ε hlocal
  rw [Measure.map_map hh hX] at hb
  filter_upwards [hb,condDistrib_coarsen ν X Y h hX hY hh] with y hy he
  simpa only [he] using hy
end SqrtDiffusion.Simulation.OneCoin
