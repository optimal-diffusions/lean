import DiffusionLower.CurrentManuscript.TailPriorProperties
import DiffusionLower.Revision20261203.CompactTerminalLaw
import Mathlib.Probability.Moments.Basic

/-! The exact scalar signal-plus-Gaussian observation underlying the tail targets. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

def scalarObservation (μ : Measure ℝ) (δ : ℝ) : Measure ℝ :=
  (μ.prod (gaussianReal 0 1)).map (fun p => p.1+Real.sqrt δ*p.2)

theorem isProbabilityMeasure_scalarObservation (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) :
    IsProbabilityMeasure (scalarObservation μ δ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem tailLine_coordinate {d : ℕ} (hd : 1 ≤ d) (y : ℝ) :
    tailLine hd y (Fin.castLE hd 0)=y := by
  rw [← Dense.projection_apply hd (tailLine hd y) (0:Fin 1)]
  change Dense.projection hd (Dense.padding hd (Revision20261203.compactScalarCoord.symm y)) 0=y
  rw [Dense.projection_padding]
  exact Revision20261203.compactScalarCoord.apply_symm_apply y

theorem line_model_target_observation {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) :
    (smoothed (μ.map (tailLine hd)) δ).map (fun x => x (Fin.castLE hd 0))=scalarObservation μ δ := by
  let i : Fin d := Fin.castLE hd 0
  let f := tailLine hd
  let s := Real.sqrt δ
  have hf : Measurable f := (tailLine hd).continuous.measurable
  have hG : Measurable (fun x : Euc d => x i) := by fun_prop
  have hg : (stdGaussian (Euc d)).map (fun x => x i)=gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian,Measure.map_map hG (by fun_prop)]
    exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq
  have hp1 : (μ.map f).prod (stdGaussian (Euc d))=
      (μ.prod (stdGaussian (Euc d))).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ (stdGaussian (Euc d)) hf measurable_id
  have hp2 : μ.prod ((stdGaussian (Euc d)).map (fun x => x i))=
      (μ.prod (stdGaussian (Euc d))).map (Prod.map id (fun x => x i)) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ (stdGaussian (Euc d)) measurable_id hG
  change (smoothed (μ.map f) δ).map (fun x => x i)=_
  rw [smoothed,Measure.map_map hG (by fun_prop),hp1,
    Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]
  unfold scalarObservation
  rw [← hg,hp2,Measure.map_map (by fun_prop) (measurable_id.prodMap hG)]
  congr 1
  funext p
  simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [tailLine_coordinate]

theorem currentTailPrior_target_observation {d : ℕ} (hd : 1 ≤ d) {δ R β w : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    (smoothed (currentTailPrior hd δ R β w) δ).map (fun x => x (Fin.castLE hd 0))=
      scalarObservation (currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w) δ := by
  let := isProbabilityMeasure_currentTailScalarLaw (a := Real.sqrt δ/4) (ell := Real.sqrt δ/8)
    (by positivity) haR (by positivity) hβ hβ' hw hw'
  rw [currentTailPrior_eq_map]
  exact line_model_target_observation hd _ δ

end DiffusionLower.CurrentManuscript
