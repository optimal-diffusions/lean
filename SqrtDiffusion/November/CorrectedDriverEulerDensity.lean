import SqrtDiffusion.Channel.Posterior
import SqrtDiffusion.November.PersistenceBrownianControl
import SqrtDiffusion.November.CorrectedDriverEuler
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def noiseDensity (s : ℝ) (z : E) : ℝ :=
  |(s^Module.finrank ℝ E)⁻¹| *(gaussianConstant ι*exp (-‖s⁻¹ • z‖^2/2))

theorem noiseDensity_pos {s : ℝ} (hs : s≠0) (z : E) : 0<noiseDensity s z :=
  mul_pos (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hs))) (mul_pos gaussianConstant_pos (exp_pos _))

theorem noiseDensity_measurable (s : ℝ) : Measurable (noiseDensity (ι:=ι) s) := by
  unfold noiseDensity;fun_prop

private def noiseScale (s : ℝ) (hs : s≠0) : E ≃ᵐ E where
  toFun z := s • z
  invFun z := s⁻¹ • z
  left_inv z := by simp [smul_smul,hs]
  right_inv z := by simp [smul_smul,hs]
  measurable_toFun := measurable_const_smul s
  measurable_invFun := measurable_const_smul s⁻¹

theorem scaled_noise_density {s : ℝ} (hs : s≠0) :
    (stdGaussian E).map (fun z => s • z) = volume.withDensity (fun z : E => ENNReal.ofReal (noiseDensity s z)) := by
  let e := noiseScale (ι:=ι) s hs
  let f := fun z : E => ENNReal.ofReal (gaussianConstant ι*exp (-‖z‖^2/2))
  have mf : Measurable f := by dsimp [f];fun_prop
  change (stdGaussian E).map e=_
  rw [stdGaussian_eq_withDensity]
  change (volume.withDensity f).map e=_
  rw [map_withDensity_equiv _ _ _ mf]
  have vol : (volume : Measure E).map e=ENNReal.ofReal |(s^Module.finrank ℝ E)⁻¹| • volume :=
    Measure.map_addHaar_smul volume hs
  rw [vol,withDensity_smul_measure,←withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  change ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _
  rw [←ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

private def addMean {H : Type*} [MeasurableSpace H] (g : H → E) (mg : Measurable g) : H × E ≃ᵐ H × E where
  toFun p := (p.1,g p.1+p.2)
  invFun p := (p.1,p.2-g p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk ((mg.comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (mg.comp measurable_fst))

/-- Append a fresh independent Gaussian Euler innovation with a mean that can
depend measurably on the entire preceding history. Both densities are explicit. -/
theorem append_euler_density {H W : Type*} [MeasurableSpace H] [MeasurableSpace W]
    (P : Measure W) [IsProbabilityMeasure P] (ν : Measure H) [SigmaFinite ν]
    (X : W → H) (Z : W → E) (mX : Measurable X) (mZ : Measurable Z)
    (f : H → ℝ≥0∞) (mf : Measurable f) (law : P.map X=ν.withDensity f)
    (fresh : IndepFun X Z P) (normal : P.map Z=stdGaussian E)
    (g : H → E) (mg : Measurable g) {s : ℝ} (hs : s≠0) :
    P.map (fun w => (X w,g (X w)+s • Z w)) =
      (ν.prod volume).withDensity (fun p => f p.1 * ENNReal.ofReal (noiseDensity s (p.2-g p.1))) := by
  let e := addMean g mg
  let p := fun w => (X w, s • Z w)
  have msz := mZ.const_smul s
  have pp : P.map p=(P.map X).prod ((stdGaussian E).map (s • ·)) := by
    have fr := fresh.comp measurable_id (measurable_const_smul s)
    change IndepFun X (fun w => s • Z w) P at fr
    have eq := (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable msz.aemeasurable).mp fr
    rw [←normal,Measure.map_map (measurable_const_smul s) mZ]
    exact eq
  have mp : Measurable p := mX.prodMk msz
  change P.map (e ∘ p) = _
  rw [←Measure.map_map e.measurable mp,pp,scaled_noise_density hs,
    prod_withDensity_right (noiseDensity_measurable (ι:=ι) s).ennreal_ofReal,
    map_withDensity_equiv _ e (fun z : H × E => ENNReal.ofReal (noiseDensity s z.2)) ((noiseDensity_measurable s).ennreal_ofReal.comp measurable_snd)]
  have es : MeasurePreserving e ((P.map X).prod volume) ((P.map X).prod volume) :=
    (MeasurePreserving.id (P.map X)).skew_product ((mg.comp measurable_fst).add measurable_snd) (ae_of_all _ fun x => Measure.IsAddLeftInvariant.map_add_left_eq_self (g x))
  rw [es.map_eq,law,prod_withDensity_left mf,←withDensity_mul]
  · rfl
  · exact mf.comp measurable_fst
  · exact (noiseDensity_measurable s).ennreal_ofReal.comp (measurable_snd.sub (mg.comp measurable_fst))

end SqrtDiffusion.November.CorrectedDriver
