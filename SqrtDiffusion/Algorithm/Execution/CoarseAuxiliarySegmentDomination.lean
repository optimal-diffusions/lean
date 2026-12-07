import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentChangeOfVariables
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentMeasurable

/-! # Actual unnormalized channel-law domination along every retained auxiliary segment -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Posterior Predictor Parameters
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem map_withDensity_mul_comp (μ : Measure (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w q : EuclideanSpace ℝ ι → ℝ≥0∞)
    (hf : Measurable f) (hw : Measurable w) (hq : Measurable q) :
    (μ.withDensity (fun x => w x*q (f x))).map f=((μ.withDensity w).map f).withDensity q := by
  ext B hB
  rw [Measure.map_apply hf hB,withDensity_apply _ (hf hB),withDensity_apply _ hB,
    setLIntegral_map hB hq hf]
  exact (setLIntegral_withDensity_eq_setLIntegral_mul μ hw (hq.comp hf) (hf hB)).symm

variable [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≠∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (g0 g1 : EuclideanSpace ℝ ι → Fin J → EuclideanSpace ℝ ι)
variable (gs : EuclideanSpace ℝ ι → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (h0 : Measurable g0) (h1 : Measurable g1) (hgs : Measurable gs)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (A : Set (EuclideanSpace ℝ ι)) (hA : MeasurableSet A)
include hprior h0 h1 hgs p h3 hC heps hepsL hA

/-- The original restricted input is a subprobability, never normalized by its mass. -/
theorem coarseAuxiliarySegment_kept_outputLaw_le (m : ℕ) (hm : m≤J)
    (k : Fin J) (hk : k.val≤m) (a : HullIndex J) (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
    ((Channel.outputLaw prior s).restrict
      (coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A)).map
        (coarseAuxiliarySegment prior hJ s h Cstar (k,a) θ)≤
      ENNReal.ofReal (Real.exp (3/2)) • Channel.outputLaw prior (s+3*h) := by
  let S := coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1) id g0 g1 gs m A
  let f := coarseAuxiliarySegment prior hJ s h Cstar (k,a) θ
  let j := fun x => ENNReal.ofReal (coarseAuxiliarySegmentDeriv prior hJ s h Cstar (k,a) θ x).det
  let q0 := fun x => ENNReal.ofReal (Channel.outputDensity prior s x)
  let qt := fun x => ENNReal.ofReal (Channel.outputDensity prior (s+3*h) x)
  let C := ENNReal.ofReal (Real.exp (3/2))
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hS : MeasurableSet S := measurableSet_coarseTrajectoryKeep prior hJ s h Cstar eps L b (16*d1)
    id g0 g1 gs m A measurable_id h0 h1 hgs hA
  have hf : Measurable f := measurable_coarseAuxiliarySegment prior hp hJ s h Cstar (k,a) θ
  have hj : Measurable j := ENNReal.measurable_ofReal.comp
    (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_coarseAuxiliarySegmentDeriv prior hp hJ s h Cstar (k,a) θ))
  have htime : Measurable (fun x : EuclideanSpace ℝ ι => (s+3*h,x)) := measurable_const.prodMk measurable_id
  have hqt : Measurable (fun x : EuclideanSpace ℝ ι => Channel.outputDensity prior (s+3*h) x) := by
    simpa only [Function.comp_def] using (Channel.measurable_outputDensity prior).comp htime
  have ht : Measurable qt := ENNReal.measurable_ofReal.comp hqt
  have hpoint : q0≤ᵐ[volume.restrict S] C • (fun x => j x*qt (f x)) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    have hd := coarseAuxiliarySegment_density_le prior hJ s h Cstar eps L b d1
      id g0 g1 gs x m hx.2 p h3 hC heps hepsL hprior hm k hk a hθ
    have hdet := coarseAuxiliarySegment_det_pos prior hJ s h Cstar eps L b d1
      id g0 g1 gs x m hx.2 p h3 hC heps hepsL hm k hk a hθ
    simp only [id_eq] at hd hdet
    have hd' : Channel.outputDensity prior s x≤Real.exp (3/2)*
        ((coarseAuxiliarySegmentDeriv prior hJ s h Cstar (k,a) θ x).det*
          Channel.outputDensity prior (s+3*h) (f x)) := hd.trans_eq (by dsimp only [f]; ring)
    have he := ENNReal.ofReal_le_ofReal hd'
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_mul hdet.le] at he
    exact he
  have hmap : ((volume.restrict S).withDensity q0).map f≤
      C • ((volume.restrict S).withDensity (fun x => j x*qt (f x))).map f := by
    have hm : ((volume.restrict S).withDensity q0).map f≤
        ((volume.restrict S).withDensity (C • (fun x => j x*qt (f x)))).map f :=
      Measure.map_mono (withDensity_mono hpoint) hf
    have hs := withDensity_smul' (μ := volume.restrict S) C (fun x => j x*qt (f x))
      (show C≠∞ from ENNReal.ofReal_ne_top)
    rw [hs,Measure.map_smul C hf.aemeasurable] at hm
    exact hm
  have hjac := coarseAuxiliarySegment_kept_jacobian_pushforward prior hprior hJ s h Cstar eps L b d1
    g0 g1 gs h0 h1 hgs p h3 hC heps hepsL A hA m hm k hk a θ hθ
  have himg := coarseAuxiliarySegment_kept_image_measurable prior hprior hJ s h Cstar eps L b d1
    g0 g1 gs h0 h1 hgs p h3 hC heps hepsL A hA m hm k hk a θ hθ
  have heq : ((volume.restrict S).withDensity (fun x => j x*qt (f x))).map f=
      (Channel.outputLaw prior (s+3*h)).restrict (f '' S) := by
    rw [map_withDensity_mul_comp _ f j qt hf hj ht]
    change (((volume.restrict S).withDensity j).map f).withDensity qt=_
    rw [hjac,Channel.outputLaw_eq_withDensity,restrict_withDensity himg]
  rw [Channel.outputLaw_eq_withDensity,restrict_withDensity hS]
  exact hmap.trans (heq ▸ smul_le_smul_left C (Measure.restrict_le_self))

end SqrtDiffusion.Algorithm.Execution
