import SqrtDiffusion.CurrentUpper.DriftCoefficients

/-! The sharp source residual moment. The actual Gaussian posterior remainder
is kept as a genuine Lp function, with the endpoint defect coefficient intact. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Oracle
open scoped ENNReal

set_option maxHeartbeats 1600000 in
theorem referenceResidual_sharp_memLp {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {s eta tau p eps L : ℝ} (he0 : 0≤eta) (he1 : eta≤1)
    (ht0 : 0≤tau) (ht1 : tau≤1/8) (hp : 2≤p) (hL : 0≤L)
    (heq : eps=Real.sqrt (eta*L)) (x cache vel : EuclideanSpace ℝ (Fin d))
    (hcenter : ‖Channel.posteriorMean prior (s+lag eta tau) x-
      Real.exp (lag eta tau) • cache‖≤3*Real.sqrt L)
    (hdefect : (1-eta)*‖Channel.posteriorMean prior (s+lag eta tau) x-vel‖≤eps)
    (hT : MemLp (referencePosteriorError prior s eta tau x cache) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hTb : lpNorm (referencePosteriorError prior s eta tau x cache)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ (Fin d)))≤eps) :
    MemLp (referenceResidual prior s eta tau x cache vel) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      lpNorm (referenceResidual prior s eta tau x cache vel) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ (Fin d)))≤16*eps := by
  let μ:=stdGaussian (EuclideanSpace ℝ (Fin d))
  let q:=ENNReal.ofReal p
  let tilt:=referencePosteriorError prior s eta tau x cache
  let r:=referenceResidual prior s eta tau x cache vel
  let C:=4*eta*‖Channel.posteriorMean prior (s+lag eta tau) x-Real.exp (lag eta tau) • cache‖+
    (1-eta)*‖Channel.posteriorMean prior (s+lag eta tau) x-vel‖
  let major : EuclideanSpace ℝ (Fin d) → ℝ:=fun g => 3*‖tilt g‖+C
  have hp0 : 0<p:=by linarith only [hp]
  have hq0 : q≠0:=(ENNReal.ofReal_pos.mpr hp0).ne'
  have hq1 : 1≤q:=by
    change 1≤ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hp] : (1:ℝ)≤p)
  have hminus : 0≤1-eta:=sub_nonneg.mpr he1
  have hC0 : 0≤C:=by dsimp [C]; positivity
  have hM : MemLp major q μ := (hT.norm.const_smul (3:ℝ)).add (memLp_const C)
  have hpoint (g : EuclideanSpace ℝ (Fin d)) : ‖r g‖≤major g := by
    simpa only [r,referenceResidual,major,C,tilt,add_assoc] using
      norm_remaining_drift_sharp he0 he1 ht0 ht1 cache _ _ _ _ _
        (posteriorMean_at_referenceQuery prior s eta tau x cache g) (by abel)
  have hMeas : Measurable r := by
    have hquery : Measurable (fun g => estimateQuery (referenceTilt eta tau) x
        (Real.exp (lag eta tau) • cache) g):=by unfold estimateQuery; fun_prop
    have hm : Measurable (fun g : EuclideanSpace ℝ (Fin d) => Channel.posteriorMean prior (s+tau)
        (estimateQuery (referenceTilt eta tau) x (Real.exp (lag eta tau) • cache) g)) :=
      (measurable_posteriorMean prior).comp (measurable_const.prodMk hquery)
    exact (hm.const_smul (1+eta)).sub measurable_const
  have hrM : MemLp r q μ:=hM.mono' hMeas.aestronglyMeasurable (.of_forall hpoint)
  have hsqrt : eta*Real.sqrt L≤eps := by
    rw [heq]
    have H:=mul_le_mul_of_nonneg_right he1 (mul_nonneg he0 hL)
    have hsq : (eta*Real.sqrt L)^2=eta^2*L:=by rw [mul_pow,Real.sq_sqrt hL]
    nlinarith only [H,hsq,Real.sq_sqrt (mul_nonneg he0 hL),Real.sqrt_nonneg (eta*L),
      show (0:ℝ)≤eta*Real.sqrt L by positivity]
  have hCb : C≤13*eps := by
    have H:=mul_le_mul_of_nonneg_left hcenter (by positivity : 0≤4*eta)
    dsimp [C]
    nlinarith only [H,hdefect,hsqrt]
  have hscale : lpNorm (fun g => (3:ℝ)*‖tilt g‖) q μ=3*lpNorm tilt q μ := by
    change lpNorm ((3:ℝ) • (fun g => ‖tilt g‖)) q μ=_
    rw [lpNorm_const_smul,lpNorm_norm hT.aestronglyMeasurable]
    norm_num
    rfl
  have hc : lpNorm (fun _ : EuclideanSpace ℝ (Fin d) => C) q μ=C := by
    rw [lpNorm_const hq0 (NeZero.ne μ) C]
    simp [μ,Real.norm_eq_abs,abs_of_nonneg hC0]
  have hmajor:=lpNorm_add_le (g:=fun _ : EuclideanSpace ℝ (Fin d) => C) (hT.norm.const_smul (3:ℝ)) hq1
  change lpNorm major q μ≤lpNorm (fun g => (3:ℝ)*‖tilt g‖) q μ+lpNorm (fun _ : EuclideanSpace ℝ (Fin d) => C) q μ at hmajor
  rw [hscale,hc] at hmajor
  refine ⟨hrM,(lpNorm_mono_real hM hpoint).trans (hmajor.trans ?_)⟩
  change 3*lpNorm tilt q μ+C≤16*eps
  dsimp only [tilt,q,μ]
  nlinarith only [hTb,hCb]

end SqrtDiffusion.CurrentUpper
