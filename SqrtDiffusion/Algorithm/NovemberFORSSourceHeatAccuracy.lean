import SqrtDiffusion.Algorithm.NovemberFORSSourcePhysicalAverage
import SqrtDiffusion.Algorithm.NovemberFORSGaussianPathFTC
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLBayes

/-! The F.3 numerical row bound on an actual heat bridge, before replacing
the two exact fixed-hot Bayes identities. All dimensional dependence is
intrinsic and all constants are absolute. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Simulation SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def sourceNumericalMesh : ℝ := 4096*(1+2000)
def optimalClippedReference (π : Measure V) [IsFiniteMeasure π] (v u : ℝ) (y : V) :=
  let g := idealProposalCenter π v u y
  let τ := pairVariance v u
  (CCDR.forsGaussian g τ).tilted (CCDR.clippedMean (factorLaw d) 1 (truePathMark π v u y g τ))

local instance (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) :
    IsProbabilityMeasure (Oracle.physicalOutputLaw π u) := by
  unfold Oracle.physicalOutputLaw
  apply Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable |>.mpr
  infer_instance

theorem source_pairVariance_time (v u ell : ℝ) (_hvu : v<u) :
    sourceFieldCoef (pairVariance v u) (Oracle.noiseVariance u)⁻¹ ell * Oracle.noiseVariance v =
      (4*(8*Real.pi^2/27))*(heatDelta v u/Oracle.noiseVariance u)*ell^2 := by
  let T := Oracle.noiseVariance v
  let t := Oracle.noiseVariance u
  let Δ := heatDelta v u
  have ht : 0 < t := Real.exp_pos _
  have hT : 0 < T := Real.exp_pos _
  have hD : Δ+t=T := by dsimp only [Δ,heatDelta,T,t]; ring
  have hpair : pairVariance v u = Δ*t/T := by change Δ*t/(Δ+t)=_; rw [hD]
  rw [hpair]; unfold sourceFieldCoef
  change 4*ell^2*t⁻¹^2*(8*Real.pi^2/27)*(Δ*t/T)*T=4*(8*Real.pi^2/27)*(Δ/t)*ell^2
  field_simp [ht.ne',hT.ne']

set_option maxHeartbeats 1900000 in
theorem physicalHeat_F3_accuracy_of_Bayes_seed (π : Measure V) [IsProbabilityMeasure π]
    {v u δ ds s : ℝ} (hvu : v<u) (hδ : 0<δ) (hv : v≤ -Real.log δ/2)
    (hd : 1≤ds) (hds : Channel.intrinsicDimension (Fintype.card (Fin d)) δ π.support ≤ ds)
    (hs : 1≤s)
    (hmesh : sourceNumericalMesh*(ds*s+s^2)*heatDelta v u ≤ Oracle.noiseVariance u)
    (hP : ∀ᵐ y ∂Oracle.physicalOutputLaw π v, (heatBridgeJoint π v u).condKernel y =
      (CCDR.forsGaussian (idealProposalCenter π v u y) (pairVariance v u)).tilted
        (CCDR.markMean (factorLaw d) (truePathMark π v u y (idealProposalCenter π v u y) (pairVariance v u))))
    (hdom : ∀ᵐ y ∂Oracle.physicalOutputLaw π v, (∃ c : ℝ≥0∞, c≠∞ ∧
      CCDR.forsGaussian (idealProposalCenter π v u y) (pairVariance v u) ≤ c • (heatBridgeJoint π v u).condKernel y) ∨
        Integrable (fun x=>Real.exp (sourceFieldCoef (pairVariance v u) (Oracle.noiseVariance u)⁻¹ (16+2*s)*
          ‖heatDenoiser π u x-heatDenoiser π v y‖^2)) (CCDR.forsGaussian (idealProposalCenter π v u y) (pairVariance v u))) :
    (∫⁻ y, klDiv ((heatBridgeJoint π v u).condKernel y) (optimalClippedReference π v u y)
      ∂Oracle.physicalOutputLaw π v) ≤ ENNReal.ofReal (Real.exp (-s)) := by
  let ell := 16+2*s
  let τ := pairVariance v u
  let t := Oracle.noiseVariance u
  let T := Oracle.noiseVariance v
  let r := heatDelta v u/t
  let C := sourceFieldCoef τ t⁻¹ ell
  let D := Channel.intrinsicDimension (Fintype.card (Fin d)) δ π.support
  let F := fun (y x : V)=>heatDenoiser π u x-heatDenoiser π v y
  let g := idealProposalCenter π v u
  let K := (heatBridgeJoint π v u).condKernel
  let hot := Oracle.physicalOutputLaw π v
  have ht : 0<t := Real.exp_pos _
  have hT : 0<T := Real.exp_pos _
  have hΔ := heatDelta_pos_of_clock hvu
  have hτ : 0≤τ := by
    change 0≤ heatDelta v u*t/(heatDelta v u+t)
    positivity
  have hr : 0≤r := div_nonneg hΔ.le ht.le
  have hC0 : 0≤C := by dsimp only [C,sourceFieldCoef]; positivity
  have hr' : 4096*(1+(2000:ℝ))*(ds*s+s^2)*r≤1 := by
    change 4096*(1+(2000:ℝ))*(ds*s+s^2)*(heatDelta v u/t)≤1
    rw [←mul_div_assoc,div_le_one ht]
    exact hmesh
  obtain ⟨hℓ,hsmall,_,hβ⟩ := CCDR.clip_bootstrap_calibration (C:=2000) (by norm_num) hr hd hs hr'
  have hπ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  have hγ : 4*(8*Real.pi^2/27)≤20 := by nlinarith only [hπ]
  have hCT : C*T ≤ 20*r*ell^2 := calc
    _ = (4*(8*Real.pi^2/27))*r*ell^2 := source_pairVariance_time v u ell hvu
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ hr) (sq_nonneg _)
  have hCT0 : 0≤C*T := mul_nonneg hC0 hT.le
  have he0 := mul_nonneg hr (sq_nonneg ell)
  have hscale : C*T≤1/32 := by nlinarith only [hCT,hsmall,he0]
  have hDim : 512*C*T*D ≤ 12*2000*r*ell^2*ds := by
    have h₁ := mul_le_mul_of_nonneg_left hds (mul_nonneg (by norm_num : 0≤(512:ℝ)) hCT0)
    have h₂ := mul_le_mul_of_nonneg_right hCT (zero_le_one.trans hd)
    have h₃ := mul_nonneg he0 (zero_le_one.trans hd)
    change D ≤ ds at hds
    nlinarith only [h₁,h₂,h₃]
  have hbudget : 4*Real.exp (8-4*ell)*Real.exp (512*C*T*D) ≤ Real.exp (-2*s)/4 := by
    rw [mul_assoc,←Real.exp_add]
    have hexp := Real.exp_le_exp.mpr (by linarith only [hDim] :
      8-4*ell+512*C*T*D ≤ 16-4*ell+12*2000*r*ell^2*ds)
    apply le_trans _ hβ
    linarith only [hexp,Real.exp_nonneg (8-4*ell+512*C*T*D)]
  have hS (w : ℝ) : Measurable (Oracle.physicalScore π w) := by
    have H : Measurable (fun x : V => exactVarianceScore π (Oracle.noiseVariance w) x) :=
      (measurable_exactVarianceScore π).of_uncurry_left
    simpa only [exactVarianceScore_at_time] using H
  have hD (u : ℝ) : Measurable (heatDenoiser π u) :=
    measurable_id.add ((measurable_const_smul _).comp (hS u))
  have hg : Measurable g := measurable_id.add ((measurable_const_smul _).comp (hS v))
  have hF : Measurable (Function.uncurry F) := ((hD u).comp measurable_snd).sub ((hD v).comp measurable_fst)
  have hJoint : hot ⊗ₘ K = heatBridgeJoint π v u := by
    change Oracle.physicalOutputLaw π v ⊗ₘ (heatBridgeJoint π v u).condKernel = _
    rw [←heatBridgeJoint_fst π hvu.le]
    exact Measure.disintegrate _ _
  have hM := physicalIncrement_MGF_intrinsic π hδ hvu.le hv hC0 hscale
  rw [←hJoint] at hM
  exact sourceField_marginal_accuracy_seed hot K g hg hτ (inv_nonneg.mpr ht.le) hℓ (zero_le_one.trans hs)
    F hF hP hdom (Real.exp_nonneg _) hM hbudget

theorem physicalHeat_F3_accuracy_of_Bayes (π : Measure V) [IsProbabilityMeasure π]
    {v u δ ds s : ℝ} (hvu : v<u) (hδ : 0<δ) (hv : v≤ -Real.log δ/2)
    (hd : 1≤ds) (hds : Channel.intrinsicDimension (Fintype.card (Fin d)) δ π.support ≤ ds)
    (hs : 1≤s)
    (hmesh : sourceNumericalMesh*(ds*s+s^2)*heatDelta v u ≤ Oracle.noiseVariance u)
    (hP : ∀ᵐ y ∂Oracle.physicalOutputLaw π v, (heatBridgeJoint π v u).condKernel y =
      (CCDR.forsGaussian (idealProposalCenter π v u y) (pairVariance v u)).tilted
        (CCDR.markMean (factorLaw d) (truePathMark π v u y (idealProposalCenter π v u y) (pairVariance v u))))
    (hdom : ∀ᵐ y ∂Oracle.physicalOutputLaw π v, ∃ c : ℝ≥0∞, c≠∞ ∧
      CCDR.forsGaussian (idealProposalCenter π v u y) (pairVariance v u) ≤ c • (heatBridgeJoint π v u).condKernel y) :
    (∫⁻ y, klDiv ((heatBridgeJoint π v u).condKernel y) (optimalClippedReference π v u y)
      ∂Oracle.physicalOutputLaw π v) ≤ ENNReal.ofReal (Real.exp (-s)) := by
  exact physicalHeat_F3_accuracy_of_Bayes_seed π hvu hδ hv hd hds hs hmesh hP (hdom.mono fun _ hx=>Or.inl hx)

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
