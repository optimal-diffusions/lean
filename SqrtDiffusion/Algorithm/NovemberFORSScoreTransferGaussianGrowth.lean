import SqrtDiffusion.Algorithm.NovemberFORSPhysicalIncrementMGF
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferGaussian
import SqrtDiffusion.Diffusion.PosteriorLinearGrowth
import SqrtDiffusion.Channel.GaussianNormSquareMGF
import SqrtDiffusion.Algorithm.Execution.ExactVarianceScore

/-! Gaussian exponential integrability needed only to start the F.3
bootstrap. The real dimension and the hot point may affect the finite
prefactor, but the coefficient threshold for the cold variance does not. -/
noncomputable section
set_option maxHeartbeats 2300000
open MeasureTheory ProbabilityTheory SqrtDiffusion.Simulation SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem heatDenoiser_measurable_forGrowth (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) :
    Measurable (heatDenoiser π u) := by
  have hf : Measurable (fun x : V => (Oracle.noiseVariance u,x)) := measurable_const.prodMk measurable_id
  have hs := (measurable_exactVarianceScore π).comp hf
  have hss : Measurable (fun x => Oracle.physicalScore π u x) := by
    simpa only [Function.comp_def,Function.uncurry_def,exactVarianceScore_at_time] using hs
  change Measurable (fun x : V => x+Oracle.noiseVariance u • Oracle.physicalScore π u x)
  fun_prop

/-- Norm growth with universal slope six in the actual physical position. -/
theorem heatDenoiser_physical_linear_growth (π : Measure V) [IsProbabilityMeasure π]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal D)
    (u : ℝ) (x : V) :
    ‖heatDenoiser π u x‖ ≤ 6*‖x‖ +
      6*Oracle.noiseScale u*(Diffusion.signalGrowthRadius u D+1) := by
  let s := Oracle.noiseScale u
  let R := Diffusion.signalGrowthRadius u D
  have hs : 0<s := Oracle.noiseScale_pos _
  have he := heatDenoiser_physicalScale π u (s⁻¹ • x)
  change heatDenoiser π u (s • s⁻¹ • x) = s • Channel.posteriorMean π u (s⁻¹ • x) at he
  rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul] at he
  have hm' := Diffusion.posteriorMean_linear_growth π hD hm u (u:=u) le_rfl (s⁻¹ • x)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le)] at hm'
  change ‖Channel.posteriorMean π u (s⁻¹ • x)‖≤6*(s⁻¹*‖x‖+R+1) at hm'
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.le]
  calc
    _ ≤ s*(6*(s⁻¹*‖x‖+R+1)) := mul_le_mul_of_nonneg_left hm' hs.le
    _ = _ := by
      change s*(6*(s⁻¹*‖x‖+R+1)) = 6*‖x‖+6*s*(R+1)
      field_simp
      ring

set_option maxHeartbeats 3300000 in
/-- Start the F.3 clipped-row bootstrap directly under the affine Gaussian
proposal. No pointwise global lower domination of the true conditional
density and no additional prior moments are required. -/
theorem gaussian_integrable_exp_heatDenoiser_diff_sq (π : Measure V) [IsProbabilityMeasure π]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal D)
    (u v : ℝ) (y g : V) {τ c : ℝ} (hτ : 0≤τ) (hc : 0≤c)
    (hsmall : 72*c*τ < 1/2) :
    Integrable (fun x => Real.exp (c*‖heatDenoiser π u x-heatDenoiser π v y‖^2))
      (CCDR.forsGaussian g τ) := by
  let s := Oracle.noiseScale u
  let R := Diffusion.signalGrowthRadius u D
  let C := 6*‖g‖+6*s*(R+1)+‖heatDenoiser π v y‖
  let A := fun z : V => g+Real.sqrt τ • z
  let f := fun x : V => Real.exp (c*‖heatDenoiser π u x-heatDenoiser π v y‖^2)
  have hs : 0<s := Oracle.noiseScale_pos _
  have hR : 0≤R := (Diffusion.signalGrowthRadius_pos u hD).le
  have hC : 0≤C := by dsimp only [C]; positivity
  have hmA : Measurable A := by dsimp only [A]; fun_prop
  have hmf : Measurable f := (measurable_const.mul
    (((heatDenoiser_measurable_forGrowth π u).sub measurable_const).norm.pow_const 2)).exp
  change Integrable f ((stdGaussian V).map A)
  rw [integrable_map_measure hmf.aestronglyMeasurable hmA.aemeasurable]
  have hI := Channel.integrable_stdGaussian_exp_norm_sq (ι:=Fin d) (72*c*τ) hsmall
  refine (hI.const_mul (Real.exp (2*c*C^2))).mono' (hmf.comp hmA).aestronglyMeasurable ?_
  filter_upwards [] with z
  let a := 6*Real.sqrt τ*‖z‖
  have hpos : 0≤a := by dsimp only [a]; positivity
  have hAz : ‖A z‖ ≤ ‖g‖+Real.sqrt τ*‖z‖ := by
    simpa only [A,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg τ)] using
      norm_add_le g (Real.sqrt τ • z)
  have hden : ‖heatDenoiser π u (A z)-heatDenoiser π v y‖ ≤ a+C := by
    calc
      _ ≤ ‖heatDenoiser π u (A z)‖+‖heatDenoiser π v y‖ := norm_sub_le _ _
      _ ≤ (6*‖A z‖+6*s*(R+1))+‖heatDenoiser π v y‖ :=
        add_le_add (heatDenoiser_physical_linear_growth π hD hm u (A z)) le_rfl
      _ ≤ (6*(‖g‖+Real.sqrt τ*‖z‖)+6*s*(R+1))+‖heatDenoiser π v y‖ := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hAz (by norm_num)) le_rfl) le_rfl
      _ = _ := by dsimp only [a,C]; ring
  have hsq : ‖heatDenoiser π u (A z)-heatDenoiser π v y‖^2 ≤ 72*τ*‖z‖^2+2*C^2 := by
    calc
      _ ≤ (a+C)^2 := pow_le_pow_left₀ (norm_nonneg _) hden 2
      _ ≤ 2*(a^2+C^2) := by nlinarith only [sq_nonneg (a-C)]
      _ = _ := by
        dsimp only [a]
        rw [mul_pow, mul_pow, Real.sq_sqrt hτ]
        ring
  change ‖Real.exp (c*‖heatDenoiser π u (A z)-heatDenoiser π v y‖^2)‖ ≤
    Real.exp (2*c*C^2)*Real.exp ((72*c*τ)*‖z‖^2)
  rw [Real.norm_eq_abs,Real.abs_exp,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hsq hc
  linarith only [h]

/-- The Gaussian prerequisite is automatically weaker than the actual
hot-marginal MGF constraint on an ordinary fine heat mesh. -/
theorem gaussian_integrable_exp_heatDenoiser_pair_diff_sq_of_hot_budget
    (π : Measure V) [IsProbabilityMeasure π]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal D)
    {u v : ℝ} (hvu : v<u) (y g : V) {c : ℝ} (hc : 0≤c)
    (hcT : c*Oracle.noiseVariance v≤1/32)
    (hmesh : 8*(Oracle.noiseVariance v-Oracle.noiseVariance u)≤Oracle.noiseVariance u) :
    Integrable (fun x => Real.exp (c*‖heatDenoiser π u x-heatDenoiser π v y‖^2))
      (CCDR.forsGaussian g (pairVariance v u)) := by
  let t := Oracle.noiseVariance u
  let T := Oracle.noiseVariance v
  let δ := T-t
  let τ := pairVariance v u
  have ht : 0<t := Real.exp_pos _
  have hT : 0<T := Real.exp_pos _
  have hlt : t<T := Real.exp_lt_exp.mpr (by linarith only [hvu])
  have hδ : 0≤δ := (sub_nonneg.mpr hlt.le)
  have heq : τ = δ*t/T := by
    change δ*t/(δ+t) = δ*t/T
    rw [show δ+t=T by dsimp only [δ]; ring]
  have hτ : 0≤τ := heq.symm ▸ div_nonneg (mul_nonneg hδ ht.le) hT.le
  have hτδ : τ≤δ := by
    rw [heq]
    exact (div_le_iff₀ hT).mpr (mul_le_mul_of_nonneg_left hlt.le hδ)
  have hT8 : τ≤T/8 := by
    change 8*δ≤t at hmesh
    linarith only [hmesh,hτδ,hlt]
  have hsmall : 72*c*τ<1/2 := by
    calc
      _ ≤ (72/8)*(c*T) := by nlinarith only [mul_le_mul_of_nonneg_left hT8 hc]
      _ ≤ (72/8)*(1/32 : ℝ) := mul_le_mul_of_nonneg_left hcT (by norm_num)
      _ < _ := by norm_num
  exact gaussian_integrable_exp_heatDenoiser_diff_sq π hD hm u v y g hτ hc hsmall

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
