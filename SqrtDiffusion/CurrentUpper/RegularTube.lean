import SqrtDiffusion.CurrentUpper.RegularFlow

/-! Uniform posterior controls on a full ball about every point of a
literal regular flow. Pairwise Lipschitz control uses two spatial shifts. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
variable {ι : Type} [Fintype ι]

def regularTubeBudget : ℝ := max 1 (2*eulerNeighborhoodConstant)
def regularTubeExponent : ℝ := eulerNeighborhoodExponent/4
def regularTubeRadius : ℝ := min (spatialShiftPrecisionConstant eulerNeighborhoodExponent)
  (spatialShiftPrecisionConstant regularTubeExponent/4)
def regularTubeConstant (Creg : ℝ) : ℝ := max (4*regularTubeBudget) (16*Creg)

theorem regularTube_constants_pos :
    1≤regularTubeBudget ∧ 0<regularTubeExponent ∧ 0<regularTubeRadius := by
  have hc := eulerNeighborhood_constants_pos.2.1
  exact ⟨le_max_left _ _,div_pos hc (by norm_num),
    lt_min (spatialShift_constants_pos hc).2.1
      (div_pos (spatialShift_constants_pos (show 0<regularTubeExponent from div_pos hc (by norm_num))).2.1 (by norm_num))⟩

/-- Full-ball regularity, with genuine exponential integrability and
pairwise mean Lipschitz control at every pair of points in that ball. -/
theorem regular_flow_tube
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h ell D lev Creg radius : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z : EuclideanSpace ℝ ι)
    (hz : RegularPoint prior (s:=s) hDprior hm hh ell D lev Creg z)
    (hD : 1≤D) (hlev : 1≤lev) (hCreg : 1≤Creg)
    (hshort : h≤eulerNeighborhoodTime) (hsize : h^2*lev≤1)
    (hsmall : radius*Real.sqrt (regularTubeBudget*D)≤regularTubeRadius)
    {τ : ℝ} (hτ : τ∈Icc 0 h) :
    let center := exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z τ
    (∀ y,‖y-center‖≤radius →
      Integrable (fun w => Real.exp (regularTubeExponent*‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) y w‖^2))
        (SqrtDiffusion.Channel.posterior prior (s+τ) y) ∧
      (∫ w,Real.exp (regularTubeExponent*‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) y w‖^2)
        ∂SqrtDiffusion.Channel.posterior prior (s+τ) y)≤Real.exp (regularTubeConstant Creg*D) ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+τ) y))≤regularTubeConstant Creg*lev) ∧
    (∀ y y',‖y-center‖≤radius → ‖y'-center‖≤radius →
      ‖SqrtDiffusion.Channel.posteriorMean prior (s+τ) y'-SqrtDiffusion.Channel.posteriorMean prior (s+τ) y‖≤
        regularTubeConstant Creg*lev*‖y'-y‖) := by
  intro center
  let K := regularTubeBudget*D
  let L := Creg*lev
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le regularTube_constants_pos.1 hD
  have hL : 1≤L := one_le_mul_of_one_le_of_one_le hCreg hlev
  have hrad := regular_flow_radial_moment prior hDprior hm hh z hz hD (zero_le_one.trans hlev) hshort hsize hτ
  have hbudget : (∫ w,Real.exp (eulerNeighborhoodExponent*‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) center w‖^2)
      ∂SqrtDiffusion.Channel.posterior prior (s+τ) center)≤Real.exp K :=
    hrad.2.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hD)))
  have hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+τ) center))≤L :=
    regular_covariance_closed prior hDprior hm hh z hz hτ
  have hbase (y : EuclideanSpace ℝ ι) (hy : ‖y-center‖≤radius) :
      Integrable (fun w => Real.exp (regularTubeExponent*‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) y w‖^2))
        (SqrtDiffusion.Channel.posterior prior (s+τ) y) ∧
      (∫ w,Real.exp (regularTubeExponent*‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) y w‖^2)
        ∂SqrtDiffusion.Channel.posterior prior (s+τ) y)≤Real.exp (4*K) ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+τ) y))≤4*L := by
    have hs : ‖y-center‖*Real.sqrt K≤spatialShiftPrecisionConstant eulerNeighborhoodExponent :=
      (mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg K)).trans
        (hsmall.trans (min_le_left _ _))
    have ht := (spatial_shift prior (s+τ) center (y-center)
      eulerNeighborhood_constants_pos.2.1 hK hL hrad.1 hbudget hcov hs).1 1 ⟨by norm_num,le_rfl⟩
    simpa only [one_smul,add_sub_cancel,regularTubeExponent] using ht
  have hfour : 4*K≤regularTubeConstant Creg*D := by
    dsimp only [K]
    calc
      4*(regularTubeBudget*D)=(4*regularTubeBudget)*D := by ring
      _≤regularTubeConstant Creg*D := mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hD)
  refine ⟨?_,?_⟩
  · intro y hy
    have hb := hbase y hy
    refine ⟨hb.1,hb.2.1.trans (Real.exp_le_exp.2 hfour),hb.2.2.trans ?_⟩
    dsimp only [L]
    have hc : 4*Creg≤regularTubeConstant Creg :=
      (by nlinarith only [hCreg] : 4*Creg≤16*Creg).trans (le_max_right _ _)
    nlinarith only [mul_le_mul_of_nonneg_right hc (zero_le_one.trans hlev)]
  · intro y y' hy hy'
    have hb := hbase y hy
    have hd : ‖y'-y‖≤2*radius := by
      calc
        ‖y'-y‖=‖(y'-center)-(y-center)‖ := by congr 1; abel
        _≤‖y'-center‖+‖y-center‖ := norm_sub_le _ _
        _≤2*radius := by linarith
    have hs : ‖y'-y‖*Real.sqrt (4*K)≤spatialShiftPrecisionConstant regularTubeExponent := by
      have hh := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg (4*K))
      have hsqrt : Real.sqrt (4*K)=2*Real.sqrt K := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
        rw [show Real.sqrt (4:ℝ)=2 by
          rw [show (4:ℝ)=2*2 by norm_num,Real.sqrt_mul_self (by norm_num : (0:ℝ)≤2)]]
      rw [hsqrt] at hh ⊢
      have ht : radius*Real.sqrt K≤spatialShiftPrecisionConstant regularTubeExponent/4 :=
        hsmall.trans (min_le_right _ _)
      nlinarith only [hh,ht]
    have hm' := (spatial_shift prior (s+τ) y (y'-y) regularTube_constants_pos.2.1
      (by linarith only [hK] : 1≤4*K) (by linarith only [hL] : 1≤4*L)
      hb.1 hb.2.1 hb.2.2 hs).2
    simp only [add_sub_cancel] at hm'
    refine hm'.trans ?_
    have hc : 16*Creg≤regularTubeConstant Creg := le_max_right _ _
    have hv := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hlev)
    have hw := mul_le_mul_of_nonneg_right hv (norm_nonneg (y'-y))
    dsimp only [L] at hm' ⊢
    nlinarith only [hw]

end SqrtDiffusion.CurrentUpper
