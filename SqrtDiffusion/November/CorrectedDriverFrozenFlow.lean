import SqrtDiffusion.November.CorrectedDriverSharedPrefix
import SqrtDiffusion.November.PersistenceAdditiveSolution
import SqrtDiffusion.November.PersistenceFirstOverflow

set_option warningAsError true
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" => VectorPath a b ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

def unitDrift (η a b : ℝ) (r : ℝ) (z : E) := (b-a) • backwardDrift π₀ η (b-(b-a)*r) z

theorem unitDrift_field {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0≤η) (e1 : η≤1) (hab : a≤b) : PersistenceField (unitDrift π₀ η a b) 1 := by
  let T := b-a
  have tp : 0≤T := sub_nonneg.mpr hab
  let K : ℝ×E→E := fun p => posteriorMean π₀ (b-T*p.1) p.2
  have m := continuous_posteriorMean_joint π₀ (memLp_prior_of_nn_moment π₀ hm)
  have ck : Continuous K := m.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd)
  refine ⟨(ck.neg.add ((ck.sub continuous_snd).const_smul η)).const_smul T,?_,?_⟩
  · intro M
    obtain ⟨L,lip⟩ := exists_reverseDrift_uniform_lipschitz π₀ (memLp_prior_of_nn_moment π₀ hm) 0 a b M
    refine ⟨⟨T*(η+(1-η)*L),mul_nonneg tp (add_nonneg ep (mul_nonneg (sub_nonneg.mpr e1) L.2))⟩,?_⟩
    intro u hu
    have uv : b-T*u∈Icc a b := ⟨by dsimp [T];nlinarith [mul_nonneg tp (sub_nonneg.mpr hu.2)],by nlinarith [mul_nonneg tp hu.1]⟩
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x hx y hy
    have mean := lipschitzOnWith_iff_norm_sub_le.mp (lip (b-T*u) uv) hx hy
    simp only [reverseDrift,add_zero,one_smul,zero_smul,sub_zero] at mean
    let m := posteriorMean π₀ (b-T*u)
    change ‖T • backwardDrift π₀ η _ x-T • backwardDrift π₀ η _ y‖≤T*(η+(1-η)*L)*‖x-y‖
    rw [←smul_sub,backward_drift_score,backward_drift_score,norm_smul,Real.norm_of_nonneg tp]
    have eq : ((-η) • x-(1-η) • m x)-((-η) • y-(1-η) • m y)=
        (-η) • (x-y)-(1-η) • (m x-m y) := by simp only [smul_sub];abel
    rw [eq,mul_assoc];apply mul_le_mul_of_nonneg_left _ tp
    apply (norm_sub_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ep,Real.norm_of_nonneg (sub_nonneg.mpr e1)]
    nlinarith only [mul_le_mul_of_nonneg_left mean (sub_nonneg.mpr e1)]
  · let C := 7*(signalGrowthRadius b D+1)
    have gr := signalGrowthRadius_pos b hD
    have cp : 0≤C := by dsimp [C];linarith
    refine ⟨T*C,T*C,mul_nonneg tp cp,mul_nonneg tp cp,?_⟩
    intro r hr x
    have upper : b-T*r≤b := sub_le_self _ (mul_nonneg tp hr.1)
    have g := posteriorMean_linear_growth π₀ hD hm b upper x
    change ‖T • backwardDrift π₀ η (b-T*r) x‖≤_
    rw [norm_smul,Real.norm_of_nonneg tp,backward_drift_score,show T*C+T*C*‖x‖=T*(C*(1+‖x‖)) by ring]
    apply mul_le_mul_of_nonneg_left _ tp
    apply (norm_sub_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ep,Real.norm_of_nonneg (sub_nonneg.mpr e1)]
    have p := mul_le_of_le_one_left (norm_nonneg x) e1
    have q := mul_le_of_le_one_left (norm_nonneg (posteriorMean π₀ (b-T*r) x)) (by linarith : 1-η≤1)
    dsimp [C];nlinarith only [p,q,g,gr, mul_nonneg gr.le (norm_nonneg x)]

/-- Deterministic strong backward flow on the unit prefix clock, with
independently variable initial endpoint and fixed corrected forcing. -/
def frozenSolve {D η : ℝ} (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0≤η) (e1 : η≤1) (hab : a≤b) (z : E) (noise : C(I,E)) : C(I,E) :=
  persistenceSolve (zero_le_one : (0:ℝ)≤1) (unitDrift_field π₀ hD hm ep e1 hab)
    (ContinuousMap.const I z + sqrt (2*η) • noise)

theorem frozenSolve_measurable {D η : ℝ} (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0≤η) (e1 : η≤1) (hab : a≤b) :
    Measurable (fun p : E × C(I,E) => frozenSolve π₀ hD hm ep e1 hab p.1 p.2) := by
  apply (persistenceSolve zero_le_one (unitDrift_field π₀ hD hm ep e1 hab)).measurable.comp
  apply ContinuousMap.measurable_iff_eval.mpr;intro r
  exact measurable_fst.add (((ContinuousMap.measurable_eval r).comp measurable_snd).const_smul (sqrt (2*η)))

/-- Every spatial path is recovered from its endpoint and extracted driver,
so freezing the driver retains the actual reversed spatial history. -/
theorem frozenSolve_recovers_path {D η : ℝ} (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0<η) (e1 : η≤1) (hab : a≤b) (x : Path) :
    frozenSolve π₀ hD hm ep.le e1 hab (x ⟨b,hab,le_rfl⟩)
      (driverFromPath π₀ (memLp_prior_of_nn_moment π₀ hm) η hab x)=x.comp (reversedClock hab) := by
  let T := b-a
  let f := unitDrift π₀ η a b
  let hf : PersistenceField f 1 := unitDrift_field π₀ hD hm ep.le e1 hab
  let e := persistenceSolve zero_le_one hf
  let X := x.comp (reversedClock hab)
  let g := fun v => backwardDrift π₀ η v (forcingExtension hab x v)
  let sig := sqrt (2*η)
  have nz : sig≠0 := (sqrt_pos.mpr (by positivity)).ne'
  apply e.symm.injective
  change e.symm (e _) = e.symm X
  rw [e.symm_apply_apply]
  ext r : 1
  let s := reversedClock hab r
  have transform :
      (∫ v in (0:ℝ)..r.val,f v (forcingExtension zero_le_one X v))=∫ u in s.val..b,g u := by
    calc
      _=∫ v in (0:ℝ)..r.val,T • g (b-T*v) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le r.2.1] at hv
        have inI : v∈Icc (0:ℝ) 1 := ⟨hv.1,hv.2.trans r.2.2⟩
        have tmem : b-T*v∈Icc a b := (reversedClock hab ⟨v,inI⟩).2
        dsimp only [f,unitDrift,g];rw [forcingExtension_of_mem _ X inI,forcingExtension_of_mem hab x tmem];rfl
      _ = _ := by
        rw [intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_left (fun v => g (b-v)) T,
          mul_zero,intervalIntegral.integral_comp_sub_left,sub_zero]
        rfl
  change x ⟨b,hab,le_rfl⟩ + sig • (sig⁻¹ • ((x s-x ⟨b,hab,le_rfl⟩)+∫ v in b..s.val,g v)) =
    x s-(∫ v in (0:ℝ)..r.val,f v (forcingExtension zero_le_one X v))
  rw [transform,smul_smul,mul_inv_cancel₀ nz,one_smul,intervalIntegral.integral_symm (a:=b)]
  abel

end SqrtDiffusion.November.CorrectedDriver
