import SqrtDiffusion.November.PersistenceRealGuideMass
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The differentiated real posterior log density along the probability flow. -/
def persistenceFlowScore (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ) (z x : E) : ℝ :=
  ⟪z-exp s • x,posteriorFluctuation π₀ s z x⟫_ℝ+operatorTrace (posteriorCovariance π₀ s z)

private theorem tail_weight {k : ℝ} (hk : 0<k) (S cut W : ℝ) (hW : 0≤W) :
    W*max (S-cut) 0≤((2/k)*exp (-(k*cut/4)))*(W^2+exp (k*S/2)) := by
  let f := (4/k)*exp (-(k*cut/4))
  have f0 : 0≤f := by dsimp [f];positivity
  have pw : max (S-cut) 0≤f*exp (k*S/4) := by
    apply max_le _ (mul_nonneg f0 (exp_pos _).le)
    dsimp only [f];rw [mul_assoc,←exp_add]
    have e := add_one_le_exp (-(k*cut/4)+k*S/4)
    have h := mul_le_mul_of_nonneg_left e (show 0≤4/k by positivity)
    apply le_trans _ h
    field_simp;linarith
  have eq : exp (k*S/4)^2=exp (k*S/2) := by rw [pow_two,←exp_add];congr 1;ring
  have young : 2*(W*exp (k*S/4))≤W^2+exp (k*S/2) := by rw [←eq];nlinarith only [sq_nonneg (W-exp (k*S/4))]
  have comp := mul_le_mul_of_nonneg_left young (show 0≤(2/k)*exp (-(k*cut/4)) by positivity)
  apply (mul_le_mul_of_nonneg_left pw hW).trans
  dsimp only [f];convert comp using 1; ring

/-- Positive excess of the material score, weighted with the posterior second
moment needed to transport a covariance. The only restriction is instantaneous. -/
theorem persistence_flow_excess_on_good (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) {s K k cut V L : ℝ} (hK : 1≤K) (hk : 0<k) (hL : 0≤L)
    (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L) (small : k*L≤1/2) (prec : k^2/2≤1/32) :
    let W := fun z x => 1+V^2+‖posteriorFluctuation π₀ s z x‖^2
    let F := persistenceFlowScore π₀ s
    (∫⁻ z in S,(∫⁻ x,ENNReal.ofReal (W z x*max (F z x-cut) 0) ∂posterior π₀ s z) ∂outputLaw π₀ s)
    ≤ENNReal.ofReal ((2/k)*exp (-(k*cut/4)))*
      (ENNReal.ofReal (2*(1+V^2)^2+2*(128*K)^2)+(1+ENNReal.ofReal (exp (2*k^2*L^2+16*k^2*K)))) := by
  intro W F
  let c := ENNReal.ofReal ((2/k)*exp (-(k*cut/4)))
  let B := 2*(1+V^2)^2+2*(128*K)^2
  let H := fun z => ∫⁻ x,ENNReal.ofReal (exp (k*F z x/2)) ∂posterior π₀ s z
  have signed := persistence_frozen_score_transport π₀ hπ (s:=s) (a:=1) (c:=0) hk.le zero_le_one hL S hS good low
    (by simpa using small) (by simpa using prec)
  have sh : (∫⁻ z in S,H z ∂outputLaw π₀ s)≤1+ENNReal.ofReal (exp (2*k^2*L^2+16*k^2*K)) := by
    dsimp only [H,F,persistenceFlowScore]
    simpa only [one_mul,zero_mul,add_zero,abs_zero,mul_zero,zero_add,one_pow,mul_one,show 32*(k^2/2)*K=16*k^2*K by ring] using signed
  have row z (hz : z∈S) : (∫⁻ x,ENNReal.ofReal (W z x*max (F z x-cut) 0) ∂posterior π₀ s z)≤c*(ENNReal.ofReal B+H z) := by
    let U := posteriorFluctuation π₀ s z
    let ν := posterior π₀ s z
    let G := fun x => 2*(1+V^2)^2+2*‖U x‖^4
    have iq : Integrable (fun x => ‖U x‖^4) ν := (memLp_posteriorFluctuation π₀ s z 4).integrable_norm_pow (by norm_num)
    have iG : Integrable G ν := (integrable_const _).add (iq.const_mul _)
    have U0 : ∀ x,0≤G x := fun x => by dsimp [G];positivity
    have gb : (∫⁻ x,ENNReal.ofReal (G x) ∂ν)≤ENNReal.ofReal B := by
      rw [←ofReal_integral_eq_lintegral_ofReal iG (ae_of_all _ U0)]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [G,B];rw [integral_add (integrable_const _) (iq.const_mul _),integral_const_mul (μ:=ν) 2 (fun x => ‖U x‖^4)]
      simp only [integral_const,probReal_univ,one_smul]
      linarith only [persistence_start_fourth π₀ hK (good hz)]
    calc
      _ ≤ ∫⁻ x,c*(ENNReal.ofReal (G x)+ENNReal.ofReal (exp (k*F z x/2))) ∂ν := by
        apply lintegral_mono;intro x
        dsimp only [c]; rw [←ENNReal.ofReal_add (U0 x) (exp_pos _).le,←ENNReal.ofReal_mul (show 0≤(2/k)*exp (-(k*cut/4)) by positivity)]
        apply ENNReal.ofReal_le_ofReal
        apply (tail_weight hk _ _ _ (show 0≤W z x by dsimp [W];positivity)).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [W,G,U];nlinarith only [sq_nonneg (1+V^2-‖posteriorFluctuation π₀ s z x‖^2)]
      _ = c*((∫⁻ x,ENNReal.ofReal (G x) ∂ν)+H z) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left' (show AEMeasurable (fun x => ENNReal.ofReal (G x)) ν from ENNReal.measurable_ofReal.comp_aemeasurable iG.aemeasurable)]
      _ ≤ _ := by gcongr
  apply (setLIntegral_mono' hS row).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const]
  apply mul_le_mul_right
  apply add_le_add _ sh
  exact (setLIntegral_le_lintegral _ _).trans_eq (by simp [B])
end SqrtDiffusion.November
