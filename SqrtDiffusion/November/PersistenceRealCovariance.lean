import SqrtDiffusion.November.PersistenceRealFlowTilt
import SqrtDiffusion.November.PersistenceCovarianceRecenter
open MeasureTheory Real Set SqrtDiffusion.Channel SqrtDiffusion.Diffusion
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Mat" => EuclideanSpace ℝ (ι×ι)

/-- Covariance at the actual output point of a real displacement, with
no covariance premise at the later time. -/
theorem persistence_real_endpoint_covariance (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K V p ℓ L : ℝ} {z : E} (good : z∈startP1 π₀ s K) (hK : 1≤K) (hp : 2≤p)
    (τ : ℝ) (d : E) (ht : |τ|≤1/2) (size : ‖d‖≤V*|τ|) (prec : 8*p*|τ|≤1/32)
    (retained : startPicardPotential π₀ s p z (τ:ℂ) (d,0)≤ℓ) (amp : ℓ/p∈Icc 0 (1/256:ℝ))
    (tail : (128*K)^2*exp (ℓ+2-p)≤1) (low : sqrt (covarianceEnergy π₀ s z)≤L) :
    let b := exp τ
    let y := z+(b-1) • posteriorMean π₀ s z+d
    sqrt (covarianceEnergy π₀ (s+τ) y)≤b^2*((4/3)*(exp 1*L+1)) := by
  intro b y
  let ν := posterior π₀ s z
  let μlater := posterior π₀ (s+τ) y
  let U := posteriorFluctuation π₀ s z
  let W := posteriorFluctuation π₀ (s+τ) y
  let B := fun x => startPicardExponent π₀ s z (τ:ℂ) (d,0) x
  let f := fun x => Complex.exp (B x)
  let Z := ∫ x,f x ∂ν
  obtain ⟨real',tilt⟩ := persistence_real_flow_tilt π₀ s τ z d
  let a := posteriorMean π₀ (s+τ) y - b • posteriorMean π₀ s z
  have recenter := persistence_covariance_recenter μlater W (memLp_posteriorFluctuation π₀ (s+τ) y 2)
    (integral_posteriorFluctuation π₀ (s+τ) y) a
  have atx x : W x+a=b • U x := by
    dsimp only [W,a,U,posteriorFluctuation,b];rw [exp_add,smul_sub,smul_smul,mul_comm (exp s)];abel
  have tensor : (∫ x,persistenceOuter (W x+a) ∂μlater)=b^2 • ∫ x,persistenceOuter (U x) ∂μlater := by
    simp_rw [atx,persistence_outer_smul];rw [integral_smul]
  have ef x : f x=((exp (B x).re:ℝ):ℂ) := by
    change Complex.exp (B x)=_
    conv_lhs => rw [show B x=((B x).re:ℂ) from real' x]
    exact (Complex.ofReal_exp _).symm
  have zmean : Z=((∫ x,exp (B x).re ∂ν:ℝ):ℂ) := by dsimp only [Z];simp_rw [ef];exact integral_complex_ofReal
  have ratio x : ‖f x/Z‖=exp (B x).re/(∫ a,exp (B a).re ∂ν) := by
    rw [ef,zmean,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_of_nonneg (integral_nonneg fun _ => (exp_pos _).le)]
  have mat := (persistence_retained_second_moment π₀ hπ good hK hp (τ:ℂ) (d,0)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using ht)
    (V:=V) (by simpa only [Complex.norm_real,Real.norm_eq_abs,norm_zero,add_zero] using size)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using prec) retained amp tail low).2
  change ‖∫ x,‖f x/Z‖ • persistenceOuter (U x) ∂ν‖≤_ at mat
  simp_rw [ratio] at mat
  have raw : ‖∫ x,persistenceOuter (U x) ∂μlater‖≤(4/3)*(exp 1*L+1) := by
    change μlater=ν.tilted (fun x => (B x).re) at tilt
    rw [tilt,integral_tilted];exact mat
  have current := (persistence_posterior_outer_norm π₀ hπ (s+τ) y).2
  rw [←current]
  apply recenter.trans
  rw [tensor,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left raw (sq_nonneg _)

/-- The covariance clause of P2 along the physically defined real
probability-flow ODE follows from real likelihood retention and size. -/
theorem persistence_flow_covariance_of_retention (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H K V p ℓ L : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : H∈Icc 0 (1/2:ℝ)) {z : E} (good : z∈startP1 π₀ s K) (hK : 1≤K) (hp : 2≤p)
    (prec : 8*p*H≤1/32) (amp : ℓ/p∈Icc 0 (1/256:ℝ)) (tail : (128*K)^2*exp (ℓ+2-p)≤1)
    (low : sqrt (covarianceEnergy π₀ s z)≤L) :
    let Z := startFlow π₀ hD hm s H hH.1 z
    let d := fun τ => Z τ-z-(exp τ-1) • posteriorMean π₀ s z
    (∀ τ∈Icc 0 H,‖d τ‖≤V*τ) →
    (∀ τ∈Icc 0 H,startPicardPotential π₀ s p z (τ:ℂ) (d τ,0)≤ℓ) →
    ∀ τ∈Icc 0 H,sqrt (covarianceEnergy π₀ (s+τ) (Z τ))≤exp (2*τ)*((4/3)*(exp 1*L+1)) := by
  intro Z d size ret τ ht
  have pos : 0≤8*p := by linarith
  have bound := persistence_real_endpoint_covariance π₀ (memLp_prior_of_nn_moment π₀ hm) good hK hp τ (d τ)
    (by rw [abs_of_nonneg ht.1];exact ht.2.trans hH.2) (V:=V) (by rw [abs_of_nonneg ht.1];exact size _ ht)
    (by rw [abs_of_nonneg ht.1];exact (mul_le_mul_of_nonneg_left ht.2 pos).trans prec) (ret _ ht) amp tail low
  have eq : z+(exp τ-1) • posteriorMean π₀ s z+d τ=Z τ := by dsimp only [d];abel
  simpa only [eq,two_mul,exp_add,pow_two] using bound
end SqrtDiffusion.November
