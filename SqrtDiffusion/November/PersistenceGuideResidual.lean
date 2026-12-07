import SqrtDiffusion.November.PersistenceRealGuide
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
theorem persistence_guide_residual (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s η p ch L Cclip Cn Cd cA Cf γ K r : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : ch∈Ioc 0 1) (hL : 1≤L) (he : η∈Ioc 0 1)
    (hγ : 0<γ) (hN : 0≤Cn) (hV : 0≤Cd*cA)
    (cal : 16*(162*Cn*sqrt ch+6*(Cd*cA))≤Cclip) (z : E) :
    let sh := ch/(4*p)
    let h := 4*sh/L
    let R := Cclip*(2*sqrt (η*sh/h))
    ∀ hr : r∈Ioc 0 h,
    let hh := hr.1.trans_le hr.2
    let v := (1-η)*r
    let b := exp (η*r)
    let a := b^2-1
    let x := startFlow π₀ hD hm s h hh.le z v
    let c := exp v • posteriorMean π₀ s z
    let U := posteriorFluctuation π₀ (s+v) x
    let ν := posterior π₀ (s+v) x
    let N := persistenceTiltNumerator π₀ (s+v) a x c
    let G := persistencePR π₀ hD hm s h η 0 h hh.le le_rfl hh.le z
    let Y := persistenceResidualNorm π₀ hD hm s η hh.le hh.le z
    PersistenceRealGuide π₀ hD hm s h η (Cd*(cA*sqrt L)) (Cf*L) hh.le z →
    a*K≤2*γ →
    Integrable (fun t => exp (γ*‖U t‖^2)) ν →
    (∫ t,exp (γ*‖U t‖^2) ∂ν)≤exp K →
    MemLp N (ENNReal.ofReal (4*p)) (stdGaussian E) →
    lpNorm N (ENNReal.ofReal (4*p)) (stdGaussian E)≤Cn*sqrt (a*(4*p))*L →
    Integrable (fun w => Y r w^(4*p)) G ∧ (∫ w,Y r w^(4*p) ∂G)≤(R/16)^(4*p) := by
  intro sh h R hr hh v b a x c U ν N G Y guide sm ie em mN bn
  obtain ⟨r1,ha,_,scale,eps⟩ := persistence_residual_mesh he hp hc hL hr
  have hguide := guide v (persistence_guide_lag ⟨he.1.le,he.2⟩ ⟨hr.1.le,hr.2⟩)
  have hlo := hguide.1
  let d := posteriorMean π₀ (s+v) x-c
  let F := fun g : E => ((1+η)*b) • persistenceTiltMean π₀ (s+v) a x c g + ((1+η)*b-(1-η)*b⁻¹) • d
  have pc := persistence_residual_coefficients (show η∈Icc 0 1 from ⟨he.1.le,he.2⟩) (show r∈Icc 0 1 from ⟨hr.1.le,r1⟩)
  have den g := persistence_denominator_of_centered_exp π₀ x c g ha hγ sm ie em
  have pt g : ‖F g‖≤18*‖N g‖+6*η*(Cd*(cA*sqrt L)) := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg (by linarith [he.1]) (exp_pos _).le),Real.norm_of_nonneg pc.2.1]
    exact add_le_add (by nlinarith only [mul_le_mul pc.1 (den g) (norm_nonneg _) (by norm_num : (0:ℝ)≤6)])
      (mul_le_mul pc.2.2 hlo (norm_nonneg d) (by linarith [he.1]))
  let Q := fun g : E => b⁻¹ • (x+a • c+sqrt a • g)
  have est g : (1+η) • posteriorMean π₀ (s+r) (Q g)-persistenceForce π₀ hD hm s h η hh.le z r=F g :=
    persistence_affine_residual π₀ hD hm hh.le z g
  have mF : AEStronglyMeasurable F (stdGaussian E) := by
    have mq : Continuous Q := by dsimp [Q];fun_prop
    have cp : Continuous (fun g => posteriorMean π₀ (s+r) (Q g)) := (contDiff_posteriorMean_joint π₀).continuous.comp (continuous_const.prodMk mq)
    exact ((cp.const_smul (1+η)).sub (continuous_const (y:=persistenceForce π₀ hD hm s h η hh.le z r))).aestronglyMeasurable.congr (ae_of_all _ est)
  have ep : 0≤sqrt (η*L) := sqrt_nonneg _
  have hB : 0≤6*η*(Cd*(cA*sqrt L)) := by nlinarith only [mul_nonneg (mul_nonneg he.1.le hV) (sqrt_nonneg L)]
  have m := persistence_gaussian_moment_budget (stdGaussian E) F N mF (by linarith : 1≤4*p) (by norm_num : (0:ℝ)≤18) hB mN bn pt
  have le : η*sqrt L≤sqrt (η*L) := by
    apply (sq_le_sq₀ (mul_nonneg he.1.le (sqrt_nonneg _)) ep).mp
    rw [mul_pow,sq_sqrt (zero_le_one.trans hL),sq_sqrt (mul_nonneg he.1.le (zero_le_one.trans hL))]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right he.1.le he.2) (zero_le_one.trans hL)]
  have bud : 18*(Cn*sqrt (a*(4*p))*L)+6*η*(Cd*(cA*sqrt L))≤R/16 := by
    change _≤Cclip*(2*sqrt (η*sh/h))/16
    rw [eps]
    nlinarith only [mul_le_mul_of_nonneg_left scale hN,mul_le_mul_of_nonneg_left le hV,mul_le_mul_of_nonneg_right cal ep]
  have data := persistence_residual_physical_integral (s:=s) π₀ hD hm hr.1 hr.2 he.1 he.2 (by linarith : 0<4*p) z
  refine ⟨data.1,data.2.le.trans (m.trans ?_)⟩
  apply rpow_le_rpow _ bud (by linarith)
  exact add_nonneg (by positivity [zero_le_one.trans hL]) hB
end SqrtDiffusion.November
