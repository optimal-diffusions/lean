import SqrtDiffusion.November.PersistenceSignedMoment

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1400000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem transport_opNorm_le (M : E→L[ℝ]E) {L : ℝ} (hL : 0≤L) (hs : transportHS M≤L^2) :
    ‖M‖≤L := by
  classical
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hL
  intro x hx
  have ho : Orthonormal ℝ ((↑) : ({x} : Set E)→E) :=
    orthonormal_subsingleton_iff.mpr (fun i => by rw [show (i:E)=x from i.property];exact hx)
  obtain ⟨u,b,sub,hb⟩ := ho.exists_orthonormalBasis_extension
  let i : u := ⟨x,sub (mem_singleton x)⟩
  have bi : b i=x := congrFun hb i
  apply (sq_le_sq₀ (norm_nonneg _) hL).mp
  rw [transportHS_basis M b] at hs
  rw [←bi]
  exact (Finset.single_le_sum (f:=fun j => ‖M (b j)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs

/-- The frozen signed transport at the actual zero Picard iterate.
There is no derivative, injectivity, transport-integral or retention
supplier. All bounds hold on the original retained start measure. -/
theorem persistence_frozen_score_transport (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) {s K k a c L : ℝ} (hk : 0≤k) (ha : 0≤a) (hL : 0≤L)
    (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L) (small : k*a*L≤1/2)
    (prec : k*|c|+k^2*a^2/2≤1/32) :
    let U := posteriorFluctuation π₀ s
    let C := fun z => operatorTrace (posteriorCovariance π₀ s z)
    let W := fun z x => a*(⟪z-exp s • x,U z x⟫_ℝ+C z)+c*(‖U z x‖^2-C z)
    let w := k*|c|+k^2*a^2/2
    let B := k*|c| * (32*K)+2*k^2*a^2*L^2
    (∫⁻ z in S,(∫⁻ x,ENNReal.ofReal (exp (k*W z x/2)) ∂posterior π₀ s z) ∂outputLaw π₀ s)
      ≤1+ENNReal.ofReal (exp (B+32*w*K)) := by
  classical
  intro U C W w B
  let v := fun p : E×E => a • U p.1 p.2
  let D := fun p : E×E => (-a) • posteriorCovariance π₀ s p.1
  let q := fun p : E×E => c*(‖U p.1 p.2‖^2-C p.1)
  have mU : Measurable (fun p : E×E => U p.1 p.2) := (measurable_posteriorFluctuation π₀).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have mC : Measurable (fun p : E×E => posteriorCovariance π₀ s p.1) := by
    convert (measurable_posteriorCovariance π₀).comp (show Measurable (fun p : E×E => (s,p.1)) by fun_prop) using 1
    rfl
  have mw : 0≤w := by dsimp [w];positivity
  have cs z (hz : z∈S) : covarianceEnergy π₀ s z≤L^2 := by
    simpa only [sq_sqrt (covarianceEnergy_nonneg π₀ s z)] using pow_le_pow_left₀ (sqrt_nonneg _) (low z hz) 2
  have md z x : (-k) • D (z,x)=(k*a) • posteriorCovariance π₀ s z := by
    change (-k) • ((-a) • posteriorCovariance π₀ s z)=(k*a) • posteriorCovariance π₀ s z
    rw [smul_smul,neg_mul_neg]
  have sm z (hz : z∈S) x : ‖(-k) • D (z,x)‖≤1/2 := by
    rw [md,norm_smul,Real.norm_of_nonneg (mul_nonneg hk ha)]
    exact (mul_le_mul_of_nonneg_left (transport_opNorm_le _ hL ((transportHS_covariance π₀ s z).trans_le (cs z hz))) (mul_nonneg hk ha)).trans small
  have der x g (_ : exp s • x+g∈S) : HasFDerivWithinAt (fun y => v (exp s • x+y,x))
      (D (exp s • x+g,x)) {y | exp s • x+y∈S} g := by
    have dm := (hasFDerivAt_posteriorMean π₀ hπ s (exp s • x+g)).comp g ((hasFDerivAt_id g).const_add (exp s • x))
    convert (((dm.const_sub (exp s • x)).const_smul a).hasFDerivWithinAt (s:={y | exp s • x+y∈S})) using 1
    · rfl
    · ext1 y
      change (-a) • posteriorCovariance π₀ s (exp s • x+g) y = a • (-(posteriorCovariance π₀ s (exp s • x+g) y))
      module
  have inj x : InjOn (fun g => g-k • v (exp s • x+g,x)) {g | exp s • x+g∈S} := by
    let Y := exp s • x
    have base := persistence_signed_injOn π₀ hπ s Y (u:=k*a) (ε:=0) (mul_nonneg hk ha) (by norm_num) S (fun _ => 0) (by simp)
    intro g hg h hh eq
    have eq' : Y+g=Y+h := by
      apply base hg hh
      simpa [v,U,posteriorFluctuation,Y,smul_smul] using eq
    exact add_left_cancel eq'
  have quad z (hz : z∈S) x : k*q (z,x)+k^2*‖v (z,x)‖^2/2+2*transportHS ((-k) • D (z,x))≤ B+w*‖U z x‖^2 := by
    have c0 : 0≤C z := trace_posteriorCovariance_nonneg π₀ s z
    have cb := transport_start_trace π₀ (good hz)
    change C z≤32*K at cb
    have pQ : c*(‖U z x‖^2-C z)≤|c| * (‖U z x‖^2+32*K) := by
      nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg ‖U z x‖),
        mul_le_mul_of_nonneg_right (neg_le_abs c) c0,mul_le_mul_of_nonneg_left cb (abs_nonneg c)]
    dsimp only [q,v,B,w]
    rw [md,transportHS_smul,transportHS_covariance,norm_smul,Real.norm_of_nonneg ha,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left pQ hk,mul_le_mul_of_nonneg_left (cs z hz) (sq_nonneg (k*a))]
  have main := transport_signed_moment π₀ S hS good ⟨mw,prec⟩ v D q
    (by dsimp only [v];fun_prop (disch := assumption)) (by dsimp only [D];fun_prop (disch := assumption))
    (by dsimp only [q,C];fun_prop (disch := assumption)) sm der inj quad
  have eq z x : ⟪z-exp s • x,v (z,x)⟫_ℝ-operatorTrace (D (z,x))+q (z,x)=W z x := by
    dsimp only [v,D,q,W,C];rw [real_inner_smul_right,map_smul,smul_eq_mul];ring
  simpa only [eq] using main
end SqrtDiffusion.November
