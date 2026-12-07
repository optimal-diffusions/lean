import SqrtDiffusion.November.ReplicaGaussianMoment

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Posterior numerator bound at every real order q ≥ 2. The next integer
replica order has precision multiplier at most 2q, preserving the
original radius and constants. -/
theorem persistence_numerator_of_replicas (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) {q γ K D2 Cf Cn L : ℝ} (hq : 2≤q) (hg : 0<γ) (hK : 1≤K)
    (hL : 1≤L) (radius : 16*K≤γ*D2)
    (cal : 3*sqrt (2*(exp 1*Cf^2+16/γ^2))≤Cn) :
    PersistenceNumeratorBound π₀ q γ K D2 Cf Cn L := by
  intro u a x c ha cut offset cov em ie
  let G := stdGaussian E
  let k := 2*q
  let n := ⌈k⌉₊
  let t := ((n:ℝ)-1)*a
  let ρ := (sqrt ((n:ℝ)-1))⁻¹
  let σ := sqrt (1-ρ^2)
  let m := posteriorMean π₀ u x
  let N := fun a => persistenceTiltNumerator π₀ u a x m
  let d := sqrt a • (c-m)
  let C := exp 1*Cf^2+16/γ^2
  have hp : 0<q := by linarith
  have hk : 1<k := by dsimp [k];linarith
  have kn : k≤n := Nat.le_ceil k
  have nk : (n:ℝ)<k+1 := Nat.ceil_lt_add_one (zero_lt_one.trans hk).le
  have n₂ : 2≤n := by exact_mod_cast (by dsimp [k] at kn; linarith : (2:ℝ)≤n)
  have km : 1≤(n:ℝ)-1 := by
    have : (2:ℝ)≤n := by exact_mod_cast n₂
    linarith
  have kt : 0<(n:ℝ)-1 := zero_lt_one.trans_le km
  have ht : 0≤t := mul_nonneg kt.le ha
  have aq := mul_nonneg hp.le ha
  have qa : 16*(q*a)≤γ := by
    have h1 := mul_le_mul_of_nonneg_left radius aq
    have h2 := mul_le_mul_of_nonneg_left cut hg.le
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hK aq]
  have tfast : t≤2*q*a := by
    dsimp only [t]
    exact mul_le_mul_of_nonneg_right (by dsimp only [k] at nk;linarith) ha
  have ts : t≤γ/4 := by linarith
  have dpos : 0≤D2 := (sq_nonneg _).trans offset
  have aD : a*D2≤1 := by
    nlinarith only [cut,mul_le_mul_of_nonneg_right (by linarith : 1≤q) (mul_nonneg ha dpos)]
  have tut : t*(D2/2)≤1 := by nlinarith only [mul_le_mul_of_nonneg_right tfast dpos,cut]
  have normd : ‖d‖^2≤1 := by
    rw [show d=sqrt a • (c-m) from rfl,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt ha]
    exact (mul_le_mul_of_nonneg_left offset ha).trans aD
  have k2 : 1≤sqrt ((n:ℝ)-1) := (Real.one_le_sqrt.mpr km)
  have r0 : 0≤ρ := inv_nonneg.mpr (sqrt_nonneg _)
  have r1 : ρ≤1 := inv_le_one_of_one_le₀ k2
  have r2 : 0≤1-ρ^2 := by nlinarith only [mul_le_mul r1 r1 r0 zero_le_one]
  have r : sqrt t*ρ=sqrt a := by
    dsimp only [t,ρ];rw [sqrt_mul kt.le];field_simp [(sqrt_pos.mpr kt).ne']
  have s : t*σ^2=t-a := by
    dsimp only [σ];rw [sq_sqrt r2]
    dsimp only [ρ,t];rw [inv_pow,sq_sqrt kt.le];field_simp [kt.ne']
  have mt (a : ℝ) : Measurable (N a) := measurable_persistenceTiltNumerator π₀ u a x m
  have lt : MemLp (N t) 2 G := by
    have b := persistence_numerator_memLp π₀ x m ht hg (by norm_num : 0<(2:ℝ)) (by linarith : 2*2*t<γ) ie
    simpa using b
  have la : MemLp (N a) (ENNReal.ofReal k) G := persistence_numerator_memLp π₀ x m ha hg
    (zero_lt_one.trans hk) (by dsimp [k];linarith) ie
  have id g : (∫ w,N t (ρ • g+σ • w) ∂G)=N a g := persistence_numerator_mehler π₀ ha ht r s u x g
  have main := replica_vector_lp n n₂ (zero_lt_one.trans hk) kn (N a) (N t) (mt a) (mt t) lt (fun g => (id g).symm)
  have second := persistence_zero_numerator_second_moment π₀ hπ (T:=D2/2) x ht hg ts tut (by linarith : 8*K≤γ*(D2/2)) ie em
  have sqc := pow_le_pow_left₀ (sqrt_nonneg _) cov 2
  rw [sq_sqrt (covarianceEnergy_nonneg π₀ u x)] at sqc
  have c0 : 0≤C := by dsimp [C];positivity
  have v0 : 0≤16/γ^2 := by positivity
  have sqL := one_le_pow₀ hL (n:=2)
  have raw : exp 1*covarianceEnergy π₀ u x+16/γ^2≤C*L^2 := by
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_left sqc (exp_pos 1).le,mul_le_mul_of_nonneg_left sqL v0]
  have l2 : lpNorm (N t) 2 G≤sqrt (2*C)*sqrt (a*q)*L := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) lt.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    rw [←one_div,←sqrt_eq_rpow]
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity [zero_le_one.trans hL])).mp
    rw [sq_sqrt (integral_nonneg fun _ => sq_nonneg _),mul_pow,mul_pow,sq_sqrt (mul_nonneg (by norm_num) c0),sq_sqrt (mul_nonneg ha hp.le)]
    change (∫ g,‖N t g‖^2 ∂G)≤_
    nlinarith only [second,mul_le_mul_of_nonneg_left raw ht,mul_le_mul_of_nonneg_right tfast (mul_nonneg c0 (sq_nonneg L))]
  have eqF : persistenceTiltNumerator π₀ u a x c=fun g => N a (g+d) := funext fun g =>
    persistence_numerator_anchor_shift π₀ u a x c g ha
  rw [eqF]
  have tr := persistence_gaussian_translation_lp (N a) (mt a) d (by linarith : 1≤q) normd la
  apply tr.trans
  have ll := mul_le_mul_of_nonneg_left (main.trans l2) (by norm_num : (0:ℝ)≤3)
  nlinarith only [ll,mul_le_mul_of_nonneg_right cal (mul_nonneg (sqrt_nonneg (a*q)) (zero_le_one.trans hL))]

end SqrtDiffusion.November
