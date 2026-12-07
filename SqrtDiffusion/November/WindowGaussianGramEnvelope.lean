import SqrtDiffusion.November.WindowGaussianGramTail

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Truncation of the squared pair inner product retains its nominal mean
on the ball and pays an absolute constant on its complement. -/
theorem window_weighted_pair_envelope {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X S : Ω → ℝ) (mX : Measurable X) (mS : Measurable S)
    {c lam T K : ℝ} (hc : 0<c) (hlam : 0≤lam) (small : lam≤c/4)
    (cut : lam*T≤1) (tail : K≤c*T/4) (sp : ∀ z,0≤S z)
    (xp : ∀ z,0≤X z) (xs : ∀ z,X z≤(S z)^2)
    (iX : Integrable X μ) (iE : Integrable (fun z ↦ exp (c*S z)) μ)
    (moment : ∫ z, exp (c*S z) ∂μ ≤ exp K) :
    Integrable (fun z ↦ X z*exp (lam*S z)) μ ∧
      (∫ z,X z*exp (lam*S z) ∂μ) ≤ exp 1*(∫ z,X z ∂μ)+16/c^2 := by
  let C := 16/c^2*exp (-K)
  have cp : 0≤C := by dsimp [C]; positivity
  have point z : X z*exp (lam*S z) ≤ exp 1*X z+C*exp (c*S z) := by
    by_cases inside : S z≤T
    · have le := exp_le_exp.mpr ((mul_le_mul_of_nonneg_left inside hlam).trans cut)
      nlinarith only [mul_le_mul_of_nonneg_left le (xp z),mul_nonneg cp (exp_pos (c*S z)).le]
    · have ps := sp z
      have Spos : 0≤c*S z/4 := by positivity
      have sqb := (sq_le_sq₀ Spos (exp_pos _).le).mpr (le_trans (by linarith : c*S z/4≤c*S z/4+1) (add_one_le_exp _))
      rw [←exp_nat_mul] at sqb
      have sq : (S z)^2≤16/c^2*exp (c*S z/2) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hc)]
        norm_num at sqb
        rw [show 2*(c*S z/4)=c*S z/2 by ring] at sqb
        nlinarith only [sqb]
      have slope : c*S z/2+lam*S z ≤ -K+c*S z := by
        nlinarith only [mul_le_mul_of_nonneg_right small ps,mul_le_mul_of_nonneg_left (le_of_not_ge inside) hc.le,tail]
      calc
        _ ≤ (16/c^2*exp (c*S z/2))*exp (lam*S z) := mul_le_mul_of_nonneg_right ((xs z).trans sq) (exp_pos _).le
        _ = 16/c^2*exp (c*S z/2+lam*S z) := by rw [exp_add]; ring
        _ ≤ 16/c^2*exp (-K+c*S z) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr slope) (by positivity)
        _ ≤ _ := by
          rw [exp_add];dsimp [C]
          nlinarith only [mul_nonneg (exp_pos 1).le (xp z)]
  have up := (iX.const_mul (exp 1)).add (iE.const_mul C)
  have i : Integrable (fun z ↦ X z*exp (lam*S z)) μ :=
    up.mono' (by fun_prop) (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (xp z) (exp_pos _).le)];exact point z)
  refine ⟨i,(integral_mono i up point).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (iX.const_mul _) (iE.const_mul _),integral_const_mul,integral_const_mul]
  apply add_le_add_right
  calc
    _ ≤ C*exp K := mul_le_mul_of_nonneg_left moment cp
    _ = _ := by dsimp [C];rw [mul_assoc,←exp_add,neg_add_cancel,exp_zero,mul_one]

/-- The raw unnormalized covariance Gram statistic at a single Gaussian query.
The precision conditions and the pair Frobenius budget carry no ambient dimension. -/
theorem window_raw_gram_tail (ν : Measure E) [IsProbabilityMeasure ν] (β : E)
    {a k c T K V : ℝ} (ha : 0≤a) (hk : 1≤k) (hc : 0<c) (hv : 0≤V)
    (small : k*a≤c/4) (cut : k*a*T≤1) (tail : 2*K≤c*T/4)
    (iE : Integrable (fun z : E ↦ exp (c*‖z‖^2)) ν)
    (moment : ∫ z,exp (c*‖z‖^2) ∂ν ≤ exp K)
    (iGram : Integrable (fun z : E×E ↦ (inner ℝ z.1 z.2)^2) (ν.prod ν))
    (gram : ∫ z : E×E,(inner ℝ z.1 z.2)^2 ∂ν.prod ν ≤ V) :
    let D := exp (a*‖β‖^2)*(exp 1*V+16/c^2)
    let W := fun g x : E ↦ exp (sqrt a*inner ℝ x g-a*‖x‖^2/2+a*inner ℝ β x)
    (stdGaussian E).real {g | 2*exp 1*D <
      ∫ z : E×E, (inner ℝ z.1 z.2)^2*(W g z.1*W g z.2) ∂ν.prod ν} ≤ exp (-k) := by
  intro D W
  let S := fun z : E×E ↦ ‖z.1‖^2+‖z.2‖^2
  let X := fun z : E×E ↦ (inner ℝ z.1 z.2)^2
  have eprod : (fun z : E×E ↦ exp (c*S z)) = fun z ↦ exp (c*‖z.1‖^2)*exp (c*‖z.2‖^2) := by
    funext z; dsimp [S];rw [mul_add,exp_add]
  have iE2 : Integrable (fun z ↦ exp (c*S z)) (ν.prod ν) := eprod ▸ iE.mul_prod iE
  have mom2 : (∫ z,exp (c*S z) ∂ν.prod ν) ≤ exp (2*K) := by
    rw [eprod,integral_prod_mul (fun z : E ↦ exp (c*‖z‖^2)) (fun z : E ↦ exp (c*‖z‖^2)),show 2*K=K+K by ring,exp_add]
    exact mul_le_mul moment moment (integral_nonneg fun _ ↦ (exp_pos _).le) (exp_pos _).le
  have xp z : 0≤X z := sq_nonneg _
  have xs z : X z≤(S z)^2 := by
    change (inner ℝ z.1 z.2)^2≤(S z)^2
    rw [←sq_abs (inner ℝ z.1 z.2)]
    apply (sq_le_sq₀ (abs_nonneg _) (by dsimp [S];positivity)).mpr
    apply (abs_real_inner_le_norm _ _).trans
    dsimp [S]
    nlinarith only [sq_nonneg (‖z.1‖-‖z.2‖),sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]
  have w := window_weighted_pair_envelope (ν.prod ν) X S (by dsimp [X];fun_prop) (by dsimp [S];fun_prop)
    hc (mul_nonneg (zero_le_one.trans hk) ha) small cut tail (fun z ↦ by dsimp [S];positivity)
    xp xs iGram iE2 mom2
  let q := fun z ↦ exp (a*‖β‖^2)*(X z*exp ((k*a)*S z))
  have qint : Integrable q (ν.prod ν) := w.1.const_mul _
  have qm : ∫ z,q z ∂ν.prod ν ≤ D := by
    dsimp [q,D]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (w.2.trans (add_le_add (mul_le_mul_of_nonneg_left gram (exp_pos 1).le) le_rfl)) (exp_pos _).le
  have hD : 0<D := by dsimp [D];positivity
  have cmp := window_gaussian_gram_tail (ν.prod ν) a k D β ha hk hD q (by dsimp [q,X,S];fun_prop)
    (fun z ↦ by dsimp [q];positivity [xp z]) qint qm
  apply (measureReal_mono (μ := stdGaussian E) (s₁ := {g | 2*exp 1*D < ∫ z : E×E, (inner ℝ z.1 z.2)^2*(W g z.1*W g z.2) ∂ν.prod ν}) _).trans cmp
  intro g hit
  simp only [Set.mem_ofPred_eq] at hit ⊢
  convert hit using 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change (exp _*(X z*exp _))*exp _ = X z*(exp _*exp _)
  rw [show ∀ v x y w : ℝ,(v*(x*y))*w=x*((v*y)*w) by intros;ring]
  simp only [←exp_add]
  congr 2
  dsimp [S,pairTiltLog]
  rw [inner_add_left,inner_add_right]
  ring

end SqrtDiffusion.November
