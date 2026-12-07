import SqrtDiffusion.November.PersistenceMovingCalibration
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem persistence_complex_exp_diff {t u : ℂ} (hu : ‖u‖≤1/2) (dist : ‖t-u‖≤1) :
    ‖Complex.exp t-Complex.exp u‖≤4*‖t-u‖ := by
  have eu := Complex.norm_exp_sub_one_le (show ‖u‖≤1 by linarith)
  have et := norm_add_le (Complex.exp u-1) 1
  rw [sub_add_cancel,norm_one] at et
  have id : Complex.exp t-Complex.exp u=Complex.exp u*(Complex.exp (t-u)-1) := by
    rw [mul_sub,←Complex.exp_add,mul_one,show u+(t-u)=t by ring]
  rw [id,norm_mul]
  nlinarith only [mul_le_mul (show ‖Complex.exp u‖≤2 by linarith) (Complex.norm_exp_sub_one_le dist)
    (norm_nonneg _) (by norm_num : (0:ℝ)≤2)]

/-- The exact complex likelihood varies linearly on a metric net. No
differentiation of the tilted posterior is needed. -/
theorem persistence_picard_exponent_difference (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s : ℝ) (z x : E) {t u : ℂ} (ht : ‖t‖≤1/8) (hu : ‖u‖≤1/8)
    (d f : E×E) {V : ℝ} (hf : ‖f.1‖+‖f.2‖≤V/2)
    (dif : ‖d.1-f.1‖+‖d.2-f.2‖≤V*‖t-u‖) :
    let B := startPicardExponent π₀ s z t d x
    let B' := startPicardExponent π₀ s z u f x
    B.re+|B.im|-(B'.re+|B'.im|) ≤
      12*‖t-u‖*(posteriorTheta π₀ s z x+operatorTrace (posteriorCovariance π₀ s z)+V^2) := by
  intro B B'
  let r := ‖t-u‖
  let U := posteriorFluctuation π₀ s z x
  let R := ⟪z-posteriorMean π₀ s z,U⟫_ℝ
  let C := operatorTrace (posteriorCovariance π₀ s z)
  let Q := ‖U‖^2-C
  let G := fun (v : E×E) => ((⟪v.1,U⟫_ℝ:ℂ)+Complex.I*(⟪v.2,U⟫_ℝ:ℂ))
  have r0 : 0≤r := norm_nonneg _
  have rr : r≤1/4 := by dsimp only [r];linarith only [norm_sub_le t u,ht,hu]
  have ee := persistence_complex_exp_diff (t:=t) (u:=u) (by linarith) (by linarith only [rr])
  have tt (v : ℂ) : ‖2*v‖=2*‖v‖ := by rw [norm_mul];norm_num
  have tu : ‖2*t-2*u‖=2*r := by rw [←mul_sub,tt]
  have ee2 := persistence_complex_exp_diff (t:=2*t) (u:=2*u) (by rw [tt];linarith) (by rw [tu];linarith)
  rw [tu] at ee2
  have et : ‖Complex.exp t‖≤2 := by
    have q := norm_add_le (Complex.exp t-1) 1
    rw [sub_add_cancel,norm_one] at q
    linarith only [q,Complex.norm_exp_sub_one_le (show ‖t‖≤1 by linarith),ht]
  have g v : ‖G v‖≤(‖v.1‖+‖v.2‖)*‖U‖ := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,add_mul]
    exact add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
  have gf : ‖G f‖≤(V/2)*‖U‖ := (g f).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  have gd : ‖G d-G f‖≤(V*r)*‖U‖ := by
    have eq : G d-G f=G (d.1-f.1,d.2-f.2) := by simp [G,inner_sub_left];ring
    rw [eq]; exact (g _).trans (mul_le_mul_of_nonneg_right dif (norm_nonneg _))
  have ct : 0≤C := trace_posteriorCovariance_nonneg π₀ s z
  have q : |Q|≤‖U‖^2+C := by dsimp only [Q];exact abs_sub_le_iff.mpr ⟨by linarith,by nlinarith only [sq_nonneg ‖U‖]⟩
  have eq : B-B'=(Complex.exp t-Complex.exp u)*(R:ℂ)+
      ((Complex.exp t-Complex.exp u)*G f+Complex.exp t*(G d-G f))-
      (Complex.exp (2*t)-Complex.exp (2*u))/2*(Q:ℂ) := by
    dsimp only [B,B',startPicardExponent,G,R,U,Q,C];ring
  have bd : ‖B-B'‖≤4*r*|R|+(4*r*((V/2)*‖U‖)+2*((V*r)*‖U‖))+4*r*(‖U‖^2+C) := by
    rw [eq]
    apply (norm_sub_le _ _).trans
    apply add_le_add ((norm_add_le _ _).trans (add_le_add _ ((norm_add_le _ _).trans (add_le_add _ _)))) _
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs];exact mul_le_mul_of_nonneg_right ee (abs_nonneg _)
    · rw [norm_mul];exact mul_le_mul ee gf (norm_nonneg _) (by positivity)
    · rw [norm_mul];exact mul_le_mul et gd (norm_nonneg _) (by norm_num)
    · rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs]
      norm_num
      apply mul_le_mul _ q (abs_nonneg _) (by positivity)
      linarith only [ee2]
  have re := (le_abs_self _).trans (Complex.abs_re_le_norm (B-B'))
  have im := Complex.abs_im_le_norm (B-B')
  have ae := abs_sub_abs_le_abs_sub B.im B'.im
  simp only [Complex.sub_re,Complex.sub_im] at re im
  change _ ≤ 12*r*(‖U‖^2+|R|+C+V^2)
  nlinarith only [re,im,ae,bd,mul_nonneg r0 (sq_nonneg (V-‖U‖)),
    mul_nonneg r0 (sq_nonneg V),mul_nonneg r0 (sq_nonneg ‖U‖),
    mul_nonneg r0 (abs_nonneg R),mul_nonneg r0 ct]
end SqrtDiffusion.November
