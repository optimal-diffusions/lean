import SqrtDiffusion.November.PersistenceNumeratorAveraging

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Translating a standard Gaussian by a vector of norm at most one costs
at most three in Lq, with the unshifted estimate evaluated in L(2q). -/
theorem persistence_gaussian_translation_lp (F : E → E) (mF : Measurable F) (v : E)
    {q : ℝ} (hq : 1≤q) (hv : ‖v‖^2≤1) (lp : MemLp F (ENNReal.ofReal (2*q)) (stdGaussian E)) :
    lpNorm (fun g => F (g+v)) (ENNReal.ofReal q) (stdGaussian E)≤3*lpNorm F (ENNReal.ofReal (2*q)) (stdGaussian E) := by
  let G := stdGaussian E
  let r := fun g : E => exp (⟪v,g⟫_ℝ-‖v‖^2/2)
  let f := fun g => ‖F g‖^q
  have pq := zero_lt_one.trans_le hq
  have p2 : 0<2*q := by positivity
  have mr : Measurable r := by dsimp [r];fun_prop
  have mf : Measurable f := mF.norm.pow_const q
  have rp g : 0≤r g := (exp_pos _).le
  have fp g : 0≤f g := rpow_nonneg (norm_nonneg _) _
  have lr : MemLp r 2 G := by
    apply (memLp_two_iff_integrable_sq mr.aestronglyMeasurable).mpr
    convert (integrable_stdGaussian_exp_inner v 2).const_mul (exp (-‖v‖^2)) using 1
    funext g;dsimp [r];rw [←exp_nat_mul,←exp_add];congr 1;norm_num;ring
  have ie : Integrable (fun g => ‖F g‖^(2*q)) G := by simpa only [ENNReal.toReal_ofReal p2.le] using lp.integrable_norm_rpow'
  have ff g : f g^2=‖F g‖^(2*q) := by
    dsimp only [f];rw [←Real.rpow_mul_natCast (norm_nonneg _)];congr 1;ring
  have lf : MemLp f 2 G := by
    apply (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr
    simpa only [ff] using ie
  have rr : (∫ g,r g^2 ∂G)=exp (‖v‖^2) := by
    have id g : r g^2=exp (-‖v‖^2)*exp (2*⟪v,g⟫_ℝ) := by
      dsimp only [r];rw [←exp_nat_mul,←exp_add];congr 1;norm_num;ring
    simp_rw [id];rw [integral_const_mul,integral_stdGaussian_exp_inner,←exp_add];congr 1;ring
  have mv : Measurable (fun g : E => g+v) := measurable_id.add_const v
  have mshift : Measurable (fun g : E => F (g+v)) := mF.comp mv
  have raw : (∫ g,f (g+v) ∂G)=∫ g,r g*f g ∂G := by
    rw [←integral_map mv.aemeasurable mf.aestronglyMeasurable,window_shiftedGaussian,
      integral_withDensity_eq_integral_toReal_smul (show Measurable (fun g : E => windowExp (⟪v,g⟫_ℝ-‖v‖^2/2)) from by unfold windowExp;fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [windowExp,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,r,G]
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=G) (p:=2) (q:=2) (by rw [Real.holderConjugate_iff];norm_num)
    (ae_of_all _ rp) (ae_of_all _ fp) (by simpa using lr) (by simpa using lf)
  simp only [Real.rpow_two,rr,ff,←raw] at cs
  let J := ∫ g,‖F g‖^(2*q) ∂G
  have j0 : 0≤J := integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  have u0 : 0≤∫ g,f (g+v) ∂G := integral_nonneg fun _ => fp _
  have l := rpow_le_rpow u0 cs (inv_nonneg.mpr pq.le)
  have eq : (exp (‖v‖^2)^(1/(2:ℝ))*J^(1/(2:ℝ)))^q⁻¹=exp (‖v‖^2/(2*q))*J^(2*q)⁻¹ := by
    rw [mul_rpow (rpow_nonneg (exp_pos _).le _) (rpow_nonneg j0 _),←rpow_mul (exp_pos _).le,←rpow_mul j0,←exp_mul]
    congr 2 <;> ring
  have fac : exp (‖v‖^2/(2*q))≤3 := (exp_le_exp.mpr ((div_le_one p2).mpr (by linarith))).trans exp_one_lt_three.le
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr pq).ne' ENNReal.ofReal_ne_top
    mshift.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr p2).ne' ENNReal.ofReal_ne_top mF.aestronglyMeasurable,
    ENNReal.toReal_ofReal pq.le,ENNReal.toReal_ofReal p2.le]
  change (∫ g,f (g+v) ∂G)^q⁻¹≤3*J^(2*q)⁻¹
  exact l.trans (eq.le.trans (mul_le_mul_of_nonneg_right fac (rpow_nonneg j0 _)))

end SqrtDiffusion.November
