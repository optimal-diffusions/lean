import DiffusionLower.Ambiguity.RevisedTwoAtom
import DiffusionLower.Ambiguity.RevisedTwoAtomParameters
import DiffusionLower.Ambiguity.RevisedGaussianShiftEnergy

/-! Exact source A.2 large-noise score comparison under the true moved prior. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Ambiguity.Revised

variable {d : ℕ}

private def rareDensity (hd : 0 < d) (β a t : ℝ) (x : Euc d) : ℝ :=
  β*gaussianKernel d t (x-line hd a)

private def entireDensity (hd : 0 < d) (β a t : ℝ) (x : Euc d) : ℝ :=
  (1-β)*gaussianKernel d t x + rareDensity hd β a t x

private def rareMean (hd : 0 < d) (β a t : ℝ) (x : Euc d) : ℝ :=
  a * rareDensity hd β a t x / entireDensity hd β a t x

private theorem entireDensity_eq (hd : 0 < d) {β a : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (t : ℝ) (x : Euc d) :
    (twoAtoms hd β a hβ hβ1).density t x = entireDensity hd β a t x := by
  unfold FiniteMixture.density entireDensity rareDensity
  rw [Fintype.sum_bool]
  simp [twoAtoms,add_comm]

private theorem rareMean_eq (hd : 0 < d) {β a : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (t : ℝ) (x : Euc d) :
    rareMean hd β a t x = rarePosterior hd (a:=a) hβ hβ1 t x * a := by
  unfold rarePosterior FiniteMixture.posteriorWeight rareMean
  rw [entireDensity_eq hd hβ hβ1]
  simp only [twoAtoms,ite_true,rareDensity]
  ring

private theorem rareDensity_pos (hd : 0 < d) {β a t : ℝ} (hβ : 0 < β)
    (ht : 0 < t) (x : Euc d) : 0 < rareDensity hd β a t x :=
  mul_pos hβ (gaussianKernel_pos ht _)

private theorem rareDensity_le (hd : 0 < d) {β a t : ℝ} (hβ1 : β ≤ 1)
    (ht : 0 < t) (x : Euc d) :
    rareDensity hd β a t x ≤ entireDensity hd β a t x := by
  unfold entireDensity
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hβ1) (gaussianKernel_pos ht _).le)

private theorem posterior_gap_density (hd : 0 < d) {β a b t : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (ht : 0 < t) (x : Euc d) :
    let p := entireDensity hd β a t x
    let u := rareDensity hd β a t x
    let v := rareDensity hd β b t x
    let m := rareMean hd β a t x
    let n := rareMean hd β b t x
    p*(m-n) = (a-b)*u+(b-n)*(u-v) := by
  dsimp only
  unfold rareMean
  have hA := (rareDensity_pos hd (a:=a) hβ ht x).trans_le (rareDensity_le hd hβ1 ht x)
  have hB := (rareDensity_pos hd (a:=b) hβ ht x).trans_le (rareDensity_le hd hβ1 ht x)
  field_simp [hA.ne', hB.ne']
  unfold entireDensity
  ring

set_option maxHeartbeats 700000 in
private theorem posterior_gap_pointwise (hd : 0 < d) {β a b t : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hb : 0 ≤ b) (ht : 0 < t) (x : Euc d) :
    let p := entireDensity hd β a t x
    let u := rareDensity hd β a t x
    let v := rareDensity hd β b t x
    let m := rareMean hd β a t x
    let n := rareMean hd β b t x
    p*(m-n)^2 ≤ 2*(a-b)^2*u+2*b^2*((u-v)^2/u) := by
  dsimp only
  let p := entireDensity hd β a t x
  let u := rareDensity hd β a t x
  let v := rareDensity hd β b t x
  let m := rareMean hd β a t x
  let n := rareMean hd β b t x
  have hu : 0 < u := rareDensity_pos hd hβ ht x
  have hup : u ≤ p := rareDensity_le hd hβ1 ht x
  have hp : 0 < p := hu.trans_le hup
  have hn : 0 ≤ n ∧ n ≤ b := by
    dsimp [n]
    rw [rareMean_eq hd hβ.le hβ1]
    have h := rarePosterior_mem hd (a:=b) hβ.le hβ1 ht x
    exact ⟨mul_nonneg h.1 hb,mul_le_of_le_one_left hb h.2⟩
  have hh : p*(m-n) = (a-b)*u+(b-n)*(u-v) :=
    posterior_gap_density hd hβ hβ1 ht x
  have hsq := congrArg (fun w : ℝ => w^2) hh
  have hsplit : (((a-b)*u+(b-n)*(u-v))^2) ≤ 2*((a-b)*u)^2+2*((b-n)*(u-v))^2 :=
    by nlinarith only [sq_nonneg ((a-b)*u-(b-n)*(u-v))]
  have hdiff : (b-n)^2 ≤ b^2 :=
    (sq_le_sq₀ (sub_nonneg.mpr hn.2) hb).2 (by linarith [hn.1])
  have hplus :
      2*((a-b)*u)^2+2*((b-n)*(u-v))^2 ≤ 2*(a-b)^2*u^2+2*b^2*(u-v)^2 := by
    rw [mul_pow,mul_pow]
    have H := mul_le_mul_of_nonneg_right hdiff (sq_nonneg (u-v))
    linarith only [H]
  change p*(m-n)^2 ≤ 2*(a-b)^2*u+2*b^2*((u-v)^2/u)
  calc
    _ = (p*(m-n))^2/p := by field_simp [hp.ne']
    _ ≤ (2*(a-b)^2*u^2+2*b^2*(u-v)^2)/p := by
      rw [hsq]
      gcongr
      exact hsplit.trans hplus
    _ ≤ (2*(a-b)^2*u^2+2*b^2*(u-v)^2)/u :=
      div_le_div_of_nonneg_left (by positivity) hu hup
    _ = _ := by field_simp [hu.ne']

private theorem integrable_means_gap (hd : 0 < d) {β a b t : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    Integrable (fun x => (rareMean hd β a t x-rareMean hd β b t x)^2)
      (smoothed (twoAtoms hd β a hβ.le hβ1).prior t) := by
  let P := (twoAtoms hd β a hβ.le hβ1)
  let _ := isProbabilityMeasure_smoothed P.prior t
  have hm : Measurable (fun x : Euc d => (rareMean hd β a t x-rareMean hd β b t x)^2) := by
    unfold rareMean entireDensity rareDensity gaussianKernel
    fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable ((a+b)^2)
  filter_upwards with x
  have ha' := rarePosterior_mem hd (a:=a) hβ.le hβ1 ht x
  have hb' := rarePosterior_mem hd (a:=b) hβ.le hβ1 ht x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    rareMean_eq hd hβ.le hβ1,rareMean_eq hd hβ.le hβ1]
  rw [← sq_abs (rarePosterior hd (a:=a) hβ.le hβ1 t x*a-
    rarePosterior hd (a:=b) hβ.le hβ1 t x*b)]
  apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg ha hb)).2
  rw [abs_sub_comm]
  have aa := mul_le_of_le_one_left ha ha'.2
  have bb := mul_le_of_le_one_left hb hb'.2
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (mul_nonneg hb'.1 hb),abs_of_nonneg (mul_nonneg ha'.1 ha)]
    linarith)

set_option maxHeartbeats 900000 in
/-- Signed A.2 loss before applying the literal time and width scale. -/
theorem large_noise_unnormalized_le (hd : 0 < d) {β a b t : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    (∫ x, (rareMean hd β a t x-rareMean hd β b t x)^2
      ∂smoothed (twoAtoms hd β a hβ.le hβ1).prior t) ≤
    2*β*((a-b)^2+b^2*(Real.exp ((a-b)^2/t)-1)) := by
  let P := (twoAtoms hd β a hβ.le hβ1)
  let A := fun x : Euc d => gaussianKernel d t (x-line hd a)
  let B := fun x : Euc d => gaussianKernel d t (x-line hd b)
  let U := rareDensity hd β a t
  let V := rareDensity hd β b t
  have hShift := gaussianKernel_shift_chiSquare ht (line hd a) (line hd b)
  have hNorm : ‖line hd b-line hd a‖^2 = (a-b)^2 := by
    rw [← line_sub,norm_line,sq_abs]
    ring
  have hUV : (fun x : Euc d => (U x-V x)^2/U x) = fun x => β*((A x-B x)^2/A x) := by
    funext x
    change (β*A x-β*B x)^2/(β*A x) = _
    have hA : 0 < A x := gaussianKernel_pos ht _
    field_simp [hβ.ne',hA.ne']
  have hU : Integrable U volume := (gaussianKernel_integrable ht _).const_mul β
  have hUVint : Integrable (fun x => (U x-V x)^2/U x) volume := by
    rw [hUV]
    exact hShift.1.const_mul β
  let F := fun x : Euc d => (rareMean hd β a t x-rareMean hd β b t x)^2
  have hpmeas : Measurable (fun x => ENNReal.ofReal (P.density t x)) :=
    (P.measurable_density.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hpfin : ∀ᵐ x ∂volume, ENNReal.ofReal (P.density t x) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hF := integrable_means_gap hd hβ hβ1 ha hb ht
  rw [P.smoothed_eq_withDensity ht] at hF
  have hProd : Integrable (fun x => P.density t x * F x) volume := by
    have hi := (integrable_withDensity_iff_integrable_smul' hpmeas hpfin).1 hF
    exact hi.congr (Filter.Eventually.of_forall fun x => by
      change (ENNReal.ofReal (P.density t x)).toReal • F x = P.density t x*F x
      rw [ENNReal.toReal_ofReal (P.density_pos ht x).le,smul_eq_mul])
  change (∫ x, F x ∂smoothed P.prior t) ≤ _
  rw [P.smoothed_eq_withDensity ht, integral_withDensity_eq_integral_toReal_smul hpmeas hpfin]
  have hEq : (fun x => (ENNReal.ofReal (P.density t x)).toReal • F x) =
      fun x => P.density t x * F x := by
    funext x; rw [ENNReal.toReal_ofReal (P.density_pos ht x).le,smul_eq_mul]
  simp_rw [hEq]
  let G := fun x : Euc d => (2*(a-b)^2)*U x + (2*b^2)*((U x-V x)^2/U x)
  have hG : Integrable G volume := (hU.const_mul _).add (hUVint.const_mul _)
  have hcomp : ∀ x, P.density t x*F x ≤ G x := by
    intro x
    dsimp only [P]
    rw [entireDensity_eq hd hβ.le hβ1]
    exact posterior_gap_pointwise hd hβ hβ1 hb ht x
  apply (integral_mono hProd hG hcomp).trans
  unfold G
  rw [integral_add (hU.const_mul _) (hUVint.const_mul _),integral_const_mul,integral_const_mul]
  have hUI : (∫ x, U x ∂volume)=β := by
    unfold U rareDensity
    rw [integral_const_mul,gaussianKernel_integral ht _,mul_one]
  have hUVI : (∫ x, (U x-V x)^2/U x ∂volume)=β*(Real.exp ((a-b)^2/t)-1) := by
    rw [hUV,integral_const_mul,hShift.2,hNorm]
  rw [hUI,hUVI]
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
/-- True normalized score MSE against the fixed reference on the entire
large-noise regime of Construction 5.3. -/
theorem largeNoise_risk (hd : 0 < d) {β a t : ℝ} (hβ : 0 < β)
    (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1)
    (ha : a ∈ Set.Icc (anchor d β) ((1+relativeWidth β)*anchor d β))
    (htT : blendTime d β ≤ t) :
    let P := twoAtoms hd β a hβ.le hβ1
    let Q := twoAtoms hd β (anchor d β) hβ.le hβ1
    Integrable (fun x => ‖exactScore P.prior t x-exactScore Q.prior t x‖^2) (smoothed P.prior t) ∧
    t * (∫ x, ‖exactScore P.prior t x-exactScore Q.prior t x‖^2 ∂smoothed P.prior t)
      ≤ 66*β := by
  dsimp only
  let b := anchor d β
  let r := relativeWidth β
  let h := a-b
  have ht := (blendTime_pos hd hβ hβcap).trans_le htT
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb : 0 < b := by unfold b anchor radius; positivity
  have ha0 : 0 ≤ a := hb.le.trans ha.1
  have hh : 0 ≤ h := sub_nonneg.mpr ha.1
  have hr : 0 < r := (relativeWidth_bounds hβ hβcap).1
  have hr1 : r ≤ 1/32 := (relativeWidth_bounds hβ hβcap).2
  have hhbr : h ≤ r*b := by
    have hu := ha.2
    change a ≤ (1+r)*b at hu
    dsimp [h]
    nlinarith only [hu]
  have htB : r*b^2/4 ≤ t := (le_of_eq (blendTime_eq_relative d β).symm).trans htT
  have hcross : b*h/t ≤ 4 := by
    apply (div_le_iff₀ ht).2
    have h := mul_le_mul_of_nonneg_left hhbr hb.le
    nlinarith only [h,htB]
  have hsq : h^2/t ≤ 1 := by
    apply (div_le_iff₀ ht).2
    have h := mul_le_mul_of_nonneg_right hhbr hh
    have h' := mul_le_mul_of_nonneg_left hhbr (mul_nonneg hr.le hb.le)
    have hh' := mul_le_mul_of_nonneg_right (show r ≤ 1/4 by linarith) (mul_nonneg hr.le (sq_nonneg b))
    nlinarith only [h,h',hh',htB]
  have hex : Real.exp (h^2/t)-1 ≤ 2*(h^2/t) :=
    (le_abs_self _).trans ((Real.abs_exp_sub_one_le (by rw [abs_of_nonneg (by positivity)]; exact hsq)).trans_eq
      (by rw [abs_of_nonneg (by positivity)]))
  have hbig : (b^2/t)*(Real.exp (h^2/t)-1) ≤ 32 := by
    calc
      _ ≤ (b^2/t)*(2*(h^2/t)) := mul_le_mul_of_nonneg_left hex (by positivity)
      _ = 2*(b*h/t)^2 := by ring
      _ ≤ 32 := by
        have h4 := (sq_le_sq₀ (by positivity : 0 ≤ b*h/t) (by norm_num : (0:ℝ) ≤ 4)).2 hcross
        linarith only [h4]
  let P := twoAtoms hd β a hβ.le hβ1
  let Q := twoAtoms hd β b hβ.le hβ1
  let F := fun x : Euc d => (rareMean hd β a t x-rareMean hd β b t x)^2
  have hEq (x : Euc d) : ‖exactScore P.prior t x-exactScore Q.prior t x‖^2 = (t^2)⁻¹ * F x := by
    rw [exactScore_twoAtoms hd hβ.le hβ1 ht,exactScore_twoAtoms hd hβ.le hβ1 ht,
      ← smul_sub,sub_sub_sub_cancel_right,← line_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht),norm_line,mul_pow,inv_pow,sq_abs]
    rw [← rareMean_eq hd hβ.le hβ1,← rareMean_eq hd hβ.le hβ1]
  have hF : Integrable F (smoothed P.prior t) := integrable_means_gap hd hβ hβ1 ha0 hb.le ht
  change Integrable (fun x => ‖exactScore P.prior t x-exactScore Q.prior t x‖^2)
      (smoothed P.prior t) ∧
    t*(∫ x, ‖exactScore P.prior t x-exactScore Q.prior t x‖^2 ∂smoothed P.prior t) ≤ 66*β
  simp_rw [hEq]
  refine ⟨hF.const_mul _,?_⟩
  rw [integral_const_mul,← mul_assoc]
  have hInt := large_noise_unnormalized_le hd hβ hβ1 ha0 hb.le ht
  change (∫ x, F x ∂smoothed P.prior t) ≤ 2*β*(h^2+b^2*(Real.exp (h^2/t)-1)) at hInt
  calc
    _ ≤ (t*(t^2)⁻¹)*(2*β*(h^2+b^2*(Real.exp (h^2/t)-1))) :=
      mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = (2*β)*(h^2/t+(b^2/t)*(Real.exp (h^2/t)-1)) := by field_simp [ht.ne']
    _ ≤ 66*β := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hsq hbig) hβ.le]

end DiffusionLower.Ambiguity.Revised
