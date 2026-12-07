import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferCore

/-! The same bounded potential cannot amplify a change of base Gaussian
by an additive constant. Retain the centered squared density and the
actual partition ratio to recover the perturbative center cost. -/
noncomputable section
open MeasureTheory InformationTheory Real
open scoped ENNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem exp_partition_ratio_le {Z₀ Z₁ B : ℝ}
    (h₀ : Real.exp (-B) ≤ Z₀) (h₁ : Z₁ ≤ Real.exp B) :
    Z₁/Z₀^2 ≤ Real.exp (3*B) := by
  have hp : 0 < Real.exp (-B) := Real.exp_pos _
  have hp2 : 0 < (Real.exp (-B))^2 := by positivity
  have hs : Real.exp (-B)^2 ≤ Z₀^2 := pow_le_pow_left₀ hp.le h₀ 2
  calc
    _ ≤ Real.exp B/(Real.exp (-B))^2 := div_le_div₀ (Real.exp_nonneg _) h₁ hp2 hs
    _ = _ := by
      rw [pow_two,←Real.exp_add,←Real.exp_sub]
      congr 1
      ring

private theorem bernoulli_exp_compress {C D : ℝ} (hC : 1≤C) (hD : 0≤D) :
    1+C*(Real.exp D-1) ≤ Real.exp (C*D) := by
  have hD' : 1 ≤ Real.exp D := Real.one_le_exp hD
  have h := one_add_mul_self_le_rpow_one_add (s:=Real.exp D-1) (p:=C) (by linarith only [hD']) hC
  rw [show 1+(Real.exp D-1)=Real.exp D by ring, ←Real.exp_mul, mul_comm D C] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- Appendix B.11 plus B.10 on the actual normalized tilted measures.
A base density with squared moment ≤ exp D costs exp(4B)·D even after
changing both laws by the same bounded potential. -/
theorem fors_kl_shared_bounded_potential_shift
    (P μ₀ μ₁ : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (r : Ω → ℝ) (hr : Measurable r) (hr0 : ∀ x,0≤r x)
    (hμ : μ₀ = μ₁.withDensity (fun x => ENNReal.ofReal (r x)))
    (hr2 : Integrable (fun x => (r x)^2) μ₁) {D : ℝ} (hD : 0≤D)
    (hMom : (∫ x,(r x)^2 ∂μ₁) ≤ Real.exp D)
    (h : Ω → ℝ) (hh : Measurable h) {B : ℝ} (hB : 0≤B)
    (hb : ∀ x,|h x|≤B)
    (hfin : klDiv P (μ₀.tilted h) ≠ ∞) :
    klDiv P (μ₁.tilted h) ≠ ∞ ∧
      (klDiv P (μ₁.tilted h)).toReal ≤ 2*(klDiv P (μ₀.tilted h)).toReal+Real.exp (4*B)*D := by
  let w := fun x => Real.exp (h x)
  let Z₀ := ∫ x,w x ∂μ₀
  let Z₁ := ∫ x,w x ∂μ₁
  let Q := μ₀.tilted h
  let R := μ₁.tilted h
  let c := Z₁/Z₀
  let s := fun x => c*r x
  have hwm : Measurable w := hh.exp
  have hwp (x : Ω) : 0<w x := Real.exp_pos _
  have hwB (x : Ω) : w x ≤ Real.exp B := Real.exp_le_exp.mpr (abs_le.mp (hb x)).2
  have hw₀ : Integrable w μ₀ := fors_integrable_exp_of_bound μ₀ hh (fun x => (abs_le.mp (hb x)).2)
  have hw₁ : Integrable w μ₁ := fors_integrable_exp_of_bound μ₁ hh (fun x => (abs_le.mp (hb x)).2)
  have hz₀ := fors_partition_bounds μ₀ hh hb
  have hz₁ := fors_partition_bounds μ₁ hh hb
  have hZ₀ : 0<Z₀ := (Real.exp_pos _).trans_le hz₀.1
  have hZ₁ : 0<Z₁ := (Real.exp_pos _).trans_le hz₁.1
  have hc : 0<c := div_pos hZ₁ hZ₀
  let : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hw₀
  let : IsProbabilityMeasure R := isProbabilityMeasure_tilted hw₁
  have hs : Measurable s := measurable_const.mul hr
  have hs0 (x : Ω) : 0≤s x := mul_nonneg hc.le (hr0 x)
  have hQ : Q = R.withDensity (fun x => ENNReal.ofReal (s x)) := by
    change μ₀.withDensity (fun x => ENNReal.ofReal (w x/Z₀)) =
      (μ₁.withDensity (fun x => ENNReal.ofReal (w x/Z₁))).withDensity (fun x => ENNReal.ofReal (s x))
    have e : μ₀.withDensity (fun x => ENNReal.ofReal (w x/Z₀)) =
        (μ₁.withDensity (fun x => ENNReal.ofReal (r x))).withDensity (fun x => ENNReal.ofReal (w x/Z₀)) :=
      congrArg (fun μ => μ.withDensity (fun x => ENNReal.ofReal (w x/Z₀))) hμ
    rw [e,←withDensity_mul μ₁ hr.ennreal_ofReal (hwm.div_const Z₀).ennreal_ofReal,
      ←withDensity_mul μ₁ (hwm.div_const Z₁).ennreal_ofReal hs.ennreal_ofReal]
    congr 1
    funext x
    simp only [Pi.mul_apply]
    rw [←ENNReal.ofReal_mul (hr0 x),←ENNReal.ofReal_mul (div_nonneg (hwp x).le hZ₁.le)]
    congr 1
    dsimp only [s,c]
    field_simp [hZ₀.ne',hZ₁.ne']
  have hr₁ : Integrable r μ₁ := by
    have hi : Integrable (fun _ : Ω => (1:ℝ)) (μ₁.withDensity (fun x => ENNReal.ofReal (r x))) :=
      hμ ▸ integrable_const _
    simpa only [mul_one] using (fors_integrable_withDensity_ofReal_iff μ₁ hr hr0 _).mp hi
  have hrMass : (∫ x,r x ∂μ₁) = 1 := by
    have hi := fors_integral_withDensity_ofReal μ₁ hr hr0 (fun _ => (1:ℝ))
    rw [←hμ,integral_const,probReal_univ,one_smul] at hi
    simpa only [mul_one] using hi.symm
  have hrw : Integrable (fun x => r x*w x) μ₁ :=
    (fors_integrable_withDensity_ofReal_iff μ₁ hr hr0 w).mp (hμ ▸ hw₀)
  have hZ : (∫ x,r x*w x ∂μ₁) = Z₀ := by
    change (∫ x,r x*w x ∂μ₁) = ∫ x,w x ∂μ₀
    rw [hμ,fors_integral_withDensity_ofReal μ₁ hr hr0]
  have hbmul {g : Ω → ℝ} (hg : Measurable g) (hpos : ∀ x,0≤g x) (hi : Integrable g μ₁) :
      Integrable (fun x => w x*g x) μ₁ := by
    refine (hi.const_mul (Real.exp B)).mono' (hwm.mul hg).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hwp x).le (hpos x))]
    exact mul_le_mul_of_nonneg_right (hwB x) (hpos x)
  have hdiff : Integrable (fun x => (r x-1)^2) μ₁ := by
    have h := (hr2.sub (hr₁.const_mul 2)).add (integrable_const (1:ℝ))
    refine h.congr (.of_forall fun x => ?_)
    change (r x)^2-2*r x+1 = (r x-1)^2
    ring
  have hdiffEq : (∫ x,(r x-1)^2 ∂μ₁) = (∫ x,(r x)^2 ∂μ₁)-1 := by
    have hp (x : Ω) : (r x-1)^2 = (r x)^2-2*r x+1 := by ring
    simp_rw [hp]
    rw [integral_add (f:=fun x => (r x)^2-2*r x) (hr2.sub (hr₁.const_mul 2)) (integrable_const (1:ℝ)),
      integral_sub hr2 (hr₁.const_mul 2),integral_const_mul,hrMass,integral_const,probReal_univ,one_smul]
    ring
  have hr2w := hbmul (hr.pow_const 2) (fun x => sq_nonneg (r x)) hr2
  have hdiffW := hbmul ((hr.sub measurable_const).pow_const 2) (fun x => sq_nonneg (r x-1)) hdiff
  let W := ∫ x,w x*(r x-1)^2 ∂μ₁
  have hW0 : 0≤W := integral_nonneg (fun x => mul_nonneg (hwp x).le (sq_nonneg _))
  have hW : W ≤ Real.exp B*(Real.exp D-1) := by
    calc
      W ≤ ∫ x,Real.exp B*(r x-1)^2 ∂μ₁ :=
        integral_mono hdiffW (hdiff.const_mul _) (fun x => mul_le_mul_of_nonneg_right (hwB x) (sq_nonneg _))
      _ = Real.exp B*((∫ x,(r x)^2 ∂μ₁)-1) := by rw [integral_const_mul,hdiffEq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hMom _) (Real.exp_nonneg _)
  have hsplit (x : Ω) : w x*(r x)^2 = w x*(r x-1)^2+2*(r x*w x)-w x := by ring
  have htotal : (∫ x,w x*(r x)^2 ∂μ₁) = W+2*Z₀-Z₁ := by
    simp_rw [hsplit]
    rw [integral_sub (f:=fun x => w x*(r x-1)^2+2*(r x*w x)) (hdiffW.add (hrw.const_mul 2)) hw₁,
      integral_add (f:=fun x => w x*(r x-1)^2) (g:=fun x => 2*(r x*w x))
        hdiffW (hrw.const_mul 2),integral_const_mul,hZ]
  have hs2 : Integrable (fun x => (s x)^2) R := by
    apply (integrable_tilted_iff hw₁ _).2
    refine (hr2w.const_mul (c^2)).congr (.of_forall fun x => ?_)
    change c^2*(w x*(r x)^2) = w x*(c*r x)^2
    ring
  have hsEq : (∫ x,(s x)^2 ∂R) = (Z₁/Z₀^2)*W + 2*c - c^2 := by
    change (∫ x, (s x)^2 ∂μ₁.tilted h) = _
    rw [integral_tilted]
    change (∫ x,(w x/Z₁)*(s x)^2 ∂μ₁) = _
    have he (x : Ω) : (w x/Z₁)*(s x)^2 = (Z₁/Z₀^2)*(w x*(r x)^2) := by
      dsimp only [s,c]
      field_simp [hZ₀.ne',hZ₁.ne']
    simp_rw [he]
    rw [integral_const_mul,htotal]
    dsimp only [c]
    field_simp [hZ₀.ne']
  have hsc : (∫ x,(s x)^2 ∂R) ≤ 1+(Z₁/Z₀^2)*W := by
    rw [hsEq]
    nlinarith only [sq_nonneg (c-1)]
  have hD' : 0≤Real.exp D-1 := sub_nonneg.mpr (Real.one_le_exp hD)
  have hCoeff : Z₁/Z₀^2 ≤ Real.exp (3*B) := exp_partition_ratio_le hz₀.1 hz₁.2
  have hBound : (∫ x,(s x)^2 ∂R) ≤ Real.exp (Real.exp (4*B)*D) := by
    calc
      _ ≤ 1+(Z₁/Z₀^2)*W := hsc
      _ ≤ 1+Real.exp (3*B)*(Real.exp B*(Real.exp D-1)) := by
        gcongr
      _ = 1+Real.exp (4*B)*(Real.exp D-1) := by
        rw [←mul_assoc,←Real.exp_add,show 3*B+B=4*B by ring]
      _ ≤ _ := bernoulli_exp_compress (Real.one_le_exp (by positivity)) hD
  exact fors_kl_reference_transfer P Q R s hs hs0 hQ hs2 (by positivity) hBound hfin

end SqrtDiffusion.Simulation.CCDR
