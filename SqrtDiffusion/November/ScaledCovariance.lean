import SqrtDiffusion.November.WeightedItoEnergy

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace SqrtDiffusion.November

/-- Scale the reverse covector energy before Young's inequality. No inverse
power of the contraction coefficient occurs, even at unit diffusion. -/
theorem scaled_reverse_covector_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w g A : ℝ → E) (Γ : ℝ → ℝ) (η t : ℝ) (ht : 0 ≤ t) (hη : 0 ≤ η) (hunit : η ≤ 1)
    (hw : Continuous w) (hg : Continuous g) (hA : Continuous A) (hΓ : Continuous Γ)
    (hw0 : w 0 = 0)
    (hd : ∀ u ∈ Icc 0 t, HasDerivAt w (g u - η • w u - (1-η) • A u) u)
    (hpsd : ∀ u ∈ Icc 0 t, 0 ≤ ⟪w u, A u⟫_ℝ)
    (hΓpos : ∀ u ∈ Icc 0 t, 0 ≤ Γ u)
    (hgrad : ∀ u ∈ Icc 0 t, ⟪w u, g u⟫_ℝ^2 ≤ ⟪w u, A u⟫_ℝ * Γ u) :
    (1-η)^2*(∫ u in 0..t, ⟪w u, A u⟫_ℝ) ≤ ∫ u in 0..t, Γ u := by
  let Q := fun u ↦ ⟪w u,A u⟫_ℝ
  let de := fun u ↦ 2*⟪w u,g u-η • w u-(1-η) • A u⟫_ℝ
  have cq : Continuous Q := hw.inner hA
  have ce : Continuous de := continuous_const.mul (hw.inner
    ((hg.sub (continuous_const.smul hw)).sub (continuous_const.smul hA)))
  let b := 1-η
  have hb : 0 ≤ b := sub_nonneg.mpr hunit
  have H u (hu : u ∈ Icc 0 t) : b^2*Q u ≤ Γ u-b*de u := by
    have hq : 0 ≤ Q u := hpsd u hu
    have hp := hΓpos u hu
    have hs : (2*b*⟪w u,g u⟫_ℝ)^2 ≤ (b^2*Q u+Γ u)^2 := by
      have h := mul_le_mul_of_nonneg_left (hgrad u hu) (sq_nonneg (2*b))
      dsimp [Q]
      nlinarith only [h,sq_nonneg (b^2*⟪w u,A u⟫_ℝ-Γ u)]
    have plus : 0 ≤ b^2*Q u+Γ u := by positivity
    have hy := (sq_le_sq.mp hs).trans_eq (abs_of_nonneg plus)
    have raw := (le_abs_self _).trans hy
    dsimp [de,Q,b] at *
    simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    nlinarith only [raw,mul_nonneg (mul_nonneg hb hη) (sq_nonneg ‖w u‖)]
  have iQ : IntervalIntegrable (fun u ↦ b^2*Q u) volume 0 t :=
    (continuous_const.mul cq).intervalIntegrable 0 t
  have iD : IntervalIntegrable (fun u ↦ b*de u) volume 0 t :=
    (continuous_const.mul ce).intervalIntegrable 0 t
  have cmp := intervalIntegral.integral_mono_on ht iQ ((hΓ.intervalIntegrable 0 t).sub iD) H
  change (∫ u in 0..t, b^2*Q u) ≤ ∫ u in 0..t, Γ u-b*de u at cmp
  rw [intervalIntegral.integral_sub (hΓ.intervalIntegrable 0 t) iD,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at cmp
  have endpt : ∫ u in 0..t, de u = ‖w t‖^2 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
      (f := fun u ↦ ‖w u‖^2) (f' := de)
      (fun u hu ↦ (hd u (by simpa [uIcc_of_le ht] using hu)).norm_sq) (ce.intervalIntegrable 0 t)
    simpa [hw0] using he
  rw [endpt] at cmp
  exact cmp.trans (sub_le_self _ (mul_nonneg hb (sq_nonneg _)))

/-- Exact revised generator line, with both dissipations retained. -/
theorem scaled_covariance_generator {η k ε J F H Htilt mix Θ gen : ℝ}
    (hη : 0 ≤ η) (hu : η ≤ 1) (hk : 1 ≤ k) (hε : ε ≤ 1)
    (hJ : 0 ≤ J) (hH : 0 ≤ H) (hT : 0 ≤ Htilt) (hmix : mix ≤ Θ)
    (hid : gen = -(1-η)*J-η*F^2-(1-η)*(k-1)*H-η*k*(1-ε)*Htilt+k*mix) :
    gen ≤ -(1-η)^2*J-η*F^2+k*Θ := by
  rw [hid]
  have hb := sub_nonneg.mpr hu
  have hk0 : 0 ≤ k := by linarith
  nlinarith only [mul_nonneg (mul_nonneg hη hb) hJ,
    mul_le_mul_of_nonneg_left hmix hk0,mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hk)) hH,
    mul_nonneg (mul_nonneg (mul_nonneg hη hk0) (sub_nonneg.mpr hε)) hT]

/-- Pointwise Young estimate in the scaled Stein integration by parts.
The right hand side is integrable once the weight times J and the
stopped scaled energy are. -/
theorem scaled_stein_cross_abs {η φ slope cross X J : ℝ} (hφ : 0 < φ)
    (hX : 0 ≤ X) (hJ : 0 ≤ J) (hcs : cross^2 ≤ X*J) :
    |(1-η)^2*slope*cross| ≤ (1-η)^2*φ*J+(slope^2/φ)*((1-η)^2*X)/4 := by
  let L := φ*J
  let R := slope^2*X/(4*φ)
  have hl : 0 ≤ L := mul_nonneg hφ.le hJ
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have eq : 4*L*R = slope^2*(X*J) := by dsimp [L,R]; field_simp
  have ds : (slope*cross)^2 ≤ (L+R)^2 := by
    nlinarith only [eq,mul_le_mul_of_nonneg_left hcs (sq_nonneg slope),sq_nonneg (L-R)]
  have bd := (sq_le_sq.mp ds).trans_eq (abs_of_nonneg (add_nonneg hl hr))
  have scalar := mul_le_mul_of_nonneg_left bd (sq_nonneg (1-η))
  rw [mul_assoc,abs_mul,abs_of_nonneg (sq_nonneg (1-η))]
  refine scalar.trans_eq ?_
  dsimp [L,R]; ring

/-- Domination supplies product integrability of the scaled differentiated
weight itself. This avoids an independent unscaled Stein boundary moment. -/
theorem scaled_stein_cross_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (left right cross : X → ℝ) (hl : Integrable left μ) (hr : Integrable right μ)
    (hm : AEStronglyMeasurable cross μ) (h : ∀ᵐ x ∂μ, |cross x| ≤ left x+right x/4) :
    Integrable cross μ := by
  exact (hl.add (hr.div_const 4)).mono' hm h

/-- The integrated cutoff Stein identity and its cross-term bound suffice
in scaled form. No integrability of an unscaled gradient term is used. -/
theorem scaled_weighted_stein_lower {η E J H cross B : ℝ} (hH : 0 ≤ H)
    (hid : (1-η)^2*E = (1-η)^2*(J-H)-cross)
    (hcross : -cross ≤ (1-η)^2*J+B/4) :
    (1-η)^2*J ≥ (1-η)^2*E/2-B/8 := by
  nlinarith only [hid,hcross,mul_nonneg (sq_nonneg (1-η)) hH]

/-- At a deterministic time all variables here are expectations. Combining
Stein with the generator leaves at least one half of the covariance energy
before the Young bound for the derivative of the potential. -/
theorem scaled_stein_drift {η E J B A K M drift : ℝ}
    (hE : 0 ≤ E)
    (hgen : drift ≤ -(1-η)^2*J-η*E + A + K)
    (hstein : (1-η)^2*J ≥ (1-η)^2*E/2-B/8) (hyoung : K ≤ E/8+M) :
    drift ≤ -(3/8)*E + A + M + B/8 := by
  nlinarith only [hgen,hyoung,hstein,mul_nonneg (sq_nonneg η) hE]

/-- Stop the scaled covector energy on the physical occupation sublevel,
then take expectations. Integrability after scaling is proved from Γ. -/
theorem scaled_stopped_covariance {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure Ω) [IsProbabilityMeasure P] (F Γ : ℝ → Ω → ℝ)
    (w g A : ℝ → Ω → E) {η t rate q D : ℝ}
    (hη : 0 ≤ η) (hu : η ≤ 1) (ht : 0 ≤ t) (hr : 0 < rate) (hq : 0 ≤ q)
    (hD : 1 ≤ D) (hsmall : rate*t ≤ q)
    (hm : Measurable (Function.uncurry F)) (hc : ∀ ω, Continuous (fun u ↦ F u ω))
    (hp : ∀ u ∈ Icc 0 t, ∀ ω, 0 ≤ F u ω)
    (hw : ∀ ω, Continuous (fun u ↦ w u ω)) (hg : ∀ ω, Continuous (fun u ↦ g u ω))
    (hA : ∀ ω, Continuous (fun u ↦ A u ω)) (hΓc : ∀ ω, Continuous (fun u ↦ Γ u ω))
    (hw0 : ∀ ω, w 0 ω = 0)
    (hd : ∀ u ∈ Icc 0 t, ∀ ω, HasDerivAt (fun v ↦ w v ω)
      (g u ω - η • w u ω - (1-η) • A u ω) u)
    (hpsd : ∀ u ∈ Icc 0 t, ∀ ω, 0 ≤ ⟪w u ω,A u ω⟫_ℝ)
    (hΓ : ∀ u ∈ Icc 0 t, ∀ ω, 0 ≤ Γ u ω)
    (hgrad : ∀ u ∈ Icc 0 t, ∀ ω, ⟪w u ω,g u ω⟫_ℝ^2 ≤ ⟪w u ω,A u ω⟫_ℝ*Γ u ω)
    (hFi : Integrable (Function.uncurry F) ((volume.restrict (uIoc 0 t)).prod P))
    (hQm : Measurable (Function.uncurry (fun u ω ↦ (1-η)^2*⟪w u ω,A u ω⟫_ℝ)))
    (hΓi : Integrable (Function.uncurry Γ) ((volume.restrict (uIoc 0 t)).prod P))
    (htest : ∀ u ∈ Icc 0 t, ∀ W : Ω → ℝ, Measurable W →
      (∀ ω, 0 ≤ W ω) → (∀ ω, W ω ≤ exp (2*q)) →
      (∫ ω, W ω*Γ u ω ∂P) ≤ D*(∫ ω, W ω*F u ω ∂P)+1) :
    let weight := fun u ω ↦ occupationWeight (fun v ↦ F v ω) rate q u
    let slope := fun u ω ↦ if rate*(∫ v in 0..u, F v ω) < 2*q then rate^2*weight u ω else 0
    Integrable (Function.uncurry (fun u ω ↦ slope u ω*((1-η)^2*⟪w u ω,A u ω⟫_ℝ)))
      ((volume.restrict (uIoc 0 t)).prod P) ∧
    (∫ ω, (∫ u in 0..t, slope u ω*((1-η)^2*⟪w u ω,A u ω⟫_ℝ)) ∂P)
      ≤ 3*rate*q*D*(∫ ω, weight t ω ∂P) := by
  apply stopped_covariance_contraction P F _ Γ t rate q D ht hr hq hD hsmall hm hc hp
    (fun ω ↦ continuous_const.mul ((hw ω).inner (hA ω)))
    (fun u h ω ↦ mul_nonneg (sq_nonneg _) (hpsd u h ω)) _ hFi hQm hΓi htest
  intro ω r hr'
  let liftMem (u : ℝ) (h : u ∈ Icc 0 r) : u ∈ Icc 0 t := ⟨h.1,h.2.trans hr'.2⟩
  change (∫ u in 0..r, (1-η)^2*⟪w u ω,A u ω⟫_ℝ) ≤ _
  rw [intervalIntegral.integral_const_mul]
  have est := scaled_reverse_covector_energy _ _ _ _ η r hr'.1 hη hu (hw ω) (hg ω)
    (hA ω) (hΓc ω) (hw0 ω) (fun u h ↦ hd u (liftMem u h) ω)
    (fun u h ↦ hpsd u (liftMem u h) ω) (fun u h ↦ hΓ u (liftMem u h) ω)
    (fun u h ↦ hgrad u (liftMem u h) ω)
  exact est

/-- The expected Stein error and martingale balance close a full prefix
without any division by 1−η. The functions are deterministic-time means.
B already includes the squared rescaling, also at the endpoint. -/
theorem uniform_weighted_prefix (E J B A K M drift G : ℝ → ℝ)
    {η t rate q D C E₀ Eₜ : ℝ}
    (ht : 0 ≤ t) (hD : 0 ≤ D) (hC : 1 ≤ C) (hGt : 0 ≤ G t)
    (hsmall : rate*q ≤ 1)
    (ie : IntervalIntegrable E volume 0 t)
    (ib : IntervalIntegrable B volume 0 t)
    (im : IntervalIntegrable (fun u ↦ A u+M u) volume 0 t)
    (idrift : IntervalIntegrable drift volume 0 t)
    (he : ∀ u ∈ Icc 0 t, 0 ≤ E u)
    (hgen : ∀ u ∈ Icc 0 t, drift u ≤ -(1-η)^2*J u-η*E u+A u+K u)
    (hstein : ∀ u ∈ Icc 0 t, (1-η)^2*J u ≥ (1-η)^2*E u/2-B u/8)
    (hyoung : ∀ u ∈ Icc 0 t, K u ≤ E u/8+M u)
    (mom : (∫ u in 0..t, A u+M u) ≤ C*D*(1+rate^2*D)*(∫ u in 0..t, G u))
    (contract : (∫ u in 0..t, B u) ≤ 3*rate*q*D*G t)
    (balance : (∫ u in 0..t, drift u) = Eₜ-E₀)
    (endpoint : E₀-Eₜ ≤ C*D*G t)
    (gint : 0 ≤ ∫ u in 0..t, G u) :
    (∫ u in 0..t, E u) ≤ 8*C*D*(G t+(1+rate^2*D)*(∫ u in 0..t, G u)) := by
  have row u (h : u ∈ Icc 0 t) := scaled_stein_drift (he u h)
    (hgen u h) (hstein u h) (hyoung u h)
  have r u (h : u ∈ Icc 0 t) :
      3*E u ≤ 8*(A u+M u)+B u-8*drift u := by linarith only [row u h]
  have cmp := intervalIntegral.integral_mono_on ht (ie.const_mul 3)
    (((im.const_mul 8).add ib).sub (idrift.const_mul 8)) r
  change (∫ u in 0..t, 3*E u) ≤ ∫ u in 0..t, 8*(A u+M u)+B u-8*drift u at cmp
  rw [intervalIntegral.integral_sub ((im.const_mul 8).add ib) (idrift.const_mul 8),
    intervalIntegral.integral_add (im.const_mul 8) ib,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,balance] at cmp
  have cg : D*G t ≤ C*(D*G t) := le_mul_of_one_le_left (mul_nonneg hD hGt) hC
  have rsmall := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hD hGt)
  have pos := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ C) hD)
    (by positivity : 0 ≤ 1+rate^2*D)) gint
  nlinarith only [cmp,mom,contract,endpoint,cg,rsmall,pos,
    mul_nonneg (by linarith : 0 ≤ C) (mul_nonneg hD hGt)]

end SqrtDiffusion.November
