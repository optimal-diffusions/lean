import DiffusionLower.Revision20261203.AmbientTailScore

/-! Derive the changed-mass score energy from the actual log-uniform
convolution, with the manuscript's altered atom, not a renormalized tail. -/

open MeasureTheory Real

namespace DiffusionLower.Revision20261203

noncomputable def ambientMixture (K : ℝ → ℝ) (r R b β h x : ℝ) : ℝ :=
  (1-(1+h)*β)*K x+(1+h)*logUniformTail K r R b x

theorem ambient_mixture_energy {K s sp : ℝ → ℝ} {t r R b β h : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1/3) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hK : ∀ x, 0 < K x) (hI : Integrable K) (hMass : (∫ x, K x)=1)
    (hKderiv : ∀ x, HasDerivAt K (K x*s x) x)
    (hD : ∀ x, HasDerivAt s (sp x) x)
    (hs0 : ∀ x, sp x ≤ 0) (hs1 : ∀ x, -(1/t) ≤ sp x) :
    let p := ambientMixture K r R b β 0
    let q := ambientMixture K r R b β h
    let F := fun x => t*q x*(deriv (fun z => log (q z)) x - deriv (fun z => log (p z)) x)^2
    Integrable F ∧ (∫ x, F x) ≤ 5*h^2*b := by
  let f := logUniformTail K r R b
  let fp := logUniformTail (fun x => K x*s x) r R b
  let g := fun x => (1-β)*K x+f x
  let m := fun x => f x/g x
  let gap := fun x => fp x-f x*s x
  let mp := fun x => (1-m x)*gap x/g x
  let u := fun x => ambientRatio β h (m x)
  have hβlt : 0 < 1-β := by linarith
  have hKC := continuous_iff_continuousAt.2 (fun x => (hKderiv x).continuousAt)
  have hsC := continuous_iff_continuousAt.2 (fun x => (hD x).continuousAt)
  have hfD (x : ℝ) : HasDerivAt f (fp x) x :=
    logUniformTail_hasDerivAt hr hrR hKderiv (hKC.mul hsC) x
  have hf0 (x : ℝ) : 0 ≤ f x := logUniformTail_nonneg hr hrR hb (fun z => (hK z).le)
  have hg (x : ℝ) : 0 < g x := add_pos_of_pos_of_nonneg
    (mul_pos hβlt (hK x)) (hf0 x)
  have hm0 (x : ℝ) : 0 ≤ m x := div_nonneg (hf0 x) (hg x).le
  have hm1 (x : ℝ) : m x ≤ 1 := (div_le_iff₀ (hg x)).2 (by
    rw [one_mul]; exact le_add_of_nonneg_left (mul_nonneg hβlt.le (hK x).le))
  have hgD (x : ℝ) : HasDerivAt g ((1-β)*(K x*s x)+fp x) x :=
    ((hKderiv x).const_mul _).fun_add (hfD x)
  have hmp (x : ℝ) : HasDerivAt m (mp x) x := by
    apply (posterior_hasDerivAt (hfD x) (hKderiv x) (hg x).ne').congr_deriv
    change (1-β)*(fp x*K x-f x*(K x*s x))/(g x)^2 =
      (1-f x/g x)*(fp x-f x*s x)/g x
    field_simp [(hg x).ne']
    unfold g
    ring
  have hGC := continuous_iff_continuousAt.2 (fun x => (hgD x).continuousAt)
  have hmC := continuous_iff_continuousAt.2 (fun x => (hmp x).continuousAt)
  have hmpC : Continuous mp := by
    have hCp : Continuous (Function.uncurry (fun z y : ℝ => K (z-y)*s (z-y))) :=
      (hKC.comp (continuous_fst.sub continuous_snd)).mul
        (hsC.comp (continuous_fst.sub continuous_snd))
    have hfp : Continuous fp := by
      -- Divide on the fixed positive compact tail; avoid dividing at the unused origin.
      let den := fun y : ℝ => max r y
      have hden : Continuous den := continuous_const.max continuous_id
      have hden' (y : ℝ) : 0 < den y := hr.trans_le (le_max_left _ _)
      have hc : Continuous (Function.uncurry (fun z y : ℝ => K (z-y)*s (z-y)/den y)) :=
        hCp.div (hden.comp continuous_snd) (fun v => (hden' v.2).ne')
      have he : fp = fun x => b*∫ y in r..R, K (x-y)*s (x-y)/den y := by
        funext x
        unfold fp logUniformTail
        congr 1
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hrR] at hy
        change K (x-y)*s (x-y)/y = K (x-y)*s (x-y)/den y
        rw [show den y = y from max_eq_right hy.1]
      rw [he]
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hc r R).const_mul b
    have hfC := continuous_iff_continuousAt.2 (fun x => (hfD x).continuousAt)
    exact (((continuous_const.sub hmC).mul (hfp.sub (hfC.mul hsC))).div hGC (fun x => (hg x).ne'))
  have hGap (x : ℝ) : 0 ≤ gap x ∧ t*gap x ≤ b :=
    ambient_tail_signed_gap ht hr hrR hb (fun z => (hK z).le) hI hMass hKC hD hs0 hs1
  have hMult (x : ℝ) : g x*mp x = (1-m x)*gap x := by
    change g x*((1-m x)*gap x/g x) = _
    field_simp [(hg x).ne']
  have hu (x : ℝ) : 0 < u x := (by norm_num : 0 < (1:ℝ)/2).trans_le
    (ambientRatio_ge_half hβ0 hβ hh0 hh1 (hm0 x))
  have hP : ambientMixture K r R b β 0 = g := by
    funext x; simp [ambientMixture,g,f]
  have hQ : ambientMixture K r R b β h = fun x => g x*u x := by
    funext x
    unfold ambientMixture u ambientRatio m f
    change (1-(1+h)*β)*K x+(1+h)*f x = g x*(1+h*(f x/g x-β)/(1-β))
    field_simp [(hg x).ne',hβlt.ne']
    unfold g
    ring
  have hU (x : ℝ) : HasDerivAt u (h*mp x/(1-β)) x := by
    exact ((((hmp x).sub_const β).const_mul h).div_const (1-β)).const_add 1
  have hLog : (fun x => log (g x*u x)) = fun x => log (g x)+log (u x) :=
    funext (fun x => log_mul (hg x).ne' (hu x).ne')
  have hS (x : ℝ) : deriv (fun y => log (g y*u y)) x - deriv (fun y => log (g y)) x =
      h*mp x/((1-β)*u x) := by
    have h1 := (hgD x).log (hg x).ne'
    have h2 := (hU x).log (hu x).ne'
    rw [hLog, (h1.fun_add h2).deriv, h1.deriv, add_sub_cancel_left]
    field_simp [hβlt.ne',(hu x).ne']
  simp only [hP,hQ,hS]
  simpa only [← mul_assoc] using ambient_changed_mass_integrated_score ht hb hβ0 hβ hh0 hh1 hg hm0 hm1 hmp
    (fun x => (hGap x).1) (fun x => (hGap x).2) hMult
    hGC.aestronglyMeasurable hmpC.aestronglyMeasurable

end DiffusionLower.Revision20261203
