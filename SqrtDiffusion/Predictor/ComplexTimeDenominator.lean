import SqrtDiffusion.Predictor.HullGeometry

/-! # Genuine complex exponential denominators on the full original panel ellipse

The lower bound uses the complex exponential Taylor remainder. The open
nonvanishing domain excludes the starting time; no removable singularity is claimed.
-/
noncomputable section
namespace SqrtDiffusion.Predictor
open Set

theorem norm_complexExp_sub_one_lower {τ : ℂ} (hτ : ‖τ‖≤1/2) :
    ‖τ‖/2≤‖Complex.exp τ-1‖ := by
  have hr := Complex.norm_exp_sub_one_sub_id_le (hτ.trans (by norm_num : (1:ℝ)/2≤1))
  have ht := norm_sub_le (Complex.exp τ-1) (Complex.exp τ-1-τ)
  rw [show (Complex.exp τ-1)-(Complex.exp τ-1-τ)=τ by ring] at ht
  have hs := mul_le_mul_of_nonneg_left hτ (norm_nonneg τ)
  nlinarith [norm_nonneg τ]

theorem norm_complexExp_le_two {τ : ℂ} (hτ : ‖τ‖≤1/2) : ‖Complex.exp τ‖≤2 := by
  have hu := Complex.norm_exp_sub_one_le (hτ.trans (by norm_num : (1:ℝ)/2≤1))
  have ha : ‖Complex.exp τ‖≤‖Complex.exp τ-1‖+1 := by
    simpa only [sub_add_cancel,norm_one] using norm_add_le (Complex.exp τ-1) (1:ℂ)
  linarith

theorem norm_complexExp_inv_le_two {τ : ℂ} (hτ : ‖τ‖≤1/2) : ‖(Complex.exp τ)⁻¹‖≤2 := by
  rw [← Complex.exp_neg]
  exact norm_complexExp_le_two (by simpa only [norm_neg] using hτ)

theorem norm_complexExp_div_sub_one_le {τ : ℂ} (hτ : ‖τ‖≤1/2) (hτ0 : 0<‖τ‖) :
    ‖Complex.exp τ/(Complex.exp τ-1)‖≤4/‖τ‖ := by
  have hl := norm_complexExp_sub_one_lower hτ
  have hv := norm_complexExp_le_two hτ
  rw [norm_div]
  calc
    _ ≤ 2/(‖τ‖/2) := by gcongr
    _ = _ := by ring

def complexExpDenominatorDomain (s : ℝ) : Set ℂ := {u | Complex.exp (u-(s:ℂ))-1≠0}

theorem isOpen_complexExpDenominatorDomain (s : ℝ) : IsOpen (complexExpDenominatorDomain s) := by
  change IsOpen ((fun u : ℂ => Complex.exp (u-(s:ℂ))-1) ⁻¹' ({0}:Set ℂ)ᶜ)
  exact isClosed_singleton.isOpen_compl.preimage (by fun_prop)

theorem complexExpDenominatorDomain_of_re_pos {s : ℝ} {u : ℂ} (hu : 0<(u-(s:ℂ)).re) :
    u∈complexExpDenominatorDomain s := by
  intro he
  have hn : 1<‖Complex.exp (u-(s:ℂ))‖ := by
    rw [Complex.norm_exp]
    exact Real.one_lt_exp_iff.mpr hu
  have hv : Complex.exp (u-(s:ℂ))=1 := sub_eq_zero.mp he
  rw [hv,norm_one] at hn
  exact lt_irrefl _ hn

theorem differentiableOn_complexExp_div_sub_one (s : ℝ) :
    DifferentiableOn ℂ (fun u => Complex.exp (u-(s:ℂ))/(Complex.exp (u-(s:ℂ))-1))
      (complexExpDenominatorDomain s) := by
  have he : Differentiable ℂ (fun u => Complex.exp (u-(s:ℂ))) :=
    Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))
  exact he.differentiableOn.div (he.sub_const 1).differentiableOn (fun _ hu => hu)

/-- The literal full filled panel has all denominator bounds and lies in an open domain. -/
theorem complexTimeDenominator_on_panel {J : ℕ} (s : ℝ) {h : ℝ} (hh : 0<h)
    (h3 : 3*h≤Real.log 2) (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    ‖u-(s:ℂ)‖≤1/2 ∧ 0<(u-(s:ℂ)).re ∧ u∈complexExpDenominatorDomain s ∧
      ‖Complex.exp (u-(s:ℂ))‖≤2 ∧ ‖(Complex.exp (u-(s:ℂ)))⁻¹‖≤2 ∧
      ‖u-(s:ℂ)‖/2≤‖Complex.exp (u-(s:ℂ))-1‖ ∧
      ‖Complex.exp (u-(s:ℂ))-1‖≤2*‖u-(s:ℂ)‖ ∧
      ‖Complex.exp (u-(s:ℂ))/(Complex.exp (u-(s:ℂ))-1)‖≤4/‖u-(s:ℂ)‖ := by
  obtain ⟨w,hw,_,_,_,hre,_,hd,_⟩ := panel_displacement s hh
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  have hs : ‖u-(s:ℂ)‖≤1/2 := by linarith [Real.log_two_lt_d9]
  have hr : 0<(u-(s:ℂ)).re := by linarith
  have hn : 0<‖u-(s:ℂ)‖ := lt_of_lt_of_le hr (Complex.re_le_norm _)
  exact ⟨hs,hr,complexExpDenominatorDomain_of_re_pos hr,norm_complexExp_le_two hs,
    norm_complexExp_inv_le_two hs,norm_complexExp_sub_one_lower hs,
    Complex.norm_exp_sub_one_le (hs.trans (by norm_num)),norm_complexExp_div_sub_one_le hs hn⟩

end SqrtDiffusion.Predictor
