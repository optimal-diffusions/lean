import SqrtDiffusion.Predictor.NovemberPaperSourceRetention

/-! Construct the source-regularity schedule with a quantitative inverse
step when the P1 cap grows with the confidence multiplier. This prevents
a circular choice of confidence and total candidate cardinality. -/
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

theorem source_coefficients_scale {f F W w C : ℝ} (hC : 1 ≤ C)
    (hf : f ≤ C*F) (hw : w ≤ C*W) :
    slopeCoeff f ≤ C*slopeCoeff F ∧ pairCoeff f w ≤ C*pairCoeff F W ∧
    velCoeff f w ≤ C*velCoeff F W ∧ lipCoeff f w ≤ C*lipCoeff F W ∧
    jacCoeff f w ≤ C*jacCoeff F W := by
  simp only [pairCoeff,absCoeff,velCoeff,lipCoeff,slopeCoeff,jacCoeff,derivCoeff]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith only [hf,hw,hC]

theorem paperSchedule_scaled_witness
    {F c a b Csp W K : ℝ} (hF : 1 ≤ F) (hc : 0 < c) (ha : 0 < a)
    (hb : 0 ≤ b) (hsp : 0 < Csp) (hW : 0 ≤ W) (hK : 0 ≤ K) :
    ∃ A : ℝ, 0 < A ∧ ∀ {C f w k : ℝ}, 1 ≤ C → 1 ≤ f → f ≤ C*F → 0 ≤ w → 0 ≤ k →
      w ≤ C*W → k ≤ C*K →
      ∃ P : PaperSchedule f w c k a b Csp, 1/P.step = A*C^3 := by
  obtain ⟨amp,hamp,hM⟩ := exists_moment_coefficient ha (by linarith only [hF]) hb
  obtain ⟨ρ₀,hρ₀,hStep,hGrid,hGauss⟩ := exists_confidence_step (a := a) hF hW hc hK
  let A := amp*Csp/((4/5:ℝ)*ρ₀)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro C f w k hC hf hfC hw hk hwC hkC
  have hf₀ : 0 ≤ f := by linarith only [hf]
  have hC₀ : 0 < C := by linarith only [hC]
  have hC2 : 1 ≤ C^2 := one_le_pow₀ hC
  let ρ := ρ₀/C^2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρle : ρ ≤ ρ₀ := div_le_self hρ₀.le hC2
  have hCρ : C*ρ ≤ ρ₀ := by
    have hE : C^2*ρ = ρ₀ := by dsimp [ρ]; field_simp
    have hCS : C ≤ C^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hC₀.le]
    exact (mul_le_mul_of_nonneg_right hCS hρ.le).trans_eq hE
  have hCoeff (x y : ℝ) (hxy : x ≤ C*y) (hy : 0 ≤ y) :
      x*ρ ≤ y*ρ₀ := calc
    _ ≤ (C*y)*ρ := mul_le_mul_of_nonneg_right hxy hρ.le
    _ = y*(C*ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCρ hy
  obtain ⟨hsl,hbnd,hvel,hlip,hjac⟩ := source_coefficients_scale hC hfC hwC
  have hSmall : StepSmall f w c ρ := by
    refine ⟨hρle.trans hStep.one,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_left hρle (by norm_num)).trans hStep.mom
    · exact (hCoeff _ _ hsl (by unfold slopeCoeff; positivity)).trans hStep.m
    · exact (hCoeff _ _ hbnd (by unfold pairCoeff absCoeff; positivity)).trans hStep.pair
    · exact (hCoeff _ _ hvel (by unfold velCoeff; positivity)).trans hStep.vel
    · have he := hCoeff _ _ hlip (by unfold lipCoeff pairCoeff absCoeff slopeCoeff; positivity)
      nlinarith only [he,hStep.near]
    · have he := hCoeff _ _ hjac (by unfold jacCoeff derivCoeff velCoeff; positivity)
      nlinarith only [he,hStep.jac]
    · have hpow := pow_le_pow_left₀ hρ.le hρle 2
      nlinarith only [hpow,hStep.logdet]
  have hg : 4*meshCoeff c*k*ρ ≤ 1 := by
    have hKρ := hCoeff _ _ hkC hK
    have hMsh : 0 ≤ 4*meshCoeff c := by unfold meshCoeff; positivity
    have h := mul_le_mul_of_nonneg_left hKρ hMsh
    nlinarith only [h,hGrid]
  have hGaussCoeff : gaussCoeff f w c k a ≤ C^2*gaussCoeff F W c K a := by
    have hK' : k ≤ C^2*K := by
      have hCs : C ≤ C^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hC) hC₀.le]
      exact hkC.trans (mul_le_mul_of_nonneg_right hCs hK)
    have hJacSq := pow_le_pow_left₀
      (show 0 ≤ jacCoeff f w by unfold jacCoeff derivCoeff velCoeff; positivity) hjac 2
    have hDiv := div_le_div_of_nonneg_right hK' hc.le
    have hAmp := mul_le_mul_of_nonneg_right hC2 (sq_nonneg a)
    simp only [gaussCoeff,div_eq_mul_inv]
    simp only [div_eq_mul_inv] at hDiv
    nlinarith only [hK',hJacSq,hDiv,hAmp]
  have hG : ρ^2*gaussCoeff f w c k a ≤ 2 := by
    have hg₀ : 0 ≤ gaussCoeff F W c K a := by unfold gaussCoeff; positivity
    have hpow := pow_le_pow_left₀ (mul_nonneg hC₀.le hρ.le) hCρ 2
    calc
      _ ≤ ρ^2*(C^2*gaussCoeff F W c K a) :=
        mul_le_mul_of_nonneg_left hGaussCoeff (sq_nonneg _)
      _ = (C*ρ)^2*gaussCoeff F W c K a := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hpow hg₀).trans hGauss
  let ampC := amp*C
  have hampC : 0 < ampC := mul_pos hamp hC₀
  have hMC : ∀ {ℓ D : ℝ}, 1 ≤ ℓ → Real.log (2+D) ≤ b*ℓ →
      let p := ampC*ℓ
      4 ≤ p ∧ 6*(ℓ+1+Real.log (2+D)) ≤ p ∧ ℓ/p ≤ 1/5120 ∧ ℓ/p ≤ a^2/(11520*f) := by
    intro ℓ D hℓ hblog p
    obtain ⟨h4,hM6,hsmall,hspatial⟩ := hM hℓ hblog
    have hell : 0 < ℓ := zero_lt_one.trans_le hℓ
    have hAP : amp*ℓ ≤ p := by
      have h := mul_le_mul_of_nonneg_left hC (mul_nonneg hamp.le hell.le)
      dsimp [p,ampC]
      nlinarith only [h]
    refine ⟨h4.trans hAP,hM6.trans hAP,
      (div_le_div_of_nonneg_left hell.le (mul_pos hamp hell) hAP).trans hsmall,?_⟩
    have he : ℓ/p = (ℓ/(amp*ℓ))/C := by dsimp [p,ampC]; field_simp
    rw [he]
    refine (div_le_div_of_nonneg_right hspatial hC₀.le).trans ?_
    rw [div_div]
    apply div_le_div_of_nonneg_left (sq_nonneg a) (by positivity)
    nlinarith only [hfC]
  let ch := ((4/5:ℝ)*ρ)/(ampC*Csp)
  have hch : 0 < ch := by dsimp [ch]; positivity
  have hFit : ampC*Csp*ch ≤ (4/5:ℝ)*ρ := by dsimp [ch]; field_simp; linarith
  let P : PaperSchedule f w c k a b Csp :=
    ⟨ampC,ch,ρ,hampC,hch,hρ,hSmall,hg,hG,hFit,hMC⟩
  refine ⟨P,?_⟩
  change 1/ch = A*C^3
  dsimp [ch,ρ,A,ampC]
  field_simp

/-- The literal P1 envelope κ=16+C has one quantitatively controlled
source schedule for every sufficiently large confidence C. -/
theorem paperSchedule_at_P1_confidence {a b Csp : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hsp : 0 < Csp) :
    ∃ A : ℝ, 0 < A ∧ ∀ {C : ℝ}, 1 ≤ C →
      ∃ P : PaperSchedule (32*(16+C)) (160*(16+C)) (1/32) (32*(16+C)) a b Csp,
        1/P.step = A*C^3 := by
  obtain ⟨A,hA,H⟩ := paperSchedule_scaled_witness (F := 544) (W := 2720) (K := 544)
    (by norm_num) (by norm_num : (0:ℝ) < 1/32) ha hb hsp (by norm_num) (by norm_num)
  refine ⟨A,hA,?_⟩
  intro C hC
  exact H hC (by linarith only [hC]) (by linarith only [hC])
    (by linarith only [hC]) (by linarith only [hC])
    (by linarith only [hC]) (by linarith only [hC])

end SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
