import DiffusionLower.Ambiguity.RevisedCommonField
import DiffusionLower.Ambiguity.RevisedTwoAtomCells
import DiffusionLower.Ambiguity.RevisedGaussianMoments

/-! True posterior Jensen and the two genuine Gaussian branches in A.2. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Ambiguity.Revised
variable {d : ℕ}

private theorem integrable_recon_atom (hd : 0 < d) {a₀ y t : ℝ} {M : ℝ}
    (hA : 0 < a₀) (ht : 0 < t) (hM : 0 ≤ M)
    (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) :
    Integrable (fun x => (reconstruct a₀ (axis hd x)-y)^2)
      (smoothed (Measure.dirac (line hd y)) t) := by
  let f := fun z : ℝ => (reconstruct a₀ z-y)^2
  have hf : Measurable f := ((measurable_reconstruct _).sub_const _).pow_const 2
  have hmap := smoothedDirac_axis_map hd y t
  change Integrable (f ∘ axis hd) _
  rw [← integrable_map_measure hf.aestronglyMeasurable (measurable_axis hd).aemeasurable,
    hmap, integrable_map_measure hf.aestronglyMeasurable (by fun_prop)]
  let σ := Real.sqrt t
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  let c := |reconstruct a₀ y-y|
  let k := 1+2*M
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hi : Integrable (fun g : ℝ => (2*(k*σ)^2)*g^2+2*c^2) standardReal :=
    (integrable_std_real_sq.const_mul _).add (integrable_const _)
  apply hi.mono' (hf.comp (by fun_prop)).aestronglyMeasurable
  filter_upwards with g
  have hb := reconstruct_spatial hA hM hχ (y+σ*g) y
  have he : y+σ*g-y = σ*g := by ring
  rw [he,abs_mul,abs_of_nonneg hσ] at hb
  have hgap : |reconstruct a₀ (y+σ*g)-y| ≤ k*σ*|g|+c := by
    have H := abs_sub_le (reconstruct a₀ (y+σ*g)) (reconstruct a₀ y) y
    exact H.trans (add_le_add (hb.trans_eq (by unfold k; ring)) le_rfl)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (reconstruct a₀ (y+σ*g)-y)^2 ≤ _
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hgap
  rw [sq_abs] at hsq
  refine hsq.trans ?_
  nlinarith only [sq_nonneg (k*σ*|g|-c),sq_abs g]

private theorem integral_recon_atom (hd : 0 < d) (a₀ y t : ℝ) :
    (∫ x, (reconstruct a₀ (axis hd x)-y)^2 ∂smoothed (Measure.dirac (line hd y)) t) =
      (∫ g : ℝ, (reconstruct a₀ (y+Real.sqrt t*g)-y)^2 ∂standardReal) := by
  let f := fun z : ℝ => (reconstruct a₀ z-y)^2
  have hf : Measurable f := ((measurable_reconstruct _).sub_const _).pow_const 2
  change (∫ x, f (axis hd x) ∂smoothed (Measure.dirac (line hd y)) t) = _
  rw [← integral_map (measurable_axis hd).aemeasurable hf.aestronglyMeasurable,
    smoothedDirac_axis_map hd y t, integral_map (by fun_prop) hf.aestronglyMeasurable]

private theorem rare_recon_cost (hd : 0 < d) {a₀ a t : ℝ} {M : ℝ}
    (hA : 0 < a₀) (ha : a₀ ≤ a) (ht : 0 < t) (hM : 0 ≤ M)
    (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) :
    (∫ x, (reconstruct a₀ (axis hd x)-a)^2 ∂smoothed (Measure.dirac (line hd a)) t) ≤
      (1+2*M)^2*t := by
  rw [integral_recon_atom hd]
  let k := (1+2*M)^2*t
  have hcost (g : ℝ) : (reconstruct a₀ (a+Real.sqrt t*g)-a)^2 ≤ k*g^2 := by
    have hb := reconstruct_spatial hA hM hχ (a+Real.sqrt t*g) a
    rw [construct_fixes_rare hA ha,
      show a+Real.sqrt t*g-a=Real.sqrt t*g by ring,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hb
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hb
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt ht.le,sq_abs] at h
    exact h.trans_eq (by unfold k; ring)
  have hR := integrable_recon_atom hd (y:=a) hA ht hM hχ
  let f := fun z : ℝ => (reconstruct a₀ z-a)^2
  have hf : Measurable f := ((measurable_reconstruct _).sub_const _).pow_const 2
  change Integrable (f ∘ axis hd) _ at hR
  rw [← integrable_map_measure hf.aestronglyMeasurable (measurable_axis hd).aemeasurable,
    smoothedDirac_axis_map hd a t, integrable_map_measure hf.aestronglyMeasurable (by fun_prop)] at hR
  apply (integral_mono hR (integrable_std_real_sq.const_mul _) hcost).trans
  rw [integral_const_mul,integral_std_real_sq,mul_one]

private theorem background_recon_cost (hd : 0 < d) {a₀ t : ℝ} {M : ℝ}
    (hA : 0 < a₀) (ht : 0 < t) (hM : 0 ≤ M)
    (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) :
    (∫ x, (reconstruct a₀ (axis hd x))^2 ∂smoothed (Measure.dirac (0:Euc d)) t) ≤
      t*affineTailConstant*Real.exp (-a₀^2/(64*t)) := by
  rw [← line_zero hd]
  have h := integral_recon_atom hd a₀ 0 t
  simp only [zero_add,sub_zero] at h
  rw [h]
  let σ := Real.sqrt t
  let v := a₀/(4*σ)
  have hσ : 0 < σ := Real.sqrt_pos.2 ht
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hcost (g : ℝ) : (reconstruct a₀ (σ*g))^2 ≤
      t*(Set.Ici v).indicator (fun z : ℝ => z^2) g := by
    by_cases hg : g ∈ Set.Ici v
    · rw [Set.indicator_of_mem hg]
      have h := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 (abs_reconstruct_le a₀ (σ*g))
      rw [sq_abs,sq_abs,mul_pow] at h
      simpa only [σ,Real.sq_sqrt ht.le] using h
    · rw [Set.indicator_of_notMem hg,mul_zero]
      have hh : σ*g ≤ a₀/4 := by
        have h' : g < v := lt_of_not_ge hg
        have hh := (lt_div_iff₀ (show 0 < 4*σ by positivity)).1 h'
        linarith only [hh]
      rw [construct_zero hA hh]
      norm_num
  have hR := integrable_recon_atom hd (y:=0) hA ht hM hχ
  let f := fun z : ℝ => (reconstruct a₀ z-0)^2
  have hf : Measurable f := ((measurable_reconstruct _).sub_const _).pow_const 2
  change Integrable (f ∘ axis hd) _ at hR
  rw [← integrable_map_measure hf.aestronglyMeasurable (measurable_axis hd).aemeasurable,
    smoothedDirac_axis_map hd 0 t, integrable_map_measure hf.aestronglyMeasurable (by fun_prop)] at hR
  simp only [f,zero_add,sub_zero] at hR
  have hI := (integrable_std_real_sq.indicator (measurableSet_Ici (a:=v))).const_mul t
  apply (integral_mono hR hI hcost).trans
  rw [integral_const_mul]
  have htail := mul_le_mul_of_nonneg_left (tail_sq_upper hv) ht.le
  have he : -v^2/4 = -a₀^2/(64*t) := by
    unfold v
    rw [div_pow,mul_pow,show σ^2 = t from Real.sq_sqrt ht.le]
    ring
  rw [he] at htail
  exact htail.trans_eq (by ring)

set_option maxHeartbeats 900000 in
/-- True normalized MSE of the reconstruction score at every t <= 2T. -/
theorem smallNoise_risk (hd : 0 < d) {β a t M : ℝ} (hβ : 0 < β)
    (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1)
    (ha : anchor d β ≤ a) (ht : 0 < t) (htT : t ≤ 2*blendTime d β)
    (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) :
    let P := twoAtoms hd β a hβ.le hβ1
    let s := reconstructField hd (anchor d β)
    Integrable (fun x => ‖s t x-exactScore P.prior t x‖^2) (smoothed P.prior t) ∧
    t*(∫ x, ‖s t x-exactScore P.prior t x‖^2 ∂smoothed P.prior t)
      ≤ ((1+2*M)^2+affineTailConstant)*β := by
  dsimp only
  let b := anchor d β
  let P := twoAtoms hd β a hβ.le hβ1
  let s := reconstructField hd b
  let ν := smoothed P.prior t
  let D := fun x : Euc d => reconstruct b (axis hd x)
  let F := fun x : Euc d => (D x-rarePosterior hd (a:=a) hβ.le hβ1 t x*a)^2
  have hb : 0 < b := by
    have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
    unfold b anchor radius
    positivity
  have hAtom₀ : Integrable (fun x => (D x)^2) (smoothed (Measure.dirac (P.atom false)) t) := by
    have h := integrable_recon_atom hd (y:=0) hb ht hM hχ
    change Integrable (fun x => (reconstruct b (axis hd x))^2) (smoothed (Measure.dirac (0:Euc d)) t)
    simpa only [line_zero,sub_zero] using h
  have hAtom₁ : Integrable (fun x => (D x-a)^2) (smoothed (Measure.dirac (P.atom true)) t) :=
    integrable_recon_atom hd (y:=a) hb ht hM hχ
  have hL₀ : Integrable (fun x => P.posteriorWeight t x false*(D x)^2) ν :=
    P.integrable_posteriorWeight_smul ht false _ hAtom₀
  have hL₁ : Integrable (fun x => P.posteriorWeight t x true*(D x-a)^2) ν :=
    P.integrable_posteriorWeight_smul ht true _ hAtom₁
  have hJ (x : Euc d) : F x ≤
      P.posteriorWeight t x false*(D x)^2+P.posteriorWeight t x true*(D x-a)^2 := by
    have h := P.posteriorWeight_sum ht x
    rw [Fintype.sum_bool] at h
    have hf := P.posteriorWeight_nonneg ht x false
    have hp := P.posteriorWeight_nonneg ht x true
    have he : P.posteriorWeight t x false = 1-P.posteriorWeight t x true := by linarith
    rw [he]
    change (D x-P.posteriorWeight t x true*a)^2 ≤
      (1-P.posteriorWeight t x true)*(D x)^2+P.posteriorWeight t x true*(D x-a)^2
    nlinarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr (show P.posteriorWeight t x true ≤ 1 by linarith))) (sq_nonneg a)]
  have hM₀ : Measurable (D : Euc d → ℝ) := (measurable_reconstruct _).comp (measurable_axis hd)
  have hW : Measurable (rarePosterior hd (a:=a) hβ.le hβ1 t) :=
    (P.measurable_posteriorWeight true).comp (measurable_const.prodMk measurable_id)
  have hF_meas : Measurable F := (hM₀.sub (hW.mul_const _)).pow_const 2
  have hF : Integrable F ν := by
    apply (hL₀.add hL₁).mono' hF_meas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hJ x
  have hEnergy (x : Euc d) : ‖s t x-exactScore P.prior t x‖^2 = (t^2)⁻¹*F x := by
    rw [exactScore_twoAtoms hd hβ.le hβ1 ht]
    unfold s reconstructField
    rw [← smul_sub,sub_sub_sub_cancel_right,← line_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht),norm_line,mul_pow,inv_pow,sq_abs]
  have hI := integral_mono hF (hL₀.add hL₁) hJ
  change (∫ x, F x ∂ν) ≤
    ∫ x, P.posteriorWeight t x false*(D x)^2+P.posteriorWeight t x true*(D x-a)^2 ∂ν at hI
  rw [integral_add hL₀ hL₁] at hI
  have hI0 := P.integral_posteriorWeight_smul ht false (fun x => (D x)^2)
  have hI1 := P.integral_posteriorWeight_smul ht true (fun x => (D x-a)^2)
  change (∫ x, P.posteriorWeight t x false*(D x)^2 ∂ν) =
    (1-β)*(∫ x, (D x)^2 ∂smoothed (Measure.dirac (0 : Euc d)) t) at hI0
  change (∫ x, P.posteriorWeight t x true*(D x-a)^2 ∂ν) =
    β*(∫ x, (D x-a)^2 ∂smoothed (Measure.dirac (line hd a)) t) at hI1
  rw [hI0,hI1] at hI
  have hbI := background_recon_cost hd hb ht hM hχ
  have haI := rare_recon_cost hd hb ha ht hM hχ
  let ℓ := oddsLog β
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by norm_num) (oddsLog_ge_one hβ hβcap)
  have ht' : 64*t*ℓ ≤ b^2 := by
    change t ≤ 2*(b^2/(128*ℓ)) at htT
    rw [← mul_div_assoc] at htT
    have h1 := (le_div_iff₀ (show 0 < 128*ℓ by positivity)).1 htT
    nlinarith only [h1]
  have hβl : β < 1 := lt_of_le_of_lt (hβcap.trans betaCap_le_quarter) (by norm_num)
  have hE : Real.exp (-b^2/(64*t)) ≤ β/(1-β) := by
    have h : ℓ ≤ b^2/(64*t) :=
      (le_div_iff₀ (show 0 < 64*t by positivity)).2 (by nlinarith only [ht'])
    have hle : -b^2/(64*t) ≤ -ℓ := by rw [neg_div]; exact neg_le_neg h
    calc
      _ ≤ Real.exp (-ℓ) := Real.exp_le_exp.mpr hle
      _ = _ := by
        unfold ℓ oddsLog
        rw [Real.exp_neg,Real.exp_log (div_pos (sub_pos.mpr hβl) hβ),inv_div]
  have hbI' : (1-β)*(∫ x, (D x)^2 ∂smoothed (Measure.dirac (0:Euc d)) t) ≤
      t*affineTailConstant*β := by
    calc
      _ ≤ (1-β)*(t*affineTailConstant*Real.exp (-b^2/(64*t))) :=
        mul_le_mul_of_nonneg_left hbI (sub_nonneg.mpr hβ1)
      _ ≤ (1-β)*(t*affineTailConstant*(β/(1-β))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hE (mul_nonneg ht.le affineTailConstant_nonneg))
          (sub_nonneg.mpr hβ1)
      _ = _ := by field_simp [(sub_pos.mpr hβl).ne']
  have haI' := mul_le_mul_of_nonneg_left haI hβ.le
  have hsource : (∫ x, F x ∂ν) ≤ t*((1+2*M)^2+affineTailConstant)*β := by
    linarith only [hI,hbI',haI']
  change Integrable (fun x => ‖s t x-exactScore P.prior t x‖^2) ν ∧
    t*(∫ x, ‖s t x-exactScore P.prior t x‖^2 ∂ν) ≤ ((1+2*M)^2+affineTailConstant)*β
  simp_rw [hEnergy]
  refine ⟨hF.const_mul _,?_⟩
  rw [integral_const_mul,← mul_assoc]
  calc
    _ ≤ (t*(t^2)⁻¹)*(t*((1+2*M)^2+affineTailConstant)*β) :=
      mul_le_mul_of_nonneg_left hsource (by positivity)
    _ = _ := by field_simp [ht.ne']

end DiffusionLower.Ambiguity.Revised
