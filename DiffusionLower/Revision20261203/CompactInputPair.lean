import DiffusionLower.Revision20261203.CompactAllVariance
import DiffusionLower.Revision20261203.CompactModelPadding
import DiffusionLower.Revision20261203.CompactTerminalLaw

/-! The compact construction supplies two actual old-model inputs that
share a single complete smooth oracle. No score or support promise is
assumed of the pair. -/

open MeasureTheory Set Filter Real
open scoped ENNReal ContDiff

namespace DiffusionLower.Revision20261203

noncomputable section

open _root_.DiffusionLower.Dense (embeddedPrior embeddedField)
open RevisedPadding (spatial_pad isSmoothField_embeddedField)

structure CompactInputPair (d : ℕ) (k δ esc a B b β h : ℝ) (i : Fin d) where
  P : Input d k δ esc
  Q : Input d k δ esc
  same : P.field = Q.field
  smooth_P : IsSmoothField d P.field
  smooth_Q : IsSmoothField d Q.field
  exact_P : ∀ t > 0, ∀ x, exactScore P.prior t x = P.field t x
  lip_P : ∀ u ≥ δ, SpatialLipschitzOn u (19*k/u) P.field
  lip_Q : ∀ u ≥ δ, SpatialLipschitzOn u (19*k/u) (exactScore Q.prior)
  project_P : P.target.map (fun x => x i/sqrt δ) = compactBaseLaw a B b β
  project_Q : Q.target.map (fun x => x i/sqrt δ) = compactChangedLaw a B b β h

private theorem compact_positiveTime_slice {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f scalarPositiveTime) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun x => f (t,x)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht)

def compact_manuscript_input_pair {d : ℕ} {k δ esc β h : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 512 ≤ k)
    (hβ0 : 0 < β) (hβLower : exp (-k/8) ≤ β) (hβUpper : β ≤ exp (-64))
    (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hErr : h^2*(β/log (min (exp (k/4)) (sqrt (d/(δ*β))) /
      (4*sqrt (log (1/β))))) ≤ esc^2) :
    let r := 4*sqrt (log (1/β))
    let R := min (exp (k/4)) (sqrt (d/(δ*β)))
    let b := β/log (R/r)
    CompactInputPair d k δ esc r R b β h (Fin.castLE hd 0) := by
  let r := 4*sqrt (log (1/β))
  let R := min (exp (k/4)) (sqrt (d/(δ*β)))
  let b := β/log (R/r)
  let i := Fin.castLE hd 0
  let e : Euc d := EuclideanSpace.single i 1
  let A := (1-β)/(1+h*β)
  let B := (1+h)/(1+h*β)
  let P := compactPrior r R b (1-β) 1
  let Q := compactPrior r R b A B
  have hβ1 : β < 1 := hβUpper.trans_lt (exp_lt_one_iff.2 (by norm_num))
  have hDen : 0 < 1+h*β := by positivity
  have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr hβ1.le) hDen.le
  have hB : 0 ≤ B := by unfold B; positivity
  have hB2 : B ≤ 2 := (div_le_iff₀ hDen).2 (by nlinarith [mul_nonneg hh hβ0.le])
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨hr1, hrR, _, _, _, hMass, hb, hMom, hCover⟩ :=
    compact_parameters_calibrated hdR hδ hδ1 hβ0 hβLower hβUpper
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hb0 := (exp_pos _).le.trans hb
  have hP : 1-β+1*(b*log (R/r))=1 := by rw [hMass]; ring
  have hQ : A+B*(b*log (R/r))=1 := by
    rw [hMass]
    unfold A B
    field_simp [hDen.ne']
    ring
  let _ : IsProbabilityMeasure P :=
    compact_prior_probability hr0 hrR.le hb0 (sub_nonneg.mpr hβ1.le) zero_le_one hP
  let _ : IsProbabilityMeasure Q := compact_prior_probability hr0 hrR.le hb0 hA hB hQ
  let _ := compactModelPrior_probability P δ
  let _ := compactModelPrior_probability Q δ
  have hCarP : ∀ᵐ x ∂P, x ∈ Icc (0:ℝ) R := compact_prior_ae_mem hr0 hrR.le
  have hCarQ : ∀ᵐ x ∂Q, x ∈ Icc (0:ℝ) R := compact_prior_ae_mem hr0 hrR.le
  have hPos : ∀ t > 0, ∀ x, 0 < compactHeatDensity P δ t x ∧
      0 < compactHeatDensity Q δ t x := by
    intro t ht x
    have c : 0 < sqrt (δ/t) := sqrt_pos.mpr (div_pos hδ ht)
    have ha := mul_pos c hr0
    have hab := mul_le_mul_of_nonneg_left hrR.le c.le
    have H := compact_heat_density_eq hr0 hrR.le hb0 hβ0.le hβ1 hh hδ ht x
    rw [H.1, H.2]
    exact ⟨div_pos (compactBase_pos ha hab hb0 hβ1 _) (sqrt_pos.mpr ht),
      div_pos (compactChanged_pos ha hab hb0 hβ0.le hβ1 hh _) (sqrt_pos.mpr ht)⟩
  have hcP := compact_heat_density_joint_smooth P hCarP δ
  have hcQ := compact_heat_density_joint_smooth Q hCarQ δ
  have hDiffP {t : ℝ} (ht : 0 < t) : Differentiable ℝ (compactHeatDensity P δ t) :=
    (compact_positiveTime_slice hcP ht).differentiable (by simp)
  have hDiffQ {t : ℝ} (ht : 0 < t) : Differentiable ℝ (compactHeatDensity Q δ t) :=
    (compact_positiveTime_slice hcQ ht).differentiable (by simp)
  have hSmoothP := compact_model_field_smooth P hCarP δ (fun t ht x => (hPos t ht x).1)
  have hMeasP := compact_model_field_measurable hSmoothP
  let S := embeddedField hd 1 (compactModelField P δ)
  let priorP := embeddedPrior hd 1 (compactModelPrior P δ)
  let priorQ := embeddedPrior hd 1 (compactModelPrior Q δ)
  have hπ : IsAdmissiblePrior d k δ priorP := by
    rw [show priorP = _ from compact_model_padding_eq hd P δ]
    exact compact_intrinsic_geometry e (by simp [e])
      hr0 hrR.le hb0 (sub_nonneg.mpr hβ1.le) zero_le_one (by norm_num)
      hP hδ hMom (by linarith) hCover
  have hπ' : IsAdmissiblePrior d k δ priorQ := by
    rw [show priorQ = _ from compact_model_padding_eq hd Q δ]
    exact compact_intrinsic_geometry e (by simp [e])
      hr0 hrR.le hb0 hA hB hB2 hQ hδ hMom (by linarith) hCover
  have hSmeas := Dense.measurable_embeddedField hd 1 (compactModelField P δ) hMeasP
  have hSsmooth : IsSmoothField d S := isSmoothField_embeddedField hd zero_lt_one hSmoothP
  have hPS {t : ℝ} (ht : 0 < t) (x : Euc d) : exactScore priorP t x = S t x :=
    compact_padded_model_score hd P δ ht hCarP (hDiffP ht) (fun x => (hPos t ht x).1) x
  have hQS {t : ℝ} (ht : 0 < t) (x : Euc d) :
      exactScore priorQ t x = embeddedField hd 1 (compactModelField Q δ) t x :=
    compact_padded_model_score hd Q δ ht hCarQ (hDiffQ ht) (fun x => (hPos t ht x).2) x
  have hScores := compact_all_variance_score_and_lipschitz hdR hδ hδ1 hk hβ0 hβLower hβUpper hh
  have hPfield : IsAdmissibleField d δ esc priorP S := by
    refine ⟨hSmeas, fun t ht => ?_⟩
    simp_rw [hPS (hδ.trans_le ht), sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      ENNReal.ofReal_zero, lintegral_zero, mul_zero]
    exact bot_le
  have hQfield : IsAdmissibleField d δ esc priorQ S := by
    refine ⟨hSmeas, fun t ht => ?_⟩
    have ht0 := hδ.trans_le ht
    rw [Dense.embeddedField_energy_identity hd zero_lt_one ht0 _
      (compact_model_memLp Q δ hCarQ) _ hMeasP]
    simp only [Dense.localVariance, one_pow, div_one]
    have hZ {μ : Measure ℝ} (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ =>
        deriv (fun x => log (compactHeatDensity μ δ q.1 x)) q.2) scalarPositiveTime) :
        Continuous (fun x => deriv (fun y => log (compactHeatDensity μ δ t y)) x) :=
      (compact_positiveTime_slice hf ht0).continuous
    have hContP := hZ (compact_heat_score_joint_smooth P hCarP δ
      (fun t ht x => (hPos t ht x).1))
    have hContQ := hZ (compact_heat_score_joint_smooth Q hCarQ δ
      (fun t ht x => (hPos t ht x).2))
    obtain ⟨hi,hI⟩ := (hScores t ht).1
    rw [compact_model_energy_identity P Q ht0 (hDiffQ ht0) (fun x => (hPos t ht0 x).2)
      ((hContQ.sub hContP).pow 2).measurable hi]
    exact ENNReal.ofReal_le_ofReal (hI.trans hErr)
  let I : Input d k δ esc := ⟨priorP,S,hπ,hPfield⟩
  let J : Input d k δ esc := ⟨priorQ,S,hπ',hQfield⟩
  have hLip {μ : Measure ℝ} (hL : ∀ t ≥ δ, LipschitzWith (toNNReal (19*k/t))
      (fun x => deriv (fun y => log (compactHeatDensity μ δ t y)) x)) :
      ∀ u ≥ δ, SpatialLipschitzOn u (19*k/u) (embeddedField hd 1 (compactModelField μ δ)) := by
    intro u hu
    have hu0 := hδ.trans_le hu
    have hk0 : 0 ≤ k := by linarith
    have hC : 0 ≤ 19*k/u := by positivity
    have hC' : u⁻¹ ≤ 19*k/u := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith) hu0.le
    apply spatial_pad hd hu0 hC' (compactModelField μ δ) (compact_model_field_spatial μ hu0 hC ?_)
    intro t ht x y
    have hBound : toNNReal (19*k/t) ≤ toNNReal (19*k/u) :=
      Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_left (by positivity) hu0 ht)
    apply (hL t (hu.trans ht) x y).trans
    gcongr
  refine ⟨I,J,rfl,hSsmooth,hSsmooth,fun _ ht => hPS ht,
    hLip (fun t ht => (hScores t ht).2.1),?_,?_,?_⟩
  · intro u hu t ht x y
    rw [hQS (hδ.trans_le (hu.trans ht)), hQS (hδ.trans_le (hu.trans ht))]
    exact hLip (fun t ht => (hScores t ht).2.2) u hu t ht x y
  · unfold Input.target I
    change (smoothed priorP δ).map _ = _
    rw [show priorP = _ from compact_model_padding_eq hd P δ,
      compact_ambient_terminal_projection i P hδ,
      compact_terminal_scalar_density hr0 hrR.le hb0 (sub_nonneg.mpr hβ1.le) zero_le_one hP]
    unfold compactBaseLaw compactBase
    simp [r]
  · unfold Input.target J
    change (smoothed priorQ δ).map _ = _
    rw [show priorQ = _ from compact_model_padding_eq hd Q δ,
      compact_ambient_terminal_projection i Q hδ,
      compact_terminal_scalar_density hr0 hrR.le hb0 hA hB hQ]
    congr 1
    funext x
    congr 1
    unfold A B compactChanged
    ring

end
end DiffusionLower.Revision20261203
