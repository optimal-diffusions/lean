import DiffusionLower.Revision20261203.PreprocessingRemark38DegenerateEndpoint
import DiffusionLower.Revision20261203.PreprocessingLabeledOriginalEndpoint

/-! Uniform (3.15) constant and bulk terms in the actual original
fresh-draw protocol for all small tolerances. After this theorem, the
only unassembled term is the nondegenerate square-root contribution. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3400000

open Dense.Revised (κ A₀)
variable {d N : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

private theorem remark38_rate_ge_one (d esc u : ℝ) : 1≤remark38Rate d esc u := le_max_left _ _
private theorem remark38_rate_ge_bulk (d esc u : ℝ) : remark38Bulk d esc u≤remark38Rate d esc u :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem original_remark38_constant_and_bulk :
    ∃ d₀ : ℕ, ∃ c α₀ : ℝ, 0<c ∧ 0<α₀ ∧ α₀≤1/64 ∧
      ∀ (d N : ℕ) (_ : d₀≤d)
      (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (kind : TrainingKind)
      (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
      (useH : Bool) (δ esc α C : ℝ) (_ : 0<δ) (_ : δ≤1) (_ : 0≤esc) (_ : 0<α) (_ : α≤α₀)
      (_ : labeledBothScoreC≤C) (P q : ℝ≥0∞)
      (_ : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (remark38PrepayExponent*d))),
      OriginalUniformGuarantees (δ:=δ) (esc:=esc) C A F kind offline fresh useH α P q →
        ENNReal.ofReal c≤q ∧
        ENNReal.ofReal (c*remark38Bulk d esc (remark38Tolerance useH α))≤q := by
  obtain ⟨dF,cF,αF,hcF,hαF,hFloor⟩ := original_exact_score_universal_fresh_floor (Ω:=Ω) (Λ:=Λ) (S:=S)
  obtain ⟨dD,cD,αD,hcD,hαD,hαD1,hDeg⟩ := original_remark38_degenerate_full_rate (Ω:=Ω) (Λ:=Λ) (S:=S)
  obtain ⟨m₀,hm₀,hmLarge⟩ := labeled_large_dimension_uniform
  let d₀ := max dF (max dD (2*m₀))
  let α₀ := min αF αD
  let C_B : ℝ := 3*147456*A₀
  let C_0 : ℝ := 384*A₀
  have hCB : 0<C_B := by unfold C_B; positivity [Dense.Revised.A₀_pos]
  have hC0 : 0<C_0 := by unfold C_0; positivity [Dense.Revised.A₀_pos]
  let c := min (min cD cF) (min (cF/C_0) C_B⁻¹)
  have hc : 0<c := lt_min (lt_min hcD hcF) (lt_min (div_pos hcF hC0) (inv_pos.2 hCB))
  refine ⟨d₀,c,α₀,hc,lt_min hαF hαD,(min_le_right _ _).trans hαD1,?_⟩
  intro d N hd A F kind offline fresh hOff hOn useH δ esc α C hδ hδ1 he hα hαcap hC P q hBudget HG
  have hCabs : 3072≤C := labeledBothScoreC_ge.trans hC
  have hF : dF≤d := (le_max_left _ _).trans hd
  have hD : dD≤d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hmD : 2*m₀≤d := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have H := HG.restrict hδ hCabs
  let u := remark38Tolerance useH α
  have hu : 0<u := remark38Tolerance_pos useH hα
  have hu1 : u≤1/64 := (remark38Tolerance_le useH hα
    (hαcap.trans ((min_le_right _ _).trans (hαD1.trans (by norm_num))))).trans
      (hαcap.trans ((min_le_right _ _).trans hαD1))
  have hU : ENNReal.ofReal cF≤q := by
    have hBudget₀ : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp ((d:ℝ)/256)) := by
      rw [div_eq_inv_mul]
      exact remark38_count_budget_mono (by simpa only [one_div] using remark38PrepayExponent_le_floor) hBudget
    exact hFloor d N hF A F kind offline fresh useH δ esc hδ hδ1 P q hBudget₀ H.offline_bound
      H.fresh_bound (fun I hI => (H.loss_bound I hI).trans (hαcap.trans (min_le_left _ _)))
  have h0 : ENNReal.ofReal c≤q :=
    (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _))).trans hU
  refine ⟨h0,?_⟩
  by_cases hDegenerate : remark38DegenerateRegime d useH α esc
  · have hn : ENNReal.ofReal (cD*remark38Rate d esc u)≤q :=
      hDeg d N hD A F kind offline fresh useH δ esc α C hδ hδ1 he hα
        (hαcap.trans (min_le_right _ _)) hCabs P q hBudget hDegenerate HG
    have hb : 0≤remark38Bulk d esc u := by unfold remark38Bulk; positivity
    refine (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hb).trans ?_)).trans hn
    exact mul_le_mul_of_nonneg_left (remark38_rate_ge_bulk _ _ _) hcD.le
  · unfold remark38DegenerateRegime at hDegenerate
    push Not at hDegenerate
    have hU' : exp (-(labeledAbsRate*(d:ℝ)))≤u := (le_of_lt hDegenerate.1)
    have hE : exp (-(2*labeledAbsRate*(d:ℝ)))≤esc^2 := (le_of_lt hDegenerate.2)
    have hsplit : ∃ m r : ℕ, r+m=d ∧ m₀≤m ∧ m≤r ∧ r≤m+1 := by
      refine ⟨d/2,d-d/2,by omega,by omega,by omega,by omega⟩
    obtain ⟨m,r,rfl,hm,hmr,hrm⟩ := hsplit
    have hm1 : 0<m := hm₀.trans hm
    have hdMR : ((r+m:ℕ):ℝ)≤3*m := by exact_mod_cast (show r+m≤3*m by omega)
    by_cases hK : 1≤calibratedModerateK m u esc
    · obtain ⟨hCloud,hs,hlog,hpoly⟩ := hmLarge m hm
      have hCal := labeled_moderate_finite_bounds_from_large_dimensions hm1 hmr hrm hCloud hs hlog hpoly
        (by simpa only [neg_mul] using hU') hu1 (by simpa only [neg_mul] using hE)
      have hB : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (labeledAbsRate*(r+m:ℕ))) :=
        remark38_count_budget_mono remark38PrepayExponent_lt.le hBudget
      have H := HG.restrict hδ hC
      have hL := actual_labeled_calibrated_original_protocol_lower useH A F kind offline fresh hδ hδ1 hCal
        hCloud hK hB (fun I hI _ => H.offline_bound I hI) (fun I hI _ => H.fresh_bound I hI)
        (fun I hI _ => (H.loss_bound I hI).trans_eq (remark38Tolerance_recovers useH hα).symm)
      have hCB0 : c≤C_B⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
      have hb0 : 0≤remark38Bulk (r+m:ℕ) esc u := by unfold remark38Bulk; positivity
      refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hCB0 hb0).trans ?_)).trans hL
      unfold remark38Bulk C_B
      have hDen : 0<147456*A₀*u := by positivity [Dense.Revised.A₀_pos]
      have hInner : ((r+m:ℕ):ℝ)*esc^2/3≤(m:ℝ)*esc^2 := by
        apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).2
        nlinarith only [mul_le_mul_of_nonneg_right hdMR (sq_nonneg esc)]
      calc
        _ = (((r+m:ℕ):ℝ)*esc^2/3)/(147456*A₀*u) := by
          field_simp [Dense.Revised.A₀_pos.ne',hu.ne']
        _ ≤ _ := div_le_div_of_nonneg_right hInner hDen.le
    · have hmB := calibratedModerateK_small_signal_bound hu hu1 (lt_of_not_ge hK)
      have hBulk : remark38Bulk (r+m:ℕ) esc u≤C_0 := by
        unfold remark38Bulk C_0
        calc
          _ ≤ (3*(m:ℝ))*esc^2/u := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdMR (sq_nonneg esc)) hu.le
          _ = 3*((m:ℝ)*esc^2/u) := by ring
          _ ≤ 384*A₀ := by linarith only [hmB]
      have hc0 : c≤cF/C_0 := (min_le_right _ _).trans (min_le_left _ _)
      have hMul : c*remark38Bulk (r+m:ℕ) esc u≤cF := by
        refine (mul_le_mul_of_nonneg_left hBulk hc.le).trans ?_
        exact ((le_div_iff₀ hC0).1 hc0)
      exact (ENNReal.ofReal_le_ofReal hMul).trans hU

end
end DiffusionLower.Revision20261203
