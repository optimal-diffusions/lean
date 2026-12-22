import DiffusionLower.CurrentManuscript.PreprocessingRateCalibration
import DiffusionLower.CurrentManuscript.PreprocessingTailPhysical
import SqrtDiffusion.CurrentMatching.ExactOriginalPhysical

/-! The current paired-score dense preprocessing rate for every positive accuracy. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
set_option maxHeartbeats 2500000
open Revision20261203 Dense.Revised
open SqrtDiffusion.CurrentMatching.ExactModel

theorem current_dense_original_rate_balanced :
    ∃ m₀ : ℕ, ∃ cpre c C : ℝ, 128≤m₀ ∧ 0<cpre ∧ 0<c ∧ 258≤C ∧
      ∀ (m r N : ℕ), m₀≤m → m≤r → r≤m+1 → (N:ℝ)≤exp (cpre*(r+m:ℕ)) →
      ∀ {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]
        (A : OriginalPrep (r+m) N Ω T) (F : OriginalFresh (r+m) N T Λ)
        (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
        {δ esc eps : ℝ}, 0<δ → δ≤1 → 0<eps → eps≤1/10 →
        (∀ o s, A.queryCount o s=(N:ℝ≥0∞)) →
        ∀ (S : Set (Input (r+m) ((r+m:ℕ):ℝ) δ esc)) (q : ℝ≥0∞),
        allTimeBothScoresClass (r+m) ((r+m:ℕ):ℝ) δ esc C ⊆ S →
        (∀ I∈S, (∫⁻ p, originalFreshCost A F I.positiveOracle p
          ∂(originalTrainingLaw (N:=N) .clean δ I.prior offline).prod fresh)≤q) →
        (∀ I∈S, (∫ p, ambientConditionalLoss true A F fresh I p
          ∂originalTrainingLaw (N:=N) .clean δ I.prior offline)≤eps) →
        ENNReal.ofReal (c*max 1 (((r+m:ℕ):ℝ)*esc^2/eps^2))≤q := by
  obtain ⟨ce,hce,dex,hFloorSpec⟩ := exists_original_physical_floor
  obtain ⟨p,hp,hCal⟩ := current_preprocessing_moderate_calibration
  obtain ⟨j,hj⟩ := exists_nat_ge (512/currentPreprocessingRate)
  obtain ⟨l,hl⟩ := exists_nat_ge (log (2:ℝ)/labeledAbsRate)
  let m₀ := max p (max dex (max j l))
  let cpre := min ce (min (currentPreprocessingRate/8) (labeledAbsRate/2))
  let B := 1+24576*A₀+2621440/currentPreprocessingRate+3*(9437184*A₀)
  let c := 1/(8*B)
  let C := max 258 labeledBothScoreC
  have hB : 0<B := by dsimp [B]; positivity [A₀_pos,currentPreprocessingRate_pos]
  have hc : 0<c := by dsimp [c]; positivity
  have hcpre : 0<cpre := by dsimp [cpre]; positivity [currentPreprocessingRate_pos,labeledAbsRate_pos]
  have hcB : c*B=1/8 := by dsimp [c]; field_simp
  have hBr : 0<2621440/currentPreprocessingRate := by positivity [currentPreprocessingRate_pos]
  have hInv : 0<1/currentPreprocessingRate := one_div_pos.mpr currentPreprocessingRate_pos
  have hc1 : c≤1/8 := by
    have hB1 : 1≤B := by dsimp [B]; linarith [A₀_pos]
    nlinarith
  refine ⟨m₀,cpre,c,C,hp.trans (le_max_left _ _),hcpre,hc,le_max_left _ _,?_⟩
  intro m r N hm hMr hRm hN Ω Λ T _ _ _ A F offline fresh _ _ δ esc eps hδ hδ1 heps heps1 hExact S q hClass hCost hRisk
  have hpM : p≤m := (le_max_left _ _).trans hm
  have hdexM : dex≤m := (le_max_left _ _).trans ((le_max_right p _).trans hm)
  have hjM : j≤m := (le_max_left _ _).trans ((le_max_right dex _).trans ((le_max_right p _).trans hm))
  have hlM : l≤m := (le_max_right _ _).trans ((le_max_right dex _).trans ((le_max_right p _).trans hm))
  have hm128 : 128≤m := hp.trans hpM
  have hm1 : 1≤m := by omega
  have hd1 : 1≤r+m := by omega
  have hD0 : 0≤((r+m:ℕ):ℝ) := Nat.cast_nonneg _
  have hD2 : 2*(m:ℝ)≤((r+m:ℕ):ℝ) := by exact_mod_cast (show 2*m≤r+m by omega)
  have hD3 : ((r+m:ℕ):ℝ)≤3*(m:ℝ) := by exact_mod_cast (show r+m≤3*m by omega)
  have hCe : cpre≤ce := min_le_left _ _
  have hCt : cpre≤currentPreprocessingRate/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hCb : cpre≤labeledAbsRate/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hNe : (N:ℝ)≤exp (ce*(r+m:ℕ)) := hN.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCe hD0))
  have hC1 : 1≤C := by dsimp [C]; linarith [le_max_left (258:ℝ) labeledBothScoreC]
  have hFloor : ENNReal.ofReal ((1:ℝ)/8)≤q := by
    apply hFloorSpec (show dex≤r+m by omega) hNe A F offline fresh hδ hδ1 hC1
      (show eps≤49/100 by linarith) hExact true S q
    · exact (exactBothClass_subset_allTimeBoth _ _ _ _ _).trans hClass
    · exact hCost
    · exact hRisk
  have hBounded (hR : ((r+m:ℕ):ℝ)*esc^2/eps^2≤B) :
      ENNReal.ofReal (c*(((r+m:ℕ):ℝ)*esc^2/eps^2))≤q := by
    exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hR hc.le).trans_eq hcB)).trans hFloor
  have hRate : ENNReal.ofReal (c*(((r+m:ℕ):ℝ)*esc^2/eps^2))≤q := by
    by_cases hU : exp (-currentPreprocessingRate*(r+m:ℕ))≤eps^2
    · by_cases hEsc : exp (-(2*currentPreprocessingRate)*(r+m:ℕ))≤esc^2
      · have hu1 : eps^2≤1/64 := by nlinarith
        obtain ⟨H,hD,hdecay,hβ⟩ := hCal m hpM r hMr hRm (eps^2) esc hU hu1 hEsc
        by_cases hK : 1≤calibratedModerateK m (eps^2) (esc/8)
        · have hBudget : (N:ℝ≥0∞)+(N:ℝ≥0∞)≤ENNReal.ofReal (exp (labeledAbsRate*(r+m:ℕ))) := by
            have hlR := hl.trans (Nat.cast_le.mpr hlM)
            have hlog := (div_le_iff₀ labeledAbsRate_pos).mp hlR
            have hgap : log (2:ℝ)+cpre*((r+m:ℕ):ℝ)≤labeledAbsRate*(r+m:ℕ) := by
              have hh := mul_le_mul_of_nonneg_right hCb hD0
              nlinarith [labeledAbsRate_pos]
            have hn2 := mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ)≤2)
            have he : 2*exp (cpre*(r+m:ℕ))≤exp (labeledAbsRate*(r+m:ℕ)) := by
              rw [← exp_log (by norm_num : (0:ℝ)<2),← exp_add]
              exact exp_le_exp.mpr hgap
            have hn := hn2.trans he
            have hh := ENNReal.ofReal_le_ofReal hn
            rw [two_mul,ENNReal.ofReal_add (Nat.cast_nonneg N) (Nat.cast_nonneg N)] at hh
            simpa only [ENNReal.ofReal_natCast] using hh
          have hFinite := current_dense_original_finite_lower true A F .clean offline fresh hδ hδ1 H
            (by omega) (by omega) hD hdecay hβ hK hBudget
            (fun I _ _ => by simp only [hExact,lintegral_const,measure_univ,mul_one]; exact le_rfl)
            (fun I hI _ => hCost I (hClass (allTimeBothScoresClass_mono hδ.le (le_max_right _ _) hI)))
            (fun I hI _ => by
              simpa only [ite_true,Real.sqrt_sq heps.le] using
                hRisk I (hClass (allTimeBothScoresClass_mono hδ.le (le_max_right _ _) hI)))
          apply le_trans (ENNReal.ofReal_le_ofReal ?_) hFinite
          have hBden : 3*(9437184*A₀)≤B := by dsimp [B]; linarith [A₀_pos]
          have hcden : c*(3*(9437184*A₀))≤1 := by nlinarith [mul_le_mul_of_nonneg_left hBden hc.le]
          have hcoef : c*((r+m:ℕ):ℝ)≤(m:ℝ)/(9437184*A₀) := by
            apply (le_div_iff₀ (by positivity [A₀_pos] : 0<9437184*A₀)).mpr
            have hscale := mul_le_mul_of_nonneg_left hD3 (show 0≤c*(9437184*A₀) by positivity [A₀_pos])
            have hmScale := mul_le_mul_of_nonneg_right hcden (Nat.cast_nonneg (α:=ℝ) m)
            nlinarith
          have hmul := mul_le_mul_of_nonneg_right hcoef (div_nonneg (sq_nonneg esc) (sq_nonneg eps))
          convert hmul using 1 <;> ring
        · apply hBounded
          exact (current_preprocessing_small_calibrated_signal hRm hm1 (sq_pos_of_pos heps) hu1 (lt_of_not_ge hK)).trans
            (by dsimp [B]; linarith [A₀_pos,div_pos (by norm_num : (0:ℝ)<3) currentPreprocessingRate_pos])
      · apply hBounded
        exact (current_preprocessing_small_score hD0 hU (le_of_not_ge hEsc)).trans
          (by dsimp [B]; rw [show 2621440/currentPreprocessingRate=2621440*(1/currentPreprocessingRate) by ring]; nlinarith [A₀_pos])
    · let J := currentPreprocessingRate*((r+m:ℕ):ℝ)/8
      have hJ : 128≤J := by
        have hjR := hj.trans (Nat.cast_le.mpr hjM)
        have hh := (div_le_iff₀ currentPreprocessingRate_pos).mp hjR
        dsimp [J]
        nlinarith [currentPreprocessingRate_pos]
      have hJd : J≤((r+m:ℕ):ℝ) := by dsimp [J]; nlinarith [currentPreprocessingRate_le_one]
      have hE : eps≤exp (-4*J) := by
        apply (sq_le_sq₀ heps.le (exp_nonneg _)).mp
        rw [show exp (-4*J)^2=exp (-4*J)*exp (-4*J) by ring,← exp_add]
        convert le_of_not_ge hU using 1; dsimp [J]; ring
      have hNJ : (N:ℝ)≤exp J := hN.trans (exp_le_exp.mpr (by
        dsimp [J]
        simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hCt hD0))
      have hTail := current_tail_batch_short_span_physical hd1 hδ hδ1 (le_max_left _ _) hJ hJd heps hE hNJ
        A F offline fresh S hClass hRisk
      apply hBounded
      have hh : ((r+m:ℕ):ℝ)*esc^2/eps^2≤2621440/currentPreprocessingRate := by
        apply (div_le_iff₀ (sq_pos_of_pos heps)).mpr
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ currentPreprocessingRate_pos).mpr
        dsimp [J] at hTail
        nlinarith
      exact hh.trans (by dsimp [B]; linarith [A₀_pos])
  rw [mul_max_of_nonneg _ _ hc.le,ENNReal.ofReal_max]
  exact max_le ((ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using hc1)).trans hFloor) hRate

end DiffusionLower.CurrentManuscript
