import SqrtDiffusion.Algorithm.NovemberGridProbeAccuracy
import SqrtDiffusion.Algorithm.NovemberGridProbeLogSupplier

/-! Nominal Gaussian selector sandwich at the appendix's logarithmic probe
precision: the shared-radius analytic moments and independent bank mean/max
bound are consumed here. Both deterministic-time learned-score MSE terms
remain explicit, and no conditional selected-law error is assumed. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Posterior SqrtDiffusion.Tests SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private def selectorFrob (prior : Measure E) [IsProbabilityMeasure prior] (s : ℝ) (z : E) :=
  Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))

private theorem measurable_selectorFrob (prior : Measure E) [IsProbabilityMeasure prior] (s : ℝ) :
    Measurable (selectorFrob prior s) := by
  unfold selectorFrob frobeniusSq
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => (measurable_channelCovariance_entries prior s i j).pow_const 2)

private def residualBank {q : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (s a : ℝ) (p : E × (Fin q → E)) :=
  rootMeanSquare q (fun j (_ : Unit) =>
    normalizedCovarianceProbeError prior s a p.1 (oracle (s,p.1)) (p.2 j)) ()

private theorem measurable_normalizedResidual (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (s a : ℝ) :
    Measurable (fun p : E × E =>
      normalizedCovarianceProbeError prior s a p.1 (oracle (s,p.1)) p.2) := by
  have hm := (Channel.measurable_posteriorMean prior).comp
    ((measurable_const (a := s)).prodMk (measurable_fst : Measurable (Prod.fst : E × E → E)))
  have he := (Channel.measurable_posteriorMean prior).comp
    ((measurable_const (a := s + Real.log (Oracle.queryScale a))).prodMk
      (measurable_actualQuery oracle ho s a))
  have hC := (Channel.measurable_posteriorCovariance prior).comp
    ((measurable_const (a := s)).prodMk (measurable_fst : Measurable (Prod.fst : E × E → E)))
  have hEval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) := by fun_prop
  have hi : Measurable (fun p : E × E => Channel.posteriorCovariance prior s p.1 p.2) :=
    hEval.measurable.comp (hC.prodMk measurable_snd)
  simp only [normalizedCovarianceProbeError, gaussianMatrixLinearMap_channelCovariance]
  exact (((he.const_smul (Oracle.queryScale a)⁻¹).sub hm).const_smul (Real.sqrt a)⁻¹).sub hi
private theorem measurable_residualBank {q : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (s a : ℝ) :
    Measurable (residualBank (q := q) prior oracle s a) := by
  have hone := measurable_normalizedResidual prior oracle ho s a
  unfold residualBank rootMeanSquare
  apply Real.continuous_sqrt.measurable.comp
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j _
  exact (hone.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp
    measurable_snd))).norm.pow_const 2

set_option maxHeartbeats 350000 in
/-- Actual learned Gaussian bank failure using only upper precision of
order `a*k*D`. The controlled numerical errors are the ideal-bank tail,
the independent analytic RMS and maximum tails, and the retained query
density tail; oracle error is accounted for at its actual two time laws.
The coarse floor, anchor and exponential-residual scalar margins remain
visible rather than requiring a stronger `a*k^2*D` upper precision. -/
theorem covarianceProbePass_bad_le_of_log_precision [DecidableEq ι]
    {N J i q : ℕ} (hi : i < N) (hq : 0 < q)
    (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle)
    {hf σa σh s δ t₀ κ D k rate L c bOrd floor : ℝ}
    (hhf : 0 < hf) (hσa : 0 < σa) (hσh : 0 < σh)
    (hδ : 0 < δ) (hs : s ≤ -Real.log δ/2)
    (hκ : 1 ≤ κ) (hD : 1 ≤ D) (hk : 2 ≤ k) (hrate : 0 ≤ rate)
    (hbOrd : 0 < bOrd) (hkD : k ≤ bOrd*D) (hFloor₀ : 0 ≤ floor)
    (hL : 0 < L) (hc : 0 < c)
    (hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+t₀ ≤ κ*D) :
    let H := step hf (capacity J i hi)
    let a := σa*H
    let T := σh/(8*H)
    let r := Real.sqrt a*(T/3)
    let CBank := (Real.log 5+1)/(Real.log 2/4)
    let CRadius := conditioningRadiusCoefficient (1/32) κ rate * (1+floor) * (1+bOrd)
    let t := s + Real.log (Oracle.queryScale a)
    a ≤ 1 → Real.exp (-floor*k) ≤ a →
    a*k*D ≤ min (1/(32*conditioningRadiusCoefficient (1/32) κ rate*(1+floor)*(1+bOrd)))
      ((1/32)/(8*bOrd)) →
    a*k*D ≤ (1/8:ℝ)^2 / (72^2*2*CBank*CRadius) →
    r^2 ≤ D → Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ T/3 →
    a*r^2*L ≤ c →
    let Q := Channel.outputLaw prior s
    let B₀ := ∫⁻ z, learnedErrorSq prior oracle s z ∂Q
    let B₁ := ∫⁻ z, learnedErrorSq prior oracle t z ∂Channel.outputLaw prior t
    (Q.prod (probeLaw q))
       {v | ¬ covarianceProbePass (J := J) hi hf σa σh s oracle v.1 v.2
        (Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s v.1)))} ≤
      (ENNReal.ofReal (Real.exp (-t₀)) + B₀/ENNReal.ofReal (r^2)) +
        (((ENNReal.ofReal (2*Real.exp (-(q:ℝ)/256)) + ((q:ℝ≥0∞)*ENNReal.ofReal ((1/2:ℝ)^k) + ENNReal.ofReal (Real.exp (-(q:ℝ))))) +
          (q:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-L/(2*c)))) +
          ENNReal.ofReal (Real.exp (1+c/(2*L)+(a*(32*(κ*D)))/2))*B₁/ENNReal.ofReal (r^2)) := by
  dsimp only
  intro haone hFloor hprec hScale hAnchorSq hExp hShift
  let H := step hf (capacity J i hi)
  let a := σa*H
  let T := σh/(8*H)
  let r := Real.sqrt a*(T/3)
  let K := κ*D
  let Q := Channel.outputLaw prior s
  let t := s + Real.log (Oracle.queryScale a)
  let B₀ := ∫⁻ z, learnedErrorSq prior oracle s z ∂Q
  let B₁ := ∫⁻ z, learnedErrorSq prior oracle t z ∂Channel.outputLaw prior t
  let μ := probeLaw (ι := ι) q
  let P1 : Set E := {z | Channel.posteriorThetaExponentialMoment prior s z ≤ Real.exp K}
  let Cache : Set E := {z | ‖cachedMean oracle s z-Channel.posteriorMean prior s z‖ ≤ r}
  let Good := P1 ∩ Cache
  let M := Q.restrict Good
  let BI := idealBad (q := q) (channelCovarianceMatrix prior s)
  let BR : Set (E × (Fin q → E)) :=
    {v | selectorFrob prior s v.1/8+T/3 < residualBank prior oracle s a v}
  let BA := (retainedBank (q := q) prior oracle s a)ᶜ
  let BL := retainedBank (q := q) prior oracle s a ∩
    {v | ENNReal.ofReal (r^2) < learnedBankSq prior oracle s a v}
  let B := (BI ∪ BR) ∪ BA ∪ BL
  let Bad : Set (E × (Fin q → E)) := {v | ¬ covarianceProbePass (J := J) hi hf σa σh s
    oracle v.1 v.2 (selectorFrob prior s v.1)}
  have hH : 0 < H := step_pos hhf _
  have ha : 0 < a := mul_pos hσa hH
  have hT : 0 < T := by unfold T; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = a*(T/3)^2 := by unfold r; rw [mul_pow, Real.sq_sqrt ha.le]
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hκ hD
  let R := conditioningChosenRadius (1/32) κ rate D k a
  let CBank := (Real.log 5+1)/(Real.log 2/4)
  let CRadius := conditioningRadiusCoefficient (1/32) κ rate * (1+floor) * (1+bOrd)
  let A := Real.sqrt (2*k*CBank)
  obtain ⟨hPrecR,hPrecGauss,hRadius⟩ := shared_probe_precision_of_coarse_budget
    ha haone hk hD (by norm_num : 0 < (1/32:ℝ)) hbOrd hkD hFloor₀ hFloor hprec
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hAnchor : r ≤ R := (sq_le_sq₀ hr.le hR).1
    (hAnchorSq.trans (conditioningChosenRadius_sq_ge_dimension
      (by norm_num : 0 < (1/32:ℝ)) (by positivity) (by positivity) ha haone))
  have hCBank : 0 < CBank := by
    unfold CBank
    exact div_pos (by have h := Real.log_pos (show (1:ℝ)<5 by norm_num); positivity)
      (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  have hCRadius : 0 < CRadius := by
    have h := (conditioningRadiusCoefficient_control (C₀ := κ) (rate := rate)
      (by norm_num : 0 < (1/32:ℝ))).1
    unfold CRadius
    positivity
  have hSlope : 72*Real.sqrt a*R*A ≤ 1/8 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : 0 ≤ (1/8:ℝ))).1
    have hA : A^2 = 2*k*CBank := Real.sq_sqrt (by positivity)
    have hs := Real.sq_sqrt ha.le
    calc
      _ = 72^2*a*R^2*(2*k*CBank) := by simp only [mul_pow,hs,hA]
      _ ≤ 72^2*a*(CRadius*D)*(2*k*CBank) := by gcongr
      _ = (a*k*D)*(72^2*2*CBank*CRadius) := by ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).1 hScale
  have hGood : MeasurableSet Good := by
    have hp1 := (Channel.measurable_posteriorThetaExponentialMoment prior).comp
      ((measurable_const (a := s)).prodMk (measurable_id (α := E)))
    have hmean := (Channel.measurable_posteriorMean prior).comp
      ((measurable_const (a := s)).prodMk (measurable_id (α := E)))
    exact (measurableSet_le hp1 measurable_const).inter
      (measurableSet_le ((measurable_cachedMean oracle ho s).sub hmean).norm measurable_const)
  have hM : M ≤ Q := Measure.restrict_le_self
  have hMass : M univ ≤ 1 := by simpa only [measure_univ] using (Measure.le_iff'.1 hM univ)
  have hCache : Q Cacheᶜ ≤ B₀/ENNReal.ofReal (r^2) := by
    rw [show Cacheᶜ = {z | r < ‖cachedMean oracle s z-Channel.posteriorMean prior s z‖} by
      ext z; simp [Cache]]
    exact cacheFailure_le_l2 Q prior oracle ho s r hr B₀ le_rfl le_rfl
  have hP1 : Q P1ᶜ ≤ ENNReal.ofReal (Real.exp (-t₀)) := by
    have hreal : Q.real P1ᶜ ≤ Real.exp (-t₀) := by
      refine (measureReal_mono ?_).trans (Channel.posteriorThetaExponentialMoment_markov prior hδ hs t₀)
      intro z hz
      change ¬ Channel.posteriorThetaExponentialMoment prior s z ≤ Real.exp K at hz
      exact (Real.exp_le_exp.mpr hΘ).trans (lt_of_not_ge hz).le
    have h := ENNReal.ofReal_le_ofReal hreal
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have hGoodErr : (Q.prod μ) (Goodᶜ ×ˢ univ) ≤
      ENNReal.ofReal (Real.exp (-t₀)) + B₀/ENNReal.ofReal (r^2) := by
    rw [Measure.prod_prod, measure_univ, mul_one]
    change Q (P1 ∩ Cache)ᶜ ≤ _
    rw [compl_inter]
    exact (measure_union_le _ _).trans (add_le_add hP1 hCache)
  have hCaps (z : E) (hz : z ∈ Good) :
      PicardStartingCaps prior s z (1/32) (32*K) (32*K) (160*K) := by
    have hFine : K/(1/32:ℝ) ≤ 32*K := by apply le_of_eq; ring
    have hLog : K ≤ 32*K := by linarith only [hK]
    have hFourth : 5*(K/(1/32:ℝ)) ≤ 160*K := by apply le_of_eq; ring
    exact picardStartingCaps_of_sourceMoment_fine prior s z (by norm_num) hK
      (Channel.integrable_posterior_theta_exp prior s z) hz.1 hFine hLog hFine hFourth
  have hsmall : ∀ᵐ z ∂M, ‖Oracle.estimateHistoryShift prior s a id
      (fun _ : E => (0 : E)) (cachedMean oracle s) z‖^2 ≤ c/L := by
    apply ae_restrict_of_forall_mem hGood
    intro z hz
    have hs₀ := Real.sqrt_nonneg a
    have hz₀ : ‖cachedMean oracle s z-Channel.posteriorMean prior s z‖ ≤ r := hz.2
    simp only [Oracle.estimateHistoryShift, Oracle.queryComparisonShift, id_eq, smul_zero,
      zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀]
    rw [mul_pow, Real.sq_sqrt ha.le]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz₀ 2) ha.le).trans
      ((le_div_iff₀ hL).2 hShift)
  have htrace : ∀ᵐ z ∂M, a*Matrix.trace (channelCovarianceMatrix prior s z) ≤ a*(32*K) := by
    apply ae_restrict_of_forall_mem hGood
    intro z hz
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hCaps z hz).trace) ha.le
  have hI : (M.prod μ) BI ≤ ENNReal.ofReal (2*Real.exp (-(q:ℝ)/256)) := by
    refine (idealBad_le_visitMass hq M _ (channelCovariance_posSemidef prior s)
      (measurableSet_idealBad _ (measurable_channelCovariance_entries prior s))).trans ?_
    exact (mul_le_mul' le_rfl hMass).trans_eq (mul_one _)
  let BRes : ℝ≥0∞ := (q:ℝ≥0∞)*ENNReal.ofReal ((1/2:ℝ)^k)+ENNReal.ofReal (Real.exp (-(q:ℝ)))
  have hpoint : ∀ᵐ z ∂M, μ (Prod.mk z ⁻¹' BR) ≤ BRes := by
    apply ae_restrict_of_forall_mem hGood
    intro z hz
    have hMk : Measurable (Prod.mk z : E → E × E) := measurable_prodMk_left
    have he₀ := (measurable_normalizedResidual prior oracle ho s a).comp hMk
    have he : Measurable fun g : E => normalizedCovarianceProbeError prior s a z (oracle (s,z)) g := by
      simpa only [Function.comp_def] using he₀
    exact oneSidedResidual_bankTail_of_shared_radius hq prior s a k (1/32) K κ rate D T
      z (oracle (s,z)) ha haone hk (by norm_num) hrate hD hK le_rfl he
      (Channel.integrable_posterior_theta_exp prior s z) hz.1 hPrecR hPrecGauss
      ((show ‖oracle (s,z)-Channel.posteriorMean prior s z‖ ≤ r from hz.2).trans hAnchor)
      hSlope hExp
  have hRes : (M.prod μ) BR ≤ BRes := by
    have hBR : MeasurableSet BR :=
      measurableSet_lt (((measurable_selectorFrob prior s).comp measurable_fst).div_const 8
        |>.add measurable_const) (measurable_residualBank prior oracle ho s a)
    rw [Measure.prod_apply hBR]
    calc
      _ ≤ ∫⁻ _ : E, BRes ∂M := lintegral_mono_ae hpoint
      _ = BRes * M univ := lintegral_const _
      _ ≤ BRes := (mul_le_mul' le_rfl hMass).trans_eq (mul_one _)
  have hA : (M.prod μ) BA ≤ (q:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-L/(2*c))) := by
    refine (actualBank_not_retained_chernoff (q := q) M prior oracle ho s a L c hL hc hsmall).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul' le_rfl hMass).trans_eq (mul_one _)
  have hB : (M.prod μ) BL ≤
      ENNReal.ofReal (Real.exp (1+c/(2*L)+(a*(32*K))/2))*B₁/ENNReal.ofReal (r^2) := by
    exact retainedBank_bad_le M prior oracle ho s a _ _
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne' ENNReal.ofReal_ne_top
      (retainedActualBank_errorL2 hq M prior s a L c (a*(32*K)) ha hL hc (by positivity)
        oracle ho hsmall htrace hM B₁ le_rfl)
  have hsub : Bad ⊆ (Goodᶜ ×ˢ univ) ∪ (B ∩ (Good ×ˢ univ)) := by
    rintro ⟨z,g⟩ hbad
    by_cases hz : z ∈ Good
    · apply Or.inr
      refine ⟨?_,hz,mem_univ g⟩
      by_contra! hBneg
      have hBI : (z,g) ∉ BI := fun h => hBneg (Or.inl (Or.inl (Or.inl h)))
      have hBR : (z,g) ∉ BR := fun h => hBneg (Or.inl (Or.inl (Or.inr h)))
      have hBA : (z,g) ∈ retainedBank prior oracle s a := by
        by_contra! h
        exact hBneg (Or.inl (Or.inr h))
      have hBL : learnedBankSq prior oracle s a (z,g) ≤ ENNReal.ofReal (r^2) := by
        by_contra! h
        exact hBneg (Or.inr ⟨hBA,h⟩)
      have hIdeal :
          |rootMeanSquare q (fun j (_ : Unit) => idealProbe prior s z (g j)) () -
            selectorFrob prior s z| ≤ selectorFrob prior s z/8 := by
        exact le_of_not_gt hBI
      have hShifted := shiftedRMS_le_of_learnedBankSq hq prior oracle s a (T/3) ha
        (by positivity) z g (by rwa [← hr2])
      have hc₀ : ‖normalizedCacheError prior oracle s a z‖ ≤ T/3 := by
        unfold normalizedCacheError
        have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsqrt.le)]
        exact (inv_mul_le_iff₀ hsqrt).2 hz.2
      exact hbad (covarianceProbePass_of_component_budgets hi hq prior oracle hhf hσa
        z g _ hIdeal (le_of_not_gt hBR) hShifted hc₀)
    · exact Or.inl ⟨hz,mem_univ g⟩
  have hCover : (Q.prod μ) (B ∩ (Good ×ˢ univ)) = (M.prod μ) B := by
    rw [← Measure.restrict_apply' (hGood.prod MeasurableSet.univ),
      ← Measure.restrict_prod_eq_prod_univ]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hCover]
  exact add_le_add hGoodErr ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hI hRes)) hA)) hB))

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
