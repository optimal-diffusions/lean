import SqrtDiffusion.Algorithm.NovemberGridGaussianSourceGate
import SqrtDiffusion.Algorithm.NovemberGridSelectorLocalFailure

/-! The selector sandwich is an event of the *nominal* start/probe law.
The learned-score terms below use deterministic-time posterior-mean MSE, not
a score tolerance postulated at each selected or visited state. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Posterior SqrtDiffusion.Tests SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- An unscaled learned-score MSE threshold on the actual retained query
bank gives the scaled RMS allowance used by the sandwich. The rescaling
at the query is contractive, and there is no probe-count loss. -/
theorem shiftedRMS_le_of_learnedBankSq {q : ℕ} (hq : 0 < q)
    (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (s a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (x : E) (bank : Fin q → E)
    (h : learnedBankSq prior oracle s a (x,bank) ≤ ENNReal.ofReal (a*r^2)) :
    rootMeanSquare q (fun j (_ : Unit) => shiftedLearnedError prior oracle s a x (bank j)) ()
      ≤ r := by
  let err (j : Fin q) :=
    oracle (s + Real.log (Oracle.queryScale a), actualQuery oracle s a (x,bank j)) -
      Channel.posteriorMean prior (s + Real.log (Oracle.queryScale a))
        (actualQuery oracle s a (x,bank j))
  let v := (q : ℝ)⁻¹ * ∑ j : Fin q, ‖err j‖^2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have he : learnedBankSq prior oracle s a (x,bank) = ENNReal.ofReal v := by
    dsimp [learnedBankSq, learnedErrorSq, err, v]
    have hsum : ENNReal.ofReal (∑ j : Fin q, ‖err j‖^2) =
        ∑ j : Fin q, ENNReal.ofReal (‖err j‖^2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hq),
      ENNReal.ofReal_natCast]
    exact congrArg (fun x : ℝ≥0∞ => (q : ℝ≥0∞)⁻¹ * x) hsum.symm
  have hvbound : v ≤ a*r^2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (he ▸ h)
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let b := Oracle.queryScale a
  have hb : 1 ≤ b := by
    unfold b Oracle.queryScale
    exact (Real.le_sqrt zero_le_one (by positivity)).2 (by linarith)
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hInv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hnode (j : Fin q) : ‖shiftedLearnedError prior oracle s a x (bank j)‖ ≤
      (Real.sqrt a)⁻¹ * ‖err j‖ := by
    change ‖(Real.sqrt a)⁻¹ • (b⁻¹ • err j)‖ ≤ _
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le),
      abs_of_nonneg (inv_nonneg.mpr hb'.le)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hInv) (by positivity)
  unfold rootMeanSquare
  apply (Real.sqrt_le_left hr).2
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ j : Fin q, ((Real.sqrt a)⁻¹ * ‖err j‖)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hnode j) 2) (by positivity)
    _ = a⁻¹*v := by
      simp only [mul_pow, inv_pow, Real.sq_sqrt ha.le]
      rw [← Finset.mul_sum]
      unfold v
      ring
    _ ≤ r^2 := (inv_mul_le_iff₀ ha).2 hvbound

/-- Pointwise conversion from the four separately controlled terms into
the exact sandwich used by `NovemberGridGaussianSourceGate`. -/
theorem covarianceProbePass_of_component_budgets {N J i q : ℕ}
    (hi : i < N) (hq : 0 < q) (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) {hf σa σh s : ℝ} (hhf : 0 < hf) (hσa : 0 < σa)
    (z : E) (bank : Fin q → E) (F : ℝ) :
    let H := step hf (capacity J i hi)
    let a := σa*H
    let T := σh/(8*H)
    |rootMeanSquare q (fun j (_ : Unit) => idealProbe prior s z (bank j)) ()-F| ≤ F/8 →
    rootMeanSquare q (fun j (_ : Unit) =>
      normalizedCovarianceProbeError prior s a z (oracle (s,z)) (bank j)) () ≤ F/8+T/3 →
    rootMeanSquare q (fun j (_ : Unit) => shiftedLearnedError prior oracle s a z (bank j)) () ≤ T/3 →
    ‖normalizedCacheError prior oracle s a z‖ ≤ T/3 →
    covarianceProbePass (J := J) hi hf σa σh s oracle z bank F := by
  dsimp only
  intro hI hR hL hCache _
  have ha : 0 < σa*step hf (capacity J i hi) := mul_pos hσa (step_pos hhf _)
  have h := estimate_abs_error_le hq prior oracle s _ ha z bank F
  constructor <;> linarith [(abs_le.mp (h.trans (by linarith : _ ≤ F/4+σh/(8*step hf (capacity J i hi))))).1,
    (abs_le.mp (h.trans (by linarith : _ ≤ F/4+σh/(8*step hf (capacity J i hi))))).2]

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

private theorem measurable_residualBank {q : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (s a : ℝ) :
    Measurable (residualBank (q := q) prior oracle s a) := by
  have hone : Measurable (fun p : E × E =>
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
  unfold residualBank rootMeanSquare
  apply Real.continuous_sqrt.measurable.comp
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j _
  exact (hone.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp
    measurable_snd))).norm.pow_const 2

/-- The actual learned selector sandwich on the nominal channel and probe
bank. The two oracle errors are the actual integrated squared errors at
the cache time and at the shifted query time. The currently verified
single-probe analytic estimate uses the explicitly stronger fine
precision `a*p^2*D`, not the manuscript's `a*p*D` alone. -/
theorem covarianceProbePass_bad_le_of_precise_source [DecidableEq ι]
    {N J i q : ℕ} (hi : i < N) (hq : 0 < q)
    (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle)
    {hf σa σh s δ t₀ κ D p rate L c : ℝ}
    (hhf : 0 < hf) (hσa : 0 < σa) (hσh : 0 < σh)
    (hδ : 0 < δ) (hs : s ≤ -Real.log δ/2)
    (hκ : 1 ≤ κ) (hD : 1 ≤ D) (hp : 2 ≤ p) (hrate : 0 ≤ rate)
    (hL : 0 < L) (hc : 0 < c)
    (hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+t₀ ≤ κ*D) :
    let H := step hf (capacity J i hi)
    let a := σa*H
    let T := σh/(8*H)
    let r := Real.sqrt a*(T/3)
    let R := conditioningChosenRadius (1/32) κ rate D p a
    let t := s + Real.log (Oracle.queryScale a)
    a*p^2*D ≤ conditioningPrecisionThreshold (1/32)
      (conditioningRadiusCoefficient (1/32) κ rate) →
    r ≤ R → 72*Real.sqrt a*p*R ≤ 1/16 → Real.exp (-rate*p) ≤ T/6 →
    a*r^2*L ≤ c →
    let Q := Channel.outputLaw prior s
    let B₀ := ∫⁻ z, learnedErrorSq prior oracle s z ∂Q
    let B₁ := ∫⁻ z, learnedErrorSq prior oracle t z ∂Channel.outputLaw prior t
    (Q.prod (probeLaw q))
       {v | ¬ covarianceProbePass (J := J) hi hf σa σh s oracle v.1 v.2
        (Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s v.1)))} ≤
      (ENNReal.ofReal (Real.exp (-t₀)) + B₀/ENNReal.ofReal (r^2)) +
        (((ENNReal.ofReal (2*Real.exp (-(q:ℝ)/256)) + ENNReal.ofReal ((1/2:ℝ)^p)) +
          (q:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-L/(2*c)))) +
          ENNReal.ofReal (Real.exp (1+c/(2*L)+(a*(32*(κ*D)))/2))*B₁/ENNReal.ofReal (r^2)) := by
  dsimp only
  intro hprec hAnchor hSlope hExp hShift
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
  have hRes : (M.prod μ) BR ≤ ENNReal.ofReal ((1/2:ℝ)^p) := by
    have hBR : MeasurableSet BR :=
      measurableSet_lt (((measurable_selectorFrob prior s).comp measurable_fst).div_const 8
        |>.add measurable_const) (measurable_residualBank prior oracle ho s a)
    rw [Measure.prod_apply hBR]
    calc
      _ ≤ ∫⁻ _ : E, ENNReal.ofReal ((1/2:ℝ)^p) ∂M := by
        apply lintegral_mono_ae
        apply ae_restrict_of_forall_mem hGood
        intro z hz
        let F := selectorFrob prior s z
        let R₀ := F/8+T/3
        let B₀ := F/16+T/6
        have hF : 0 ≤ F := Real.sqrt_nonneg _
        have hR₀ : 0 < R₀ := by unfold R₀; positivity
        have hB₀ : 0 ≤ B₀ := by unfold B₀; positivity
        have h' := normalizedCovarianceProbeError_fine_bound prior s a p (1/32) K κ rate D
          z (oracle (s,z)) ha hp (by norm_num) hrate hD hK le_rfl
          (Channel.integrable_posterior_theta_exp prior s z) hz.1 hprec
          ((show ‖oracle (s,z)-Channel.posteriorMean prior s z‖ ≤ r from hz.2).trans hAnchor)
        have hbudget : covarianceProbeFineBudget prior s a p (1/32) κ rate D z ≤ B₀ := by
          unfold covarianceProbeFineBudget B₀
          have hb := mul_le_mul_of_nonneg_right hSlope hF
          exact add_le_add (hb.trans_eq (by ring : (1/16:ℝ)*F = F/16)) hExp
        have htail := oneSidedResidual_bankTail hq prior s a z (oracle (s,z))
          hp hB₀ hR₀ h'.1 (h'.2.trans (ENNReal.ofReal_le_ofReal hbudget))
        have hratio : B₀/R₀ = 1/2 := by
          apply (div_eq_iff hR₀.ne').2
          unfold B₀ R₀
          ring
        rw [hratio] at htail
        exact htail
      _ ≤ _ := by rw [lintegral_const]; exact (mul_le_mul' le_rfl hMass).trans_eq (mul_one _)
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
