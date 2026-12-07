import SqrtDiffusion.Simulation.PhysicalTimeTestedTimeIntegral

/-! # Physical weighted transitions with random signed inner history

Frozen source SHA256 491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
`eq:parametrix-estimator` (2681). The history is independent of the outer actual
Gaussian coin and Gaussian draw, while its state and signed coefficient may both
depend on the sampled physical time. All Fubini steps follow product integrability.
No target-law or accuracy premise is assumed.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma randomHistory_coin_time_mem {t : ℝ} (ht : 0 ≤ t) (c : GaussianCoinSeed) :
    t*(1-(gaussianCoin c)^2) ∈ Icc (0:ℝ) t := by
  have hc0 := gaussianCoin_nonneg c
  have hc1 := gaussianCoin_le_one c
  constructor
  · exact mul_nonneg ht (by nlinarith)
  · nlinarith [mul_nonneg ht (sq_nonneg (gaussianCoin c))]

/-- Uniform integrable sections remain integrable after evaluating a random parameter. -/
lemma integrable_randomHistory_parameter {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (r : A → ℝ) (hr : Measurable r)
    {t C : ℝ} (hrange : ∀ a, r a ∈ Icc (0:ℝ) t)
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F))
    (hi : ∀ u ∈ Icc (0:ℝ) t, Integrable (F u) μ)
    (hb : ∀ u ∈ Icc (0:ℝ) t, (∫ h, ‖F u h‖ ∂μ) ≤ C) :
    Integrable (fun q : A × Ω => F (r q.1) q.2) (ν.prod μ) := by
  have hm : Measurable (fun q : A × Ω => F (r q.1) q.2) :=
    hF.comp ((hr.comp measurable_fst).prodMk measurable_snd)
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (fun a => hi _ (hrange a)), ?_⟩
  apply (integrable_const C).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  exact Eventually.of_forall fun a => by
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hb _ (hrange a)

/-- Time-Jacobian transfer for a genuinely random signed history. Uniform L1
section bounds are enough; no pointwise bound on the history coefficient is used. -/
theorem randomHistory_weightScale_integral
    {eta alpha t C : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t) (hC : 0 ≤ C)
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F))
    (hi : ∀ u ∈ Icc (0:ℝ) t, Integrable (F u) μ)
    (hb : ∀ u ∈ Icc (0:ℝ) t, (∫ h, ‖F u h‖ ∂μ) ≤ C) :
    Integrable (fun q : GaussianCoinSeed × Ω =>
      weightScale eta alpha t (t*(1-(gaussianCoin q.1)^2)) * F (t*(1-(gaussianCoin q.1)^2)) q.2)
      (gaussianCoinLaw.prod μ) ∧
    Integrable (fun q : ℝ × Ω => damping alpha (t-q.1) /
      Real.sqrt (variance eta alpha (t-q.1)) * F q.1 q.2)
      ((volume.restrict (Icc (0:ℝ) t)).prod μ) ∧
    (∫ q : GaussianCoinSeed × Ω,
      weightScale eta alpha t (t*(1-(gaussianCoin q.1)^2)) * F (t*(1-(gaussianCoin q.1)^2)) q.2
      ∂gaussianCoinLaw.prod μ) =
      ∫ u in Icc (0:ℝ) t, ∫ h, damping alpha (t-u) /
        Real.sqrt (variance eta alpha (t-u)) * F u h ∂μ := by
  let T : GaussianCoinSeed → ℝ := fun c => t*(1-(gaussianCoin c)^2)
  let Q : ℝ → ℝ := fun u => damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u))
  have hT : Measurable T := measurable_const.mul
    (measurable_const.sub (measurable_gaussianCoin.pow_const 2))
  have hQ : Measurable Q :=
    ((measurable_damping alpha).comp (measurable_const.sub measurable_id)).div
      (((measurable_variance eta alpha).comp (measurable_const.sub measurable_id)).sqrt)
  have hQ0 (u : ℝ) : 0 ≤ Q u :=
    div_nonneg (damping_pos _ _).le (Real.sqrt_nonneg _)
  let N : ℝ → ℝ := (Icc (0:ℝ) t).indicator (fun u => ∫ h, ‖F u h‖ ∂μ)
  have hN : Measurable N :=
    hF.norm.stronglyMeasurable.integral_prod_right'.measurable.indicator measurableSet_Icc
  have hNb (u : ℝ) : |N u| ≤ C := by
    by_cases hu : u ∈ Icc (0:ℝ) t
    · rw [show N u = ∫ h, ‖F u h‖ ∂μ from indicator_of_mem hu _]
      rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hb u hu
    · rw [show N u = 0 from indicator_of_notMem hu _]
      simpa using hC
  have hNtime := weightScale_actualCoin_integral_bounded heta halpha ht N hN C hC hNb
  have hUF : Measurable (fun q : ℝ × Ω => Q q.1 * F q.1 q.2) :=
    (hQ.comp measurable_fst).mul hF
  have hIF : Integrable (fun q : ℝ × Ω => Q q.1 * F q.1 q.2)
      ((volume.restrict (Icc (0:ℝ) t)).prod μ) := by
    apply (integrable_prod_iff hUF.aestronglyMeasurable).2
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact (hi u hu).const_mul _
    · apply hNtime.1.congr
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hQ0 u), integral_const_mul]
      rw [show N u = ∫ h, ‖F u h‖ ∂μ from indicator_of_mem hu _]
      simp only [Real.norm_eq_abs]
      rfl
  have hWF : Measurable (fun q : GaussianCoinSeed × Ω =>
      weightScale eta alpha t (T q.1) * F (T q.1) q.2) := by
    have hscale : Measurable (fun c => weightScale eta alpha t (T c)) := by
      unfold weightScale
      exact ((measurable_const.mul ((measurable_const.mul
        (measurable_const.sub hT)).sqrt)).mul
        ((measurable_damping alpha).comp (measurable_const.sub hT))).div
        (((measurable_variance eta alpha).comp (measurable_const.sub hT)).sqrt)
    exact (hscale.comp measurable_fst).mul
      (hF.comp ((hT.comp measurable_fst).prodMk measurable_snd))
  have hIC : Integrable (fun q : GaussianCoinSeed × Ω =>
      weightScale eta alpha t (T q.1) * F (T q.1) q.2) (gaussianCoinLaw.prod μ) := by
    apply (integrable_prod_iff hWF.aestronglyMeasurable).2
    refine ⟨?_, ?_⟩
    · exact Eventually.of_forall fun c => by
        simpa only [T] using (hi _ (randomHistory_coin_time_mem ht.le c)).const_mul
          (weightScale eta alpha t (T c))
    · apply hNtime.2.1.congr
      exact Eventually.of_forall fun c => by
        dsimp only
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (weightScale_nonneg _ _ _ _),
          integral_const_mul]
        rw [show N (T c) = ∫ h, ‖F (T c) h‖ ∂μ from
          indicator_of_mem (randomHistory_coin_time_mem ht.le c) _]
        simp only [Real.norm_eq_abs]
        rfl
  let M : ℝ → ℝ := (Icc (0:ℝ) t).indicator (fun u => ∫ h, F u h ∂μ)
  have hM : Measurable M :=
    hF.stronglyMeasurable.integral_prod_right'.measurable.indicator measurableSet_Icc
  have hMb (u : ℝ) : |M u| ≤ C := by
    by_cases hu : u ∈ Icc (0:ℝ) t
    · rw [show M u = ∫ h, F u h ∂μ from indicator_of_mem hu _]
      exact (norm_integral_le_integral_norm _).trans (hb u hu)
    · rw [show M u = 0 from indicator_of_notMem hu _]
      simpa using hC
  have hMtime := weightScale_actualCoin_integral_bounded heta halpha ht M hM C hC hMb
  refine ⟨hIC, hIF, ?_⟩
  rw [integral_prod _ hIC]
  calc
    _ = ∫ c, weightScale eta alpha t (T c) * M (T c) ∂gaussianCoinLaw := by
      apply integral_congr_ae
      exact Eventually.of_forall fun c => by
        dsimp only
        rw [integral_const_mul, show M (T c) = ∫ h, F (T c) h ∂μ from
          indicator_of_mem (randomHistory_coin_time_mem ht.le c) _]
    _ = ∫ u in Icc (0:ℝ) t, Q u * M u := hMtime.2.2
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [integral_const_mul, show M u = ∫ h, F u h ∂μ from indicator_of_mem hu _]

/-- The actual outer coin and Gaussian with a time-dependent random inner state
and signed inner coefficient. The independent history law remains literal. -/
def randomHistoryTransitionTest (d : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (z : ℝ → Ω → E d) (W : ℝ → Ω → ℝ)
    (phi : E d → ℝ) (q : (GaussianCoinSeed × Ω) × E d) : ℝ :=
  let u := t*(1-(gaussianCoin q.1.1)^2)
  W u q.1.2 * weightScale eta alpha t u * ⟪f u (z u q.1.2),q.2⟫ *
    phi (referenceDraw d eta alpha gamma u t (z u q.1.2) q.2)

/-- The physical forward derivative tested against a random signed inner history. -/
def randomHistoryForwardTest (d : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (z : ℝ → Ω → E d) (W : ℝ → Ω → ℝ)
    (phi : E d → ℝ) (q : ℝ × Ω) : ℝ :=
  W q.1 q.2 * ∫ y, phi y *
    referenceForwardFactor d eta alpha gamma q.1 t (f q.1 (z q.1 q.2)) (z q.1 q.2) y

/-- Signed random-history bridge under uniform L1 coefficient moments.
Both product integrability claims precede the Gaussian and time Fubini steps. -/
theorem randomHistoryTransitionTest_integral_L1 (d : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha t C : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t) (hC : 0 ≤ C)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (z : ℝ → Ω → E d) (hz : Measurable (Function.uncurry z))
    (W : ℝ → Ω → ℝ) (hW : Measurable (Function.uncurry W))
    (hWi : ∀ u ∈ Icc (0:ℝ) t, Integrable (W u) μ)
    (hWb : ∀ u ∈ Icc (0:ℝ) t, (∫ h, ‖W u h‖ ∂μ) ≤ C)
    (phi : E d → ℝ) (hphi : Measurable phi)
    (beta L : ℝ) (hbeta : 0 ≤ beta) (hL : 0 ≤ L)
    (hfb : ∀ u x, ‖f u x‖ ≤ beta) (hphib : ∀ y, |phi y| ≤ L) :
    Integrable (randomHistoryTransitionTest d f eta alpha t gamma z W phi)
      ((gaussianCoinLaw.prod μ).prod (stdGaussian (E d))) ∧
    Integrable (randomHistoryForwardTest d f eta alpha t gamma z W phi)
      ((volume.restrict (Icc (0:ℝ) t)).prod μ) ∧
    (∫ q, randomHistoryTransitionTest d f eta alpha t gamma z W phi q
      ∂(gaussianCoinLaw.prod μ).prod (stdGaussian (E d))) =
      ∫ u in Icc (0:ℝ) t, ∫ h,
        randomHistoryForwardTest d f eta alpha t gamma z W phi (u,h) ∂μ := by
  let T : GaussianCoinSeed → ℝ := fun c => t*(1-(gaussianCoin c)^2)
  let G : ℝ → Ω → ℝ := fun u h => ∫ g : E d, ⟪f u (z u h),g⟫ *
    phi (referenceDraw d eta alpha gamma u t (z u h) g) ∂stdGaussian (E d)
  have hG : Measurable (Function.uncurry G) := by
    have hz' : Measurable (fun q : (ℝ × Ω) × E d => z q.1.1 q.1.2) := hz.comp measurable_fst
    have hf' : Measurable (fun q : (ℝ × Ω) × E d => f q.1.1 (z q.1.1 q.1.2)) :=
      hf.comp (measurable_fst.fst.prodMk hz')
    have hd := measurable_referenceDraw d eta alpha hg measurable_fst.fst
      (measurable_const : Measurable (fun _ : (ℝ × Ω) × E d => t)) hz' measurable_snd
    exact ((hf'.inner measurable_snd).mul (hphi.comp hd)).stronglyMeasurable.integral_prod_right'.measurable
  have hGb (u : ℝ) (h : Ω) : |G u h| ≤ L*beta :=
    (abs_integral_referenceDraw_tested_projection_le d eta alpha gamma u t
      (f u (z u h)) (z u h) phi hphi L hL hphib).trans
      (mul_le_mul_of_nonneg_left (hfb _ _) hL)
  let F : ℝ → Ω → ℝ := fun u h => W u h * G u h
  have hF : Measurable (Function.uncurry F) := hW.mul hG
  have hFi (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) : Integrable (F u) μ := by
    apply ((hWi u hu).norm.const_mul (L*beta)).mono'
      ((hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    exact Eventually.of_forall fun h => by
      change ‖W u h * G u h‖ ≤ L*beta*‖W u h‖
      rw [norm_mul, mul_comm (L*beta)]
      exact mul_le_mul_of_nonneg_left (hGb u h) (norm_nonneg _)
  have hFb (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) : (∫ h, ‖F u h‖ ∂μ) ≤ (L*beta)*C := by
    calc
      _ ≤ ∫ h, (L*beta)*‖W u h‖ ∂μ := by
        apply integral_mono_ae (hFi u hu).norm ((hWi u hu).norm.const_mul (L*beta))
        exact Eventually.of_forall fun h => by
          change ‖W u h * G u h‖ ≤ L*beta*‖W u h‖
          rw [norm_mul, mul_comm (L*beta)]
          exact mul_le_mul_of_nonneg_left (hGb u h) (norm_nonneg _)
      _ = (L*beta) * ∫ h, ‖W u h‖ ∂μ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hWb u hu) (mul_nonneg hL hbeta)
  have hTF := randomHistory_weightScale_integral μ heta halpha ht (by positivity : 0 ≤ (L*beta)*C)
    F hF hFi hFb
  have hTW := randomHistory_weightScale_integral μ heta halpha ht hC W hW hWi hWb
  have hT : Measurable T := measurable_const.mul
    (measurable_const.sub (measurable_gaussianCoin.pow_const 2))
  have hscale : Measurable (fun c => weightScale eta alpha t (T c)) := by
    unfold weightScale
    exact ((measurable_const.mul ((measurable_const.mul
      (measurable_const.sub hT)).sqrt)).mul
      ((measurable_damping alpha).comp (measurable_const.sub hT))).div
      (((measurable_variance eta alpha).comp (measurable_const.sub hT)).sqrt)
  have hpair : Measurable (fun q : (GaussianCoinSeed × Ω) × E d => (T q.1.1,q.1.2)) :=
    (hT.comp measurable_fst.fst).prodMk measurable_fst.snd
  have hz' := hz.comp hpair
  have hf' := hf.comp ((hT.comp measurable_fst.fst).prodMk hz')
  have hd := measurable_referenceDraw d eta alpha hg (hT.comp measurable_fst.fst)
    (measurable_const : Measurable (fun _ : (GaussianCoinSeed × Ω) × E d => t)) hz' measurable_snd
  have hm : Measurable (randomHistoryTransitionTest d f eta alpha t gamma z W phi) :=
    (((hW.comp hpair).mul (hscale.comp measurable_fst.fst)).mul
      (hf'.inner measurable_snd)).mul (hphi.comp hd)
  have hGN : Integrable (fun g : E d => ‖g‖) (stdGaussian (E d)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (E d))).integrable (by norm_num) |>.norm
  have hprod : Integrable (randomHistoryTransitionTest d f eta alpha t gamma z W phi)
      ((gaussianCoinLaw.prod μ).prod (stdGaussian (E d))) := by
    apply ((hTW.1.norm.mul_prod hGN).const_mul (beta*L)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun q => by
      change ‖W (T q.1.1) q.1.2 * weightScale eta alpha t (T q.1.1) *
        ⟪f (T q.1.1) (z (T q.1.1) q.1.2),q.2⟫ *
        phi (referenceDraw d eta alpha gamma (T q.1.1) t (z (T q.1.1) q.1.2) q.2)‖ ≤
        beta*L * (‖weightScale eta alpha t (T q.1.1) * W (T q.1.1) q.1.2‖ * ‖q.2‖)
      rw [norm_mul, norm_mul, mul_comm (W (T q.1.1) q.1.2)]
      have hip : ‖⟪f (T q.1.1) (z (T q.1.1) q.1.2),q.2⟫‖ ≤ beta*‖q.2‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hfb _ _) (norm_nonneg _))
      calc
        _ ≤ (‖weightScale eta alpha t (T q.1.1) * W (T q.1.1) q.1.2‖ * (beta*‖q.2‖))*L :=
          mul_le_mul (mul_le_mul_of_nonneg_left hip (norm_nonneg _)) (hphib _)
            (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have hae : (fun q : ℝ × Ω => damping alpha (t-q.1) /
      Real.sqrt (variance eta alpha (t-q.1)) * F q.1 q.2) =ᵐ[(volume.restrict (Icc (0:ℝ) t)).prod μ]
      randomHistoryForwardTest d f eta alpha t gamma z W phi := by
    have htime : ∀ᵐ u : ℝ ∂volume.restrict (Icc (0:ℝ) t), u < t := by
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ t := by simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with u hu hne
      exact lt_of_le_of_ne hu.2 hne
    have hfst := (measurePreserving_fst (μ := volume.restrict (Icc (0:ℝ) t)) (ν := μ)).quasiMeasurePreserving.ae htime
    filter_upwards [hfst] with q hq
    dsimp only [randomHistoryForwardTest, F, G]
    rw [(referenceForwardFactor_integral d heta halpha hq gamma
      (f q.1 (z q.1 q.2)) (z q.1 q.2) phi hphi L hphib).2.2]
    ring
  have hforward := hTF.2.1.congr hae
  refine ⟨hprod, hforward, ?_⟩
  calc
    _ = ∫ q : GaussianCoinSeed × Ω,
        weightScale eta alpha t (T q.1) * F (T q.1) q.2 ∂gaussianCoinLaw.prod μ := by
      rw [integral_prod _ hprod]
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by
        dsimp only [randomHistoryTransitionTest, F, G, T]
        simp only [mul_assoc, integral_const_mul]
        ring
    _ = ∫ u in Icc (0:ℝ) t, ∫ h, damping alpha (t-u) /
        Real.sqrt (variance eta alpha (t-u)) * F u h ∂μ := hTF.2.2
    _ = ∫ q, randomHistoryForwardTest d f eta alpha t gamma z W phi q
        ∂(volume.restrict (Icc (0:ℝ) t)).prod μ := by
      rw [← integral_prod _ hTF.2.1]
      exact integral_congr_ae hae
    _ = _ := integral_prod _ hforward

/-- L2 moments on a probability history law imply the L1 bound used in Fubini. -/
lemma integral_norm_le_of_eLpNorm_two_le (W : Ω → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hW : MemLp W 2 μ) (hb : eLpNorm W 2 μ ≤ ENNReal.ofReal C) :
    (∫ h, ‖W h‖ ∂μ) ≤ C := by
  have hi := hW.integrable (by norm_num)
  have he : ENNReal.ofReal (∫ h, ‖W h‖ ∂μ) = eLpNorm W 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [he]
  exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans hb

/-- Random signed inner history with an explicit uniform L2 coefficient bound.
The coefficient may be unbounded and signed. Only times in [0,t] need moment
control, allowing direct use of the physical joint-coefficient moment theorem. -/
theorem randomHistoryTransitionTest_integral (d : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha t C : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t) (hC : 0 ≤ C)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (z : ℝ → Ω → E d) (hz : Measurable (Function.uncurry z))
    (W : ℝ → Ω → ℝ) (hW : Measurable (Function.uncurry W))
    (hW2 : ∀ u ∈ Icc (0:ℝ) t, MemLp (W u) 2 μ)
    (hWb : ∀ u ∈ Icc (0:ℝ) t, eLpNorm (W u) 2 μ ≤ ENNReal.ofReal C)
    (phi : E d → ℝ) (hphi : Measurable phi)
    (beta L : ℝ) (hbeta : 0 ≤ beta) (hL : 0 ≤ L)
    (hfb : ∀ u x, ‖f u x‖ ≤ beta) (hphib : ∀ y, |phi y| ≤ L) :
    Integrable (randomHistoryTransitionTest d f eta alpha t gamma z W phi)
      ((gaussianCoinLaw.prod μ).prod (stdGaussian (E d))) ∧
    Integrable (randomHistoryForwardTest d f eta alpha t gamma z W phi)
      ((volume.restrict (Icc (0:ℝ) t)).prod μ) ∧
    (∫ q, randomHistoryTransitionTest d f eta alpha t gamma z W phi q
      ∂(gaussianCoinLaw.prod μ).prod (stdGaussian (E d))) =
      ∫ u in Icc (0:ℝ) t, ∫ h,
        randomHistoryForwardTest d f eta alpha t gamma z W phi (u,h) ∂μ :=
  randomHistoryTransitionTest_integral_L1 μ d f hf heta halpha ht hC gamma hg z hz W hW
    (fun u hu => (hW2 u hu).integrable (by norm_num))
    (fun u hu => integral_norm_le_of_eLpNorm_two_le μ (W u) hC (hW2 u hu) (hWb u hu))
    phi hphi beta L hbeta hL hfb hphib

end SqrtDiffusion.Simulation.PhysicalTime
