import SqrtDiffusion.Algorithm.V3ClaimAWireCost
import SqrtDiffusion.Algorithm.V3KLAuxClipTail
import SqrtDiffusion.Algorithm.V3KLAuxReverseKernel

/-! # The averaged drift energy of the auxiliary sampler (`top_down_proof.tex`, proof of `prop:auxiliary-kl`)

`docs/implementation/V3-kl-aux.md`.  The drift comparison of one interval is controlled by the energy
`gapInt` along the exact diffusion.  Averaged over the starting point `z ~ q_s` and integrated over the interval,
it is bounded through the exact transition law of the strength-one diffusion
(`reverseTransitionKernel_one_ae_eq_localizationKernel`), the clipping tail of the localization coupling
(`localization_clipTail_le`) and the score error assumption.
-/

set_option linter.unusedSectionVars false
noncomputable section
namespace SqrtDiffusion.Algorithm.V3KL.Aux
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian

variable {d : ℕ}

/-- The pointwise drift gap at elapsed time `u`, query point `x`, with cached estimate `m`:
`(excess of ‖2(m_{s+u}(x) - e^u m)‖ over R, plus min(2‖m̂ - m‖, 2R))²`. -/
def gapInt (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] (R s : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d)) (u : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (max (‖(2 : ℝ) • (Channel.posteriorMean prior (s + u) x - Real.exp u • m)‖ - R) 0 +
    min (2 * ‖Oracle.normalizedField score (s + u) x - Channel.posteriorMean prior (s + u) x‖) (2 * R)) ^ 2

theorem gapInt_nonneg (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] (R s : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (m x : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    0 ≤ gapInt prior R s score m u x := sq_nonneg _

theorem measurable_gapInt (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] (R s : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hscore : Measurable (Function.uncurry score)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) =>
      gapInt prior R s score p.1 p.2.1 p.2.2) := by
  have hpm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) =>
      Channel.posteriorMean prior (s + p.2.1) p.2.2) :=
    (Channel.measurable_posteriorMean prior).comp (f := fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) =>
      (s + p.2.1, p.2.2)) (by fun_prop)
  have hnf : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) =>
      Oracle.normalizedField score (s + p.2.1) p.2.2) :=
    (Oracle.measurable_normalizedField hscore).comp (f := fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) =>
      (s + p.2.1, p.2.2)) (by fun_prop)
  unfold gapInt
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) =>
      (2 : ℝ) • (Channel.posteriorMean prior (s + p.2.1) p.2.2 - Real.exp p.2.1 • p.1)) :=
    by fun_prop
  exact (((h1.norm.sub_const R).max measurable_const).add
    (((hnf.sub hpm).norm.const_mul 2).min measurable_const)).pow_const 2

/-- Pointwise bound of the gap by the clipping tail integrand, the cached score error and the score error. -/
theorem gapInt_le (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] (R s : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (u : ℝ) (hR : 0 ≤ R)
    (xs xu : EuclideanSpace ℝ (Fin d)) :
    gapInt prior R s score (Oracle.normalizedField score s xs) u xu ≤
      3 * ((max (‖(2 : ℝ) • (Channel.posteriorMean prior (s + u) xu -
          Real.exp u • Channel.posteriorMean prior s xs)‖ - R) 0) ^ 2 +
        4 * Real.exp u ^ 2 * ‖Oracle.normalizedField score s xs - Channel.posteriorMean prior s xs‖ ^ 2 +
        4 * ‖Oracle.normalizedField score (s + u) xu - Channel.posteriorMean prior (s + u) xu‖ ^ 2) := by
  set A1 := max (‖(2 : ℝ) • (Channel.posteriorMean prior (s + u) xu -
    Real.exp u • Channel.posteriorMean prior s xs)‖ - R) 0 with hA1
  set e1 := ‖Oracle.normalizedField score s xs - Channel.posteriorMean prior s xs‖ with he1
  set B := ‖Oracle.normalizedField score (s + u) xu - Channel.posteriorMean prior (s + u) xu‖ with hB
  have hA1n : 0 ≤ A1 := le_max_right _ _
  have he1n : 0 ≤ e1 := norm_nonneg _
  have hBn : 0 ≤ B := norm_nonneg _
  have hexp : 0 < Real.exp u := Real.exp_pos u
  -- triangle inequality for the cached estimate
  have h1 : ‖(2 : ℝ) • (Channel.posteriorMean prior (s + u) xu -
        Real.exp u • Oracle.normalizedField score s xs)‖ ≤
      ‖(2 : ℝ) • (Channel.posteriorMean prior (s + u) xu -
        Real.exp u • Channel.posteriorMean prior s xs)‖ + 2 * Real.exp u * e1 := by
    have : (2 : ℝ) • (Channel.posteriorMean prior (s + u) xu - Real.exp u • Oracle.normalizedField score s xs) =
        (2 : ℝ) • (Channel.posteriorMean prior (s + u) xu - Real.exp u • Channel.posteriorMean prior s xs) +
        ((2 * Real.exp u) : ℝ) • (Channel.posteriorMean prior s xs - Oracle.normalizedField score s xs) := by
      module
    rw [this]
    have hn : ‖((2 * Real.exp u : ℝ)) • (Channel.posteriorMean prior s xs - Oracle.normalizedField score s xs)‖ =
        2 * Real.exp u * e1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
    rw [← hn]
    exact norm_add_le _ _
  have h2 : max (‖(2 : ℝ) • (Channel.posteriorMean prior (s + u) xu -
        Real.exp u • Oracle.normalizedField score s xs)‖ - R) 0 ≤ A1 + 2 * Real.exp u * e1 := by
    refine max_le (by linarith [le_max_left (‖(2 : ℝ) • (Channel.posteriorMean prior (s + u) xu -
      Real.exp u • Channel.posteriorMean prior s xs)‖ - R) 0]) (by positivity)
  have h3 : min (2 * B) (2 * R) ≤ 2 * B := min_le_left _ _
  unfold gapInt
  rw [← hB]
  have hnn : 0 ≤ max (‖(2 : ℝ) • (Channel.posteriorMean prior (s + u) xu -
        Real.exp u • Oracle.normalizedField score s xs)‖ - R) 0 := le_max_right _ _
  have hmin : 0 ≤ min (2 * B) (2 * R) := le_min (by positivity) (by linarith)
  have hsum : max (‖(2 : ℝ) • (Channel.posteriorMean prior (s + u) xu -
        Real.exp u • Oracle.normalizedField score s xs)‖ - R) 0 + min (2 * B) (2 * R) ≤
      A1 + 2 * Real.exp u * e1 + 2 * B := by linarith
  have hsq := pow_le_pow_left₀ (add_nonneg hnn hmin) hsum 2
  refine hsq.trans ?_
  nlinarith [sq_nonneg (A1 - 2 * Real.exp u * e1), sq_nonneg (A1 - 2 * B), sq_nonneg (2 * Real.exp u * e1 - 2 * B)]


/-- The score error of the cached estimate, as a function of the query point at time `t`. -/
def scoreErr (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖Oracle.normalizedField score t x - Channel.posteriorMean prior t x‖

theorem measurable_scoreErr (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hscore : Measurable (Function.uncurry score))
    (t : ℝ) : Measurable (scoreErr prior score t) := by
  unfold scoreErr
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) => Oracle.normalizedField score t x) :=
    (Oracle.measurable_normalizedField hscore).comp (f := fun x : EuclideanSpace ℝ (Fin d) => (t, x))
      (by fun_prop)
  have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin d) => Channel.posteriorMean prior t x) :=
    (Channel.measurable_posteriorMean prior).comp (f := fun x : EuclideanSpace ℝ (Fin d) => (t, x))
      (by fun_prop)
  exact (h1.sub h2).norm

theorem measurable_normalizedField_at' (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score)) (t : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) => Oracle.normalizedField score t z) :=
  (Oracle.measurable_normalizedField hscore).comp (f := fun x : EuclideanSpace ℝ (Fin d) => (t, x))
    (by fun_prop)

/-- The averaged gap at elapsed time `u` along the exact transition. -/
theorem pair_gap_le (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hscore : Measurable (Function.uncurry score))
    {s u R δ dstar εsc : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hsu : s + u ≤ -Real.log δ / 2)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin d)) δ prior.support ≤ dstar)
    (hS0 : ∫⁻ x, ENNReal.ofReal (scoreErr prior score s x ^ 2) ∂(Channel.outputLaw prior s) ≤ ENNReal.ofReal (εsc ^ 2))
    (hS1 : ∫⁻ x, ENNReal.ofReal (scoreErr prior score (s + u) x ^ 2) ∂(Channel.outputLaw prior (s + u)) ≤
      ENNReal.ofReal (εsc ^ 2)) :
    ∫⁻ p, ENNReal.ofReal (gapInt prior R s score (Oracle.normalizedField score s p.1) u p.2)
      ∂(Channel.outputLaw prior s ⊗ₘ reverseTransitionKernel prior hD hmom (zero_le_one : (0 : ℝ) ≤ 1)
        (le_add_of_nonneg_right hu0.le : s ≤ s + u)) ≤
    ENNReal.ofReal (3 * (1024 * Real.exp (16 * dstar - (1 / 1024 : ℝ) * R ^ 2) +
      4 * Real.exp 2 * εsc ^ 2 + 4 * εsc ^ 2)) := by
  have hsu' : s < s + u := by linarith
  set a : ℝ := Real.exp (2 * u) - 1 with ha
  have ha0 : 0 < a := by
    have := Real.add_one_lt_exp (by positivity : 2 * u ≠ 0)
    linarith
  have hpair : Channel.outputLaw prior s ⊗ₘ reverseTransitionKernel prior hD hmom (zero_le_one : (0 : ℝ) ≤ 1)
      (le_add_of_nonneg_right hu0.le : s ≤ s + u) = Oracle.localizationCoupling prior s a := by
    have := outputLaw_compProd_reverseTransitionKernel_one prior hD hmom hsu'
    rw [show s + u - s = u by ring] at this
    exact this
  rw [hpair]
  set Q := Oracle.localizationCoupling prior s a with hQ
  have hmQ1 : Q.map Prod.fst = Channel.outputLaw prior s := Oracle.localizationCoupling_first_marginal prior s a
  have hmQ2 : Q.map Prod.snd = Channel.outputLaw prior (s + u) := by
    have := Oracle.localizationCoupling_second_marginal prior s a ha0
    rw [ha, queryScale_exp_two_mul_sub_one, Real.log_exp] at this
    exact this
  have hE1 := measurable_scoreErr prior score hscore s
  have hE2 := measurable_scoreErr prior score hscore (s + u)
  have hAm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (max (‖(2:ℝ) • (Channel.posteriorMean prior (s + u) p.2 -
        Real.exp u • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2) := by
    have := measurable_meanChange prior s u
    unfold meanChange at this
    exact ((this.norm.sub_const R).max measurable_const).pow_const 2
  have hpt : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (gapInt prior R s score (Oracle.normalizedField score s p.1) u p.2) ≤
      3 * (ENNReal.ofReal ((max (‖(2:ℝ) • (Channel.posteriorMean prior (s + u) p.2 -
        Real.exp u • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2) +
        ENNReal.ofReal (4 * Real.exp u ^ 2) * ENNReal.ofReal (scoreErr prior score s p.1 ^ 2) +
        ENNReal.ofReal 4 * ENNReal.ofReal (scoreErr prior score (s + u) p.2 ^ 2)) := by
    intro p
    have h := gapInt_le prior R s score u hR p.1 p.2
    have h' := ENNReal.ofReal_le_ofReal h
    refine h'.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp only [scoreErr]
    norm_num
  calc ∫⁻ p, ENNReal.ofReal (gapInt prior R s score (Oracle.normalizedField score s p.1) u p.2) ∂Q
      ≤ ∫⁻ p, 3 * (ENNReal.ofReal ((max (‖(2:ℝ) • (Channel.posteriorMean prior (s + u) p.2 -
        Real.exp u • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2) +
        ENNReal.ofReal (4 * Real.exp u ^ 2) * ENNReal.ofReal (scoreErr prior score s p.1 ^ 2) +
        ENNReal.ofReal 4 * ENNReal.ofReal (scoreErr prior score (s + u) p.2 ^ 2)) ∂Q := lintegral_mono hpt
    _ = 3 * (∫⁻ p, ENNReal.ofReal ((max (‖(2:ℝ) • (Channel.posteriorMean prior (s + u) p.2 -
        Real.exp u • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2) ∂Q +
        ENNReal.ofReal (4 * Real.exp u ^ 2) * ∫⁻ p, ENNReal.ofReal (scoreErr prior score s p.1 ^ 2) ∂Q +
        ENNReal.ofReal 4 * ∫⁻ p, ENNReal.ofReal (scoreErr prior score (s + u) p.2 ^ 2) ∂Q) := by
      have mA := hAm.ennreal_ofReal
      have mE1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (scoreErr prior score s p.1 ^ 2)) := (hE1.pow_const 2).ennreal_ofReal.comp measurable_fst
      have mE2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (scoreErr prior score (s + u) p.2 ^ 2)) := (hE2.pow_const 2).ennreal_ofReal.comp measurable_snd
      have mAB : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal ((max (‖(2:ℝ) • (Channel.posteriorMean prior (s + u) p.2 -
            Real.exp u • Channel.posteriorMean prior s p.1)‖ - R) 0) ^ 2) +
          ENNReal.ofReal (4 * Real.exp u ^ 2) * ENNReal.ofReal (scoreErr prior score s p.1 ^ 2)) :=
        mA.add (mE1.const_mul _)
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left mAB,
        lintegral_add_left mA, lintegral_const_mul _ mE1, lintegral_const_mul _ mE2]
    _ ≤ _ := by
      have I1 := localization_clipTail_le prior hδ hu0 hu1 hsu hdim hR
      have I2 : ∫⁻ p, ENNReal.ofReal (scoreErr prior score s p.1 ^ 2) ∂Q ≤ ENNReal.ofReal (εsc ^ 2) := by
        rw [← lintegral_map ((hE1.pow_const 2).ennreal_ofReal) measurable_fst, hmQ1]; exact hS0
      have I3 : ∫⁻ p, ENNReal.ofReal (scoreErr prior score (s + u) p.2 ^ 2) ∂Q ≤ ENNReal.ofReal (εsc ^ 2) := by
        rw [← lintegral_map ((hE2.pow_const 2).ennreal_ofReal) measurable_snd, hmQ2]; exact hS1
      have he : Real.exp u ^ 2 ≤ Real.exp 2 := by
        rw [← Real.exp_nat_mul]; push_cast; exact Real.exp_le_exp.mpr (by linarith)
      have e1 : ENNReal.ofReal (4 * Real.exp u ^ 2) ≤ ENNReal.ofReal (4 * Real.exp 2) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      calc _ ≤ 3 * (ENNReal.ofReal (1024 * Real.exp (16 * dstar - (1 / 1024 : ℝ) * R ^ 2)) +
              ENNReal.ofReal (4 * Real.exp 2) * ENNReal.ofReal (εsc ^ 2) +
              ENNReal.ofReal 4 * ENNReal.ofReal (εsc ^ 2)) := by gcongr
        _ = ENNReal.ofReal (3 * (1024 * Real.exp (16 * dstar - (1 / 1024 : ℝ) * R ^ 2) +
              4 * Real.exp 2 * εsc ^ 2 + 4 * εsc ^ 2)) := by
          have hb : ENNReal.ofReal (4 * Real.exp 2) * ENNReal.ofReal (εsc ^ 2) =
              ENNReal.ofReal (4 * Real.exp 2 * εsc ^ 2) := (ENNReal.ofReal_mul (by positivity)).symm
          have hc : ENNReal.ofReal 4 * ENNReal.ofReal (εsc ^ 2) = ENNReal.ofReal (4 * εsc ^ 2) :=
            (ENNReal.ofReal_mul (by positivity)).symm
          rw [hb, hc, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
          norm_num


section Fubini
open SqrtDiffusion.Algorithm.Execution.CorrectorV3

variable (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
  {D : ℝ} (hD : 0 ≤ D) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)

/-- The exact strength-one diffusion on `[s, s+h]` from `z`, driven by the noise `w`, at the elapsed time `u`. -/
def exPath (s h : ℝ) (hh : 0 < h) (z : EuclideanSpace ℝ (Fin d)) (w : VectorPath 0 h (Fin d)) (u : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  exactPhysicalPath s h 1 prior hD hmom one_pos (le_add_of_nonneg_right hh.le) z w (projIcc 0 h hh.le u)

theorem measurable_exPath (s h : ℝ) (hh : 0 < h) :
    Measurable (fun r : ℝ × (EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d)) =>
      exPath prior hD hmom s h hh r.2.1 r.2.2 r.1) := by
  have hPm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d) =>
      exactPhysicalPath s h 1 prior hD hmom one_pos (le_add_of_nonneg_right hh.le) p.1 p.2) :=
    measurable_exactPhysicalPath_comp s h 1 prior hD hmom one_pos (le_add_of_nonneg_right hh.le)
      measurable_fst measurable_snd
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun (u : ℝ) (p : EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d)) =>
      exPath prior hD hmom s h hh p.1 p.2 u)
    (fun p => (exactPhysicalPath s h 1 prior hD hmom one_pos (le_add_of_nonneg_right hh.le) p.1 p.2).continuous.comp
      continuous_projIcc)
    (fun u => (ContinuousMap.measurable_eval (projIcc 0 h hh.le u)).comp hPm)

/-- The energy along the exact diffusion of one interval (strength one), started at `z` with cached estimate `m`. -/
def stepEnergy (R s h : ℝ) (hh : 0 < h) (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z m : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ w, (∫⁻ u in Ioc 0 h, ENNReal.ofReal (gapInt prior R s score m u (exPath prior hD hmom s h hh z w u)))
    ∂(vectorPathLaw hh.le (Fin d))

theorem exPath_eval_law (s h : ℝ) (hh : 0 < h) (z : EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : u ∈ Icc 0 h) :
    (vectorPathLaw hh.le (Fin d)).map (fun w => exPath prior hD hmom s h hh z w u) =
      reverseTransitionKernel prior hD hmom (zero_le_one : (0 : ℝ) ≤ 1)
        (le_add_of_nonneg_right hu.1 : s ≤ s + u) z := by
  have hev : Measurable (fun w : VectorPath 0 h (Fin d) =>
      exactPhysicalPath s h 1 prior hD hmom one_pos (le_add_of_nonneg_right hh.le) z w ⟨u, hu⟩) :=
    (ContinuousMap.measurable_eval _).comp
      (measurable_exactPhysicalPath_comp s h 1 prior hD hmom one_pos (le_add_of_nonneg_right hh.le)
        measurable_const measurable_id)
  have := exactPhysicalPath_eval_law prior hD hmom s h 1 one_pos hh.le (le_add_of_nonneg_right hh.le) z u hu
  rw [← this]
  congr 1
  funext w
  simp only [exPath, projIcc_of_mem _ hu]

/-- The integrand of `stepEnergy` with the cached estimate `m̂_s(z)` as a function of `(u, (z, w))`. -/
def gapG (R s h : ℝ) (hh : 0 < h) (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ) (p : EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (gapInt prior R s score (Oracle.normalizedField score s p.1) u (exPath prior hD hmom s h hh p.1 p.2 u))

theorem measurable_gapG (R s h : ℝ) (hh : 0 < h) (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score)) :
    Measurable (fun r : ℝ × (EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d)) =>
      gapG prior hD hmom R s h hh score r.1 r.2) := by
  have hm : Measurable (fun r : ℝ × (EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d)) =>
      (Oracle.normalizedField score s r.2.1, r.1, exPath prior hD hmom s h hh r.2.1 r.2.2 r.1)) := by
    have hnf : Measurable (fun r : ℝ × (EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d)) =>
        Oracle.normalizedField score s r.2.1) :=
      (measurable_normalizedField_at' score hscore s).comp (measurable_fst.comp measurable_snd)
    exact hnf.prodMk (measurable_fst.prodMk (measurable_exPath prior hD hmom s h hh))
  exact ((measurable_gapInt prior R s score hscore).comp hm).ennreal_ofReal

/-- **Averaged energy of one interval.**  If the averaged gap against the exact transition law from `s` to `s+u`
is at most `B` for every `u ∈ (0,h]`, then the energy along the exact diffusion, averaged over the starting point
`z ~ q_s` (with cached estimate `m̂_s(z)`), is at most `h B`. -/
theorem lintegral_stepEnergy_le
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hscore : Measurable (Function.uncurry score))
    (R s h : ℝ) (hh : 0 < h) {B : ℝ≥0∞}
    (hB : ∀ u (hu : u ∈ Ioc 0 h),
      ∫⁻ p, ENNReal.ofReal (gapInt prior R s score (Oracle.normalizedField score s p.1) u p.2)
        ∂(Channel.outputLaw prior s ⊗ₘ reverseTransitionKernel prior hD hmom (zero_le_one : (0 : ℝ) ≤ 1)
          (le_add_of_nonneg_right hu.1.le : s ≤ s + u)) ≤ B) :
    ∫⁻ z, stepEnergy prior hD hmom R s h hh score z (Oracle.normalizedField score s z)
      ∂(Channel.outputLaw prior s) ≤ ENNReal.ofReal h * B := by
  have hmeasQ : IsProbabilityMeasure (Channel.outputLaw prior s) := inferInstance
  have hGm := measurable_gapG prior hD hmom R s h hh score hscore
  have hG2 : Measurable (fun r : (EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d)) × ℝ =>
      gapG prior hD hmom R s h hh score r.2 r.1) :=
    hGm.comp (f := fun r : (EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d)) × ℝ => (r.2, r.1)) (by fun_prop)
  have hG3 : ∀ u, Measurable (gapG prior hD hmom R s h hh score u) :=
    fun u => hGm.comp (f := fun p : EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d) => (u, p)) (by fun_prop)
  have e1 : ∫⁻ z, stepEnergy prior hD hmom R s h hh score z (Oracle.normalizedField score s z)
        ∂(Channel.outputLaw prior s) =
      ∫⁻ p, (∫⁻ u in Ioc 0 h, gapG prior hD hmom R s h hh score u p)
        ∂((Channel.outputLaw prior s).prod (vectorPathLaw hh.le (Fin d))) := by
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d) =>
        ∫⁻ u in Ioc 0 h, gapG prior hD hmom R s h hh score u p) :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Ioc 0 h)) hG2
    rw [lintegral_prod _ hm2.aemeasurable]
    rfl
  have e2 : ∫⁻ p, (∫⁻ u in Ioc 0 h, gapG prior hD hmom R s h hh score u p)
        ∂((Channel.outputLaw prior s).prod (vectorPathLaw hh.le (Fin d))) =
      ∫⁻ u in Ioc 0 h, ∫⁻ p, gapG prior hD hmom R s h hh score u p
        ∂((Channel.outputLaw prior s).prod (vectorPathLaw hh.le (Fin d))) :=
    lintegral_lintegral_swap hG2.aemeasurable
  have e3 : ∀ u ∈ Ioc 0 h, ∫⁻ p, gapG prior hD hmom R s h hh score u p
        ∂((Channel.outputLaw prior s).prod (vectorPathLaw hh.le (Fin d))) ≤ B := by
    intro u hu
    have hu' : u ∈ Icc 0 h := ⟨hu.1.le, hu.2⟩
    rw [lintegral_prod _ (hG3 u).aemeasurable]
    have hsu : s ≤ s + u := le_add_of_nonneg_right hu.1.le
    have hφm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (gapInt prior R s score (Oracle.normalizedField score s p.1) u p.2)) := by
      have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (Oracle.normalizedField score s p.1, u, p.2)) :=
        ((measurable_normalizedField_at' score hscore s).comp measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd)
      exact ((measurable_gapInt prior R s score hscore).comp hm).ennreal_ofReal
    have hper : ∀ z, ∫⁻ w, gapG prior hD hmom R s h hh score u (z, w) ∂(vectorPathLaw hh.le (Fin d)) =
        ∫⁻ x, ENNReal.ofReal (gapInt prior R s score (Oracle.normalizedField score s z) u x)
          ∂(reverseTransitionKernel prior hD hmom (zero_le_one : (0 : ℝ) ≤ 1) hsu z) := by
      intro z
      have hev : Measurable (fun w : VectorPath 0 h (Fin d) => exPath prior hD hmom s h hh z w u) :=
        (measurable_exPath prior hD hmom s h hh).comp
          (f := fun w : VectorPath 0 h (Fin d) => (u, (z, w))) (by fun_prop)
      have hφz : Measurable (fun x => ENNReal.ofReal
          (gapInt prior R s score (Oracle.normalizedField score s z) u x)) :=
        hφm.comp (f := fun x : EuclideanSpace ℝ (Fin d) => (z, x)) (by fun_prop)
      rw [← exPath_eval_law prior hD hmom s h hh z hu', lintegral_map hφz hev]
      rfl
    simp_rw [hper]
    rw [← Measure.lintegral_compProd hφm]
    exact hB u hu
  rw [e1, e2]
  calc ∫⁻ u in Ioc 0 h, ∫⁻ p, gapG prior hD hmom R s h hh score u p
        ∂((Channel.outputLaw prior s).prod (vectorPathLaw hh.le (Fin d))) ≤ ∫⁻ u in Ioc 0 h, B :=
        setLIntegral_mono' measurableSet_Ioc e3
    _ = ENNReal.ofReal h * B := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]


theorem measurable_stepEnergy (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score)) (R s h : ℝ) (hh : 0 < h) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) =>
      stepEnergy prior hD hmom R s h hh score z (Oracle.normalizedField score s z)) := by
  have hGm := measurable_gapG prior hD hmom R s h hh score hscore
  have hG2 : Measurable (fun r : (EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d)) × ℝ =>
      gapG prior hD hmom R s h hh score r.2 r.1) :=
    hGm.comp (f := fun r : (EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d)) × ℝ => (r.2, r.1)) (by fun_prop)
  have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × VectorPath 0 h (Fin d) =>
      ∫⁻ u in Ioc 0 h, gapG prior hD hmom R s h hh score u p) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioc 0 h)) hG2
  exact Measurable.lintegral_prod_right' (ν := vectorPathLaw hh.le (Fin d)) hm2

end Fubini

end SqrtDiffusion.Algorithm.V3KL.Aux
