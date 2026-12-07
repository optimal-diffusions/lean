import SqrtDiffusion.Algorithm.V3KLAuxEuler
import SqrtDiffusion.Algorithm.V3KLAuxLsc
import SqrtDiffusion.Algorithm.V3KLChain
import SqrtDiffusion.Algorithm.V3CorrectorLocalStep

/-!
# One-interval KL bound for the strength-one clipped-drift sampler (`lem:drift-comparison`)

The auxiliary sampler of `prop:auxiliary-kl` runs the corrector with strength `η = 1` and the Euler candidate
(`stored = none`), so that the guiding mean is `M_u = e^u m` (`m` the cached estimate) and the guide is
`e^{-τ}(z - m) + e^τ m`.  `local_step_klDiv_le` bounds the KL divergence between the exact transition law of the
reverse diffusion (strength one) from `(s, z)` and the law of the sampler output by

`ε² + (1/2) E_exact ∫_0^h (max(|2(m_{s+u}(Z_u) - e^u m)| - R, 0) + min(2|m̂ - m|, 2R))² du`.

Proof.
1. `P_n`: the exact-score corrector tilt with clipping radius `R + n`; `P_n → P₀ := exactBaselineLaw` in total
   variation (`tendsto_tv_exactBaselineLaw_any`, strength one).
2. `Q`: the corrector tilt for the approximate score and radius `R`.  `corrector_two_tilt_kl` gives
   `KL(P_n‖Q) = (1/4) E_{P_n} ∫ |D_n - D|² dσ`, which in physical time is the integral of
   `|clip_{R+n} a - clip_R b|² ≤ (max(|a| - R, 0) + min(|a - b|, 2R))²` along the physical state.
3. On the event that the exit function of the physical noise is at most `R + n` the physical state is the exact
   reverse path; off this event it is dominated through `norm_physicalState_le_any`, with a square integrable
   envelope (second moment of the Wiener sup norm).  Hence `KL(P_n‖Q) ≤ (1/4)(E_exact[F] + e_n)`, `e_n → 0`.
4. Lower semicontinuity of KL under total variation convergence (`klDiv_le_liminf_of_tendsto_tv`).
5. Transport to physical endpoint coordinates (data processing and measurable left inverses) and the Rényi-two
   bound for the typed one-coin subdivision sampler (`sourceGridEndpoint_typedSubdivision_bound`) through
   `klDiv_le_two_mul_add_of_rnSquare_le`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram Filter
open scoped Topology ENNReal
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage

section TwoRadius
universe u v
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)
variable {H : Type v} [MeasurableSpace H]
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (heta : 0 < eta) (hh : 0 ≤ h)

/-- The physical-time energy of the difference of two clipped drifts (radii `R₁, R₂`, scores
`score₁, score₂`) along a physical path `Zp` of the label `ℓ`. -/
def physicalScoreErrorTwo (R₁ R₂ : ℝ) (score₁ score₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ℓ : H) (Zp : VectorPath 0 h ι) : ℝ :=
  ∫ u in (0 : ℝ)..h,
    ‖correctorClip R₁ ((1 + eta) • (Oracle.normalizedField score₁ (s + u) (Zp (projIcc 0 h hh u)) -
        correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u))) -
      correctorClip R₂ ((1 + eta) • (Oracle.normalizedField score₂ (s + u) (Zp (projIcc 0 h hh u)) -
        correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + u)))‖ ^ 2

include heta in
/-- The two-tilt energy of `corrector_two_tilt_kl` in physical time, along the physical state. -/
theorem twoTiltEnergy_eq_physical (R₁ R₂ : ℝ) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (score₁ score₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    (∫ σ in Icc 0 (correctorClock eta h),
        ‖intervalZero (baselineDrift hJ s h eta R₁ z m stored score₁) σ ω -
          intervalZero (baselineDrift hJ s h eta R₂ z m stored score₂) σ ω‖ ^ 2) =
      physicalScoreErrorTwo hJ s h eta z m stored hh R₁ R₂ score₁ score₂ ω.1
        (physicalStatePath hJ s h eta z m stored heta hh ω) := by
  set Gt : ℝ → ℝ := fun u =>
    ‖correctorClip R₁ ((1 + eta) • (Oracle.normalizedField score₁ (s + u)
        (physicalState hJ s h eta z m stored heta hh ω (projIcc 0 h hh u)) -
        correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u))) -
      correctorClip R₂ ((1 + eta) • (Oracle.normalizedField score₂ (s + u)
        (physicalState hJ s h eta z m stored heta hh ω (projIcc 0 h hh u)) -
        correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u)))‖ ^ 2 with hGt
  set f : ℝ → ℝ := fun v => Real.exp (-2 * eta * correctorInverseClock eta v) *
    Gt (correctorInverseClock eta v) with hf
  have hpt : ∀ σ ∈ Icc 0 (correctorClock eta h),
      ‖intervalZero (baselineDrift hJ s h eta R₁ z m stored score₁) σ ω -
        intervalZero (baselineDrift hJ s h eta R₂ z m stored score₂) σ ω‖ ^ 2 = f σ := by
    intro σ hσ
    have h1 := intervalZero_baselineDrift_eq hJ s h eta R₁ z m stored heta hh hR₁ score₁ ω ⟨σ, hσ⟩
    have h2 := intervalZero_baselineDrift_eq hJ s h eta R₂ z m stored heta hh hR₂ score₂ ω ⟨σ, hσ⟩
    have hv := clockInverseNode_val h eta heta hh ⟨σ, hσ⟩
    simp only at hv
    rw [h1, h2, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hf]
    simp only
    have hnode : projIcc 0 h hh (correctorInverseClock eta σ) = clockInverseNode h eta hh ⟨σ, hσ⟩ := rfl
    have e : Real.exp (-eta * (clockInverseNode h eta hh ⟨σ, hσ⟩ : ℝ)) ^ 2 =
        Real.exp (-2 * eta * correctorInverseClock eta σ) := by
      rw [← Real.exp_nat_mul, ← hv]
      congr 1
      push_cast
      ring
    rw [e, hGt]
    simp only
    rw [hnode, ← hv]
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (correctorClock_nonneg heta hh),
    ← correctorClock_integral_substitution eta heta h f]
  unfold physicalScoreErrorTwo
  apply intervalIntegral.integral_congr
  intro u _
  simp only [smul_eq_mul, hf, correctorInverseClock_clock heta]
  have : Real.exp (2 * eta * u) * Real.exp (-2 * eta * u) = 1 := by
    rw [← Real.exp_add]; simp
  show _ = Gt u
  rw [← mul_assoc, this, one_mul]

end TwoRadius

section Gap
variable {d : ℕ}

/-- The pointwise gap of the strength-one drift comparison at elapsed time `u` and point `x`:
`(max(|2(m_{s+u}(x) - e^u m)| - R, 0) + min(2|m̂_{s+u}(x) - m_{s+u}(x)|, 2R))²`. -/
def auxGap (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s u : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (max (‖(2:ℝ) • (Channel.posteriorMean prior (s + u) x - Real.exp u • m)‖ - R) 0 +
    min (2 * ‖Oracle.normalizedField score (s + u) x - Channel.posteriorMean prior (s + u) x‖) (2 * R)) ^ 2

/-- The integrated gap along a path. -/
def auxGapPath (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (R : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s h : ℝ) (hh : 0 ≤ h)
    (Zp : VectorPath 0 h (Fin d)) : ℝ≥0∞ :=
  ∫⁻ u in Ioc 0 h, ENNReal.ofReal (auxGap prior score R m s u (Zp (projIcc 0 h hh u)))

theorem norm_correctorClip_two_sub_le {R R' : ℝ} (hR : 0 ≤ R) (hRR' : R ≤ R') (a b : EuclideanSpace ℝ (Fin d)) :
    ‖correctorClip R' a - correctorClip R b‖ ≤ max (‖a‖ - R) 0 + min ‖a - b‖ (2 * R) := by
  have h1 : ‖correctorClip R' a - correctorClip R a‖ ≤ max (‖a‖ - R) 0 := by
    rw [norm_sub_rev]; exact norm_correctorClip_sub_correctorClip_le hR hRR' a
  have h2 : ‖correctorClip R a - correctorClip R b‖ ≤ min ‖a - b‖ (2 * R) :=
    le_min (norm_correctorClip_sub_le hR a b) (norm_correctorClip_sub_le_two_mul hR a b)
  calc _ = ‖(correctorClip R' a - correctorClip R a) + (correctorClip R a - correctorClip R b)‖ := by
        congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (hh : 0 ≤ h)
variable (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Pointwise comparison of the strength-one two-radius energy with the gap. -/
theorem ofReal_physicalScoreErrorTwo_le {H : Type*} (zz : EuclideanSpace ℝ (Fin d))
    (m : H → EuclideanSpace ℝ (Fin d)) (R R' : ℝ) (hR : 0 ≤ R) (hRR' : R ≤ R')
    (ℓ : H) (Zp : VectorPath 0 h (Fin d)) :
    ENNReal.ofReal (physicalScoreErrorTwo hJ s h 1 (fun _ => zz) m (fun _ => (Sum.inr none : CorrectorStored J (Fin d))) hh
      R' R (exactVarianceScore prior) score ℓ Zp) ≤ auxGapPath prior score R (m ℓ) s h hh Zp := by
  unfold physicalScoreErrorTwo auxGapPath
  rw [intervalIntegral.integral_of_le hh]
  refine (ofReal_integral_le_lintegral_ofReal' _ _ (fun _ => sq_nonneg _)).trans ?_
  refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_
  simp only [normalizedField_exactVarianceScore,
    correctorGuidingMean_euler_coarse hJ s h 1 one_pos]
  set x := Zp (projIcc 0 h hh u)
  set a : EuclideanSpace ℝ (Fin d) := (1 + 1 : ℝ) • (Channel.posteriorMean prior (s + u) x - Real.exp u • m ℓ) with ha
  set b : EuclideanSpace ℝ (Fin d) := (1 + 1 : ℝ) • (Oracle.normalizedField score (s + u) x - Real.exp u • m ℓ) with hb
  have hab : ‖a - b‖ = 2 * ‖Oracle.normalizedField score (s + u) x - Channel.posteriorMean prior (s + u) x‖ := by
    have e : a - b = (1 + 1 : ℝ) • (Channel.posteriorMean prior (s + u) x -
        Oracle.normalizedField score (s + u) x) := by
      rw [ha, hb]; module
    rw [e, norm_smul, norm_sub_rev]
    norm_num
  have key := norm_correctorClip_two_sub_le hR hRR' a b
  rw [hab] at key
  unfold auxGap
  have hna : ‖a‖ = ‖(2:ℝ) • (Channel.posteriorMean prior (s + u) x - Real.exp u • m ℓ)‖ := by
    rw [ha]; norm_num
  rw [← hna]
  exact pow_le_pow_left₀ (norm_nonneg _) key 2

include hh in
theorem measurable_auxGapPath (hscore : Measurable (Function.uncurry score)) (R : ℝ) (m : EuclideanSpace ℝ (Fin d)) :
    Measurable (auxGapPath prior score R m s h hh) := by
  unfold auxGapPath
  have hev : Measurable (fun p : VectorPath 0 h (Fin d) × ℝ => p.1 (projIcc 0 h hh p.2)) :=
    (continuous_eval.comp (continuous_fst.prodMk
      ((continuous_projIcc (a := 0) (b := h) (h := hh)).comp continuous_snd))).measurable
  have ht : Measurable (fun p : VectorPath 0 h (Fin d) × ℝ => s + p.2) := measurable_const.add measurable_snd
  have hpm : Measurable (fun p : VectorPath 0 h (Fin d) × ℝ =>
      Channel.posteriorMean prior (s + p.2) (p.1 (projIcc 0 h hh p.2))) :=
    (Channel.measurable_posteriorMean prior).comp (ht.prodMk hev)
  have hnf : Measurable (fun p : VectorPath 0 h (Fin d) × ℝ =>
      Oracle.normalizedField score (s + p.2) (p.1 (projIcc 0 h hh p.2))) :=
    (Oracle.measurable_normalizedField hscore).comp (ht.prodMk hev)
  have hex : Measurable (fun p : VectorPath 0 h (Fin d) × ℝ => Real.exp p.2 • m) :=
    (Real.measurable_exp.comp measurable_snd).smul measurable_const
  have hg : Measurable (fun p : VectorPath 0 h (Fin d) × ℝ =>
      ENNReal.ofReal (auxGap prior score R m s p.2 (p.1 (projIcc 0 h hh p.2)))) := by
    unfold auxGap
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ 2)
    refine Measurable.add ?_ ?_
    · exact ((((hpm.sub hex).const_smul (2:ℝ)).norm).sub_const R).max measurable_const
    · exact (((hnf.sub hpm).norm).const_mul 2).min measurable_const
  exact hg.lintegral_prod_right'

/-- The envelope constant: `K(X) = 2(6(X + ρ + 1) + e^h |m|) + 2R`. -/
def auxEnvK (rho R h : ℝ) (m : EuclideanSpace ℝ (Fin d)) (X : ℝ) : ℝ := 2 * (6 * (X + rho + 1) + Real.exp h * ‖m‖) + 2 * R

include hh in
/-- The gap along a path bounded by `X` is at most `h K(X)²`. -/
theorem auxGapPath_le_of_norm_le {D : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (R : ℝ) (hR : 0 ≤ R) (m : EuclideanSpace ℝ (Fin d)) (Zp : VectorPath 0 h (Fin d)) (X : ℝ) (hX : ∀ t, ‖Zp t‖ ≤ X) :
    auxGapPath prior score R m s h hh Zp ≤
      ENNReal.ofReal (h * auxEnvK (signalGrowthRadius (s + h) D) R h m X ^ 2) := by
  set ρ := signalGrowthRadius (s + h) D with hρ
  have hρ0 : 0 ≤ ρ := (signalGrowthRadius_pos (s + h) hD).le
  have hpt : ∀ u ∈ Ioc 0 h, ENNReal.ofReal (auxGap prior score R m s u (Zp (projIcc 0 h hh u))) ≤
      ENNReal.ofReal (auxEnvK ρ R h m X ^ 2) := by
    intro u hu
    apply ENNReal.ofReal_le_ofReal
    set x := Zp (projIcc 0 h hh u)
    have hx : ‖x‖ ≤ X := hX _
    have hgr := posteriorMean_linear_growth prior hD hmom (s + h) (u := s + u) (by linarith [hu.2]) x
    have hexp : Real.exp u ≤ Real.exp h := Real.exp_le_exp.mpr hu.2
    have hA : ‖((2:ℝ) • (Channel.posteriorMean prior (s + u) x - Real.exp u • m) : EuclideanSpace ℝ (Fin d))‖ ≤
        2 * (6 * (X + ρ + 1) + Real.exp h * ‖m‖) := by
      rw [norm_smul, Real.norm_two]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by norm_num)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have := mul_le_mul_of_nonneg_right hexp (norm_nonneg m)
      linarith
    have h1 : max (‖(2:ℝ) • (Channel.posteriorMean prior (s + u) x - Real.exp u • m)‖ - R) 0 ≤
        2 * (6 * (X + ρ + 1) + Real.exp h * ‖m‖) :=
      max_le (by linarith) (by
        have := norm_nonneg ((2:ℝ) • (Channel.posteriorMean prior (s + u) x - Real.exp u • m))
        linarith)
    have h2 : min (2 * ‖Oracle.normalizedField score (s + u) x - Channel.posteriorMean prior (s + u) x‖)
        (2 * R) ≤ 2 * R := min_le_right _ _
    have h0 : 0 ≤ max (‖(2:ℝ) • (Channel.posteriorMean prior (s + u) x - Real.exp u • m)‖ - R) 0 +
        min (2 * ‖Oracle.normalizedField score (s + u) x - Channel.posteriorMean prior (s + u) x‖) (2 * R) :=
      add_nonneg (le_max_right _ _) (le_min (by positivity) (by linarith))
    unfold auxGap auxEnvK
    exact pow_le_pow_left₀ h0 (add_le_add h1 h2) 2
  unfold auxGapPath
  calc _ ≤ ∫⁻ u in Ioc 0 h, ENNReal.ofReal (auxEnvK ρ R h m X ^ 2) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (auxEnvK ρ R h m X ^ 2) * ENNReal.ofReal h := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

end Gap

section Limit
variable {d J : ℕ} (hJ : 2 ≤ J) (s h R : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (hscore : Measurable (Function.uncurry score))

include hscore in
/-- **The drift comparison for the strength-one sampler, in the baseline coordinates of the corrector tilt.**
`KL(P₀ ‖ Q) ≤ (1/4) E_exact ∫_0^h gap`, with `P₀` the exact reverse diffusion (strength one, from `(s, z)`) and
`Q` the clipped tilt of radius `R` for the approximate score (Euler candidate, cached estimate `m`). -/
theorem aux_baseline_klDiv_le (z m : EuclideanSpace ℝ (Fin d)) (hh : 0 ≤ h) (hR : 0 < R) :
    klDiv (exactBaselineLaw hJ s h 1 (fun _ : Unit => z) (fun _ : Unit => m)
        (fun _ : Unit => (Sum.inr none : CorrectorStored J (Fin d))) prior hD hmom one_pos hh
        (le_add_of_nonneg_right hh) (Measure.dirac ()))
      (auxiliaryTilt hJ s h 1 R (fun _ : Unit => z) (fun _ : Unit => m)
        (fun _ : Unit => (Sum.inr none : CorrectorStored J (Fin d))) score one_pos hh hR.le
        measurable_const measurable_const measurable_const hscore (Measure.dirac ())) ≤
      ENNReal.ofReal (1 / 4) * ∫⁻ w, auxGapPath prior score R m s h hh
        (exactPhysicalPath s h 1 prior hD hmom one_pos (le_add_of_nonneg_right hh) z w)
          ∂(vectorPathLaw hh (Fin d)) := by
  have hab : s ≤ s + h := le_add_of_nonneg_right hh
  set zf : Unit → EuclideanSpace ℝ (Fin d) := fun _ => z with hzf
  set mf : Unit → EuclideanSpace ℝ (Fin d) := fun _ => m with hmf
  set sf : Unit → CorrectorStored J (Fin d) := fun _ => Sum.inr none with hsf
  obtain ⟨AM, -, hAM⟩ := exists_norm_guidingMean_le hJ s h 1 z m (Sum.inr none : CorrectorStored J (Fin d))
  have hAM' : ∀ ℓ : Unit, ∀ τ ∈ Icc 0 h,
      ‖correctorGuidingMean hJ s h 1 (zf ℓ) (mf ℓ) (sf ℓ) (s + τ)‖ ≤ AM := fun _ => hAM
  have hsc := measurable_exactVarianceScore prior
  set ρ := signalGrowthRadius (s + h) D with hρ
  set W := vectorPathLaw hh (Fin d) with hW
  set P₀ := exactBaselineLaw hJ s h 1 zf mf sf prior hD hmom one_pos hh hab (Measure.dirac ()) with hP₀
  set Q := auxiliaryTilt hJ s h 1 R zf mf sf score one_pos hh hR.le
    measurable_const measurable_const measurable_const hscore (Measure.dirac ()) with hQ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_auxiliaryTilt hJ s h 1 R zf mf sf score one_pos hh
    hR.le measurable_const measurable_const measurable_const hscore (Measure.dirac ())
  let Pn : ℕ → Measure (Unit × VectorPath 0 (correctorClock 1 h) (Fin d)) := fun n =>
    auxiliaryTilt hJ s h 1 (R + n) zf mf sf (exactVarianceScore prior) one_pos hh
      (add_nonneg hR.le (Nat.cast_nonneg n)) measurable_const measurable_const measurable_const hsc
      (Measure.dirac ())
  have hPn : ∀ n, IsProbabilityMeasure (Pn n) := fun n =>
    isProbabilityMeasure_auxiliaryTilt hJ s h 1 (R + n) zf mf sf (exactVarianceScore prior) one_pos hh
      (add_nonneg hR.le (Nat.cast_nonneg n)) measurable_const measurable_const measurable_const hsc
      (Measure.dirac ())
  have htv : Tendsto (fun n => SqrtDiffusion.totalVariationDistance (Pn n) P₀) atTop (𝓝 0) :=
    tendsto_tv_exactBaselineLaw_any hJ s h 1 R zf mf sf prior hD hmom one_pos hh hR.le measurable_const
      measurable_const measurable_const hsc hab AM hAM' (Measure.dirac ())
  -- the envelope
  set Xf : VectorPath 0 h (Fin d) → ℝ := fun w =>
    growthBound h 1 AM ρ (‖z‖ + Real.sqrt (2 * 1) * ‖w‖) with hXf
  set env : VectorPath 0 h (Fin d) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (h * auxEnvK ρ R h m (Xf w) ^ 2) with henv
  set zeroSet : Set (VectorPath 0 h (Fin d)) := {w | w ⟨0, le_rfl, hh⟩ ≠ 0} with hzeroSet
  set bad : ℕ → Set (VectorPath 0 h (Fin d)) := fun n =>
    {w | R + n < clipThreshold h 1 AM ρ (‖z‖ + Real.sqrt (2 * 1) * ‖w‖)} with hbad
  set A := ∫⁻ w, auxGapPath prior score R m s h hh
    (exactPhysicalPath s h 1 prior hD hmom one_pos hab z w) ∂W with hA
  set e : ℕ → ℝ≥0∞ := fun n => ∫⁻ w, (bad n ∪ zeroSet).indicator env w ∂W with he
  have hXc : Continuous Xf := by
    rw [hXf]; unfold growthBound; fun_prop
  have henvm : Measurable env := by
    rw [henv]; unfold auxEnvK
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hzerom : MeasurableSet zeroSet :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const).compl
  have hbadm : ∀ n, MeasurableSet (bad n) := fun n =>
    measurableSet_lt measurable_const (by unfold clipThreshold growthBound; fun_prop)
  -- the per-radius bound
  have hkl : ∀ n : ℕ, klDiv (Pn n) Q ≤ ENNReal.ofReal (1 / 4) * (A + e n) := by
    intro n
    have hRn : (0 : ℝ) ≤ R + n := add_nonneg hR.le (Nat.cast_nonneg n)
    set B := physicalNoisePath hJ s h 1 (R + n) zf mf sf (exactVarianceScore prior) one_pos hh hRn
      measurable_const measurable_const measurable_const hsc with hB
    have hBm : Measurable B := measurable_physicalNoisePath hJ s h 1 (R + n) zf mf sf (exactVarianceScore prior)
      one_pos hh hRn measurable_const measurable_const measurable_const hsc
    have hlaw : (Pn n).map B = W := by
      have hj := physicalNoisePath_joint_label_law hJ s h 1 (R + n) zf mf sf (exactVarianceScore prior) one_pos hh
        hRn measurable_const measurable_const measurable_const hsc (Measure.dirac ())
      have h2 := congrArg (fun ν : Measure (Unit × VectorPath 0 h (Fin d)) => ν.map Prod.snd) hj
      rw [Measure.map_map measurable_snd (measurable_fst.prodMk hBm), Measure.map_snd_prod, measure_univ,
        one_smul] at h2
      exact h2
    have hklE := (corrector_two_tilt_kl hJ s h 1 zf mf sf one_pos hh measurable_const measurable_const
      measurable_const (R + n) R hRn hR.le (exactVarianceScore prior) score hsc hscore (Measure.dirac ())).2
    change klDiv (Pn n) Q = _ at hklE
    rw [hklE]
    have hpt : ∀ ω : Unit × VectorPath 0 (correctorClock 1 h) (Fin d),
        ENNReal.ofReal (∫ σ in Icc 0 (correctorClock 1 h),
          ‖intervalZero (baselineDrift hJ s h 1 (R + n) zf mf sf (exactVarianceScore prior)) σ ω -
            intervalZero (baselineDrift hJ s h 1 R zf mf sf score) σ ω‖ ^ 2) ≤
          auxGapPath prior score R m s h hh (exactPhysicalPath s h 1 prior hD hmom one_pos hab z (B ω)) +
            (bad n ∪ zeroSet).indicator env (B ω) := by
      intro ω
      rw [twoTiltEnergy_eq_physical hJ s h 1 zf mf sf one_pos hh (R + n) R hRn hR.le]
      refine (ofReal_physicalScoreErrorTwo_le hJ s h hh prior score z mf R (R + n) hR.le
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ω.1 _).trans ?_
      by_cases hg : B ω ∈ bad n ∪ zeroSet
      · rw [Set.indicator_of_mem hg]
        refine le_trans ?_ le_add_self
        refine auxGapPath_le_of_norm_le s h hh prior score hD hmom R hR.le m _ (Xf (B ω)) (fun t => ?_)
        exact norm_physicalState_le_any hJ s h 1 zf mf sf prior hD hmom (R + n) measurable_const
          measurable_const measurable_const hsc ω AM (hAM' ω.1) one_pos hh hRn t
      · rw [Set.indicator_of_notMem hg, add_zero]
        have hB0 : B ω ⟨0, le_rfl, hh⟩ = 0 := by
          by_contra hne
          exact hg (Or.inr hne)
        have hgood : exitFunction h 1 zf AM ρ (ω.1, B ω) ≤ R + n :=
          not_lt.mp (fun hlt => hg (Or.inl hlt))
        rw [physicalStatePath_eq_exactPhysicalPath hJ s h 1 (R + n) zf mf sf prior hD hmom one_pos hh hRn
          measurable_const measurable_const measurable_const hsc hab AM ω (hAM' ω.1) hB0 hgood]
    have hGm : Measurable (fun w : VectorPath 0 h (Fin d) => auxGapPath prior score R m s h hh
        (exactPhysicalPath s h 1 prior hD hmom one_pos hab z w)) :=
      (measurable_auxGapPath s h hh prior score hscore R m).comp
        (measurable_exactPhysicalPath_comp s h 1 prior hD hmom one_pos hab measurable_const measurable_id)
    have hIm : Measurable ((bad n ∪ zeroSet).indicator env) := henvm.indicator ((hbadm n).union hzerom)
    calc ENNReal.ofReal (1 / (4 * 1) * ∫ ω, (∫ σ in Icc 0 (correctorClock 1 h),
          ‖intervalZero (baselineDrift hJ s h 1 (R + n) zf mf sf (exactVarianceScore prior)) σ ω -
            intervalZero (baselineDrift hJ s h 1 R zf mf sf score) σ ω‖ ^ 2) ∂(Pn n))
        = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (∫ ω, (∫ σ in Icc 0 (correctorClock 1 h),
          ‖intervalZero (baselineDrift hJ s h 1 (R + n) zf mf sf (exactVarianceScore prior)) σ ω -
            intervalZero (baselineDrift hJ s h 1 R zf mf sf score) σ ω‖ ^ 2) ∂(Pn n)) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal (1 / 4) * ∫⁻ ω, (auxGapPath prior score R m s h hh
            (exactPhysicalPath s h 1 prior hD hmom one_pos hab z (B ω)) +
            (bad n ∪ zeroSet).indicator env (B ω)) ∂(Pn n) := by
          gcongr
          refine (ofReal_integral_le_lintegral_ofReal' _ _
            (fun ω => integral_nonneg (fun _ => sq_nonneg _))).trans ?_
          exact lintegral_mono hpt
      _ = ENNReal.ofReal (1 / 4) * (A + e n) := by
          congr 1
          have hGB : Measurable (fun ω => auxGapPath prior score R m s h hh
              (exactPhysicalPath s h 1 prior hD hmom one_pos hab z (B ω))) := hGm.comp hBm
          rw [lintegral_add_left hGB, ← lintegral_map hGm hBm, ← lintegral_map hIm hBm, hlaw]
  -- the error term tends to zero
  have hfin : ∫⁻ w, env w ∂W ≠ ∞ := by
    set c : ℝ := Real.sqrt (2 * 1) with hc
    set α : ℝ := auxEnvK ρ R h m (growthBound h 1 AM ρ ‖z‖) with hα
    set β : ℝ := 12 * (c + h * growthC1 1 * c * Real.exp (growthC1 1 * h)) with hβ
    have haff : ∀ w : VectorPath 0 h (Fin d), auxEnvK ρ R h m (Xf w) = α + β * ‖w‖ := by
      intro w
      rw [hXf, hα, hβ]
      unfold auxEnvK growthBound
      ring
    have h1 : MemLp (fun w : VectorPath 0 h (Fin d) => ‖w‖) 2 W := (memLp_vectorPath_two hh).norm
    have h2 : MemLp (fun w : VectorPath 0 h (Fin d) => β * ‖w‖) 2 W := h1.const_mul β
    have hmem : MemLp (fun w : VectorPath 0 h (Fin d) => α + β * ‖w‖) 2 W := (memLp_const α).add h2
    have hint : Integrable (fun w : VectorPath 0 h (Fin d) => h * (α + β * ‖w‖) ^ 2) W :=
      (hmem.integrable_sq).const_mul h
    have heq : ∫⁻ w, env w ∂W = ∫⁻ w, ENNReal.ofReal (h * (α + β * ‖w‖) ^ 2) ∂W := by
      refine lintegral_congr fun w => ?_
      rw [henv]
      simp only
      rw [haff w]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun w => mul_nonneg hh (sq_nonneg _))]
    exact ENNReal.ofReal_ne_top
  have he0 : Tendsto e atTop (𝓝 0) := by
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := W) (f := fun _ => 0) env
      (fun n => henvm.indicator ((hbadm n).union hzerom))
      (fun n => Eventually.of_forall fun w => Set.indicator_le_self _ _ w) hfin ?_
    · simpa using hdom
    · filter_upwards [vectorPathLaw_initial (ι := Fin d) hh] with w hw0
      obtain ⟨N, hN⟩ := exists_nat_gt (clipThreshold h 1 AM ρ (‖z‖ + Real.sqrt (2 * 1) * ‖w‖) - R)
      refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hnot : w ∉ bad n ∪ zeroSet := by
        rintro (hb | hz)
        · change R + n < _ at hb
          linarith
        · exact hz hw0
      exact (Set.indicator_of_notMem hnot env).symm
  -- lower semicontinuity
  calc klDiv P₀ Q ≤ liminf (fun n => klDiv (Pn n) Q) atTop :=
        SqrtDiffusion.Algorithm.V3KL.Aux.klDiv_le_liminf_of_tendsto_tv htv
    _ ≤ liminf (fun n => ENNReal.ofReal (1 / 4) * (A + e n)) atTop :=
        liminf_le_liminf (Eventually.of_forall hkl)
    _ = ENNReal.ofReal (1 / 4) * A := by
        have ht : Tendsto (fun n => ENNReal.ofReal (1 / 4) * (A + e n)) atTop
            (𝓝 (ENNReal.ofReal (1 / 4) * (A + 0))) :=
          ENNReal.Tendsto.const_mul (tendsto_const_nhds.add he0) (Or.inr ENNReal.ofReal_ne_top)
        rw [add_zero] at ht
        exact ht.liminf_eq

end Limit

section Transport

/-- Data processing in reverse: a measurable map with a measurable left inverse does not decrease KL. -/
theorem klDiv_le_map_of_leftInverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {g : β → α} (hf : Measurable f) (hg : Measurable g) (hgf : ∀ x, g (f x) = x)
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv P Q ≤ klDiv (P.map f) (Q.map f) := by
  have h := klDiv_map_le (P.map f) (Q.map f) hg
  have hc : g ∘ f = id := funext hgf
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hc, Measure.map_id, Measure.map_id] at h

/-- The Rényi-two output of `sourceGridEndpoint_typedSubdivision_bound` in the form used by
`klDiv_le_two_mul_add_of_rnSquare_le`. -/
theorem lintegral_rnDeriv_sq_le_of_log_le {α : Type*} [MeasurableSpace α] (S0 S : Measure α)
    [IsFiniteMeasure S0] [IsFiniteMeasure S] {ε : ℝ}
    (hint : Integrable (fun a => ((S0.rnDeriv S a).toReal) ^ 2) S)
    (hlog : Real.log (∫ a, ((S0.rnDeriv S a).toReal) ^ 2 ∂S) ≤ ε) :
    ∫⁻ x, (S0.rnDeriv S x) ^ 2 ∂S ≤ ENNReal.ofReal (Real.exp ε) := by
  have heq : ∫⁻ x, (S0.rnDeriv S x) ^ 2 ∂S = ∫⁻ x, ENNReal.ofReal (((S0.rnDeriv S x).toReal) ^ 2) ∂S := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top S0 S] with x hx
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  set I := ∫ a, ((S0.rnDeriv S a).toReal) ^ 2 ∂S
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  rcases hI0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact (Real.exp_pos _).le
  · calc I = Real.exp (Real.log I) := (Real.exp_log hpos).symm
      _ ≤ Real.exp ε := Real.exp_le_exp.mpr hlog

end Transport

open SqrtDiffusion.Simulation.OneCoin in
/-- **One-interval KL bound for the strength-one clipped-drift sampler (`lem:drift-comparison`, auxiliary
sampler of `prop:auxiliary-kl`).**  For the exact transition law of the reverse diffusion with strength one from
`(s, z)` over `[s, s+h]` and the law of the output of the strength-one corrector with the Euler candidate (cached
estimate `m`, clipping radius `R`, approximate score `score`, the literal typed one-coin subdivision sampler at
accuracy `εs`),
`KL ≤ εs² + (1/2) E_exact ∫_0^h (max(|2(m_{s+u}(Z_u) - e^u m)| - R, 0) + min(2|m̂_{s+u}(Z_u) - m_{s+u}(Z_u)|, 2R))² du`. -/
theorem local_step_klDiv_le {d J : ℕ} (hJ : 2 ≤ J) (s h R : ℝ)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score))
    (z m : EuclideanSpace ℝ (Fin d)) (hhpos : 0 < h) (hR : 0 < R)
    (C εs : ℝ) (hC : 512 ≤ C) (hεs : 0 < εs) (hεs1 : εs < 1 / 4) :
    let hab : s ≤ s + h := le_add_of_nonneg_right hhpos.le
    let T := correctorClock 1 h
    let P := sourceMomentOrder C R 1 T εs
    let k := subdivisionCount C R 1 T P
    let M := truncationDepth C P
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by unfold subdivisionSeedLaw; infer_instance
    klDiv (Diffusion.reverseTransitionKernel prior hD hmom (zero_le_one : (0:ℝ) ≤ 1) hab z)
        ((subdivisionSeedLaw d M k).map (fun v : Fin k → Seed d M =>
          retardedReturn hJ s h 1 z m (Sum.inr (none : CoarseStored J (Fin d)))
            (run score (correctorSubdivisionOracle d M k hJ s h 1 R z m (Sum.inr (none : CoarseStored J (Fin d)))
              (T / (k : ℝ)) 0 0 v)).1.1)) ≤
      ENNReal.ofReal (εs ^ 2) + ENNReal.ofReal (1 / 2) *
        ∫⁻ w, (∫⁻ u in Set.Ioc 0 h, ENNReal.ofReal
          ((max (‖(2:ℝ) • (Channel.posteriorMean prior (s + u) (exactPhysicalPath s h 1 prior hD hmom one_pos hab z w (Set.projIcc 0 h hhpos.le u)) - Real.exp u • m)‖ - R) 0 +
            min (2 * ‖Oracle.normalizedField score (s + u) (exactPhysicalPath s h 1 prior hD hmom one_pos hab z w (Set.projIcc 0 h hhpos.le u)) -
                  Channel.posteriorMean prior (s + u) (exactPhysicalPath s h 1 prior hD hmom one_pos hab z w (Set.projIcc 0 h hhpos.le u))‖) (2 * R)) ^ 2))
          ∂(vectorPathLaw hhpos.le (Fin d)) := by
  intro hab T P k M hseed
  have hh : 0 ≤ h := hhpos.le
  set A : ℝ≥0∞ := ∫⁻ w, auxGapPath prior score R m s h hh
    (exactPhysicalPath s h 1 prior hD hmom one_pos hab z w) ∂(vectorPathLaw hh (Fin d)) with hA
  change _ ≤ ENNReal.ofReal (εs ^ 2) + ENNReal.ofReal (1 / 2) * A
  by_cases hAtop : A = ∞
  · rw [hAtop, ENNReal.mul_top (by norm_num), add_top]
    exact le_top
  set zf : Unit → EuclideanSpace ℝ (Fin d) := fun _ => z with hzf
  set mf : Unit → EuclideanSpace ℝ (Fin d) := fun _ => m with hmf
  set sf : Unit → CorrectorStored J (Fin d) := fun _ => Sum.inr none with hsf
  have hT : 0 < T := correctorClock_pos one_pos hhpos
  set Q := auxiliaryTilt hJ s h 1 R zf mf sf score one_pos hh hR.le
    measurable_const measurable_const measurable_const hscore (Measure.dirac ()) with hQ
  have hQp : IsProbabilityMeasure Q := isProbabilityMeasure_auxiliaryTilt hJ s h 1 R zf mf sf score one_pos hh
    hR.le measurable_const measurable_const measurable_const hscore (Measure.dirac ())
  set P₀ := exactBaselineLaw hJ s h 1 zf mf sf prior hD hmom one_pos hh hab (Measure.dirac ()) with hP₀
  have hbase : klDiv P₀ Q ≤ ENNReal.ofReal (1 / 4) * A :=
    aux_baseline_klDiv_le hJ s h R prior hD hmom score hscore z m hh hR
  set e := fun v : Unit × VectorPath 0 (correctorClock 1 h) (Fin d) =>
    ((v.1, T), Real.sqrt (2 * 1) • v.2 ⟨T, hT.le, le_rfl⟩) with he
  have hem : Measurable e :=
    (measurable_fst.prodMk measurable_const).prodMk
      (((ContinuousMap.measurable_eval (⟨T, hT.le, le_rfl⟩ : Icc (0 : ℝ) (correctorClock 1 h))).comp
        measurable_snd).const_smul (Real.sqrt (2 * 1)))
  have hT7 := sourceGridEndpoint_typedSubdivision_bound hJ s h 1 R zf mf sf score one_pos hh hR.le
    measurable_const measurable_const measurable_const hscore (Measure.dirac ()) C T εs hC hT le_rfl hεs hεs1
  have hseed' : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
    unfold subdivisionSeedLaw; infer_instance
  have hSmeas := measurable_typedSubdivisionOutput hJ s h 1 R zf mf sf score measurable_const measurable_const
    measurable_const hscore M k T
  set S := ((Measure.dirac ()).prod (subdivisionSeedLaw d M k)).map (fun v =>
      ((v.1, T), (run score (correctorSubdivisionOracle d M k hJ s h 1 R
        (zf v.1) (mf v.1) (sf v.1) (T / (k : ℝ)) 0 0 v.2)).1.1)) with hS
  have hSp : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff hSmeas.aemeasurable).mpr inferInstance
  have hS0p : IsProbabilityMeasure (Q.map e) := (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).mpr inferInstance
  have hP₀p : IsProbabilityMeasure (P₀.map e) := (Measure.isProbabilityMeasure_map_iff hem.aemeasurable).mpr inferInstance
  obtain ⟨hac, hint, hlog, -⟩ := hT7
  have hD2 : ∫⁻ x, ((Q.map e).rnDeriv S x) ^ 2 ∂S ≤ ENNReal.ofReal (Real.exp (εs ^ 2)) :=
    lintegral_rnDeriv_sq_le_of_log_le (Q.map e) S hint hlog
  have hkl0 : klDiv (P₀.map e) (Q.map e) ≤ ENNReal.ofReal (1 / 4) * A :=
    (klDiv_map_le P₀ Q hem).trans hbase
  have hfin : ENNReal.ofReal (1 / 4) * A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAtop
  have hne : klDiv (P₀.map e) (Q.map e) ≠ ∞ := ne_top_of_le_ne_top hfin hkl0
  have hκ : (klDiv (P₀.map e) (Q.map e)).toReal ≤ 1 / 4 * A.toReal := by
    have := ENNReal.toReal_mono hfin hkl0
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at this
  have hchain := SqrtDiffusion.Algorithm.V3KL.klDiv_le_two_mul_add_of_rnSquare_le (P₀.map e) (Q.map e) S
    (1 / 4 * A.toReal) (εs ^ 2) hne hκ hac hD2
  -- transport to the physical endpoint
  set Pend := exactEndpointLaw s h 1 zf prior hD hmom one_pos hh hab (Measure.dirac ()) with hPend
  set S' := ((Measure.dirac ()).prod (subdivisionSeedLaw d M k)).map (fun v =>
      (v.1, retardedReturn hJ s h 1 (zf v.1) (mf v.1) (sf v.1)
        (run score (correctorSubdivisionOracle d M k hJ s h 1 R
          (zf v.1) (mf v.1) (sf v.1) (T / (k : ℝ)) 0 0 v.2)).1.1)) with hS'
  let G : Unit → EuclideanSpace ℝ (Fin d) := fun ℓ =>
    correctorGuide hJ s h 1 (zf ℓ) (mf ℓ) (sf ℓ) (s + h)
  have hG : Measurable G := measurable_correctorGuide hJ s h 1 measurable_const measurable_const measurable_const
    measurable_const
  have hc : Real.exp (-1 * h) ≠ 0 := (Real.exp_pos _).ne'
  let Ξ := affineReturnEquiv G hG (Real.exp (-1 * h)) hc
  have hΦT := measurableEmbedding_constPair (H := Unit) (E := EuclideanSpace ℝ (Fin d)) T
  have hΦTm : Measurable (fun q : Unit × EuclideanSpace ℝ (Fin d) => ((q.1, T), q.2)) := hΦT.measurable
  have hout : Measurable (fun v : Unit × (Fin k → Seed d M) => (run score (correctorSubdivisionOracle d M k
      hJ s h 1 R (zf v.1) (mf v.1) (sf v.1) (T / (k : ℝ)) 0 0 v.2)).1.1) := measurable_snd.comp hSmeas
  have hf2 : Measurable (fun v : Unit × (Fin k → Seed d M) =>
      (v.1, retardedReturn hJ s h 1 (zf v.1) (mf v.1) (sf v.1)
        (run score (correctorSubdivisionOracle d M k hJ s h 1 R
          (zf v.1) (mf v.1) (sf v.1) (T / (k : ℝ)) 0 0 v.2)).1.1)) :=
    measurable_fst.prodMk ((hG.comp measurable_fst).add (hout.const_smul (Real.exp (-1 * h))))
  have hS'eq : S.map Ξ = S'.map (fun q : Unit × EuclideanSpace ℝ (Fin d) => ((q.1, T), q.2)) := by
    rw [hS, hS', Measure.map_map Ξ.measurable hSmeas, Measure.map_map hΦTm hf2]
    rfl
  have hE2 : (P₀.map e).map Ξ = Pend.map (fun q : Unit × EuclideanSpace ℝ (Fin d) => ((q.1, T), q.2)) := by
    have hΘ := measurable_physicalToBaseline hJ s h 1 zf mf sf one_pos hh measurable_const measurable_const
      measurable_const
    have hΦm := measurable_exactPhysicalCoordinates s h 1 zf prior hD hmom one_pos measurable_const hab
    have hEnd : Measurable (fun p : Unit × VectorPath 0 h (Fin d) =>
        (p.1, exactPhysicalPath s h 1 prior hD hmom one_pos hab (zf p.1) p.2 ⟨h, hh, le_rfl⟩)) :=
      measurable_fst.prodMk (((ContinuousMap.measurable_eval (⟨h, hh, le_rfl⟩ : Icc (0 : ℝ) h)).comp
        (measurable_exactPhysicalPath_comp s h 1 prior hD hmom one_pos hab (measurable_const.comp measurable_fst)
          measurable_snd)))
    rw [hP₀, exactBaselineLaw, exactPhysicalLaw, Measure.map_map hΘ hΦm,
      Measure.map_map hem (hΘ.comp hΦm), Measure.map_map Ξ.measurable (hem.comp (hΘ.comp hΦm)),
      hPend, exactEndpointLaw, Measure.map_map hΦTm hEnd]
    congr 1
    funext q
    refine Prod.ext rfl ?_
    exact retardedReturn_baseline_endpoint hJ s h 1 zf mf sf one_pos hh q.1
      (exactPhysicalPath s h 1 prior hD hmom one_pos hab (zf q.1) q.2)
  -- the unit label
  have hret : Measurable (fun v : Fin k → Seed d M => retardedReturn hJ s h 1 z m (Sum.inr none)
      (run score (correctorSubdivisionOracle d M k hJ s h 1 R z m (Sum.inr none)
        (T / (k : ℝ)) 0 0 v)).1.1) :=
    measurable_const.add ((hout.comp (measurable_prodMk_left (x := ()))).const_smul (Real.exp (-1 * h)))
  have hPendK : Pend = (Diffusion.reverseTransitionKernel prior hD hmom (zero_le_one : (0:ℝ) ≤ 1) hab z).map
      (fun x => ((), x)) :=
    exactEndpointLaw_dirac s h 1 prior hD hmom one_pos hh hab z
  have hS'K : S' = ((subdivisionSeedLaw d M k).map (fun v : Fin k → Seed d M =>
      retardedReturn hJ s h 1 z m (Sum.inr none)
        (run score (correctorSubdivisionOracle d M k hJ s h 1 R z m (Sum.inr none)
          (T / (k : ℝ)) 0 0 v)).1.1)).map (fun x => ((), x)) := by
    rw [hS', Measure.dirac_prod, Measure.map_map hf2 (measurable_prodMk_left (x := ())),
      Measure.map_map (measurable_prodMk_left (x := ())) hret]
    rfl
  have hKp : IsProbabilityMeasure ((subdivisionSeedLaw d M k).map (fun v : Fin k → Seed d M =>
      retardedReturn hJ s h 1 z m (Sum.inr none)
        (run score (correctorSubdivisionOracle d M k hJ s h 1 R z m (Sum.inr none)
          (T / (k : ℝ)) 0 0 v)).1.1)) := (Measure.isProbabilityMeasure_map_iff hret.aemeasurable).mpr inferInstance
  have hPendp : IsProbabilityMeasure Pend := by rw [hPend]; infer_instance
  have hS'p : IsProbabilityMeasure S' := (Measure.isProbabilityMeasure_map_iff hf2.aemeasurable).mpr inferInstance
  have htrans : klDiv (Diffusion.reverseTransitionKernel prior hD hmom (zero_le_one : (0:ℝ) ≤ 1) hab z)
      ((subdivisionSeedLaw d M k).map (fun v : Fin k → Seed d M =>
        retardedReturn hJ s h 1 z m (Sum.inr none)
          (run score (correctorSubdivisionOracle d M k hJ s h 1 R z m (Sum.inr none)
            (T / (k : ℝ)) 0 0 v)).1.1)) ≤ klDiv (P₀.map e) S := by
    calc _ ≤ klDiv ((Diffusion.reverseTransitionKernel prior hD hmom (zero_le_one : (0:ℝ) ≤ 1) hab z).map
            (fun x => ((), x)))
          (((subdivisionSeedLaw d M k).map (fun v : Fin k → Seed d M =>
            retardedReturn hJ s h 1 z m (Sum.inr none)
              (run score (correctorSubdivisionOracle d M k hJ s h 1 R z m (Sum.inr none)
                (T / (k : ℝ)) 0 0 v)).1.1)).map (fun x => ((), x))) :=
          klDiv_le_map_of_leftInverse (measurable_prodMk_left (x := ())) measurable_snd (fun _ => rfl) _ _
      _ = klDiv Pend S' := by rw [hPendK, hS'K]
      _ ≤ klDiv (Pend.map (fun q : Unit × EuclideanSpace ℝ (Fin d) => ((q.1, T), q.2)))
            (S'.map (fun q : Unit × EuclideanSpace ℝ (Fin d) => ((q.1, T), q.2))) :=
          klDiv_le_map_of_leftInverse hΦTm
            (g := fun q : (Unit × ℝ) × EuclideanSpace ℝ (Fin d) => (q.1.1, q.2))
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (fun _ => rfl) _ _
      _ = klDiv ((P₀.map e).map Ξ) (S.map Ξ) := by rw [hE2, hS'eq]
      _ ≤ klDiv (P₀.map e) S := klDiv_map_le _ _ Ξ.measurable
  refine htrans.trans (hchain.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  congr 1
  rw [show 2 * (1 / 4 * A.toReal) = 1 / 2 * A.toReal by ring, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_toReal hAtop]

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
