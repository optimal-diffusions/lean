import DiffusionLower.Backup.IdealClippingMoment
import DiffusionLower.Backup.IdealRNSquareFinite
import DiffusionLower.Backup.RNSquareCauchy
import SqrtDiffusion.Algorithm.V3KLChain

/-! # Conditional clipping estimates for the actual ideal estimator
C3 of the reviewed contract. Every conversion is guarded by the actual
true-row exponential moment. No global error integrability is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}

def idealClippingTail (π : Measure (Euc d)) (t delta B ell : ℝ)
    (p : (Euc d × Euc d) × IdealRowSeed d) : ℝ :=
  Real.exp (2*ell*ClippingMean.tail B (idealEstimatorWeight π t delta p))-1

theorem measurable_idealClippingTail (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta B ell : ℝ) : Measurable (idealClippingTail π t delta B ell) := by
  have hm := (measurable_idealEstimatorWeight π t delta).norm
  change Measurable (fun p => Real.exp (2*ell*max 0
    (|idealEstimatorWeight π t delta p|-B))-1)
  convert ((measurable_const.mul (measurable_const.max (hm.sub measurable_const))).exp.sub measurable_const) using 1

theorem idealClippingTail_nonneg (π : Measure (Euc d)) (t delta B : ℝ) {ell : ℝ}
    (hell : 0 ≤ ell) (p : (Euc d × Euc d) × IdealRowSeed d) :
    0 ≤ idealClippingTail π t delta B ell p := by
  apply sub_nonneg.mpr
  exact Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (ClippingMean.tail_nonneg _ _))

def idealClippingError (π : Measure (Euc d)) (t delta B ell : ℝ) (y : Euc d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2*B))*∫⁻ p, ENNReal.ofReal
    (idealClippingTail π t delta B ell ((y,p.1),p.2))
    ∂(arcGaussian (idealCenter π t delta y) (reverseVariance t delta)).prod
      (idealRowSeedLaw (idealCenter π t delta y) (reverseVariance t delta))

theorem measurable_idealClippingError (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (B ell : ℝ) :
    Measurable (idealClippingError π t delta B ell) := by
  have hm := (measurable_idealClippingTail π t delta B ell).ennreal_ofReal
  have hc := measurable_idealCenter π hπ ht hd
  have hi := measurable_lintegral_idealRowSeedLaw (hc.comp measurable_fst)
    (reverseVariance t delta) hm
  have ho := measurable_lintegral_arcGaussian hc (reverseVariance t delta) hi
  have he : idealClippingError π t delta B ell = fun y =>
      ENNReal.ofReal (Real.exp (2*B))*(∫⁻ x, ∫⁻ s, ENNReal.ofReal
        (idealClippingTail π t delta B ell ((y,x),s))
        ∂idealRowSeedLaw (idealCenter π t delta y) (reverseVariance t delta)
        ∂arcGaussian (idealCenter π t delta y) (reverseVariance t delta)) := by
    funext y
    unfold idealClippingError
    have hms : Measurable (fun p : Euc d × IdealRowSeed d =>
        ENNReal.ofReal (idealClippingTail π t delta B ell ((y,p.1),p.2))) :=
      hm.comp (by fun_prop)
    exact congrArg (ENNReal.ofReal (Real.exp (2*B))*·) (lintegral_prod _ hms.aemeasurable)
  rw [he]
  exact measurable_const.mul ho

/-- Finiteness is transferred from the actual true row before applying clipping. -/
theorem idealClipping_tail_integrable (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta B ell : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hB : 0 ≤ B) (hell : 0 ≤ ell) (y : Euc d)
    (hM : idealClippingMoment π t delta ell y ≠ ∞) :
    Integrable (fun x => idealMeanExp π t delta
      (6*ell^2*reverseVariance t delta/t^2) (y,x))
      (arcGaussian (idealCenter π t delta y) (reverseVariance t delta)) ∧
    Integrable (fun p => idealClippingTail π t delta B ell ((y,p.1),p.2))
      ((arcGaussian (idealCenter π t delta y) (reverseVariance t delta)).prod
        (idealRowSeedLaw (idealCenter π t delta y) (reverseVariance t delta))) ∧
    idealClippingError π t delta B ell y ≠ ∞ := by
  let q := arcGaussian (idealCenter π t delta y) (reverseVariance t delta)
  let ρ := reverseKernel π t delta y
  let a := idealRowSeedLaw (idealCenter π t delta y) (reverseVariance t delta)
  let f := fun x => idealMeanExp π t delta (6*ell^2*reverseVariance t delta/t^2) (y,x)
  let Wtail := fun p : Euc d × IdealRowSeed d => idealClippingTail π t delta B ell ((y,p.1),p.2)
  let := reverseKernel_isMarkov π ht hd
  have hf : Measurable f := (measurable_idealMeanExp π t delta _).comp
    (measurable_const.prodMk measurable_id)
  have hsq (x : Euc d) : f x^2 = idealMeanExp π t delta
      (12*ell^2*reverseVariance t delta/t^2) (y,x) := by
    dsimp [f,idealMeanExp]
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hf2 : Integrable (fun x => f x^2) ρ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hf.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => sq_nonneg _)).mp
    simpa only [hsq,idealClippingMoment,ρ] using hM
  have hqρ : q ≪ ρ := by
    dsimp [q,ρ]
    rw [reverseKernel_eq_ideal_tilt π hπ ht hd y]
    exact absolutelyContinuous_tilted (idealPotential_exp_integrable π hπ ht hd y)
  have hqf := (integral_le_sqrt_rnSquare_mul q ρ hqρ
    (idealProposal_reverse_rnSquare_finite π hπ ht hd y).2 hf
    (fun x => (Real.exp_pos _).le) hf2).1
  have htail := idealWeight_tail_exp π (delta := delta) ht (reverseVariance_pos ht hd) hB hell
    (idealCenter π t delta y) y
  have htail' : (∫⁻ p, ENNReal.ofReal (Wtail p) ∂q.prod a) ≤
      ENNReal.ofReal (2*Real.exp (-2*ell*B))*(∫⁻ x, ENNReal.ofReal (f x) ∂q) := htail
  have hqfin : (∫⁻ x, ENNReal.ofReal (f x) ∂q) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr hqf
  have htailfin : (∫⁻ p, ENNReal.ofReal (Wtail p) ∂q.prod a) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqfin) htail'
  have htm : Measurable Wtail := (measurable_idealClippingTail π t delta B ell).comp (by fun_prop)
  have hti : Integrable Wtail (q.prod a) :=
    (lintegral_ofReal_ne_top_iff_integrable htm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => idealClippingTail_nonneg π t delta B hell _)).mp htailfin
  exact ⟨hqf,hti,ENNReal.mul_ne_top ENNReal.ofReal_ne_top htailfin⟩

/-- Both RN orientations for the literal true and clipped rows, after actual finiteness. -/
theorem idealClipping_row_rnSquare (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta B ell : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hB : 0 ≤ B) (hell : 2 ≤ ell) (y : Euc d)
    (hM : idealClippingMoment π t delta ell y ≠ ∞) :
    idealClippingError π t delta B ell y ≠ ∞ ∧
    reverseKernel π t delta y ≪ idealClippedKernel π t delta B y ∧
    idealClippedKernel π t delta B y ≪ reverseKernel π t delta y ∧
    Integrable (fun x => ((reverseKernel π t delta y).rnDeriv
      (idealClippedKernel π t delta B y) x).toReal^2) (idealClippedKernel π t delta B y) ∧
    Integrable (fun x => ((idealClippedKernel π t delta B y).rnDeriv
      (reverseKernel π t delta y) x).toReal^2) (reverseKernel π t delta y) ∧
    rnSquare (reverseKernel π t delta y) (idealClippedKernel π t delta B y) ≤
      ENNReal.ofReal (1+(idealClippingError π t delta B ell y).toReal) ∧
    rnSquare (idealClippedKernel π t delta B y) (reverseKernel π t delta y) ≤
      ENNReal.ofReal (1+(idealClippingError π t delta B ell y).toReal) := by
  let q := arcGaussian (idealCenter π t delta y) (reverseVariance t delta)
  let a := idealRowSeedLaw (idealCenter π t delta y) (reverseVariance t delta)
  let W := fun p : Euc d × IdealRowSeed d => idealEstimatorWeight π t delta ((y,p.1),p.2)
  let F := fun p : Euc d × IdealRowSeed d => idealClippingTail π t delta B ell ((y,p.1),p.2)
  have hW : Measurable W := (measurable_idealEstimatorWeight π t delta).comp (by fun_prop)
  have hi (x : Euc d) : Integrable (fun s => W (x,s)) a :=
    idealWeight_aux_integrable π ht y x (idealCenter π t delta y) (reverseVariance t delta)
  obtain ⟨_hqf,hFi,hEfin⟩ := idealClipping_tail_integrable π hπ ht hd hB (by linarith) y hM
  have hF0 (p : Euc d × IdealRowSeed d) : 0 ≤ F p :=
    idealClippingTail_nonneg π t delta B (by linarith) _
  have hErr : (idealClippingError π t delta B ell y).toReal =
      Real.exp (2*B)*(∫ p, F p ∂q.prod a) := by
    change (ENNReal.ofReal (Real.exp (2*B))*(∫⁻ p, ENNReal.ofReal (F p) ∂q.prod a)).toReal = _
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0) hFi.aestronglyMeasurable]
  have hb := ClippingMean.clipped_estimator_rnSquare q a hW hB hell hi hFi
  obtain ⟨_hgm,_hhm,_hbd,_hE,_hg,_hh,_hp,_hq,hac,hacR,hif,hir,hRN,hRNR⟩ := hb
  have hg : q.tilted (ClippingMean.rawMean a W)=reverseKernel π t delta y :=
    idealRawPotential_tilt π hπ ht hd y
  have hh : q.tilted (ClippingMean.clippedMean a W B)=idealClippedKernel π t delta B y :=
    (idealClippedKernel_apply π hπ ht hd B y).symm
  rw [hg,hh] at hac hacR hif hir hRN hRNR
  refine ⟨hEfin,hac,hacR,hif,hir,?_,?_⟩
  · simpa only [hErr,F,idealClippingTail,W] using hRN
  · simpa only [hErr,F,idealClippingTail,W] using hRNR

end DiffusionLower.Backup
