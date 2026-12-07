import SqrtDiffusion.Algorithm.DigestionNativeClippedWeak
import SqrtDiffusion.Algorithm.NovemberGridActualReverseComparison
import SqrtDiffusion.Corrector.NovemberComputedReference

/-! The native paid row against the original physical reverse diffusion.
The historical mesh is used only to establish true guide geometry; the
paid endpoint is the revised masked predictor and single E.2 coin. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion
variable {d r : ℕ} {L : Type} [MeasurableSpace L]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem oneCoin_radius_controls_clipping {η h R ell : ℝ} {n : ℕ}
    (hη : 0 < η) (hh : 0 ≤ h) (hℓ : 2 ≤ ell) (hn : 2*ell ≤ (n:ℝ))
    (hbudget : R^2*h/η*((n:ℝ)+1) ≤ 1/128) :
    h*R^2/(2*η) ≤ boundedLossEnergyThreshold ((2:ℝ)^(-ell)/1000) := by
  let eps := (2:ℝ)^(-ell)
  have he : 0 < eps := Real.rpow_pos_of_pos (by norm_num) _
  have hq0 : 0 ≤ R^2*h/η := by positivity
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlog2' : Real.log (2:ℝ) ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hlog1000 : Real.log (1000:ℝ) ≤ 10 := by
    calc
      _ ≤ Real.log ((2:ℝ)^(10:ℝ)) :=
        Real.log_le_log (by norm_num) (by rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num)
      _ = 10 * Real.log 2 := Real.log_rpow (by norm_num) _
      _ ≤ _ := by linarith
  have hlogE : Real.log (1/(eps/1000)) = Real.log 1000+ell*Real.log 2 := by
    rw [show 1/(eps/1000) = 1000/eps by field_simp [he.ne']]
    rw [Real.log_div (by norm_num : (1000:ℝ) ≠ 0) he.ne']
    dsimp [eps]
    rw [Real.log_rpow (by norm_num)]
    ring
  unfold boundedLossEnergyThreshold
  change h*R^2/(2*η) ≤ (1+2*Real.log (1/(eps/1000)))⁻¹
  have hD : 0 < 1+2*Real.log (1/(eps/1000)) := by
    rw [hlogE]
    have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1000)
    have h' : 0 ≤ ell*Real.log 2 := mul_nonneg (by linarith) hlog2.le
    linarith
  rw [← one_div]
  apply (le_div_iff₀ hD).2
  have hL := mul_le_mul_of_nonneg_left hlog2' (show 0 ≤ ell by linarith)
  have hDle : 1+2*Real.log (1/(eps/1000)) ≤ 256*((n:ℝ)+1) := by
    rw [hlogE]
    linarith only [hL,hlog1000,hn,hℓ]
  calc
    _ = (R^2*h/η/2)*(1+2*Real.log (1/(eps/1000))) := by ring
    _ ≤ (R^2*h/η/2)*(256*((n:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hDle (by positivity)
    _ = 128*(R^2*h/η*((n:ℝ)+1)) := by ring
    _ ≤ 1 := by linarith only [hbudget]

set_option maxHeartbeats 1000000 in
/-- Actual reverse conditional row against the actual native paid row.
The true reverse law, score-bound clock, and affine Gaussian reference are
all constructed, not supplied as equality hypotheses. Only the good
label’s Gaussian overflow and source score-energy estimates are inputs. -/
theorem ReadyVisit.nativeReverseRow_hellinger
    (x : ReadyVisit d r L) (l : L) (n : ℕ) (ell : ℝ)
    (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    {C η R h b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal C)
    (hη : 0 < η) (hη1 : η ≤ 1) (hh : 0 < h) (hR : 0 ≤ R)
    (hb : x.s l+h ≤ b) (hℓ : 2 ≤ ell) (hn : 2*ell ≤ (n:ℝ))
    (hzero : x.mesh.time 0 = 0) (hstep : ∀ i,x.mesh.time i < x.mesh.time (i+1))
    (hN : 0 < x.cells) (hhN : h ≤ x.mesh.time x.cells)
    (hbudget : R^2*h/η*((n:ℝ)+1) ≤ 1/128)
    {M : ℝ} (hM : 0 ≤ M)
    (hmse : rowScore (panelTrAll prior hC hm hη.le b)
      (posteriorScoreError prior (Oracle.normalizedField score)) (x.s l) (x.s l+h)
      (x.z l) ≤ ENNReal.ofReal M)
    (hInt :
      let force := x.force score η l
      let path := computedGuidePath x.mesh x.weights (x.z l) (x.cache l) (x.node score l)
        hzero hstep x.mweight hN hη.le hη1 hh.le hhN
      let G := ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
        (affineReference hh.le hη.le path)
      Integrable (exactClippingOverflow η R (fun u y => force u-η • y)
        (scoreResidual η force (fun u y => Channel.posteriorMean prior (x.s l+u) y))) G) :
    let force := x.force score η l
    let path := computedGuidePath x.mesh x.weights (x.z l) (x.cache l) (x.node score l)
      hzero hstep x.mweight hN hη.le hη1 hh.le hhN
    let G := ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
      (affineReference hh.le hη.le path)
    let : IsMarkovKernel (x.paidKernel n score η R h hh.le) :=
      x.paidKernel_isMarkov n score hs η R h hh.le
    squaredHellinger (reverseTransitionKernel (a := x.s l) (b := x.s l+h)
      prior hC hm hη.le (le_add_of_nonneg_right hh.le) (x.z l))
      (x.paidKernel n score η R h hh.le l) ≤
      90*Real.exp 1*(∫ v,exactClippingOverflow η R (fun u y => force u-η • y)
        (scoreResidual η force (fun u y => Channel.posteriorMean prior (x.s l+u) y)) v ∂G) +
        4*((1+η)^2*M/η)+4*(2:ℝ)^(-ell) := by
  intro force path G hK
  let eps := (2:ℝ)^(-ell)
  have he : 0 < eps := Real.rpow_pos_of_pos (by norm_num) _
  have he1 : eps < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hF := computedGuideForce_measurable x.mesh x.weights (x.z l) (x.cache l)
    (x.node score l) x.mweight x.cells η
  have hFI : Measurable (fun t : Icc 0 h => force t) := hF.comp measurable_subtype_coe
  have hFb := computedGuideForce_bounded x.mesh x.weights (x.z l) (x.cache l)
    (x.node score l) x.mweight x.cells η h
  have hbLoc : IsLocallyBoundedDrift h (fun u y => force u-η • y) := by
    have hl := locallyBounded_add_bounded_time (h := h) force (fun _ y => -(η • y))
      ((continuous_snd.const_smul η).neg) hFb
    simpa only [sub_eq_add_neg,add_comm] using hl
  have hG := computedGuideReference_weak x.mesh x.weights (x.z l) (x.cache l)
    (x.node score l) hzero hstep x.mweight hN hη.le hη1 hh.le hhN
  dsimp only at hG
  let Q := x.clippedWeakRow l n score hs η R h ell hη hη1 hR hh hℓ hn
    hzero hstep hN hhN hbudget
  exact actualReverseRow_physicalHellinger prior hC hm hη hh.le hb hR (x.z l)
    force hFI hbLoc (Oracle.normalizedField score) (Oracle.measurable_normalizedField hs)
    hG Q.solution hM hmse (ε := eps) (by positivity) (by linarith)
    (oneCoin_radius_controls_clipping hη hh.le hℓ hn hbudget) hInt _ Q.error

end SqrtDiffusion.Algorithm.Digestion
