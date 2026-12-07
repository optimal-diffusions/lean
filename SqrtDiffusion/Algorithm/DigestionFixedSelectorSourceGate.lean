import SqrtDiffusion.Algorithm.DigestionFixedSelectorHistory
import SqrtDiffusion.Algorithm.NovemberGridGaussianSourceGate

/-! Exact actual selected-start gate for the revised fixed-precision bank.
The pointwise local aux coefficient only proves the sandwich at the current
site; the complete original path uses the actual fixed selector throughout. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- At a live site the actual Gaussian-selector rounds fail the source
starting gate only on the P1 exception or the nominal covariance-probe
failure. Each is booked only once, after summing all realized levels. -/
theorem analyticPanel_fixedSelector_sourceGate_exception
    {N J m : ℕ} {V A : Type} [MeasurableSpace V] [MeasurableSpace A]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b δ tail K prec σh : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (hδ : 0 < δ) (hb : b ≤ -Real.log δ/2) (habStrict : a < b) (hσ : 0 < σh)
    (hK : 1 ≤ K)
    (hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+tail ≤ K)
    (oracle : ℝ × E → E) (hOracle : Measurable oracle)
    (ν : Measure V) [IsProbabilityMeasure ν]
    (predict : (State N E × Level J) × V → A) (hPredict : Measurable predict)
    (pad : Draw J A) (n : ℕ) (s : Site N) (hs : s.val < N)
    (F : Level J → ℝ) (hF0 : 32*K ≤ F 0)
    (hF : ∀ j : Level J, 0 < j.val → 4*σh/step ((b-a)/(N:ℝ)) j.val ≤ F j) :
    let hf := (b-a)/(N:ℝ)
    let clock := uniformClock a b s
    let μ := probeLaw (ι := ι) m
    let S := fixedSelector (N := N) (J := J) (q := m) (uniformClock a b) hf prec σh oracle
    let draw := seededRound S predict
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let Vj (j : Level J) := ((rawVisitLaw draw pad P T n s).restrict
      {v : E × ((Fin m → E) × V) | (draw ((s,v.1),v.2)).1 = j}).map (fun v => (v.1,v.2.2))
    let bad (j : Level J) := (picardSourceStartingSet prior clock K (F j))ᶜ
    (∑ j, Vj j (bad j ×ˢ univ)) ≤ ENNReal.ofReal (Real.exp (-tail))+
      ((Channel.outputLaw prior clock).prod μ)
        (fixedBankBad (J := J) (q := m) prior a b prec σh oracle s) := by
  dsimp only
  let hf := (b-a)/(N:ℝ)
  have hhf : 0 < hf := div_pos (sub_pos.mpr habStrict) (Nat.cast_pos.mpr hN)
  let clock := uniformClock a b s
  let μ := probeLaw (ι := ι) m
  let S := fixedSelector (N := N) (J := J) (q := m) (uniformClock a b) hf prec σh oracle
  have hS : Measurable S := measurable_fixedSelector (uniformClock a b) hhf prec σh oracle hOracle
  let draw := seededRound S predict
  let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let P := analyticPanelGridLaw prior hC hm heta hab N
  let Vj (j : Level J) := ((rawVisitLaw draw pad P T n s).restrict
    {v : E × ((Fin m → E) × V) | (draw ((s,v.1),v.2)).1 = j}).map (fun v => (v.1,v.2.2))
  let bad (j : Level J) := (picardSourceStartingSet prior clock K (F j))ᶜ
  let Q := Channel.outputLaw prior clock
  let U₁ : Set E := {z | ¬ Channel.posteriorThetaExponentialMoment prior clock z ≤ Real.exp K}
  let U₂ := fixedBankBad (J := J) (q := m) prior a b prec σh oracle s
  change (∑ j, Vj j (bad j ×ˢ univ)) ≤ ENNReal.ofReal (Real.exp (-tail))+(Q.prod μ) U₂
  have hNom : (∑ j, Vj j (bad j ×ˢ univ)) ≤
      (Q.prod μ) {p | p.1 ∈ bad (S ((s,p.1),p.2))} :=
    analyticPanel_sum_selected_bad_le_preSelector_nominal prior hC hm heta hab hN
      μ ν draw pad (measurable_seededRound S predict hS hPredict) S hS n s hs bad
      (fun j => (measurableSet_picardSourceStartingSet prior clock K (F j)).compl)
  have hSub : {p : E × (Fin m → E) | p.1 ∈ bad (S ((s,p.1),p.2))} ⊆
      (U₁ ×ˢ univ) ∪ U₂ := by
    rintro ⟨z,g⟩ hz
    by_cases h₁ : Channel.posteriorThetaExponentialMoment prior clock z ≤ Real.exp K
    · apply Or.inr
      by_contra h₂
      let H := step hf (capacity J s.val hs)
      have hH : 0 < H := step_pos hhf _
      have hPrec : (prec/H)*H = prec := div_mul_cancel₀ _ hH.ne'
      have hProbe : covarianceProbePass (J := J) hs hf (prec/H) σh clock oracle z g
          (Real.sqrt (frobeniusSq (channelCovarianceMatrix prior clock z))) := by
        intro hCap
        have hl := notMem_fixedBankBad_sandwich prior a b prec σh oracle s hs hCap hhf z g h₂
        dsimp only at hl ⊢
        rw [show step hf (capacity J s.val hs) = H from rfl,hPrec]
        simpa only [selector_frobeniusSq_eq_covarianceEnergy] using hl
      have hg := sourceStartingSet_selectAt_of_moment_and_probe hs prior hhf hσ hK oracle
        z g F hF0 hF h₁ hProbe
      exact hz (by
        simpa only [S,fixedSelector,dite_eq_left hs,fixedSelectAt_eq_siteScaled hs hhf] using hg)
    · exact Or.inl ⟨h₁,mem_univ g⟩
  have hP1 : Q U₁ ≤ ENNReal.ofReal (Real.exp (-tail)) := by
    have h : Q.real U₁ ≤ Real.exp (-tail) := by
      apply (measureReal_mono ?_).trans
        (Channel.posteriorThetaExponentialMoment_markov prior hδ ((uniformClock_mem hN hab s).2.trans hb) tail)
      intro z hz
      exact (Real.exp_le_exp.mpr hΘ).trans (lt_of_not_ge hz).le
    have he := ENNReal.ofReal_le_ofReal h
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  refine hNom.trans ((measure_mono hSub).trans ((measure_union_le _ _).trans ?_))
  rw [Measure.prod_prod, measure_univ, mul_one]
  exact add_le_add hP1 le_rfl


end SqrtDiffusion.Algorithm.Digestion
