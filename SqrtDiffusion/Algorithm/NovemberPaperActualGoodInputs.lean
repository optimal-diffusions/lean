import SqrtDiffusion.Algorithm.NovemberPaperSelectedReady
import SqrtDiffusion.Algorithm.NovemberGridExpectedBad
import SqrtDiffusion.Algorithm.NovemberGridRecordedPredictorTape
import SqrtDiffusion.Algorithm.NovemberGridBackwardCharging
import SqrtDiffusion.Predictor.NovemberSelectedPredictorSource

/-! The exact good set already charged in the history bound supplies the
analytic start and the actual paid predictor data needed by the executed
row, with no change in the cached oracle or random tape. -/
open MeasureTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

variable {N J d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local instance actualGoodInputsDecidableAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

set_option maxHeartbeats 1400000 in
theorem paper_retained_predictor_good_inputs
    (prior : Measure V) [IsProbabilityMeasure prior] {Dprior a b η ca σh : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hmom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hab : a < b) (hN : 0 < N) (k : Addr N J) (hallowed : Allowed N J k.1.val k.2.val)
    {γ L₁ D f κ amp bLog Csp cPic : ℝ}
    (P : SelectedMargins.PaperSchedule f (160*κ) (1/32) (32*κ) amp bLog Csp)
    (hγ : 0 < γ) (hγs : γ ≤ 1/16) (hD : 1 ≤ D)
    (hf1 : 1 ≤ f) (hκ : 1 ≤ κ) (ha : 0 ≤ amp) (haf : amp ≤ 1/360)
    (hL₁ : 1 ≤ L₁) (hsp : 0 < Csp) (hℓ : 1 ≤ Csp*L₁)
    (hlog : Real.log (2+D) ≤ bLog*(Csp*L₁))
    (hCP : bLog*Csp+2*SelectedMargins.picardSlackCoeff (1/32) amp ≤ cPic)
    {m Jp r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m) (score : ℝ → V → V)
    (x : V × (Fin (fullHorizonPaidCount m Jp) → V)) :
    let hf := (b-a)/(N:ℝ)
    let h := gridPhysicalStep (N := N) a b k.2
    let hh := gridPhysicalStep_pos hN hab k.2
    let clock := uniformClock a b k.1
    let lev := 4*σh/h
    let ell := Csp*L₁
    let τ := min h (1/(P.amp*ell*D))
    let e := fun j : Level J => Real.sqrt (η*(4*σh/step hf j.val))
    let R := candidateRetainedSet (N := N) (J := J) prior a b D κ f σh γ
      (P.amp*ell) ell (Nat.ceil (cPic*L₁))
    let G := gridPredictorTapeGood (Jp := Jp) prior a b η ca hm hr
      (Function.uncurry (Oracle.normalizedField score))
      (fun _ j => e j/1024) (fun _ j => e j/256) (fun _ j => ENNReal.ofReal ((e j/256)^2))
    let PG := fun s j => if Allowed N J s.val j.val then G s j else univ
    let data := paperPaidRowData (a := a) (b := b) η ca (Jp := Jp) hm hr score k
    1 ≤ lev → lev ≤ 2*D → L₁*h*lev = P.step → L₁*h*Real.sqrt D ≤ P.step →
    x ∈ retainedPredictorGood R PG k.1 k.2 →
    admissible k.1 k.2 ∧
    PicardStartingCaps prior clock x.1 (1/32) (32*κ*D) (f*lev) (160*κ*D) ∧
    ExactFlowP2 prior (s := clock) hDprior hmom hh x.1 γ τ
      (amp*Real.sqrt lev) (SelectedMargins.velCoeff f (160*κ)*lev) ∧
    (∀ n : ℕ, ContDiffOn ℝ n
      (exactCenteredDisplacement prior (s := clock) hDprior hmom hh.le x.1) (Icc 0 h)) ∧
    x ∉ data.badRun prior (Real.sqrt (η*lev)/1024) (Real.sqrt (η*lev)/256)
       (ENNReal.ofReal ((Real.sqrt (η*lev)/256)^2)) (fullHorizonPaidCount m Jp) := by
  intro hf h hh clock lev ell τ e R G PG data hl hld hstep hsqrt hx
  have hlen : h = step hf k.2.val := BackwardCharging.physicalLength_eq_step hf k.2
  have hR : x.1 ∈ R k.1 k.2 := hx.1.1
  have hGate : x ∈ G k.1 k.2 := by
    have H : x ∈ PG k.1 k.2 := hx.2
    simpa only [PG,ite_eq_left hallowed] using H
  have hR' : x.1 ∈ picardRetainedStart prior
      (picardSourceStartingSet prior clock (κ*D) (f*lev))
      clock h γ τ (P.amp*ell) ell (Nat.ceil (cPic*L₁)+1) := by
    simpa only [R,candidateRetainedSet,ite_eq_left hallowed,candidateSourceSet,clock,lev,τ,hf,← hlen] using hR
  obtain ⟨hp1,hp2,hsmooth⟩ := retainedSourceStart_predictor_inputs prior hDprior hmom x.1 P
    hh hγ hγs hl hld hD hf1 hκ ha haf hL₁ hsp hℓ hstep hsqrt hlog hCP hR'
  refine ⟨(BackwardCharging.admissible_iff_allowed _ _).mpr hallowed,hp1,hp2,hsmooth,?_⟩
  simpa only [G,gridPredictorTapeGood,mem_compl_iff,data,paperPaidRowData,learnedTapeData,
    Function.uncurry_apply_pair,clock,hf,e,lev,← hlen] using hGate

end SqrtDiffusion.NovemberGridPadding.SinglePath
