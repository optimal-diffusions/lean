import SqrtDiffusion.Algorithm.DigestionNativeCandidateReady
import SqrtDiffusion.Algorithm.DigestionProofGridOverlay
import SqrtDiffusion.Algorithm.DigestionAdmissibleGood
import SqrtDiffusion.Algorithm.NovemberPaperCommonLocalMargins

/-! One exact good predicate is shared by the selected bad-history proof
and the native Hellinger proof. The all-address readiness theorem pays the
geometry by the literal grid, not an auxiliary sampler. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Posterior SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

variable {d N J : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local instance nativeAllAddressAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by unfold Allowed; infer_instance

/-- The good set before the (zero-cost) admissibility guard, exactly as
used by the fixed-selector bad-count ledger. -/
def ProgramConfig.nativeCarriedGood (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (D κ f γ p ell : ℝ) (KPic : ℕ)
    (s : Site N) (j : Level J) : Set (VisitLabels d) :=
  let e := fun (_ : Site N) (j : Level J) => Real.sqrt (c.eta*(4*c.sigma/c.stepAt N j))
  retainedPredictorGood (candidateRetainedSet prior c.a c.b D κ f c.sigma γ p ell KPic)
    (fun i j' => if Allowed N J i.val j'.val then
      c.predictorCoherentGood hm hr prior score (fun i j => e i j/1024)
        (fun i j => e i j/256) (fun i j => ENNReal.ofReal ((e i j/256)^2)) i j'
      else univ) s j

theorem ProgramConfig.nativeCarriedGood_mem (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (D κ f γ p ell : ℝ) (KPic : ℕ)
    (s : Site N) (j : Level J) (l : VisitLabels d) :
    let e := fun (_ : Site N) (j : Level J) => Real.sqrt (c.eta*(4*c.sigma/c.stepAt N j))
    l ∈ closeGoodAdmissible (c.nativeCarriedGood hm hr prior score D κ f γ p ell KPic) s j →
    Allowed N J s.val j.val ∧
      l.1 ∈ candidateRetainedSet prior c.a c.b D κ f c.sigma γ p ell KPic s j ∧
      l ∈ c.predictorCoherentGood hm hr prior score (fun i j => e i j/1024)
        (fun i j => e i j/256) (fun i j => ENNReal.ofReal ((e i j/256)^2)) s j := by
  intro e h
  obtain ⟨had,hRaw⟩ := mem_closeGoodAdmissible h
  have ht : Allowed N J s.val j.val := ⟨Nat.le_of_lt_succ j.isLt,had⟩
  exact ⟨ht,hRaw.1.1,by
    simpa only [ProgramConfig.nativeCarriedGood,retainedPredictorGood,mem_inter_iff,
      ite_eq_left ht] using hRaw.2⟩

theorem ProgramConfig.nativeCarriedGood_measurable (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (D κ f γ p ell : ℝ) (KPic : ℕ)
    (hR : ∀ (s : Site N) (j : Level J),
      MeasurableSet (candidateRetainedSet prior c.a c.b D κ f c.sigma γ p ell KPic s j))
    (s : Site N) (j : Level J) :
    MeasurableSet (c.nativeCarriedGood hm hr prior score D κ f γ p ell KPic s j) := by
  unfold ProgramConfig.nativeCarriedGood
  apply measurableSet_retainedPredictorGood _ hR
  intro i j'
  split
  · exact c.predictorCoherentGood_measurable hm hr prior score hs _ _ _ i j'
  · exact MeasurableSet.univ

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 1024 in
theorem Parameters.nativeCarriedGood_ready (p : Parameters) (d : ℕ) (g : p.GridSetup d)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hScore : Measurable (Function.uncurry score))
    {Dprior conf L₀ bLog Csp cPic kj kr kt r₀ rL : ℝ}
    (hC : 0 ≤ Dprior)
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1) (hca : 0 ≤ p.Ca⁻¹)
    (hEll : 2 ≤ p.ell d)
    (P : SelectedMargins.PaperSchedule (32*(16+1)) (160*(16+1)) (1/32) (32*(16+1))
      (1/512) bLog Csp)
    (hL₁ : 2 ≤ conf*L₀)
    (hlog : Real.log (2+4*(p.config d).D) ≤ bLog*(Csp*(conf*L₀)))
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*(32*(16+1))+22) ≤ Csp)
    (hCP : bLog*Csp+2*SelectedMargins.picardSlackCoeff (1/32) (1/512) ≤ cPic)
    (hStep : (conf*L₀)*(4*(p.config d).sigma) = P.step)
    (hCh : P.step ≤ 1/2)
    (M : PaperCommonLocalMargins p.Ca⁻¹ (1/512) 1 P.step kt r₀ rL p.Cclip)
    (htiny : 16*p.Cclip^2*(p.config d).sigma*(p.ell d) ≤ 1/128)
    (hm : 0 < (p.config d).m) (hJ : 0 < (p.config d).Jp) (hr0 : 0 < (p.config d).r)
    (hr : 2*(p.config d).r^2 ≤ (p.config d).m)
    (hStencil : 8*((p.config d).r:ℝ)^2 ≤ (1/16)*((p.config d).m:ℝ))
    (hkj : 0 ≤ kj) (hjCut : (1/2:ℝ)^(p.config d).Jp ≤ kj*p.eta*Real.sqrt p.eta)
    (hrCut : (1/2:ℝ)^(p.config d).r ≤ kr*Real.sqrt p.eta)
    (hkjSmall : (1/512:ℝ)*kj/(1/16) ≤ 1/512) (hkrSmall : (1/512:ℝ)*kr ≤ 1/256) :
    let c := p.config d
    let N := p.gridCount d
    let J := p.scaleCount d
    let L₁ := conf*L₀
    let ell := Csp*L₁
    let KPic := Nat.ceil (cPic*L₁)
    let good := closeGoodAdmissible (c.nativeCarriedGood (N:=N) (J:=J) hm hr prior score
      (4*c.D) (16+1) (32*(16+1)) (1/16) (P.amp*ell) ell KPic)
    ∀ (k : Addr N J) (l : VisitLabels d), k.1.val < N → l ∈ good k.1 k.2 →
      admissible k.1 k.2 ∧
      let h := c.stepAt N k.2
      let hhp := (c.stepAt_pos g.time g.count k.2).le
      let t := uniformClock c.a c.b k.1
      let Q := (c.readyAt (d := d) hm hr k).paidKernel c.order score c.eta (c.localRadius h) h hhp
      let : IsMarkovKernel Q := (c.readyAt hm hr k).paidKernel_isMarkov c.order score hScore
        c.eta (c.localRadius h) h hhp
      ∀ v : ℝ, 0 ≤ v →
        rowScore (panelTrAll prior hC hMom hη.le c.b)
          (posteriorScoreError prior (Oracle.normalizedField score)) t (t+h) l.1 ≤ ENNReal.ofReal v →
        squaredHellinger (reverseTransitionKernel (a := t) (b := t+h)
          prior hC hMom hη.le (le_add_of_nonneg_right hhp) l.1) (Q l) ≤
          (90*Real.exp 1*(4*c.Cclip^2*c.sigma*(16:ℝ)^(-(2+L₁)))+4*(2:ℝ)^(-c.ell))+
            (4*(1+c.eta)^2/c.eta)*v := by
  intro c N J L₁ ell KPic good k l _ hl
  obtain ⟨ha,hRet,hGood⟩ := c.nativeCarriedGood_mem hm hr prior score _ _ _ _ _ _ _ k.1 k.2 l hl
  refine ⟨ha.2,?_⟩
  obtain ⟨_,hL,hLD,hStep₁,hStepD,hStepη⟩ := p.proof_grid_overlay d g
    (show 0 ≤ L₁ by linarith only [hL₁]) k.2
  have hD : 1 ≤ 4*c.D := by linarith only [g.dimension]
  exact c.nativeCandidate_hellinger g.time g.count hm hJ hr0 hr prior score hScore
    (κ := 16+1) (f := 32*(16+1)) (γ := 1/16) (amp := 1/512) (kbar := 32*(16+1))
    (kt := kt) (r₀ := r₀) (rL := rL)
    hC hMom hη hη1 hca g.step hEll M.clip_pos htiny
    hD (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hL₁ hlog (by norm_num) hsp hCP P hStencil hkj hjCut hrCut hkjSmall hkrSmall M.kt_one M.r0_nonneg
    k.1 k.2 ha l hL hLD (hStep₁.trans hStep) (hStepD.trans hStep.le) (hStepη.trans hStep.le)
    hCh M.tube M.radialSquare M.forwardTime M.spatial M.quad M.radiusTail M.radiusCut
    (by simpa only [velocityCapAtConfidence,add_comm,add_left_comm,add_assoc] using M.radiusAnchor)
    M.physicalTilt M.short M.generalClip hRet hGood

end SqrtDiffusion.Algorithm.Digestion
