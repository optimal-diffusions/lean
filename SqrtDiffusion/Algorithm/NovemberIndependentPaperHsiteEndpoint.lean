import SqrtDiffusion.Algorithm.NovemberIndependentPaperHsiteMargins
import SqrtDiffusion.Algorithm.NovemberPaperProbeActualCapacity

/-! The physical `hsite` input at the exact executed clocks and literal
rounded paper counts.  No bad-event, probability-budget, or path-law
comparison appears among the assumptions.  The remaining inequalities are
deterministic tuning conditions on the stated source/predictor parameters. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local instance independentHsiteEndpointAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

set_option maxHeartbeats 3500000 in
/-- Source-measurable good set for the exact executable theorem; its raw
bad-site bound holds for *every* number of visits, not only up to N_grid. -/
theorem paperExecuted_hsite_from_physical_score
    {I Cq CPic CJ Cr Cm Csp c cs amp γ ca cj cr floor rate : ℝ}
    (hI : 0 ≤ I) (hQ : 1 ≤ Cq) (hPic : 0 ≤ CPic) (hCJp : 0 ≤ CJ) (hCr : 0 ≤ Cr) (hCm : 0 ≤ Cm)
    (hsp1 : 1 ≤ Csp) (hc : 0 < c) (hcs : 0 < cs) (hcs2 : cs ≤ 2)
    (ha : 0 ≤ amp) (haf : amp ≤ 1/360) (hγ : 0 < γ) (hγs : γ ≤ 1/16)
    (hca : 0 < ca) (hcj : 0 ≤ cj) (hcr : 0 ≤ cr)
    (hCJ : cj*(amp+1/256) ≤ 1/256) (hCR : amp*cr ≤ 1/256)
    (hflo : 0 ≤ floor) (hrate : 0 < rate)
    (hsp : 2*((5/4)*meshCoeff (1/32)*544+22) ≤ Csp)
    (hCP : (2/Csp)*Csp+2*picardSlackCoeff (1/32) amp ≤ CPic) :
    ∃ Cstar : ℝ, 1 ≤ Cstar ∧ ∀ {C d ds η δ ξ εsc kt r₀ rL : ℝ},
      Cstar ≤ C → 2 ≤ d → 1 ≤ ds → ds ≤ d →
      0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → 0 < ξ → ξ < 1/4 →
      ∀ (prior : Measure E) [IsProbabilityMeasure prior],
      (hmom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal d) →
      Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ ds →
      ∀ (score : ℝ → E → E), Measurable (Function.uncurry score) →
      let a := executedStart d ξ
      let b := executedEnd δ
      (∀ t ∈ Icc a b, ENNReal.ofReal (Oracle.noiseVariance t) *
        (∫⁻ z, ENNReal.ofReal (‖score (Oracle.noiseVariance t) z - Oracle.physicalScore prior t z‖^2)
          ∂Oracle.physicalOutputLaw prior t) ≤ ENNReal.ofReal (εsc^2)) →
      let L := paperQueryLog d η δ ξ
      let T := paperQueryHorizon d δ ξ
      let D := ds+L
      let x := C*L
      let κ := 16+C
      ∀ (Psch : PaperSchedule (32*κ) (160*κ) (1/32) (32*κ) amp (2/Csp) Csp),
      let ch := Psch.step
      let σ := ch/(4*x)
      let N := paperGridCount T D σ
      let J := paperGridDepth T D σ η
      let K := Nat.ceil (CPic*x)
      let q := Nat.ceil (Cq*x)
      let m := paperPaidRows Cr Cm η
      let Jp := paperPaidDepth CJ η
      let r := Nat.ceil (Cr*Real.log (Real.exp 1/η))
      let fs := velCoeff (32*κ) (160*κ)
      let u := forwardMomentsExp (1/32)
      let CBank := (Real.log 5+1)/(Real.log 2/4)
      let R := conditioningRadiusCoefficient (1/32) κ rate*(1+floor)*(1+C)
      ch ≤ 1 → 1/ch ≤ I*C^3 → cs*ch ≤ 1 →
      cs*ch ≤ min (1/(32*R)) ((1/32)/(8*C)) →
      cs*ch ≤ (1/8:ℝ)^2/(72^2*2*CBank*R) →
      Real.exp (-floor*x) ≤ cs*η*ch/(2*x*D) → 2*CBank*96^2/rate^2 ≤ C →
      (hmP : 0 < m) → 0 < Jp → (hr : 2*r^2 ≤ m) →
      ca*η*(m:ℝ) ≤ 1 → 0 < r → 8*(r:ℝ)^2 ≤ γ*(m:ℝ) →
      (1/2:ℝ)^Jp ≤ cj*η*Real.sqrt η → (1/2:ℝ)^r ≤ cr*Real.sqrt η →
      1 ≤ kt → 0 ≤ r₀ → 0 ≤ rL →
      forwardMomentsConst (1/32)*(32*κ+2*amp^2) ≤ kt → kt ≤ r₀^2 →
      ch ≤ forwardMomentsTauStar (1/32) → r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius u) →
      ch^2 ≤ u → ca*rL^2*ch ≤ 1/4 → ca*kt*ch ≤ u →
      kt+max 0 (1+Real.log (4/u)) ≤ u*r₀^2/2 → 8*((17+u)*kt)/(u/6) ≤ rL^2 →
      2*(amp+1/256+3*fs) ≤ rL → 63*fs*ch ≤ 1/2 →
      2*(ch/ca)+2*(ca*(amp+1/256)^2*ch) ≤ 1 →
      2*(32*(1+1/(u/6))*(3*fs+1)*Real.sqrt (ca*ch)) ≤ 1/256 →
      let hf := (b-a)/(N:ℝ)
      let oracle := Function.uncurry (Oracle.normalizedField score)
      let ell := Csp*x
      let Rt := candidateRetainedSet (N := N) (J := J) prior a b D κ (32*κ) σ γ (Psch.amp*ell) ell K
      let eps := fun (j : Level J) => Real.sqrt (η*(4*σ/step hf j.val))
      let PG₀ := gridPredictorTapeGood (Jp := Jp) prior a b η ca hmP hr oracle
        (fun _ j => eps j/1024) (fun _ j => eps j/256) (fun _ j => ENNReal.ofReal ((eps j/256)^2))
      let Good := goodAtAdmissibleOnly (retainedPredictorGood Rt
        (fun s j => if Allowed N J s.val j.val then PG₀ s j else univ))
      let μ := probeLaw (ι := ι) q
      let ν := predictorTapeLaw (ι := ι) m Jp
      let pick := select (N := N) (J := J) (q := q) (uniformClock a b) hf (cs*η) σ oracle
      let Dr := seededRound pick (recordPredictorTape (ι := ι) (V := Fin (fullHorizonPaidCount m Jp) → E))
      let CB := deterministicScoreBase cs ch*C*((paperPredictorCubic CJ Cr Cm+1)+C)*(3+1/Real.log 2)
      ∀ (pad : Draw J (Fin (fullHorizonPaidCount m Jp) → E)) (n : ℕ),
      (∀ s j, MeasurableSet (Good s j)) ∧
      ∀ (hD : 0 ≤ d) (hη0 : 0 ≤ η) (hab : a ≤ b),
      let P := analyticPanelGridLaw prior hD hmom hη0 hab N
      let tape := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
      (∑ s : Site N, if s.val < N then rawVisitLaw Dr pad P tape n s (rawBadRow Dr Good s) else 0) ≤
        ENNReal.ofReal (ξ^2+CB*L^6/η*(εsc^2)) := by
  obtain ⟨Ct,hCt,hNum⟩ := paper_actual_history_budget (ι := ι) hI hQ hPic hCJp hCr hCm hsp1 hc hcs hcs2
  refine ⟨Ct,hCt,?_⟩
  intro C d ds η δ ξ εsc kt r₀ rL hCtC hd hds hdsd hη hη1 hδ hδ1 hξ hξ4 prior prob hmom hintr score hscore a b hraw
    L T D x κ Psch ch σ N J K q m Jp r fs u CBank R hOne hInv hUnit hPrec hBank hFloor hLarge hmP hJp hr hmargin
    hr0 hStencil hJcut hRcut hkt hr₀ hrL hTube hR₀ hTime hSpatial hQuad hTilt hGauss hTail hCut hAnchor hShort
    hShift hLoc hf oracle ell Rt eps PG₀ Good μ ν pick Dr CB pad n
  have hC := hCt.trans hCtC
  have hd1 : 1 ≤ d := by linarith only [hd]
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have hgeom := paper_log_scales hd hds hdsd hη hη1 hδ hδ1 hξ hξ4.le hC Psch.step_pos hOne
  have hTdef : (1/2)*Real.log (d/(δ*ξ^2)) = T := by dsimp only [T,paperQueryHorizon]; ring
  rw [hTdef] at hgeom
  obtain ⟨hL2,hT1,hTL,hDim,hx1,hlog,hσ,hCount⟩ := hgeom
  change 2 < L at hL2
  have hL : 1 ≤ L := by linarith only [hL2]
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hspan : b-a = T := by
    dsimp only [a,b,executedStart,executedEnd,T,paperQueryHorizon]
    rw [Real.log_div hd0.ne' (pow_ne_zero 2 hξ.ne'),Real.log_div hd0.ne' (mul_ne_zero hδ.ne' (pow_ne_zero 2 hξ.ne')),
      Real.log_mul hδ.ne' (pow_ne_zero 2 hξ.ne')]
    ring
  have hab : a < b := sub_pos.mp (hspan.symm ▸ hT0)
  have hN0 : (0:ℝ) < N := zero_lt_one.trans_le (hCount.trans (Nat.le_ceil _))
  have hN := Nat.cast_pos.mp hN0
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxp : 2 ≤ x := by
    have H : L ≤ x := le_mul_of_one_le_left hL0 hC
    linarith only [hL2,H]
  have hqx : 0 < (q:ℝ) := hx0.trans_le ((le_mul_of_one_le_left hx0.le hQ).trans (Nat.le_ceil _))
  have hq := Nat.cast_pos.mp hqx
  have hS0 : 0 < cs*η := mul_pos hcs hη
  have hκ : 1 ≤ κ := by dsimp only [κ]; linarith only [hC]
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hf1 : 1 ≤ 32*κ := by linarith only [hκ]
  have hcpos : 0 < C := zero_lt_one.trans_le hC
  have hkD : x ≤ C*D := mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith only [hds]) hcpos.le
  have hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+x ≤ κ*D := by
    dsimp only [κ,D,x]
    nlinarith only [hintr,mul_nonneg hcpos.le (zero_le_one.trans hds),hL0]
  have hKconf : 32*κ ≤ 544*C := by dsimp only [κ]; linarith only [hC]
  have hlog' := (paper_log_bound_for_sp hL0 hC (zero_lt_one.trans_le hsp1) hlog).1
  have hhf : 0 < hf := div_pos (sub_pos.mpr hab) hN0
  have hDpos := zero_lt_one.trans_le hDim
  have hfUpper : hf ≤ (4*σ)/D := by
    dsimp only [hf]; rw [hspan]
    exact (fine_step_rounding hT0 hDpos hσ hCount).2.2.1
  have hF₀ : 32*(κ*D) ≤ (32*κ)*(4*σ/hf) := by
    have hu := (le_div_iff₀ hDpos).mp hfUpper
    change hf*D ≤ 4*σ at hu
    have hdlev : D ≤ 4*σ/hf := (le_div_iff₀ hhf).mpr ((mul_comm D hf).le.trans hu)
    calc
      _ = (32*κ)*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdlev (by positivity)
  have hStep : x*(4*σ)=Psch.step := by dsimp only [σ,ch]; field_simp
  have hLev (s : Site N) (j : Level J) (hAl : Allowed N J s.val j.val) :
      let h := step hf j.val
      let lev := 4*σ/h
      1 ≤ lev ∧ lev ≤ 2*D ∧ x*h*Real.sqrt D ≤ ch ∧ x*η*h*D ≤ ch := by
    have bd := paper_candidate_in_range hT0 hDpos hσ hCount hAl.1
    have hh := optimized_parameter_check hT0 hDim Psch.step_pos hx0 hη hη1 hCount bd.1 bd.2
    have hident : step hf j.val = (2:ℝ)^j.val*paperFineStep T D σ := by
      dsimp only [step,cells,hf,paperFineStep]
      rw [hspan,Nat.cast_pow,Nat.cast_ofNat]
    dsimp only
    rw [hident]
    exact ⟨hh.2.1.1,hh.2.1.2,hh.2.2.2⟩
  have hProbe := paper_probe_at_actual_capacity hT0 hDim hη hη1 hcs Psch.step_pos hC hL hc hrate
    hCount hUnit hPrec hBank hFloor hLarge
  have hPr (s : Site N) (hs : s.val < N) := hProbe s.val hs
  have hUse := paper_raw_hsite_from_physical_score_and_common_margins hq prior hd0.le hmom hη.le hab hN hδ (hb := le_rfl)
    hS0 hσ hκ hDim hxp hrate.le hcpos hkD hflo (show 0 < 2*c*x by positivity) hc hΘ K Psch hf1
    hγ hγs ha haf hC hL hlog' (by norm_num : (0:ℝ) ≤ 544) hKconf hsp hF₀ hStep
    (fun s j hj => ⟨(hLev s j hj).1,(hLev s j hj).2.1,(hLev s j hj).2.2.1⟩)
    (fun s hs => by simpa only [hspan,paperFineStep,N,J,κ,D,σ,x,L,paperQueryLog,ch,mul_assoc] using hPr s hs)
    score hscore hca hη hη1 hmP hJp hr hmargin hr0 hxp hCP rfl hStencil hcj hcr hJcut hRcut hCJ hCR
    hkt hr₀ hrL (fun s j hj => (hLev s j hj).2.2.2) pad n εsc hraw hOne hTube hR₀ hTime hSpatial
    hQuad hTilt hGauss hTail hCut hAnchor hShort hShift hLoc
  refine ⟨hUse.1,?_⟩
  intro hD heta hab0 P tape
  have hmse u' (hu : u' ∈ Icc a b) : (∫⁻ z,learnedErrorSq prior oracle u' z ∂Channel.outputLaw prior u') ≤ ENNReal.ofReal (εsc^2) :=
    (Oracle.normalized_score_error_lintegral prior score u').le.trans (hraw _ hu)
  have hPaid := hNum hCtC hd hds hdsd hη hη1 hδ hδ1 hξ hξ4 Psch.step_pos hOne hUnit hInv hspan
    (sq_nonneg εsc) prior oracle hmse 0 (Nat.zero_le _)
  have hSource : actualHistoryCharge N J K q (fullHorizonPaidCount m Jp) prior oracle a b D C L η cs ch Csp c
      (ENNReal.ofReal (εsc^2)) ≤ ENNReal.ofReal (ξ^2+CB*L^6/η*(εsc^2)) := by
    simpa only [paperCorrectorNumerical,Nat.cast_zero,zero_mul,ENNReal.ofReal_zero,add_zero] using hPaid
  exact hUse.2.trans hSource

end SqrtDiffusion.NovemberGridPadding.SinglePath
