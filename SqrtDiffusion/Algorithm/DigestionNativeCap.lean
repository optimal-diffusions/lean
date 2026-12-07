import SqrtDiffusion.Algorithm.DigestionFixedSelectorHistory
import SqrtDiffusion.Algorithm.DigestionCapSourceReserve
import SqrtDiffusion.November.PersistenceVisitCap
import SqrtDiffusion.November.CorrectedDriverVisitOverflow
import SqrtDiffusion.Algorithm.NovemberGridPhysicalLawIdentity

/-! Exact Appendix-I cap receiver, with the actual long and fine branches
and the separate untruncated physical reference path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.November
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion

theorem measurable_time_prod_fst {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (fun t (w : Ω × Ξ) => F t w.1)) :=
  hF.comp (show Measurable (fun p : ℝ × (Ω × Ξ) => (p.1,p.2.1)) from
    measurable_fst.prodMk measurable_snd.fst)

theorem measurable_time_slice {Ω : Type} [MeasurableSpace Ω]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F)) (t : ℝ) : Measurable (F t) :=
  hF.comp (show Measurable (fun w : Ω => (t,w)) from measurable_const.prodMk measurable_id)

theorem twoTimePersistence_pullback {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {f : Ω → Ξ} (hf : MeasurePreserving f P Q)
    (F : ℝ → Ξ → ℝ) (hF : ∀ t, Measurable (F t))
    {a b hfine hcoarse σ C e : ℝ} (h : TwoTimePersistence Q F a b hfine hcoarse σ C e) :
    TwoTimePersistence P (fun t ω => F t (f ω)) a b hfine hcoarse σ C e := by
  intro r s L hL0 hL1 har hrs hsL hLb
  let E : Set Ξ := {ω | F r ω ≤ L ∧ C*L < F s ω}
  have hm : MeasurableSet E := (measurableSet_le (hF _) measurable_const).inter
    (measurableSet_lt measurable_const (hF _))
  change P.real (f ⁻¹' E) ≤ e
  rw [← map_measureReal_apply hf.measurable hm,hf.map_eq]
  exact h r s L hL0 hL1 har hrs hsL hLb

theorem measurable_occupation_between {Ω : Type} [MeasurableSpace Ω]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F)) (a b : ℝ) :
    Measurable (fun ω => ∫ t in a..b,F t ω) := by
  let Fshift := fun t ω => F (t+a) ω
  have hShift : Measurable (Function.uncurry Fshift) :=
    hF.comp (show Measurable (fun p : ℝ × Ω => (p.1+a,p.2)) from
      (measurable_fst.add_const a).prodMk measurable_snd)
  have hm := measurable_covariance_occupation Fshift hShift (b-a)
  have heq : (fun ω => ∫ t in 0..b-a,Fshift t ω) = (fun ω => ∫ t in a..b,F t ω) := by
    funext ω
    simpa only [Fshift,zero_add,sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (f:=fun t => F t ω) (a:=0) (b:=b-a) a)
  rwa [heq] at hm

theorem occupationTail_pullback {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {f : Ω → Ξ} (hf : MeasurePreserving f P Q)
    (F : ℝ → Ξ → ℝ) {a b level epsilon : ℝ}
    (hm : Measurable (fun ω => ∫ t in a..b,F t ω))
    (h : Q.real {ω | level ≤ ∫ t in a..b,F t ω} ≤ epsilon) :
    P.real {ω | level ≤ ∫ t in a..b,F t (f ω)} ≤ epsilon := by
  let E : Set Ξ := {ω | level ≤ ∫ t in a..b,F t ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hm
  change P.real (f ⁻¹' E) ≤ epsilon
  rw [← map_measureReal_apply hf.measurable hE,hf.map_eq]
  exact h

theorem reference_fineCap_cannot_overflow {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (N J : ℕ) (hf σ CK CO ell D ds : ℝ) (est : Ω → ℕ → ℝ)
    (hshort : ¬(1 ≤ (N:ℝ)*hf ∧ 8*((N:ℝ)*hf)^2 ≤ ds)) :
    P.real {ω | visitCap CK CO ((N:ℝ)*hf) (step hf J) ell D σ ds J N <
      fullVisits N J hf σ (est ω)} = 0 := by
  rw [visitCap_fine CK CO ((N:ℝ)*hf) (step hf J) ell D σ ds J N hshort]
  have he : {ω | N < fullVisits N J hf σ (est ω)} = (∅ : Set Ω) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hw
    have hm : fullVisits N J hf σ (est ω) ≤ N :=
      Nat.find_min' (p:=fun t => SqrtDiffusion.Algorithm.UniformDyadicSelector.run
        N J hf σ (est ω) t = N) _ (SqrtDiffusion.Algorithm.UniformDyadicSelector.run_terminal ..)
    exact (not_lt_of_ge hm) hw
  rw [he,measureReal_empty]

set_option maxHeartbeats 1000000 in
/-- Direct consumer of the old native two-time and occupation estimates with
the new long-window cap. The deterministic reserve and its threshold are
proved here, not assumed as part of any stochastic comparison row. -/
theorem reference_longCap_overflow {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → Ω → ℝ) (N J A : ℕ) (a hf σ C eOcc eTwo CK CO ell D ds Cocc : ℝ)
    (est : Ω → ℕ → ℝ) (bad : Set Ω)
    (hhf : 0 < hf) (hσ : 0 < σ) (hC : 1 ≤ C) (hA : 16*C < A) (he : 0 ≤ eTwo)
    (hm : Measurable (Function.uncurry F)) (hcont : ∀ ω, Continuous (fun t => F t ω))
    (hpos : ∀ ω t, t∈Icc a (site a hf N) → 0 ≤ F t ω)
    (hp : TwoTimePersistence P F a (site a hf N) hf (step hf J) σ C eTwo)
    (hstep : ∀ ω ∉ bad, LowerStepsize N J a hf σ (est ω) (fun t => F t ω))
    (hOcc : P.real {ω | Cocc*((N:ℝ)*hf)*(Real.sqrt ds+(N:ℝ)*hf) ≤
      ∫ t in a..site a hf N,F t ω} ≤ eOcc)
    (hT : 1 ≤ (N:ℝ)*hf) (hds : 8*((N:ℝ)*hf)^2 ≤ ds)
    (hTcoarse : step hf J ≤ (N:ℝ)*hf) (hell : (N:ℝ)*hf ≤ ell) (hD : ds ≤ D)
    (hCocc : 0 ≤ Cocc) (hCO : 2*Cocc ≤ 5*CO) (hCK : 2*(2*(A:ℝ)+3) ≤ CK) :
    P.real {ω | visitCap CK CO ((N:ℝ)*hf) (step hf J) ell D σ ds J N <
      fullVisits N J hf σ (est ω)} ≤ P.real bad+((N*(J+1):ℕ):ℝ)*(2*eTwo)+eOcc := by
  let T := (N:ℝ)*hf
  let hc := step hf J
  let threshold := 5*CO*ell*Real.sqrt D
  let M := visitCap CK CO T hc ell D σ ds J N
  have hcomp : Cocc*T*(Real.sqrt ds+T) ≤ threshold :=
    long_occupation_threshold_reserve hT hds hell hD hCocc hCO
  have ht : 0 ≤ threshold := (by positivity : 0 ≤ Cocc*T*(Real.sqrt ds+T)).trans hcomp
  have hOcc' : P.real {ω | threshold ≤ ∫ t in a..site a hf N,F t ω} ≤ eOcc :=
    (measureReal_mono (μ := P) (fun ω ho => hcomp.trans ho)).trans hOcc
  have hRes : (2*(A:ℝ)+3)*(1+T/hc+J)+(2*(A:ℝ)+3)/σ*threshold ≤ M :=
    long_visitCap_reserve hT hds (step_pos hhf J) hTcoarse (by positivity) hCK hσ ht
  exact visit_cap_from_two_time P F N J A M a hf σ C eTwo threshold eOcc est bad
    hhf hσ hC hA he hm hcont hpos hp hstep hOcc' hRes

variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

set_option maxHeartbeats 500000 in
/-- The analytic grid is the original reverse path on the actual clock,
with the same exact marked tapes used by the newest paid selector. The
count in the conclusion is the named padded recorder's actual overflow. -/
theorem analyticPanel_fixed_longCap_timeout
    {N J q A : ℕ} {U B : Type} [MeasurableSpace U] [MeasurableSpace B]
    (prior : Measure V) [IsProbabilityMeasure prior]
    {Dmom eta a b δ dstar prec σ C eTwo CK CO ell D : ℝ}
    (hDmom : 0 ≤ Dmom)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dmom)
    (he : 0 < eta) (he1 : eta ≤ 1) (hab : a < b) (hδ : 0 < δ)
    (hb : b ≤ -Real.log δ/2)
    (hintr : intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar)
    (hN : 0 < N) (hσ : 0 < σ) (hC : 1 ≤ C) (hA : 16*C < A) (heTwo : 0 ≤ eTwo)
    (hT : 1 ≤ b-a) (hlong : 8*(b-a)^2 ≤ dstar)
    (hell : b-a ≤ ell) (hD : dstar ≤ D) (hCO : 2*48640000000000 ≤ 5*CO)
    (hCK : 2*(2*(A:ℝ)+3) ≤ CK)
    (oracle : ℝ × V → V) (ho : Measurable oracle)
    (ν : Measure U) [IsProbabilityMeasure ν]
    (predict : (State N V × Level J) × U → B) (hPredict : Measurable predict)
    (pad : Draw J B) :
    let hf := (b-a)/(N:ℝ)
    let hc := step hf J
    let P := analyticPanelBase prior hab.le
    let F := visitCovariance prior hDmom hm he.le hab.le
    let G := analyticPanelGridLaw prior hDmom hm he.le hab.le N
    let pick := fixedSelector (J:=J) (q:=q) (uniformClock a b) hf prec σ oracle
    let draw := seededRound pick predict
    let μ := probeLaw (ι:=ι) q
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let bad := fixedBankBad (J:=J) (q:=q) prior a b prec σ oracle
    let m := visitCap CK CO (b-a) hc ell D σ dstar J N
    hc ≤ b-a →
    TwoTimePersistence P F a b hf hc σ C eTwo →
    (G.prod T).real {v | siteRun draw pad v (min m N) ≠ terminal N} ≤
      (G.prod T).real (anyRawSelectorFail draw pad N (fun s => (Prod.map id Prod.fst) ⁻¹' bad s))+
        ((N*(J+1):ℕ):ℝ)*(2*eTwo)+Real.exp (-(4*(b-a))) := by
  intro hf hc P F G pick draw μ T bad m hcoarse hTwo
  let Ω := V × VectorPath a b ι
  let Z := fun u (ω : Ω) => forcingExtension hab.le (reverseSolutionPath prior hDmom hm he.le hab.le ω) u
  let grid := fun (ω : Ω) (i : Site N) => Z (uniformClock a b i) ω
  let : IsProbabilityMeasure P := analyticPanelBase_probability prior hab.le
  let : IsProbabilityMeasure T := by
    dsimp only [T, μ]
    infer_instance
  let R := P.prod T
  let : IsProbabilityMeasure R := by
    dsimp only [R]
    infer_instance
  let sample := fun w : Ω × (ℕ → ((Fin q → V) × U)) => (grid w.1,w.2)
  let f := fun t (w : Ω × (ℕ → ((Fin q → V) × U))) => F t w.1
  let O := anyRawSelectorFail draw pad N (fun s => (Prod.map id Prod.fst) ⁻¹' bad s)
  let E := sample ⁻¹' O
  let scalar := fixedSelectorScalar (N:=N) (J:=J) (q:=q) (U:=U) (uniformClock a b) prec oracle
  let est := fun w t => scalar (current draw pad (sample w) t,w.2 t)
  have hhf : 0 < hf := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hlen : (N:ℝ)*hf = b-a := by
    dsimp only [hf]
    field_simp
  have hbgrid : site a hf N = b := by
    change a+(N:ℝ)*hf = b
    rw [hlen]
    ring
  have hg : Measurable grid := by
    apply Measurable.of_eval
    intro i
    have ht := uniformClock_mem hN hab.le i
    simp only [grid,Z,forcingExtension_of_mem hab.le _ ht]
    exact measurable_reverseSolutionPath_eval prior hDmom hm he.le hab.le _
  have hmap : P.map grid = G := by
    change P.map grid = P.map (fun ω i =>
      panelProc prior hDmom hm he.le hab.le id (uniformClock a b i) ω)
    rfl
  have hsample : MeasurePreserving sample R (G.prod T) :=
    (show MeasurePreserving grid P G from ⟨hg,hmap⟩).prod (MeasurePreserving.id T)
  have hP : Measurable pick := measurable_fixedSelector (uniformClock a b) hhf prec σ oracle ho
  have hDr : Measurable draw := measurable_seededRound pick predict hP hPredict
  have hO : MeasurableSet O :=
    measurableSet_anyRawSelectorFail draw pad hDr N _
      (fun s => (measurableSet_fixedBankBad prior a b prec σ oracle ho s).preimage
        (measurable_id.prodMap measurable_fst))
  have hSame : (G.prod T).real O = R.real E := by
    rw [← hsample.map_eq,map_measureReal_apply hsample.measurable hO]
  have hF : Measurable (Function.uncurry F) ∧ ∀ ω, Continuous (fun t => F t ω) :=
    visitCovariance_regular prior hDmom hm he.le hab.le
  have hmF := measurable_time_prod_fst (Ξ := ℕ → ((Fin q → V) × U)) F hF.1
  have hproj : MeasurePreserving (Prod.fst : Ω × (ℕ → (Fin q → V) × U) → Ω) R P :=
    measurePreserving_fst (μ:=P) (ν:=T)
  have hTwo' : TwoTimePersistence R f a (site a hf N) hf hc σ C eTwo := by
    rw [hbgrid]
    exact twoTimePersistence_pullback hproj F (measurable_time_slice F hF.1) hTwo
  have hstep : ∀ w ∉ E, LowerStepsize N J a hf σ (est w) (fun t => f t w) := by
    intro w hw
    apply fixedSelector_lowerStepsize_of_good hab hN hσ prior oracle predict pad (sample w) (fun t => f t w)
    · intro j
      rfl
    · exact hw
  have hq : 2 ≤ 4*(b-a) := by linarith only [hT]
  have hd0 : 0 ≤ dstar :=
    zero_le_one.trans ((one_le_intrinsicDimension (Fintype.card ι) δ prior.support).trans hintr)
  let threshold := 2560000000000*(Real.sqrt ((b-a)*(4*(b-a)+(b-a))*dstar)+
    (b-a)*Real.sqrt (4*(b-a))+(4*(b-a))^2)
  have occ : P.real {ω | threshold ≤ ∫ t in a..b,F t ω} ≤ Real.exp (-(4*(b-a))) :=
    CorrectedDriver.physical_occupation_tail prior hDmom hm he he1 hab hδ hb hintr hq
  have hthreshold := mul_le_mul_of_nonneg_left (sampler_occupation_threshold hq hd0)
    (show (0:ℝ) ≤ 2560000000000 by norm_num)
  have hOcc : P.real {ω | 48640000000000*(b-a)*(Real.sqrt dstar+(b-a)) ≤
      ∫ t in a..b,F t ω} ≤ Real.exp (-(4*(b-a))) := by
    have hs : {ω | 48640000000000*(b-a)*(Real.sqrt dstar+(b-a)) ≤ ∫ t in a..b,F t ω} ⊆
        {ω | threshold ≤ ∫ t in a..b,F t ω} := by
      intro ω hω
      change threshold ≤ ∫ t in a..b,F t ω
      have hω' : 48640000000000*(b-a)*(Real.sqrt dstar+(b-a)) ≤ ∫ t in a..b,F t ω := hω
      refine hthreshold.trans ?_
      rw [show (2560000000000:ℝ)*(19*(b-a)*(Real.sqrt dstar+(b-a))) =
        48640000000000*(b-a)*(Real.sqrt dstar+(b-a)) by ring]
      exact hω'
    exact (measureReal_mono (μ:=P) hs).trans occ
  have hOcc' : R.real {ω | 48640000000000*((N:ℝ)*hf)*(Real.sqrt dstar+(N:ℝ)*hf) ≤
      ∫ t in a..site a hf N,f t ω} ≤ Real.exp (-(4*(b-a))) := by
    rw [hlen,hbgrid]
    exact occupationTail_pullback hproj F (measurable_occupation_between F hF.1 a b) hOcc
  have hcTail := reference_longCap_overflow R f N J A a hf σ C (Real.exp (-(4*(b-a))))
    eTwo CK CO ell D dstar 48640000000000 est E hhf hσ hC hA heTwo hmF
    (fun w => hF.2 w.1) (show ∀ w t, t ∈ Icc a (site a hf N) → 0 ≤ f t w from
      fun _ _ _ => Real.sqrt_nonneg _) hTwo' hstep hOcc' 
    (by simpa only [hlen] using hT) (by simpa only [hlen] using hlong)
    (by simpa only [hlen] using hcoarse) (by simpa only [hlen] using hell) hD (by norm_num) hCO hCK
  have hTimeout : MeasurableSet {v : Sample N V ((Fin q → V) × U) |
      siteRun draw pad v (min m N) ≠ terminal N} :=
    (measurableSet_eq_fun (measurable_siteRun draw pad hDr _) measurable_const).compl
  rw [hSame,← hsample.map_eq,map_measureReal_apply hsample.measurable hTimeout]
  have hsubset : (sample ⁻¹' {v | siteRun draw pad v (min m N) ≠ terminal N}) ⊆
      {w | m < fullVisits N J hf σ (est w)} := by
    intro w hw
    have live : (siteRun draw pad (sample w) (min m N)).val ≠ N := fun h => hw (Fin.ext h)
    have fail := persistence_incomplete_prefix draw pad m (sample w) live
    exact lt_of_lt_of_eq fail (persistence_recorded_count draw pad hf σ scalar
      (fixedSeeded_selector_level (uniformClock (N:=N) a b) hf prec σ oracle predict) (sample w))
  refine (measureReal_mono (μ:=R) hsubset).trans ?_
  simpa only [hlen] using hcTail

end SqrtDiffusion.Algorithm.Digestion
