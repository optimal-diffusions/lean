import SqrtDiffusion.CurrentUpper.RegularitySource
import SqrtDiffusion.Algorithm.DigestionAnalyticReserve

/-! Pick the analytic moment coefficient before the mesh. Shrink only the
physical step after choosing the mesh and tilt coefficient, preserving the
moment coefficient and eliminating the Cm/Creg circularity. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open scoped ENNReal
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath

abbrev sourceCovarianceCoefficient : ℝ := velCoeff (32*(16+1)) (160*(16+1))

def sourceRegularityCoefficient (amp : ℝ) : ℝ :=
  max (16+64*amp+sourceCovarianceCoefficient)
    (max ((2+amp*paperFixedSpacing)/(1/48:ℝ)) (2*sourceCovarianceCoefficient))

theorem sourceRegularityCoefficient_bounds {amp : ℝ} (hamp : 0<amp) :
    1 ≤ sourceRegularityCoefficient amp ∧
    16+64*amp+sourceCovarianceCoefficient ≤ sourceRegularityCoefficient amp ∧
    max ((2+amp*paperFixedSpacing)/(1/48:ℝ)) (2*sourceCovarianceCoefficient) ≤ sourceRegularityCoefficient amp := by
  have hb := le_max_left (16+64*amp+sourceCovarianceCoefficient)
    (max ((2+amp*paperFixedSpacing)/(1/48:ℝ)) (2*sourceCovarianceCoefficient))
  refine ⟨?_,hb,le_max_right _ _⟩
  unfold sourceRegularityCoefficient sourceCovarianceCoefficient velCoeff at *
  linarith only [hb,hamp]

/-- Preserve a previously chosen analytic coefficient while installing all
local predictor/corrector reserves for the subsequently chosen mesh. -/
theorem fixedSchedule_local_packet
    (P : PaperSchedule (32*(16+1)) (160*(16+1)) (1/32) (32*(16+1))
      (1/512) (2/paperFixedSpacing) paperFixedSpacing)
    {ca room : ℝ} (hca : 0<ca) (hroom : 0<room) :
    ∃ Q : PaperSchedule (32*(16+1)) (160*(16+1)) (1/32) (32*(16+1))
      (1/512) (2/paperFixedSpacing) paperFixedSpacing,
      ∃ kt r₀ rL clip : ℝ, Q.amp=P.amp ∧
      PaperCommonLocalMargins ca (1/512) 1 Q.step kt r₀ rL clip ∧
      Q.step≤room ∧ Q.step≤1/2 ∧ 4*clip^2*paperFixedSpacing*Q.step≤1/128 := by
  obtain ⟨ρ,hρ,reserve⟩ := paper_common_local_reserve (by norm_num : (0:ℝ)≤1/512) hca
  let ch₀ := min P.step ρ
  have hch₀ : 0<ch₀ := lt_min P.step_pos hρ
  obtain ⟨kt,r₀,rL,clip,M⟩ := reserve (C:=1) (ch:=ch₀) (by norm_num) hch₀ (by simpa only [one_pow,div_one] using (min_le_right P.step ρ : ch₀ ≤ ρ))
  let ch := min ch₀ (min room (min (1/2) (1/(512*clip^2*paperFixedSpacing))))
  have hc := M.clip_pos
  have hsp : 0<paperFixedSpacing := by norm_num [paperFixedSpacing]
  have hch : 0<ch := lt_min hch₀ (lt_min hroom (lt_min (by norm_num) (by positivity)))
  have hle : ch≤ch₀ := min_le_left _ _
  have H := paperCommonLocalMargins_shrink M hca (by norm_num : (1:ℝ)≤1) hch hle
  refine ⟨shrinkPaperSchedule P hch (hle.trans (min_le_left _ _)) hsp.le,kt,r₀,rL,clip,rfl,H,?_,?_,?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  · have hh : ch≤1/(512*clip^2*paperFixedSpacing) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hn := (le_div_iff₀ (by positivity : 0<512*clip^2*paperFixedSpacing)).1 hh
    change 4*clip^2*paperFixedSpacing*ch≤1/128
    nlinarith only [hn]

structure SourcePredictorTuning where
  tuning : LocalTuning
  cmreg : 4*sourceRegularityCoefficient tuning.analytic.amp ≤ tuning.Cm
  startup : ∀ {η : ℝ}, 0<η → η≤1 →
    (1/2:ℝ)^(Nat.ceil (tuning.CJ*Real.log (Real.exp 1/η))) ≤
      η*Real.sqrt η/(3200*sourceRegularityCoefficient tuning.analytic.amp)
  order : ∀ {η : ℝ}, 0<η → η≤1 →
    (1/2:ℝ)^(Nat.ceil (tuning.Cr*Real.log (Real.exp 1/η))) ≤ Real.sqrt η/384

set_option maxHeartbeats 1600000 in
/-- Stronger source mesh constants exist before all problem data, with any
prescribed positive physical-step reserve. No global algorithm rate changes. -/
theorem exists_sourcePredictorTuning_below {room : ℝ} (hroom : 0<room) :
    ∃ T : SourcePredictorTuning, T.tuning.sigmaScale≤room := by
  obtain ⟨P⟩ := nonempty_paperSchedule (f:=32*(16+1)) (w:=160*(16+1)) (c:=1/32) (k₀:=32*(16+1))
    (a:=1/512) (b:=2/paperFixedSpacing) (Csp:=paperFixedSpacing)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [paperFixedSpacing]) (by norm_num [paperFixedSpacing])
  let Creg := sourceRegularityCoefficient P.amp
  have hC : 1≤Creg := (sourceRegularityCoefficient_bounds P.amp_pos).1
  have hC0 : 0<Creg := zero_lt_one.trans_le hC
  let γ := min (1/16:ℝ) (1/Creg)
  let cj := min (1/16:ℝ) (1/(3200*Creg))
  have hγ : 0<γ := lt_min (by norm_num) (by positivity)
  have hcj : 0<cj := lt_min (by norm_num) (by positivity)
  have hγ16 : γ≤1/16 := min_le_left _ _
  have hγC : γ*Creg≤1 := (le_div_iff₀ hC0).1 (min_le_right _ _)
  obtain ⟨CJ,Cr,Cm,ca,hJ,hr,hm,hca,hmesh⟩ :=
    paper_literal_paid_mesh_calibration hγ hcj (by norm_num : (0:ℝ)<1/384)
  have hCmReg : 4*Creg≤Cm := by
    obtain ⟨hr1,_,_,_,hStencil,_,_,_⟩ := hmesh (η:=1) (by norm_num) (by norm_num)
    let r := Nat.ceil (Cr*Real.log (Real.exp 1/(1:ℝ)))
    let m := paperPaidRows Cr Cm 1
    change 8*(r:ℝ)^2≤γ*(m:ℝ) at hStencil
    have hrR : 1≤(r:ℝ) := by exact_mod_cast hr1
    have hrSq : 1≤(r:ℝ)^2 := one_le_pow₀ hrR
    have hmR : (m:ℝ)≤Cm*(r:ℝ)^2+1 := by
      exact (Nat.ceil_lt_add_one (mul_nonneg hm.le (sq_nonneg (r:ℝ)))).le
    by_contra! hbad
    have hh := mul_le_mul_of_nonneg_left hmR hγ.le
    have hγ1 : γ≤1 := hγ16.trans (by norm_num)
    have hcmp := mul_le_mul_of_nonneg_right hbad.le (sq_nonneg (r:ℝ))
    have hcmp' := mul_le_mul_of_nonneg_left hcmp hγ.le
    have hγCr := mul_le_mul_of_nonneg_right hγC (sq_nonneg (r:ℝ))
    have hneg : 0≤γ := hγ.le
    nlinarith only [hStencil,hh,hcmp',hγCr,hγ1,hrSq]
  have hsp : 0<paperFixedSpacing := by norm_num [paperFixedSpacing]
  let reserve := min (4*room/paperFixedSpacing) (2/paperFixedSpacing)
  have hreserve : 0<reserve := lt_min (by positivity) (by positivity)
  obtain ⟨Q,kt,r₀,rL,clip,hamp,M,hstep,hhalf,hclip⟩ := fixedSchedule_local_packet P hca hreserve
  have hconf : paperFixedSpacing*Q.step≤2 := by
    have hh := (le_div_iff₀ hsp).1 (hstep.trans (min_le_right _ _))
    nlinarith only [hh]
  have hσ : paperFixedSpacing*Q.step/4≤room := by
    have hh := (le_div_iff₀ hsp).1 (hstep.trans (min_le_left _ _))
    linarith only [hh]
  let T : LocalTuning := ⟨CJ,Cr,Cm,ca,hJ,hr,hm,hca,?_,Q,kt,r₀,rL,clip,M,hhalf,hclip,hconf⟩
  · refine ⟨⟨T,?_,?_,?_⟩,hσ⟩
    · simpa only [T,hamp] using hCmReg
    · intro η hη hη1
      have hh := (hmesh hη hη1).2.2.2.2.2.1
      have hcj' : cj≤1/(3200*Creg) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_right hcj' (mul_nonneg hη.le (Real.sqrt_nonneg η))
      have hh' := hh.trans (show cj*η*Real.sqrt η ≤ (η*Real.sqrt η)/(3200*Creg) by convert hm using 1 <;> ring)
      simpa only [T,hamp,Creg,paperPaidDepth] using hh'
    · intro η hη hη1
      have hh := (hmesh hη hη1).2.2.2.2.2.2.1
      simpa only [T,one_div_mul_eq_div] using hh
  · intro η hη hη1
    obtain ⟨hr',hJ',hm',hnode,hst,hstart,horder,htilt⟩ := hmesh hη hη1
    refine ⟨hr',hJ',hm',hnode,?_,?_,?_,htilt⟩
    · exact hst.trans (mul_le_mul_of_nonneg_right hγ16 (by positivity))
    · exact hstart.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show cj≤1/16 from min_le_left _ _) hη.le) (Real.sqrt_nonneg η))
    · exact horder.trans (mul_le_mul_of_nonneg_right (by norm_num : (1/384:ℝ)≤1) (by positivity))

/-- Enlarging Creg preserves every part of literal regularity, including
all orders and the positive-time derivative-existence condition. -/
theorem RegularPoint.mono_constant {ι : Type} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h ell D lev Creg Creg' : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (hell : 0≤ell) (hD : 0≤D) (hlev : 0≤lev) (hC : 0≤Creg)
    (hCC : Creg≤Creg') (z : EuclideanSpace ℝ ι)
    (hz : RegularPoint prior (s:=s) hDprior hm hh ell D lev Creg z) :
    RegularPoint prior (s:=s) hDprior hm hh ell D lev Creg' z := by
  refine ⟨hz.good,hz.derivatives,?_,?_,?_⟩
  · intro t ht
    exact (hz.covariance t ht).trans (mul_le_mul_of_nonneg_right hCC hlev)
  · intro t ht
    exact (hz.first t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (Real.sqrt_nonneg _)) (by positivity))
  · intro k t ht
    have htp := ht.1
    have hp := pow_le_pow_left₀ (div_nonneg hC htp.le)
      (div_le_div_of_nonneg_right hCC htp.le) k
    exact (hz.higher k t ht).trans (mul_le_mul_of_nonneg_left hp (by positivity))

structure SourcePredictorCalibration where
  source : SourcePredictorTuning
  bankSmallA : 4*source.tuning.sigmaScale≤nativeBankSmallA
  bankSmallB : 4*source.tuning.sigmaScale≤nativeBankSmallB
  persistenceSmall : 16*source.tuning.sigmaScale≤(1/16200000:ℝ)^2
  Cstar : ℝ
  confidence : source.tuning.nativeTable.AbsoluteConfidence 17 1 paperFixedSpacing Cstar

/-- The stronger calibration remains an ordinary native selector calibration;
its additional mesh bounds are available without changing the program. -/
def SourcePredictorCalibration.selector (S : SourcePredictorCalibration) : SelectorCalibration :=
  ⟨⟨S.source.tuning,S.bankSmallA,S.bankSmallB,S.persistenceSmall⟩,S.Cstar,S.confidence⟩

theorem exists_sourcePredictorCalibration : Nonempty SourcePredictorCalibration := by
  let room := min (nativeBankSmallA/4) (min (nativeBankSmallB/4) ((1/16200000:ℝ)^2/16))
  have hr : 0<room := lt_min (div_pos nativeBankSmallA_pos (by norm_num))
    (lt_min (div_pos nativeBankSmallB_pos (by norm_num)) (by norm_num))
  obtain ⟨T,hT⟩ := exists_sourcePredictorTuning_below hr
  have hA := hT.trans (min_le_left (nativeBankSmallA/4) _)
  have hB := hT.trans ((min_le_right (nativeBankSmallA/4) _).trans (min_le_left (nativeBankSmallB/4) _))
  have hP := hT.trans ((min_le_right (nativeBankSmallA/4) _).trans
    (min_le_right (nativeBankSmallB/4) ((1/16200000:ℝ)^2/16)))
  obtain ⟨C,_,_,hC⟩ := T.tuning.nativeTable.choose_absolute_confidence 17 1 paperFixedSpacing 0 0
  exact ⟨⟨T,by linarith only [hA],by linarith only [hB],by linarith only [hP],C,hC⟩⟩

/-- The stronger calibration discharges the two source numerical consistency
margins at every dissipation and nonnegative covariance level. -/
theorem SourcePredictorTuning.consistency_margins (S : SourcePredictorTuning)
    {η lev : ℝ} (hη : 0<η) (hη1 : η≤1) (_hlev : 0≤lev) :
    let Creg := sourceRegularityCoefficient S.tuning.analytic.amp
    let J := Nat.ceil (S.tuning.CJ*Real.log (Real.exp 1/η))
    let r := Nat.ceil (S.tuning.Cr*Real.log (Real.exp 1/η))
    2*Creg*Real.sqrt lev*(1/2:ℝ)^J/η ≤ Real.sqrt (η*lev)/800 ∧
      24*Real.sqrt lev*(1/2:ℝ)^r ≤ Real.sqrt (η*lev)/16 := by
  intro Creg J r
  have hC : 0<Creg := zero_lt_one.trans_le (sourceRegularityCoefficient_bounds S.tuning.analytic.amp_pos).1
  have hJ := S.startup hη hη1
  have hr := S.order hη hη1
  have heps : Real.sqrt (η*lev)=Real.sqrt η*Real.sqrt lev := Real.sqrt_mul hη.le lev
  constructor
  · have hh := mul_le_mul_of_nonneg_left hJ (by positivity : 0≤2*Creg*Real.sqrt lev/η)
    change (2*Creg*Real.sqrt lev/η)*(1/2:ℝ)^J ≤
      (2*Creg*Real.sqrt lev/η)*(η*Real.sqrt η/(3200*Creg)) at hh
    have heq : (2*Creg*Real.sqrt lev/η)*(η*Real.sqrt η/(3200*Creg)) = Real.sqrt (η*lev)/1600 := by
      rw [heps]
      field_simp
      ring
    rw [heq] at hh
    have hh' : 2*Creg*Real.sqrt lev*(1/2:ℝ)^J/η ≤ Real.sqrt (η*lev)/1600 := by
      convert hh using 1
      ring
    exact hh'.trans (by nlinarith only [Real.sqrt_nonneg (η*lev)])
  · have hh := mul_le_mul_of_nonneg_left hr (by positivity : 0≤24*Real.sqrt lev)
    convert hh using 1
    rw [heps]
    ring

end SqrtDiffusion.CurrentUpper
