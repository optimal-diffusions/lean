import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompExists
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompSched
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsm
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxRhoStarWide

/-! Consistency witness for the v3 KL assembly (independent reviewer): the calibrated schedule `S2` with `cm = 1/32`, `Cm = 16`,
`hF < hC`, a Dirac prior, the exact score; every field of `DirApproxV3KLAsmInputs` is proved at `h = hC` (`inputs0`), and
`dirKLAsm_certificates_sched`, `dirKLAsm_residual_sched`, `dirKLAsm_completeness_wide` and `dirKL_predictorCertificate_coarse` are instantiated
(`wit_certificates`, `wit_residual`, `wit_completeness`, `wit_package`).  `RetAll = ∅` there (so `hdom` and `hRet` are trivial) and
the Dirac prior makes every flag set empty: the witness shows joint satisfiability, not tightness. -/

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.defProp false

namespace SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness
open SqrtDiffusion SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.DirectApprox.CompExists SqrtDiffusion.Algorithm.DirectApprox.SchedExists SqrtDiffusion.Predictor SqrtDiffusion.Posterior

lemma poly_log_small (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ k ≤ ε * x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := k)).def hε
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  simpa [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg (by linarith : 0 ≤ x)] using hx

lemma exists_big (c1 : ℝ) (hc1 : 1 ≤ c1) (m : ℕ) :
    ∃ N : ℕ, 8 ≤ N ∧ (3 * c1 * Real.log N) ^ (2 * m) ≤ (N : ℝ) / 4 ∧
      (3 * c1 * Real.log N) ^ (2 * m + 1) ≤ (N : ℝ) ^ 2 / 2 := by
  have hc : 0 < 3 * c1 := by linarith
  have h1 := poly_log_small (2 * m) (1 / (4 * (3 * c1) ^ (2 * m))) (by positivity)
  have h2 := poly_log_small (2 * m + 1) (1 / (2 * (3 * c1) ^ (2 * m + 1))) (by positivity)
  have h3 := (h1.and h2).and (eventually_ge_atTop (8 : ℝ))
  obtain ⟨N, hN⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually h3).and (eventually_ge_atTop 8) |>.exists
  obtain ⟨⟨⟨hN1, hN2⟩, hN3⟩, hN4⟩ := hN
  refine ⟨N, hN4, ?_, ?_⟩
  · rw [mul_pow]
    have : (3 * c1) ^ (2 * m) * Real.log N ^ (2 * m) ≤ (3 * c1) ^ (2 * m) * (1 / (4 * (3 * c1) ^ (2 * m)) * N) :=
      mul_le_mul_of_nonneg_left hN1 (by positivity)
    have e : (3 * c1) ^ (2 * m) * (1 / (4 * (3 * c1) ^ (2 * m)) * (N : ℝ)) = (N : ℝ) / 4 := by
      field_simp
    linarith
  · rw [mul_pow]
    have : (3 * c1) ^ (2 * m + 1) * Real.log N ^ (2 * m + 1) ≤
        (3 * c1) ^ (2 * m + 1) * (1 / (2 * (3 * c1) ^ (2 * m + 1)) * N) :=
      mul_le_mul_of_nonneg_left hN2 (by positivity)
    have e : (3 * c1) ^ (2 * m + 1) * (1 / (2 * (3 * c1) ^ (2 * m + 1)) * (N : ℝ)) = (N : ℝ) / 2 := by
      field_simp
    have hN8 : (8 : ℝ) ≤ N := hN3
    nlinarith



noncomputable def XX : DirApproxConsts :=
  { X0 with
    cm := 1 / 32
    Cm := 16
    cm_pos := by norm_num
    Cm_ge := by norm_num }

theorem boundsG (X : DirApproxConsts) : DirApproxAnalysisBounds (A0 X) X where
  Kl_ge := le_rfl
  Kest_le := dirApproxKlMin_one_le X
  ml_ge := le_rfl
  COmega_ge := by simp only [A0]; norm_num
  θ_le := min_le_left _ _
  θ_le_fine := by
    have := min_le_right (dirApproxThetaMax X) (SqrtDiffusion.Posterior.fineLocalRadius X.cm X.Cm / 32)
    show 32 * min _ _ ≤ _
    linarith

noncomputable def AA : RetainedAnalysis :=
  { A0 XX with
    Cres := 352
    Cpoly := cpolyN
    one_le_Cres := by norm_num
    two_le_Cpoly := by unfold cpolyN; omega }

theorem bnd : DirApproxAnalysisBounds AA XX where
  Kl_ge := (boundsG XX).Kl_ge
  Kest_le := (boundsG XX).Kest_le
  ml_ge := (boundsG XX).ml_ge
  COmega_ge := (boundsG XX).COmega_ge
  θ_le := (boundsG XX).θ_le
  θ_le_fine := (boundsG XX).θ_le_fine

noncomputable abbrev cc : Constants := c3 cBase AA XX

noncomputable def Nbig : ℕ := Classical.choose (exists_big cc.CL1 cc.one_le_CL1 cc.CL2)

lemma Nbig_spec : 8 ≤ Nbig ∧ (3 * cc.CL1 * Real.log Nbig) ^ (2 * cc.CL2) ≤ (Nbig : ℝ) / 4 ∧
      (3 * cc.CL1 * Real.log Nbig) ^ (2 * cc.CL2 + 1) ≤ (Nbig : ℝ) ^ 2 / 2 :=
  Classical.choose_spec (exists_big cc.CL1 cc.one_le_CL1 cc.CL2)

noncomputable def dataB : ProblemData where
  d := Nbig ^ 2
  delta := 1
  xi := 1 / 8
  dstar := ((Nbig ^ 2 : ℕ) : ℝ)
  two_le_d := by
    have := (Nbig_spec).1
    nlinarith
  delta_pos := by norm_num
  delta_le_one := le_rfl
  xi_pos := by norm_num
  xi_lt_quarter := by norm_num
  one_le_dstar := by
    have := (Nbig_spec).1
    have : 1 ≤ Nbig ^ 2 := by nlinarith
    exact_mod_cast this
  dstar_le_d := le_rfl

noncomputable def schedB : ReferenceSchedule cc dataB where
  n0 := (Nbig : ℝ)
  sqrt_dstar_le := by
    show Real.sqrt ((Nbig ^ 2 : ℕ) : ℝ) ≤ Nbig
    push_cast
    rw [Real.sqrt_sq (by positivity)]
  n0_le_dstar := by
    show (Nbig : ℝ) ≤ ((Nbig ^ 2 : ℕ) : ℝ)
    have := (Nbig_spec).1
    have : Nbig ≤ Nbig ^ 2 := by nlinarith
    exact_mod_cast this

noncomputable def S2 : DirApproxSchedData where
  c := cc
  data := dataB
  sched := schedB
  A := AA
  X := XX
  cal := exists_calibration cBase AA XX
  bounds := bnd

lemma S2_hF_lt_hC : S2.hF < S2.hC := by
  obtain ⟨hN8, hA, hB⟩ := Nbig_spec
  set N : ℝ := (Nbig : ℝ) with hNdef
  have hN : (8 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN8
  have hN0 : 0 < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  -- L0 ≤ 3 log N
  have hL0 : S2.sched.common.L0 ≤ 3 * Real.log N := by
    unfold Common.L0
    show Real.log (((Nbig ^ 2 : ℕ) : ℝ) / (Real.sqrt 1 * (1 / 8))) ≤ 3 * Real.log N
    have e : ((Nbig ^ 2 : ℕ) : ℝ) / (Real.sqrt 1 * (1 / 8)) = 8 * N ^ 2 := by
      push_cast; rw [Real.sqrt_one]; field_simp; rfl
    rw [e]
    have h1 : 8 * N ^ 2 ≤ N ^ 3 := by nlinarith [sq_nonneg N]
    calc Real.log (8 * N ^ 2) ≤ Real.log (N ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * Real.log N := by rw [Real.log_pow]; norm_num
  have hL0p : 0 < S2.sched.common.L0 := S2.sched.common.L0_pos
  have hc1 : (1 : ℝ) ≤ cc.CL1 := cc.one_le_CL1
  have hL1def : S2.sched.common.L1 = cc.CL1 * S2.sched.common.L0 := rfl
  have hL1p : 0 < S2.sched.common.L1 := S2.sched.common.L1_pos
  have hL1le : S2.sched.common.L1 ≤ 3 * cc.CL1 * Real.log N := by
    rw [hL1def]; nlinarith
  set L1 := S2.sched.common.L1 with hL1
  have hL2def : S2.sched.common.L2 = L1 ^ cc.CL2 := rfl
  have hL2sq : S2.sched.common.L2 ^ 2 ≤ N / 4 := by
    rw [hL2def, ← pow_mul, mul_comm]
    exact (pow_le_pow_left₀ hL1p.le hL1le _).trans hA
  have hL12 : L1 * S2.sched.common.L2 ^ 2 ≤ N ^ 2 / 2 := by
    have e : L1 * S2.sched.common.L2 ^ 2 = L1 ^ (2 * cc.CL2 + 1) := by rw [hL2def]; ring
    rw [e]
    exact (pow_le_pow_left₀ hL1p.le hL1le _).trans hB
  have hL2p : 0 < S2.sched.common.L2 := S2.sched.common.L2_pos
  have hd1 : S2.sched.common.d1 = N ^ 2 + L1 := by
    show ((Nbig ^ 2 : ℕ) : ℝ) + L1 = N ^ 2 + L1
    push_cast; rfl
  have hn0 : S2.sched.n0 = N := rfl
  show S2.sched.hF < S2.sched.hC
  unfold ReferenceSchedule.hF ReferenceSchedule.hC
  rw [hn0]
  have hd2 : S2.sched.common.d2 = S2.sched.common.L2 * S2.sched.common.d1 := rfl
  apply one_div_lt_one_div_of_lt (by positivity)
  rw [hd2]
  set L2 := S2.sched.common.L2
  have key : (N + L1) * L2 ^ 2 < S2.sched.common.d1 := by
    rw [hd1]
    have : (N + L1) * L2 ^ 2 = N * L2 ^ 2 + L1 * L2 ^ 2 := by ring
    have h2 : N * L2 ^ 2 ≤ N * (N / 4) := mul_le_mul_of_nonneg_left hL2sq hN0.le
    nlinarith
  have : (N + L1) * L2 ^ 7 = L2 ^ 5 * ((N + L1) * L2 ^ 2) := by ring
  rw [this]
  calc L2 ^ 5 * ((N + L1) * L2 ^ 2) < L2 ^ 5 * S2.sched.common.d1 :=
        mul_lt_mul_of_pos_left key (by positivity)
    _ = L2 ^ 4 * (L2 * S2.sched.common.d1) := by ring





lemma S2_hF_le_hC : S2.hF ≤ S2.hC := S2_hF_lt_hC.le

noncomputable abbrev S : DirApproxSchedData := S2
abbrev E := EuclideanSpace ℝ (Fin S.data.d)
noncomputable abbrev P0 : Measure E := Measure.dirac (0 : E)

lemma post0 (u : ℝ) (z : E) : Channel.posterior P0 u z = P0 := by
  rw [Channel.posterior_eq_withDensity, dirac_withDensity]
  have hn : Channel.normalizer P0 u z = Real.exp (-‖z - Real.exp u • (0:E)‖ ^ 2 / 2) := by
    unfold Channel.normalizer Channel.quadraticNormalizer Channel.quadraticWeight
    simp [integral_dirac]
  rw [hn, div_self (Real.exp_pos _).ne']
  simp

lemma mean0 (u : ℝ) (z : E) : Channel.posteriorMean P0 u z = 0 := by
  rw [Channel.posteriorMean_eq_integral, post0, integral_dirac]
  simp

lemma cov0 (u : ℝ) (x : E) : Posterior.channelCovarianceMatrix P0 u x = 0 := by
  rw [Posterior.channelCovarianceMatrix_eq_secondMomentMatrix, post0]
  funext i j
  simp [Posterior.secondMomentMatrix, integral_dirac, Channel.posteriorFluctuation, mean0]

lemma frob0 : Posterior.frobeniusSq (0 : Fin S.data.d → Fin S.data.d → ℝ) = 0 := by
  simp [Posterior.frobeniusSq]

lemma expmom0 (u : ℝ) (x : E) (θ D : ℝ) (hD : 0 ≤ D) : PosteriorExpMoment P0 u x θ D := by
  unfold PosteriorExpMoment
  simp only [post0]
  have hU : Channel.posteriorFluctuation P0 u x (0 : E) = 0 := by
    simp [Channel.posteriorFluctuation, mean0]
  have hs : channelExpMomentStatistic P0 u x (0 : E) = 0 := by
    unfold channelExpMomentStatistic
    rw [hU]; simp [eulerTiltStatistic]
  constructor
  · exact integrable_dirac (by simp)
  · rw [integral_dirac, hs]; simpa using Real.one_le_exp hD

noncomputable def sc : ℝ → E → E := fun t x => -(t⁻¹) • x

lemma nf0 (u : ℝ) (z : E) : Oracle.normalizedField sc u z = 0 := by
  unfold Oracle.normalizedField sc Oracle.noiseScale Oracle.noiseVariance
  rw [smul_smul, smul_smul]
  have : Real.exp (-u) * -((Real.exp (-2 * u))⁻¹) * Real.exp (-u) = -1 := by
    have h1 : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1]
    have := Real.exp_pos (-u)
    field_simp
  rw [this]; simp

lemma nf0' : Oracle.normalizedField sc = fun _ _ => (0 : E) := by
  funext u z; exact nf0 u z

lemma mean0' : Channel.posteriorMean P0 = fun _ _ => (0 : E) := by
  funext u z; exact mean0 u z

lemma sc_meas : Measurable (Function.uncurry sc) := by unfold sc; fun_prop

lemma cache0 (s : ℝ) (z : E) : dirApproxV3Cache sc s z = 0 := nf0 s z

lemma est0 (u a : ℝ) (x anchor g : E) :
    Tests.covarianceProbeEstimate (Oracle.normalizedField sc) u a x anchor g = 0 := by
  simp [Tests.covarianceProbeEstimate, nf0']

lemma estm0 (u a : ℝ) (x anchor g : E) :
    Tests.covarianceProbeEstimate (Channel.posteriorMean P0) u a x anchor g = 0 := by
  simp [Tests.covarianceProbeEstimate, mean0']


lemma target0 (s v : ℝ) (x : E) : Tests.approxMomTarget P0 s v 0 x = 0 := by
  have hM : Tests.approxMomMatrix P0 s v 0 x = 0 := by
    unfold Tests.approxMomMatrix Tests.testedBaseCovariance Tests.approxMomOffset Tests.testedBaseMean
    have h0 : SqrtDiffusion.Tests.meanOffsetMatrix (0 : E) = (0 : Matrix (Fin S.data.d) (Fin S.data.d) ℝ) := by
      funext i j; simp [SqrtDiffusion.Tests.meanOffsetMatrix]
    ext i j
    simp [cov0, mean0, h0]
    exact add_zero (0:ℝ)
  unfold Tests.approxMomTarget
  rw [hM]
  simp [Posterior.frobeniusSq]

lemma retErr0 (u a cCov L : ℝ) (hb : 0 ≤ cCov * Real.sqrt a * L) (x anchor : E) (Jc : ℕ) (G : Fin Jc → E) :
    Tests.covarianceReturnedErrorBoundsA P0 (Oracle.normalizedField sc) u a cCov L x anchor Jc G := by
  intro i
  simp [est0, estm0]
  exact hb

lemma klstat_eq (s v a : ℝ) (J Jc : ℕ) (z cache : E) (G : Fin Jc → Fin (J + 2) → E) :
    Tests.approxKLFieldStatistic (Oracle.normalizedField sc) s v a J Jc z cache G =
      Tests.approxKLExactStatistic P0 s v a J Jc z cache G := by
  simp [Tests.approxKLExactStatistic, nf0', mean0']


lemma mixedMom0 (s : ℝ) (z : E) (w c0 C0 D L : ℝ) (hw : 0 < w) (hL : 0 ≤ L) (hCD : 0 ≤ C0 * D) :
    Tests.mixedTimeMomentConditions P0 s z (0 : E) w c0 C0 D L := by
  have hmo : Tests.mixedTimeMeanOffset P0 s z (0:E) w = 0 := by
    unfold Tests.mixedTimeMeanOffset
    simp [mean0, Tests.cachedEulerPoint]
  have hcv : Tests.mixedTimeCovarianceMatrix P0 s z (0:E) w = 0 := by
    rw [Tests.mixedTimeCovarianceMatrix_eq_scaled P0 _ _ _ hw, cov0, smul_zero]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmo]; simpa using hL
  · rw [hcv]; simp [Posterior.frobeniusSq]; exact hL
  · simp only [post0]
    exact integrable_dirac (by simp)
  · simp only [post0]
    rw [integral_dirac]
    have hU : Channel.posteriorFluctuation P0 (s + Real.log w) (Tests.cachedEulerPoint z (0:E) w) (0 : E) = 0 := by
      simp [Channel.posteriorFluctuation, mean0]
    rw [hU]
    simp [Tests.fluctuationStatistic]
    exact hCD


section Good
variable {P : DirApproxParams} (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) (k : DirKLConsts)
  (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)

/-- All side conditions hold for the Dirac prior with the zero field, every history. -/
theorem side0 (hh : 0 ≤ h) (hEc : 0 ≤ Ec) (hR : 0 ≤ k.R) (hRn : 0 ≤ kn.R) (hRv : 0 ≤ kv.R)
    (hcs : 0 ≤ k.Ks) (hcf : 0 ≤ k.Kf) (hcCov : 0 ≤ k.cCov) (hcn : 0 ≤ kn.cCov) (hcv : 0 ≤ kv.cCov)
    (hL : 0 ≤ P.L) (hη : 0 ≤ kl.η)
    (hLL : 0 ≤ kl.L) (hCD : 0 ≤ kl.C0 * kl.D) (hK0 : 0 ≤ kl.K0) (hd1 : 0 ≤ kl.d1)
    (hprec : ∀ j : Fin (P.J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) P.a P.J j * 2 ^ 2 * kl.D ≤
      Posterior.conditioningPrecisionThreshold (kl.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (kl.c0 / 2) (kl.C0 + kl.c0) kl.rate))
    (σ : DirApproxV3KLSlot P) (q : E × DirApproxV3KLFlat P (Fin S.data.d)) :
    q ∈ dirKLAsmSide P0 P hJ hNv s h sc k kn kv Ec kl σ := by
  have hb1 : 0 ≤ k.cCov * Real.sqrt P.a * P.L := by positivity
  have hb2 : 0 ≤ kn.cCov * Real.sqrt P.a * P.L := by positivity
  have hb3 : 0 ≤ kv.cCov * Real.sqrt P.a * P.L := by positivity
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hKLLoc : ∀ z : E, dirKLKLLocFull P0 P s h sc kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 z := by
    intro z
    refine ⟨⟨fun j => ?_, hprec⟩, expmom0 _ _ _ _ hK0, ?_⟩
    · rw [cache0]
      exact mixedMom0 s z _ _ _ _ _ (lt_of_lt_of_le one_pos (Tests.one_le_approxKLScale hv1 P.J j)) hLL hCD
    · simpa [cache0, mean0] using hd1
  cases σ with
  | cache =>
    refine ⟨⟨mem_univ _, mem_univ _⟩, ?_⟩
    show ‖dirApproxV3Cache sc s q.1 - Channel.posteriorMean P0 s q.1‖ ≤ Ec
    simpa [cache0, mean0] using hEc
  | startCov =>
    refine ⟨⟨expmom0 _ _ _ _ hcs, ?_⟩, retErr0 _ _ _ _ hb1 _ _ _ _⟩
    show ‖dirApproxV3Cache sc s q.1 - Channel.posteriorMean P0 s q.1‖ ≤ k.R
    simpa [cache0, mean0] using hR
  | eulerCov l =>
    refine ⟨⟨⟨expmom0 _ _ _ _ hcf, fun _ => hKLLoc _⟩, ?_⟩, retErr0 _ _ _ _ hb1 _ _ _ _, fun _ => ?_⟩
    · show ‖dirApproxV3KLCenter P h (dirApproxV3Cache sc s q.1) l.succ - _‖ ≤ k.R
      simpa [dirApproxV3KLCenter, cache0, mean0] using hR
    · rw [klstat_eq]; simpa using hη
  | node kk i j =>
    refine ⟨⟨mem_univ _, fun _ => ?_⟩, fun _ => ?_⟩
    · show ‖dirKLNodeAnchor P hJ s h sc q.1 i j - _‖ ≤ kn.R
      simpa [dirKLNodeAnchor, cache0, mean0] using hRn
    · simp only [est0, estm0, sub_self, norm_zero]; exact hb2
  | auxCov kk p =>
    refine ⟨⟨expmom0 _ _ _ _ hcf, ?_⟩, retErr0 _ _ _ _ hb1 _ _ _ _⟩
    show ‖dirApproxV3LookAheadCenter h (dirApproxV3Cache sc s q.1) - _‖ ≤ k.R
    simpa [dirApproxV3LookAheadCenter, cache0, mean0] using hR
  | validation i j =>
    refine ⟨⟨mem_univ _, fun _ => ?_⟩, fun _ => ?_⟩
    · show ‖dirKLValAnchor P hNv s h sc q.1 i j - _‖ ≤ kv.R
      simpa [dirKLValAnchor, cache0, mean0] using hRv
    · simp only [est0, estm0, sub_self, norm_zero]; exact hb3

end Good

section Good2
variable {P : DirApproxParams} (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) (k : DirKLConsts)
  (kn kv : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)

lemma nodeBound0 (a L : ℝ) (kn : DirKLNodeConsts) (hc : 0 ≤ kn.c) (hκ : 0 ≤ kn.κp) (hC : 0 ≤ kn.cCov) (hL : 0 ≤ L)
    (u : ℝ) (x : E) (Pa : DirApproxParams) :
    0 ≤ dirKLNodeBound P0 Pa kn u x ∨ ¬ (0 ≤ Pa.L) := by
  by_cases hL' : 0 ≤ Pa.L
  · left
    unfold dirKLNodeBound
    have := Tests.approxMomProbeOffset_nonneg Pa.a kn.p kn.c kn.R kn.cCov Pa.L kn.κp hc hκ hC hL'
    have := Tests.approxMomProbeSlope_nonneg Pa.a kn.p kn.c kn.κp hc hκ
    positivity
  · right; exact hL'

theorem notBad0 (hκL : 0 ≤ P.κmom * P.L) (hL : 0 ≤ P.L) (hEc : 0 ≤ Ec) (hcn : 0 ≤ kn.c) (hκn : 0 ≤ kn.κp)
    (hcnC : 0 ≤ kn.cCov) (hcv : 0 ≤ kv.c) (hκv : 0 ≤ kv.κp) (hcvC : 0 ≤ kv.cCov) (hk0 : 0 ≤ kl.k0 P h)
    (σ : DirApproxV3KLSlot P) (q : E × DirApproxV3KLFlat P (Fin S.data.d)) :
    q ∉ dirKLAsmBad P0 P hJ hNv s h sc kn kv Ec kl σ := by
  have hbn : ∀ u (x : E), 0 ≤ dirKLNodeBound P0 P kn u x := by
    intro u x
    unfold dirKLNodeBound
    have := Tests.approxMomProbeOffset_nonneg P.a kn.p kn.c kn.R kn.cCov P.L kn.κp hcn hκn hcnC hL
    have := Tests.approxMomProbeSlope_nonneg P.a kn.p kn.c kn.κp hcn hκn
    positivity
  have hbv : ∀ u (x : E), 0 ≤ dirKLNodeBound P0 P kv u x := by
    intro u x
    unfold dirKLNodeBound
    have := Tests.approxMomProbeOffset_nonneg P.a kv.p kv.c kv.R kv.cCov P.L kv.κp hcv hκv hcvC hL
    have := Tests.approxMomProbeSlope_nonneg P.a kv.p kv.c kv.κp hcv hκv
    positivity
  cases σ with
  | node kk i j =>
    rintro ⟨⟨-, -⟩, hn⟩
    apply hn
    show ‖dirKLNodeEst P hJ s h sc q.1 (dirApproxV3KLToSeeds q.2) kk i j (q.2 (.node kk i j)) - _‖ ≤ _
    simp only [dirKLNodeEst, est0, mean0, sub_self, norm_zero]
    exact hbn _ _
  | validation i j =>
    rintro ⟨⟨-, -⟩, hn⟩
    apply hn
    show ‖dirKLValEst P hJ hNv s h sc q.1 (dirApproxV3KLToSeeds q.2) i j (q.2 (.validation i j)) - _‖ ≤ _
    simp only [dirKLValEst, est0, mean0, sub_self, norm_zero]
    exact hbv _ _
  | cache =>
    rintro ⟨-, hn⟩
    apply hn
    show ‖dirApproxV3Cache sc s q.1 - Channel.posteriorMean P0 s q.1‖ ≤ Ec
    simpa [cache0, mean0] using hEc
  | startCov =>
    rintro ⟨-, hn⟩
    apply hn
    show Real.sqrt (frobeniusSq (channelCovarianceMatrix P0 s q.1)) ≤ 3 * (P.κmom * P.L)
    rw [cov0, frob0]; simp; linarith
  | eulerCov l =>
    rintro ⟨-, hn | ⟨-, hn⟩⟩
    · apply hn
      show Tests.approxMomTarget P0 s (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache sc s q.1)
        (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache sc s q.1) l.succ) ≤ 11 * (P.κmom * P.L)
      rw [cache0, target0]; linarith
    · apply hn
      show (InformationTheory.klDiv (Channel.posterior P0 s q.1) (Channel.posterior P0 (s + 3 * h)
        (Tests.cachedEulerPoint q.1 (dirApproxV3Cache sc s q.1) (Real.exp (3 * h))))).toReal ≤ kl.k0 P h
      simp [post0]; exact hk0
  | auxCov kk p =>
    rintro ⟨-, hn⟩
    apply hn
    show Tests.approxMomTarget P0 s (Real.exp (3 * h)) (dirApproxV3Cache sc s q.1)
      (dirApproxV3VAuxPoint P hJ s h sc q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p) ≤ 11 * (P.κmom * P.L)
    rw [cache0, target0]; linarith

end Good2

section Decisions
open ScoreProgram

lemma runCov0 (u a : ℝ) (x c : E) (J : ℕ) (gs : Fin J → E × E) :
    (Tests.runCovarianceCached (Oracle.normalizedField sc) u a x c J gs).statistic = 0 := by
  rw [Tests.runCovarianceCached_statistic]
  simp [Tests.covarianceEstimateStatistic, Tests.rootMeanSquare, Tests.pairedCovarianceProbe, Tests.covarianceProbeEstimate, nf0']

lemma runCov0A (u a : ℝ) (x c : E) (J : ℕ) (G : Fin J → E) :
    (Tests.runCovarianceAntithetic (Oracle.normalizedField sc) u a x c J G).statistic = 0 := by
  unfold Tests.runCovarianceAntithetic Tests.covarianceRunAntithetic
  simp [runCov0]

lemma runMom0A (v : ℝ) (u a : ℝ) (x c' : E) (J : ℕ) (G : Fin J → E) :
    dirApproxMomentStatistic v (0 : E) (Tests.runCovarianceAntithetic (Oracle.normalizedField sc) u a x c' J G) = 0 := by
  unfold dirApproxMomentStatistic dirApproxFirstProbe
  rw [runCov0A]
  split_ifs <;> simp [Tests.runCovarianceAntithetic, Tests.covarianceRunAntithetic, Tests.runCovarianceCached, Tests.covarianceProbeEstimate, nf0']

lemma res0 {J Nv : ℕ} (dZ : Fin J → Fin (Nv + 1) → E) (hd : dZ = fun _ _ => 0) :
    approxResidualStatistic dZ (fun _ _ => (0 : E)) = 0 := by
  subst hd
  simp [approxResidualStatistic]

lemma grid0 {J n : ℕ} (s : ℝ) (cache : E) (a : ℝ) (node : Fin J → Fin n → ℝ) (pt : Fin J → Fin n → E)
    (g : Fin J → Fin n → E) :
    dirApproxV3GridValues s cache a node pt sc g = fun _ _ => 0 := by
  funext i j
  simp [dirApproxV3GridValues, dirApproxV3GridValue, Tests.covarianceProbeEstimate, nf0']

lemma round0 (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z : E) (previous : CoarseStored P.J (Fin S.data.d))
    (g : Fin P.J → Fin P.J → E) :
    dirApproxV3RoundData hJ s h z (0 : E) P.a sc previous g = fun _ _ => 0 := by
  funext i j
  simp [dirApproxV3RoundData, grid0]

lemma stored0 (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ) (z : E) (g : ℕ → Fin P.J → Fin P.J → E) (k : ℕ) :
    ∃ d : CoarseStored P.J (Fin S.data.d), dirApproxV3StoredRecurrence hJ s h z (0 : E) P.a sc g k = d ∧
      (∀ d' : CoarseArray P.J (Fin S.data.d), d = some d' → d' = fun _ _ => 0) := by
  induction k with
  | zero => exact ⟨none, rfl, by simp⟩
  | succ k ih =>
    refine ⟨_, rfl, ?_⟩
    intro d' hd'
    simp only [dirApproxV3StoredRecurrence, Option.some.injEq] at hd'
    rw [← hd']
    exact round0 P hJ s h z _ _

theorem wit_resid (P : DirApproxParams) (hκ : 0 ≤ P.κres * P.ε) (s h : ℝ) (z : E) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (sd : DirApproxV3KLSeeds P (Fin S.data.d)) :
    dirApproxV3KLResidualDecision P hJ hNv s h sc z sd = true := by
  unfold dirApproxV3KLResidualDecision dirApproxV3ResidualDecision dirApproxV3VResidualStat dirApproxV3ResidualPotentialRecord
  simp only [cache0]
  have hz : approxResidualStatistic
      (dirApproxValDerivative hJ hNv s h (0 : E)
        (dirApproxV3VStoredBefore P hJ s h sc z sd.toV3 P.K) )
      (dirApproxV3GridValues s (0 : E) P.a (dirApproxValNode hNv s h)
        (dirApproxValPoint hJ hNv s h z (0 : E) (dirApproxV3VStoredBefore P hJ s h sc z sd.toV3 P.K))
        sc sd.toV3.residual) = 0 := by
    rw [grid0]
    apply res0
    funext i j
    obtain ⟨d, hd, hd'⟩ := stored0 P hJ s h z sd.toV3.rounds P.K
    simp only [dirApproxV3VStoredBefore, cache0, hd]
    unfold dirApproxValDerivative dirApproxCandidateDerivative
    cases d with
    | none => simp
    | some d' =>
      have := hd' d' rfl
      subst this
      simp [lobattoInterpolate, vectorInterpolate]
  rw [hz]
  simpa [approxAccepts] using hκ

lemma klstat0 (P : DirApproxParams) (s h : ℝ) (z : E) (sd : DirApproxV3KLSeeds P (Fin S.data.d)) :
    Tests.approxKLFieldStatistic (Oracle.normalizedField sc) s (Real.exp (3 * h)) P.a P.J P.Jcov z 0 sd.gauss ≤ 0 := by
  unfold Tests.approxKLFieldStatistic
  by_cases hn : 0 < P.Jcov
  · apply Tests.approxKLMedian_le _ hn
    intro i
    unfold Tests.approxKLFieldReplica Tests.approxKLReplica Tests.approxKLNodeComponent Tests.approxKLComponent
      Tests.approxKLZeta Tests.approxKLProbe Tests.covarianceProbeEstimate
    simp [nf0']
  · have : P.Jcov = 0 := by omega
    simp [Tests.approxKLMedian, this]

theorem wit_decisions (P : DirApproxParams) (hκm : 0 ≤ P.κmom * P.L) (hκk : 0 ≤ P.κmix * P.ℓmix)
    (hκr : 0 ≤ P.κres * P.ε) (s h : ℝ) (z : E) (hJ : 2 ≤ P.J)
    (sd : DirApproxV3KLSeeds P (Fin S.data.d)) :
    ∀ σ : DirApproxV3KLSlot P, dirApproxV3KLDecision P hJ s h sc z sd σ = true := by
  intro σ
  have hEuler : ∀ l : Fin (P.J + 1), approxAccepts (dirApproxV3KLVEulerStat P s h sc z sd l) P.κmom P.L = true := by
    intro l
    simp only [dirApproxV3KLVEulerStat, dirApproxV3KLEulerRecordOf, dirApproxV3KLCovRecordOf, cache0, runMom0A]
    simpa [approxAccepts] using hκm
  cases σ with
  | cache => rfl
  | startCov =>
    simp only [dirApproxV3KLDecision, dirApproxV3KLVStart, dirApproxV3KLCovRecordOf, cache0, runCov0A]
    simpa [approxAccepts] using hκm
  | eulerCov l =>
    simp only [dirApproxV3KLDecision, hEuler l, Bool.true_and]
    split_ifs
    · have := klstat0 P s h z sd
      rw [dirApproxV3KLVKLDecision]
      have e := dirApproxV3KLStatistic_eq_field P s h z sd sc (dirApproxV3Cache sc s z)
      simp only [dirApproxV3KLAccept]
      rw [cache0] at e
      rw [dirApproxV3KLVStart, dirApproxV3KLVEulerRecords, cache0, e]
      simp only [approxAccepts, decide_eq_true_eq]
      linarith
    · rfl
  | node k i j => rfl
  | auxCov k p =>
    simp only [dirApproxV3KLDecision, dirApproxV3KLVAuxStat, dirApproxV3KLCovRecordOf, cache0, runMom0A]
    simpa [approxAccepts] using hκm
  | validation i j => rfl

theorem wit_accepted (P : DirApproxParams) (hκm : 0 ≤ P.κmom * P.L) (hκk : 0 ≤ P.κmix * P.ℓmix)
    (hκr : 0 ≤ P.κres * P.ε) (ha : 0 < P.a) (s h : ℝ) (z : E) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (sd : DirApproxV3KLSeeds P (Fin S.data.d)) :
    (dirApproxV3KLCoarsePotential P hJ hNv s h z sd sc).accepted = true :=
  (dirApproxV3KL_accepted_iff P hJ hNv s h sc z sd ha).2
    ⟨wit_decisions P hκm hκk hκr s h z hJ sd, wit_resid P hκr s h z hJ hNv sd⟩

end Decisions

lemma frobM0 : Posterior.frobeniusSq (0 : Matrix (Fin S.data.d) (Fin S.data.d) ℝ) = 0 := by
  simp [Posterior.frobeniusSq]

lemma meanOff0 (s v : ℝ) (z x : E) : Tests.testedMeanOffset P0 s v z x = 0 := by
  simp [Tests.testedMeanOffset, Tests.testedBaseMean, mean0]

lemma baseCov0 (s v : ℝ) (x : E) : Tests.testedBaseCovariance P0 s v x = 0 := by
  unfold Tests.testedBaseCovariance; rw [cov0]; ext i j; simp

lemma auxCert0 (s v L : ℝ) (hL : 0 ≤ L) (z x : E) : RhoStar.AuxMomentCert P0 s v L z x := by
  have h2 : Tests.testedSecondMomentMatrix P0 s v z x = 0 := by
    unfold Tests.testedSecondMomentMatrix
    rw [baseCov0, meanOff0]
    funext i j
    simp [Tests.meanOffsetMatrix]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, frobM0]; simp; positivity
  · rw [baseCov0, frobM0]; simp; positivity
  · rw [meanOff0]; simp; positivity

/-- WideCert with m = J for the Dirac prior at 0, at every h and every z. -/
theorem wit_wide (s h : ℝ) (z : E) :
    WideCert P0 S.sched.common.two_le_J s h S.X.Cstar (S.tol h) S.L2 S.d1 z S.J where
  exp_start := expmom0 _ _ _ _ (by have := S.sched.common.one_lt_d1; show 0 ≤ 16 * S.d1; linarith)
  exp_euler := expmom0 _ _ _ _ (by have := S.sched.common.one_lt_d1; show 0 ≤ 16 * S.d1; linarith)
  cov_start := by
    rw [cov0, frob0]; simp
    have := S.tol_pos h; positivity
  cov_euler := by
    rw [cov0, frob0]; simp
    have := S.tol_pos h; positivity
  mean_euler := by
    rw [meanOff0]; simp
    have := S.tol_pos h; positivity
  kl_euler := by
    rw [post0, post0, InformationTheory.klDiv_self]; simp
  aux := fun k hk a => ⟨auxCert0 _ _ _ (by have := S.tol_pos h; positivity) _ _,
    expmom0 _ _ _ _ (by have := S.sched.common.one_lt_d1; show 0 ≤ 16 * S.d1; linarith)⟩


lemma out0 (t : ℝ) : Channel.outputLaw P0 t = stdGaussian E := by
  unfold Channel.outputLaw Channel.scaledOutput
  rw [Measure.dirac_prod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

lemma scoreErr0 (s w a : ℝ) (x : E) :
    Tests.klScoreError P0 (Oracle.normalizedField sc) s w a x = 0 := by
  simp [Tests.klScoreError, nf0', mean0']

lemma scoreErr0' (s w a : ℝ) :
    Tests.klScoreError P0 (Oracle.normalizedField sc) s w a = fun _ => 0 := funext (scoreErr0 s w a)

lemma hyp0 (s vp ah L c C0 tb Bδ ε : ℝ) (J : ℕ) (hC0 : 1 ≤ C0) (hc : 0 ≤ c) (hL : 0 < L) (htb : 0 ≤ tb)
    (hB : 0 ≤ Bδ) :
    Tests.KLScoreHyp P0 (Oracle.normalizedField sc) (Channel.outputLaw P0 s) s vp ah L c C0 tb Bδ ε J (fun z => z)
      (fun z => dirApproxV3Cache sc s z) (fun _ => id) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Filter.Eventually.of_forall fun x => ?_
    simp [Tests.klPreShift, Oracle.estimateHistoryShift, Oracle.queryComparisonShift, Tests.klDisplacement, cache0, mean0,
      Tests.cachedEulerPoint]
    positivity
  · intro j
    refine Filter.Eventually.of_forall fun x => ?_
    simp [cov0, Matrix.trace, Matrix.diag]; exact htb
  · intro j
    rw [Measure.map_id, out0, out0, Measure.le_iff']
    intro t
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left (zero_le) (ENNReal.one_le_ofReal.2 hC0)
  · intro j
    refine Filter.Eventually.of_forall fun x => ?_
    simp [Oracle.bridgeDisplacement, Tests.klDisplacement, cache0, Tests.cachedEulerPoint]
    exact hB
  · intro j
    rw [scoreErr0']; exact measurable_const
  · intro j
    rw [scoreErr0']; exact MeasureTheory.MemLp.zero
  · intro j
    simp only [scoreErr0]; simp; positivity

lemma hass0 (umax ε : ℝ) (hε : 0 ≤ ε) : ScoreErrorAssumption P0 (Oracle.normalizedField sc) umax ε := by
  intro t _
  simp only [Tests.meanHistoryScoreError, nf0', mean0', out0]
  simp

noncomputable abbrev hc0 : ℝ := S.hC
noncomputable abbrev NN : ℕ := S.J - 1
lemma hNJ' : S.J = NN + 1 := (Nat.sub_add_cancel S.sched.common.J_pos).symm

noncomputable def fail0 (kn kv : DirKLNodeConsts) (k : DirKLConsts) (kl : DirKLKLParams) (s : ℝ)
    (hη : kl.η = (1 / S.L1) / S.L2) :
    DirApproxV3KLFailInputs S hc0 P0 (Channel.outputLaw P0 s) s sc k kn kv kl where
  RetAll := ∅
  umax := ∑ e : DirApproxV3KLEval (schedParams S hc0), |dirApproxV3KLEvalTime (schedParams S hc0).a
      (dirApproxV3KLSlotTime (schedParams S hc0) (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0) e|
  εsc := 1
  hass := hass0 _ _ zero_le_one
  hu := fun e => (le_abs_self _).trans (Finset.single_le_sum (f := fun e : DirApproxV3KLEval (schedParams S hc0) =>
    |dirApproxV3KLEvalTime (schedParams S hc0).a
      (dirApproxV3KLSlotTime (schedParams S hc0) (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0) e|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  Cd := 1
  hCd := zero_le_one
  hdom := fun e => by
    simp [Oracle.restrictedQueryLaw, dirKLAsmRetainedE]
    exact Measure.zero_le _
  L := 1
  c := 1
  Cn := 1
  traceBudget := 0
  Bδ := 0
  ϑ := 1 / S.L1
  hL := one_pos
  hc0 := one_pos
  hCn := zero_le_one
  hT := le_rfl
  hB := le_rfl
  hϑ := by have := S.L1_pos; positivity
  hη := hη
  barX := fun _ => id
  hb := fun _ => measurable_id
  hyp := hyp0 s _ _ _ _ _ _ _ _ _ le_rfl zero_le_one zero_lt_one le_rfl le_rfl
  hRet := fun q hq => absurd hq (Set.notMem_empty _)

noncomputable abbrev Pc : DirApproxParams := schedParams S hc0

noncomputable def kS : DirKLConsts where
  p := S.L1
  C₀ := 1
  rate := 1
  D := 12 * S.d2
  B := 3
  R := Real.sqrt S.d2
  κp := S.X.κp
  cCov := S.X.cCov
  cs := 1 / 32
  Ks := 16 * S.d1
  cf := 1 / 32
  Kf := 16 * S.d1

noncomputable def Knode : ℝ :=
  3 * ((1 / 240) * (1 / 2 * S.Ec hc0 ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * S.tol hc0) (16 * S.d1) (coarseTrajectoryQ (NN + 1) S.L2)
        (coarseTrajectoryDelta (NN + 1) S.L2 hc0 (S.tol hc0) S.X.Cstar) (S.Ec hc0)) +
      (S.Ec hc0 + 4 * dirWireDataBound NN S.L2 (S.tol hc0) (S.Ec hc0) (S.epsN hc0) * hc0) ^ 2

noncomputable def knS : DirKLNodeConsts where
  p := S.L1
  c := 1 / 2880
  K := Knode
  R := Real.sqrt (23040 * Knode)
  κp := S.X.κp
  cCov := S.X.cCov

lemma hFr0 : DirApproxV3KLFraction S (1 / S.L1) :=
  ⟨by have := S.L1_pos; positivity, by have := S.L1_pos; field_simp; exact le_refl _⟩

noncomputable abbrev klS : DirKLKLParams := schedKLParams S hc0 (1 / S.L1) (1 / 32) 0 0

lemma klS_eta : klS.η = (1 / S.L1) / S.L2 := rfl


lemma one_le_sqrt2 : (1:ℝ) ≤ Real.sqrt 2 := by
  rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)

lemma kS_guards : DirKLMomGuards (schedParams S hc0) kS (1 / 32) (16 * S.d1) := by
  have G := SchedGuards.momGuards S (le_refl S.hC)
  have hR0 : 0 ≤ Posterior.conditioningCoarseComparisonRadius (1 / 32) 1 1 (12 * S.d2) S.L1 3 :=
    Real.sqrt_nonneg _
  refine
    { hJ := G.hJ, ha := G.ha, hp := G.hp, hc := by norm_num, hrate := G.hrate, hD := G.hD, hK1 := G.hK1,
      hKD := G.hKD, hprec := G.hprec, hB := G.hB, hfloor := G.hfloor, hR := G.hR, hlikelihood := G.hlikelihood,
      hcut := G.hcut, hκp := G.hκp, hRrad := G.hRrad, hL := G.hL, hCov := G.hCov, hκ := G.hκ, hθ := ?_,
      hE := ?_, hρ := G.hρ }
  · have : Tests.covarianceTestTheta (schedParams S S.hC).a kS.p (1 / 32) kS.C₀ kS.rate kS.D kS.B ≤ 1 / 8 := G.hθ
    unfold Tests.covarianceTestTheta at this
    unfold Tests.covarianceTestThetaA
    have hp : 0 ≤ Real.sqrt (schedParams S S.hC).a * kS.p := by
      have := G.ha; have := G.hp; show 0 ≤ _ * S.L1; positivity
    have h1 := mul_le_mul_of_nonneg_left one_le_sqrt2 (by positivity : 0 ≤ 144 * (Real.sqrt (schedParams S S.hC).a * kS.p *
        Posterior.conditioningCoarseComparisonRadius (1 / 32) kS.C₀ kS.rate kS.D kS.p kS.B))
    nlinarith [h1]
  · have : Tests.covarianceTestAdditiveError kS.p kS.rate kS.cCov (schedParams S S.hC).L ≤
        (schedParams S S.hC).κmom * (schedParams S S.hC).L / 4 := G.hE
    unfold Tests.covarianceTestAdditiveError at this
    unfold Tests.covarianceTestAdditiveErrorA
    have hL : 0 ≤ (schedParams S S.hC).L := le_trans zero_le_one G.hL
    have he : 0 ≤ Real.exp (-kS.rate * kS.p) := (Real.exp_pos _).le
    have hc : 0 ≤ kS.cCov := G.hCov
    nlinarith [mul_le_mul_of_nonneg_left one_le_sqrt2 (by positivity : 0 ≤ 2 * Real.exp (-kS.rate * kS.p)),
      mul_le_mul_of_nonneg_left one_le_sqrt2 (by positivity : 0 ≤ kS.cCov * (schedParams S S.hC).L)]

lemma hEcK0 : S.X.cCov * Real.sqrt (S.prec hc0) * S.tol hc0 ≤ S.Ec hc0 := by
  unfold DirApproxSchedData.Ec Tests.approxMomProbeOffset
  have hs := Tests.approxMomProbeSlope_nonneg (S.prec hc0) S.L1 (1 / 32) S.X.κp (by norm_num)
    (by linarith [S.X.κp_gt])
  have h1 : 0 ≤ Tests.approxMomProbeSlope (S.prec hc0) S.L1 (1 / 32) S.X.κp * Real.exp (-(1 / 32) * Real.sqrt S.d2 ^ 2 / 8) :=
    mul_nonneg hs (Real.exp_pos _).le
  have h2 : 0 ≤ Tests.approxMomProbeSlope (S.prec hc0) S.L1 (1 / 32) S.X.κp * (3 * (S.X.κ * S.tol hc0)) := by
    have := S.X.κ_pos; have := S.tol_pos hc0
    exact mul_nonneg hs (by positivity)
  linarith

lemma hh2_0 : hc0 ≤ 1 / 2 := by
  have h3 := S.three_h_le_log_two S2_hF_le_hC (le_refl S.hC)
  have := Real.log_two_lt_d9
  linarith

lemma hκL0 : 4 * hc0 * (3 * max 1 (632 * (12 * S.tol hc0))) ≤ 1 / 4 := by
  have hh : 0 < hc0 := S.sched.hC_pos
  have ht1 : (1 : ℝ) ≤ S.tol hc0 := S.sched.retainedCal_one_le_tolerance (le_refl S.hC)
  have hLle : 3 * max 1 (632 * (12 * S.tol hc0)) ≤ 23000 * S.tol hc0 := by
    have : max 1 (632 * (12 * S.tol hc0)) = 632 * (12 * S.tol hc0) := max_eq_right (by linarith)
    rw [this]; linarith
  have := S.h_mul_L_le_small' hh hLle
  nlinarith

lemma hcρJ0 : S.A.cRho ≤ ((NN + 1 : ℕ) : ℝ) / 20 := by
  have h1 := S.A.cRho_le_one
  have h2 : (S.J : ℝ) ≥ S.c.C0 * S.L1 := (S.sched.common.J_bounds).1
  have h3 := S.c.one_le_C0
  have h4 := S.L1_ge
  have : ((NN + 1 : ℕ) : ℝ) = (S.J : ℝ) := by rw [← hNJ']
  rw [this]; nlinarith

lemma hk0_0 : klS.k0 Pc hc0 ≤ S.j0 hc0 := by
  unfold DirKLKLParams.k0 DirApproxSchedData.j0
  have h3 : Tests.klDyadicLower klS.κ klS.K0 klS.d1 hc0 = 0 := by
    show Tests.klDyadicLower (1 / 32) 0 0 hc0 = 0
    simp [Tests.klDyadicLower, Tests.klDyadicK]
  rw [h3]
  have hL1 := S.L1_ge
  have hL2 := S.L2_pos
  have hB : 0 ≤ Real.exp 1 * Tests.mixedTimeSourceBudget hc0 S.L1 (1 / 32) 1 1 (12 * S.d2) (12 * S.tol hc0) := by
    have h1 := S.sched.hC_pos
    have h2 := S.L1_pos
    have h5 : 0 < S.tol hc0 := S.sched.tolerance_pos hc0
    have h6 := S.d2_pos
    unfold Tests.mixedTimeSourceBudget
    positivity
  have e1 : Pc.κmix * Pc.ℓmix = S.X.κmix * (1 / S.L2) := rfl
  have e2 : klS.η = (1 / S.L1) / S.L2 := rfl
  have e3 : klS.δ = (1 / S.L1) / S.L2 := rfl
  rw [e1, e2, e3]
  have hh : (1 / S.L1) / S.L2 + (1 / S.L1) / S.L2 ≤ 1 / (4 * S.L2) := by
    rw [← add_div, div_le_div_iff₀ hL2 (by positivity)]
    have : 1 / S.L1 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  linarith

section Num
lemma hCtol : hc0 * S.tol hc0 = 1 / S.L2 ^ 4 := S.step_mul_tol S2_hF_le_hC

lemma n0L1_pos : 0 < S.sched.n0 + S.L1 := add_pos S.sched.n0_pos S.L1_pos

lemma tolC : S.tol hc0 = (S.sched.n0 + S.L1) * S.L2 ^ 3 := by
  have h1 := hCtol
  have h2 := n0L1_pos
  have h3 := S.L2_pos
  have h4 : hc0 = 1 / ((S.sched.n0 + S.L1) * S.L2 ^ 7) := rfl
  have hne : hc0 ≠ 0 := S.sched.hC_pos.ne'
  have h5 : S.tol hc0 = (1 / S.L2 ^ 4) / hc0 := by
    rw [← h1]; field_simp
  rw [h5, h4]; field_simp

lemma aC : S.prec hc0 = S.c.ca / (S.d2 * S.L2 ^ 7) := by
  have h2 := n0L1_pos
  have h3 := S.L2_pos
  have h6 := S.d2_pos
  show S.sched.precision hc0 = _
  unfold ReferenceSchedule.precision ReferenceSchedule.barH ReferenceSchedule.eta
  rw [max_eq_left (by exact S2_hF_le_hC)]
  show S.c.ca * ((S.sched.n0 + S.L1) / S.d2) * (1 / ((S.sched.n0 + S.L1) * S.L2 ^ 7)) = _
  field_simp

lemma d1_le_sq : S.d1 ≤ (S.sched.n0 + S.L1) ^ 2 := by
  have h1 := S.sched.sqrt_dstar_le
  have h2 : S.sched.common.problem.dstar ≤ S.sched.n0 ^ 2 := by
    have := S.sched.common.problem.one_le_dstar
    calc _ = Real.sqrt S.sched.common.problem.dstar ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have h3 := S.sched.n0_pos
  have h4 := S.L1_pos
  have h5 : 1 ≤ S.L1 := by linarith [S.L1_ge]
  show S.sched.common.problem.dstar + S.L1 ≤ _
  nlinarith

lemma n0L1_le_d1 : S.sched.n0 + S.L1 ≤ S.d1 := S.sched.retainedCal_n0_add_L1_le_d1
end Num

section Num2

lemma hκp_le : 4225 * S.X.κp ≤ S.L1 :=
  S.K_le_L1 (K := 4225 * S.X.κp) (le_dirApproxKlMin (by
    have := (dirApproxM_ge S.X).2.1
    nlinarith [(dirApproxM_ge S.X).1]))

lemma hM_big : 1.2e12 * S.L1 ^ 2 ≤ S.L2 := by
  have h8 := S.L1_pow_eight_le_L2
  have hx := S.L1_ge
  have h6 : (104:ℝ) ^ 6 ≤ S.L1 ^ 6 := pow_le_pow_left₀ (by norm_num) hx 6
  have : S.L1 ^ 8 = S.L1 ^ 6 * S.L1 ^ 2 := by ring
  nlinarith [sq_nonneg S.L1]

lemma hεnB_gen (kn : DirKLNodeConsts) (hp : kn.p = S.L1) (hc : kn.c = 1 / 2880) (hκ : kn.κp = S.X.κp)
    (hC : kn.cCov = S.X.cCov) :
    dirKLNodeBoundAt Pc kn (632 * (12 * S.tol hc0)) ≤ S.epsN hc0 := by
  have hx := S.L1_ge
  have hk := hκp_le
  have hM := hM_big
  have ht1 : (1:ℝ) ≤ S.tol hc0 := S.sched.retainedCal_one_le_tolerance (le_refl S.hC)
  have hsa : Real.sqrt (S.prec hc0) * S.tol hc0 = S.E hc0 / S.L2 :=
    S.sched.retainedCal_sqrt_precision_mul_tolerance hc0
  have hE0 : 0 ≤ S.E hc0 := S.sched.retainedCal_E_nonneg hc0
  have hL2 := S.L2_pos
  have hepsN : S.epsN hc0 = S.E hc0 := by
    show S.A.Kest * S.E hc0 = S.E hc0
    show (1:ℝ) * S.E hc0 = S.E hc0
    ring
  have ha0 := S.prec_pos hc0
  have hκ0 : 0 < S.X.κp := by linarith [S.X.κp_gt]
  have hsq0 : 0 ≤ Real.sqrt (S.prec hc0) := Real.sqrt_nonneg _
  have hEeq : S.E hc0 = S.L2 * (Real.sqrt (S.prec hc0) * S.tol hc0) := by rw [hsa]; field_simp
  have hcC1 : S.X.cCov ≤ 1 := by linarith [S.X.cCov_le, S.X.κ_le]
  have hcC0 := S.X.cCov_pos
  unfold dirKLNodeBoundAt Tests.approxMomProbeOffset Tests.approxMomProbeSlope
  rw [hp, hc, hκ, hC, hepsN, hEeq]
  show S.X.κp * (32 * (1 + 1 / (1 / 2880)) * Real.sqrt (S.prec hc0 * S.L1)) *
        Real.exp (-(1 / 2880) * kn.R ^ 2 / 8) + S.X.cCov * Real.sqrt (S.prec hc0) * S.tol hc0 +
      S.X.κp * (32 * (1 + 1 / (1 / 2880)) * Real.sqrt (S.prec hc0 * S.L1)) * (632 * (12 * S.tol hc0)) ≤ _
  have hexp : Real.exp (-(1 / 2880) * kn.R ^ 2 / 8) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ kn.R ^ 2 := sq_nonneg _
    nlinarith
  have hsx : Real.sqrt (S.prec hc0 * S.L1) ≤ Real.sqrt (S.prec hc0) * S.L1 := by
    rw [Real.sqrt_mul ha0.le]
    have : Real.sqrt S.L1 ≤ S.L1 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    exact mul_le_mul_of_nonneg_left this hsq0
  set sa := Real.sqrt (S.prec hc0) with hsa_def
  set t := S.tol hc0 with ht_def
  set x := S.L1 with hx_def
  set s0 := Real.sqrt (S.prec hc0 * x) with hs0
  have hs00 : 0 ≤ s0 := Real.sqrt_nonneg _
  have e1 : S.X.κp * (32 * (1 + 1 / (1 / 2880)) * s0) * Real.exp (-(1 / 2880) * kn.R ^ 2 / 8) ≤
      S.X.κp * (32 * 2881 * (sa * x)) * 1 := by
    have : (1 + 1 / (1 / 2880 : ℝ)) = 2881 := by norm_num
    rw [this]
    have h2 : s0 ≤ sa * x := hsx
    apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) hκ0.le
  have e2 : S.X.κp * (32 * (1 + 1 / (1 / 2880)) * s0) * (632 * (12 * t)) ≤
      S.X.κp * (32 * 2881 * (sa * x)) * (7584 * t) := by
    have : (1 + 1 / (1 / 2880 : ℝ)) = 2881 := by norm_num
    rw [this]
    have h2 : s0 ≤ sa * x := hsx
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) hκ0.le
  have hsat : 0 ≤ sa * t := by positivity
  have e3 : S.X.cCov * sa * t ≤ 1 * (sa * t) := by nlinarith
  have key : S.X.κp * (32 * 2881 * (sa * x)) * 1 + S.X.κp * (32 * 2881 * (sa * x)) * (7584 * t) +
      1 * (sa * t) ≤ S.L2 * (sa * t) := by
    have h1 : S.X.κp * x ≤ x * x / 4225 := by nlinarith
    have h2 : S.X.κp * (32 * 2881 * (sa * x)) * 1 ≤ S.X.κp * (32 * 2881 * (sa * x)) * t := by
      apply mul_le_mul_of_nonneg_left ht1 (by positivity)
    have h3 : S.X.κp * (32 * 2881 * (sa * x)) * t + S.X.κp * (32 * 2881 * (sa * x)) * (7584 * t) =
        (S.X.κp * x) * (sa * t) * (32 * 2881 * 7585) := by ring
    have h4 : (S.X.κp * x) * (sa * t) * (32 * 2881 * 7585) ≤ (x * x / 4225) * (sa * t) * (32 * 2881 * 7585) := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_right h1 hsat
    have h5 : (x * x / 4225) * (32 * 2881 * 7585) ≤ S.L2 - 1 := by nlinarith
    have h6 : (x * x / 4225) * (sa * t) * (32 * 2881 * 7585) ≤ (S.L2 - 1) * (sa * t) := by
      have : (x * x / 4225) * (sa * t) * (32 * 2881 * 7585) = ((x * x / 4225) * (32 * 2881 * 7585)) * (sa * t) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h5 hsat
    nlinarith
  linarith

end Num2

section Num3

theorem compBoundsX : DirApproxCompBounds S.A where
  CL_ge := by show (1 : ℝ) ≤ 11; norm_num
  Kest_ge := by show (1 : ℝ) ≤ 1; norm_num
  Cres_ge := by show 2 * (176 : ℝ) ≤ 352; norm_num
  Cpoly_ge := prefactor_le_cpoly


theorem compExtraX : DirApproxCompExtra S.c := by
  show DirApproxCompExtra (c3 cBase AA XX)
  have h1 : (preC cBase AA XX).CL1 ≤ (c3 cBase AA XX).CL1 :=
    (calibrateRetained_ge (preC cBase AA XX) AA).2.2.trans (c3_CL1_ge_c1 cBase AA XX)
  have h2 : cBase.CL1 ≤ (preC cBase AA XX).CL1 := le_max_left _ _
  have h3 : 32 * Real.sqrt (Posterior.interpolationRemainderConstant 2) ≤ cBase.CL1 := le_max_right _ _
  unfold DirApproxCompExtra
  linarith


noncomputable abbrev c2 : ℝ := Posterior.interpolationRemainderConstant 2

lemma c2_pos : 0 < c2 := by
  have := interpolationRemainderConstant_two_ge_134
  show 0 < Posterior.interpolationRemainderConstant 2
  linarith

lemma c2_le : c2 ≤ S.L1 ^ 2 / 1024 := by
  have h := compExtraX
  have h1 : 32 * Real.sqrt c2 ≤ S.c.CL1 := h
  have h2 : S.c.CL1 ≤ S.L1 := S.CL1_le_L1
  have hs : 0 ≤ Real.sqrt c2 := Real.sqrt_nonneg _
  have hsq : Real.sqrt c2 ^ 2 = c2 := Real.sq_sqrt c2_pos.le
  have : 32 * Real.sqrt c2 ≤ S.L1 := h1.trans h2
  nlinarith

lemma J_ge : S.L1 ≤ (S.J : ℝ) := by
  have h2 : (S.J : ℝ) ≥ S.c.C0 * S.L1 := (S.sched.common.J_bounds).1
  have h3 := S.c.one_le_C0
  have h4 := S.L1_pos
  nlinarith

lemma J_le2 : (S.J : ℝ) ≤ 2 * S.L1 ^ 2 := by
  have h1 := S.J_le
  have h2 := S.C0_sq_le
  have hx := S.L1_ge
  have h3 := S.c.one_le_C0
  have hC : S.c.C0 ≤ S.L1 := by nlinarith
  nlinarith

lemma Cs_le : S.X.Cstar ≤ S.L1 :=
  S.K_le_L1 (K := S.X.Cstar) (le_dirApproxKlMin (by
    have := (dirApproxM_ge S.X).2.2.2.2.2.2.1
    nlinarith [(dirApproxM_ge S.X).1]))

lemma A_le : coarseTrajectoryA ≤ 600 * S.L1 := by
  have h := compExtraX
  have h1 : 32 * Real.sqrt c2 ≤ S.c.CL1 := h
  have h2 : S.c.CL1 ≤ S.L1 := S.CL1_le_L1
  have hs : 0 ≤ Real.sqrt c2 := Real.sqrt_nonneg _
  have h6 : Real.sqrt (6 * c2) ≤ 2.45 * Real.sqrt c2 := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 6 ≤ 2.45 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this hs
  unfold coarseTrajectoryA
  have : 6912 * Real.sqrt (6 * c2) ≤ 6912 * (2.45 * Real.sqrt c2) :=
    mul_le_mul_of_nonneg_left h6 (by norm_num)
  nlinarith

lemma M_pow (k : ℕ) (hk : k ≤ 8) : S.L1 ^ k ≤ S.L2 := S.L1_pow_le_L2 (by have := S.CL2_ge_eight; omega)

end Num3

section Abs

lemma pow_ge_self (M : ℝ) (hM : 1 ≤ M) (k : ℕ) (hk : 1 ≤ k) : M ≤ M ^ k := by
  calc M = M ^ 1 := (pow_one M).symm
    _ ≤ M ^ k := pow_le_pow_right₀ hM hk

lemma yu_bound (M y T Q c2' J : ℝ) (hM : 1e16 ≤ M) (hy : 0 < y) (hyT : y * T = 1 / M ^ 4) (hy7 : y ≤ 1 / M ^ 7)
    (hQ : Q = 16 * J ^ 3 / M) (hc2J : c2' * J ^ 3 ≤ M / 128) (hc2 : 0 ≤ c2') (hJ : 0 ≤ J) (hT : 0 < T) :
    y * Real.sqrt (128 * c2' * Q * (12 * T)) ≤ 1 / 100 := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hR0 : 0 ≤ 128 * c2' * Q * (12 * T) := by positivity
  have hsq : (y * Real.sqrt (128 * c2' * Q * (12 * T))) ^ 2 = y ^ 2 * (128 * c2' * Q * (12 * T)) := by
    rw [mul_pow, Real.sq_sqrt hR0]
  have hTy : T * y ^ 2 = y * (1 / M ^ 4) := by rw [← hyT]; ring
  have hy11 : y * (1 / M ^ 4) ≤ 1 / M ^ 11 := by
    calc y * (1 / M ^ 4) ≤ (1 / M ^ 7) * (1 / M ^ 4) := by
          apply mul_le_mul_of_nonneg_right hy7 (by positivity)
      _ = 1 / M ^ 11 := by field_simp
  have hc : y ^ 2 * (128 * c2' * Q * (12 * T)) = 24576 * (c2' * J ^ 3) * (T * y ^ 2) / M := by
    rw [hQ]; field_simp; ring
  have hM11 : M ≤ M ^ 11 := pow_ge_self M hM1 11 (by norm_num)
  have hfin : y ^ 2 * (128 * c2' * Q * (12 * T)) ≤ 1 / 10000 := by
    rw [hc]
    have h1 : 24576 * (c2' * J ^ 3) * (T * y ^ 2) ≤ 24576 * (M / 128) * (1 / M ^ 11) := by
      have hTy0 : 0 ≤ T * y ^ 2 := by positivity
      have : T * y ^ 2 ≤ 1 / M ^ 11 := by rw [hTy]; exact hy11
      have hcj0 : 0 ≤ c2' * J ^ 3 := by positivity
      calc 24576 * (c2' * J ^ 3) * (T * y ^ 2) ≤ 24576 * (M / 128) * (T * y ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hTy0
            linarith
        _ ≤ 24576 * (M / 128) * (1 / M ^ 11) := by
            apply mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : 24576 * (M / 128) * (1 / M ^ 11) / M = 192 / M ^ 11 := by field_simp; ring
    have h3 : 192 / M ^ 11 ≤ 192 / M := by
      apply div_le_div_of_nonneg_left (by norm_num) hM0 hM11
    have h4 : 192 / M ≤ 1 / 10000 := by
      rw [div_le_div_iff₀ hM0 (by norm_num)]; nlinarith
    calc 24576 * (c2' * J ^ 3) * (T * y ^ 2) / M ≤ 24576 * (M / 128) * (1 / M ^ 11) / M :=
          div_le_div_of_nonneg_right h1 hM0.le
      _ ≤ 1 / 10000 := by rw [h2]; linarith
  have hyu0 : 0 ≤ y * Real.sqrt (128 * c2' * Q * (12 * T)) := by positivity
  apply le_of_sq_le_sq _ (by norm_num)
  rw [hsq]; nlinarith

lemma ey_bound (M y T e : ℝ) (hM : 1e16 ≤ M) (hy : 0 < y) (hyT : y * T = 1 / M ^ 4) (hy7 : y ≤ 1 / M ^ 7)
    (he0 : 0 ≤ e) (he2 : e ^ 2 ≤ T / M) (hT : 0 < T) : y * e ≤ 1 / 100 := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hTy : T * y ^ 2 = y * (1 / M ^ 4) := by rw [← hyT]; ring
  have hy11 : y * (1 / M ^ 4) ≤ 1 / M ^ 11 := by
    calc y * (1 / M ^ 4) ≤ (1 / M ^ 7) * (1 / M ^ 4) := by
          apply mul_le_mul_of_nonneg_right hy7 (by positivity)
      _ = 1 / M ^ 11 := by field_simp
  have hM11 : M ≤ M ^ 11 := pow_ge_self M hM1 11 (by norm_num)
  have h1 : (y * e) ^ 2 ≤ y ^ 2 * (T / M) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left he2 (by positivity)
  have h2 : y ^ 2 * (T / M) = (T * y ^ 2) / M := by ring
  have h3 : (T * y ^ 2) / M ≤ 1 / 10000 := by
    have : T * y ^ 2 ≤ 1 / M ^ 11 := by rw [hTy]; exact hy11
    have h4 : 1 / M ^ 11 ≤ 1 / M := one_div_le_one_div_of_le hM0 hM11
    have h5 : 1 / M ≤ 1 / 10000 := by
      rw [div_le_div_iff₀ hM0 (by norm_num)]; nlinarith
    calc (T * y ^ 2) / M ≤ T * y ^ 2 := div_le_self (by positivity) hM1
      _ ≤ 1 / M ^ 11 := this
      _ ≤ 1 / M := h4
      _ ≤ 1 / 10000 := h5
  have hye0 : 0 ≤ y * e := by positivity
  apply le_of_sq_le_sq _ (by norm_num)
  nlinarith

lemma delta_bound (M y T Ah : ℝ) (hM : 1e16 ≤ M) (hy : 0 < y) (hyT : y * T = 1 / M ^ 4) (hy7 : y ≤ 1 / M ^ 7)
    (hAh0 : 0 ≤ Ah) (hAh : Ah ≤ M ^ 6) (hT : 0 < T) : (Ah * y) ^ 2 * (T / M) ≤ 1 := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hTy : T * y ^ 2 = y * (1 / M ^ 4) := by rw [← hyT]; ring
  have hy11 : y * (1 / M ^ 4) ≤ 1 / M ^ 11 := by
    calc y * (1 / M ^ 4) ≤ (1 / M ^ 7) * (1 / M ^ 4) := by
          apply mul_le_mul_of_nonneg_right hy7 (by positivity)
      _ = 1 / M ^ 11 := by field_simp
  have h1 : (Ah * y) ^ 2 * (T / M) = Ah ^ 2 * (T * y ^ 2) / M := by ring
  have h2 : Ah ^ 2 ≤ M ^ 12 := by
    calc Ah ^ 2 ≤ (M ^ 6) ^ 2 := pow_le_pow_left₀ hAh0 hAh 2
      _ = M ^ 12 := by ring
  have h3 : T * y ^ 2 ≤ 1 / M ^ 11 := by rw [hTy]; exact hy11
  rw [h1]
  have hTy0 : 0 ≤ T * y ^ 2 := by positivity
  calc Ah ^ 2 * (T * y ^ 2) / M ≤ M ^ 12 * (1 / M ^ 11) / M := by
        apply div_le_div_of_nonneg_right _ hM0.le
        exact mul_le_mul h2 h3 hTy0 (by positivity)
    _ = 1 := by field_simp

end Abs

section Num4

lemma hM16 : 1e16 ≤ S.L2 := by
  have h1 := hM_big
  have hx := S.L1_ge
  nlinarith

lemma hy7C : hc0 ≤ 1 / S.L2 ^ 7 := by
  have h1 : (1:ℝ) ≤ S.sched.n0 + S.L1 := by have := S.sched.retainedCal_one_le_n0; have := S.L1_pos; linarith
  have hL := S.L2_pos
  show 1 / ((S.sched.n0 + S.L1) * S.L2 ^ 7) ≤ 1 / S.L2 ^ 7
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [pow_pos hL 7]

lemma epsN_sq : S.epsN hc0 ^ 2 ≤ S.tol hc0 / S.L2 := by
  have h := S.epsN_le (h := hc0)
  have h0 : 0 ≤ S.epsN hc0 := S.epsN_nonneg hc0
  have : 0 ≤ S.tol hc0 / S.L2 := by have := S.tol_pos hc0; have := S.L2_pos; positivity
  calc S.epsN hc0 ^ 2 ≤ Real.sqrt (S.tol hc0 / S.L2) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = _ := Real.sq_sqrt this

lemma c2J : c2 * (S.J : ℝ) ^ 3 ≤ S.L2 / 128 := by
  have h1 := c2_le
  have h2 := J_le2
  have h3 := J_ge
  have h8 := S.L1_pow_eight_le_L2
  have hx := S.L1_ge
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ3 : (S.J : ℝ) ^ 3 ≤ (2 * S.L1 ^ 2) ^ 3 := pow_le_pow_left₀ hJ0 h2 3
  have hc20 := c2_pos
  calc c2 * (S.J : ℝ) ^ 3 ≤ (S.L1 ^ 2 / 1024) * (2 * S.L1 ^ 2) ^ 3 := by
        apply mul_le_mul h1 hJ3 (by positivity) (by positivity)
    _ = S.L1 ^ 8 / 128 := by ring
    _ ≤ S.L2 / 128 := by linarith

lemma AhJ : coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 ≤ S.L2 ^ 6 := by
  have h1 := A_le
  have h2 := Cs_le
  have h3 := J_le2
  have hx := S.L1_ge
  have h8 := S.L1_pow_eight_le_L2
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hA0 : 0 ≤ coarseTrajectoryA := by unfold coarseTrajectoryA; positivity
  have hC0 : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
  have hJ4 : (S.J : ℝ) ^ 4 ≤ (2 * S.L1 ^ 2) ^ 4 := pow_le_pow_left₀ hJ0 h3 4
  have h38 : (104:ℝ) ^ 38 ≤ S.L1 ^ 38 := pow_le_pow_left₀ (by norm_num) hx 38
  have h48 : S.L1 ^ 48 ≤ S.L2 ^ 6 := by
    calc S.L1 ^ 48 = (S.L1 ^ 8) ^ 6 := by ring
      _ ≤ S.L2 ^ 6 := pow_le_pow_left₀ (by positivity) h8 6
  calc coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 ≤ (600 * S.L1) * S.L1 * (2 * S.L1 ^ 2) ^ 4 := by
        apply mul_le_mul (mul_le_mul h1 h2 hC0 (by positivity)) hJ4 (by positivity) (by positivity)
    _ = 9600 * S.L1 ^ 10 := by ring
    _ ≤ S.L1 ^ 38 * S.L1 ^ 10 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (9600:ℝ) ≤ 104 ^ 38 := by norm_num
        linarith
    _ = S.L1 ^ 48 := by ring
    _ ≤ S.L2 ^ 6 := h48

end Num4

section Num5

lemma Knode_le : Knode ≤ 1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
  have hM := hM16
  have hy := S.sched.hC_pos
  have hyT := hCtol
  have hy7 := hy7C
  have hT := S.tol_pos hc0
  have hTC := tolC
  have hn := n0L1_le_d1
  have hd1 := S.d1_pos
  have hM0 := S.L2_pos
  have he2 := epsN_sq
  have he0 := S.epsN_nonneg hc0
  have hEc0 := S.Ec_nonneg hc0
  have hEce : S.Ec hc0 ≤ S.epsN hc0 := S.Ec_le_epsN compBoundsX.Kest_ge (le_refl _)
  have hJ1 : (1:ℝ) ≤ (S.J : ℝ) := by
    have := J_ge ; have := S.L1_ge; linarith
  have hQ : coarseTrajectoryQ (NN + 1) S.L2 = 16 * (S.J : ℝ) ^ 3 / S.L2 := by
    unfold coarseTrajectoryQ; rw [← hNJ']
  have hdl : (coarseTrajectoryDelta (NN + 1) S.L2 hc0 (S.tol hc0) S.X.Cstar) ^ 2 ≤ 1 := by
    unfold coarseTrajectoryDelta
    rw [← hNJ']
    have hdb := delta_bound S.L2 hc0 (S.tol hc0) (coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4) hM hy hyT hy7
      (by have : 0 ≤ coarseTrajectoryA := by unfold coarseTrajectoryA; positivity
          have : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
          positivity) AhJ hT
    have hs : (coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * hc0 * Real.sqrt (S.tol hc0 / S.L2)) ^ 2 =
        (coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * hc0) ^ 2 * (S.tol hc0 / S.L2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hs]; exact hdb
  -- the data bound
  have hu := yu_bound S.L2 hc0 (S.tol hc0) (coarseTrajectoryQ (NN + 1) S.L2) c2 (S.J : ℝ) hM hy hyT hy7 (by rw [hQ])
    c2J c2_pos.le (by linarith) hT
  have hey := ey_bound S.L2 hc0 (S.tol hc0) (S.epsN hc0) hM hy hyT hy7 he0 he2 hT
  have hw : 4 * dirWireDataBound NN S.L2 (S.tol hc0) (S.Ec hc0) (S.epsN hc0) * hc0 ≤ 1 := by
    unfold dirWireDataBound
    rw [show coarseTrajectoryQ (NN + 1) S.L2 = coarseTrajectoryQ (NN + 1) S.L2 from rfl]
    have hEy : hc0 * S.Ec hc0 ≤ hc0 * S.epsN hc0 := mul_le_mul_of_nonneg_left hEce hy.le
    nlinarith
  have hP1 : (1:ℝ) ≤ (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
    have h1 : (1:ℝ) ≤ (S.J : ℝ) ^ 3 := one_le_pow₀ hJ1
    have h2 : (1:ℝ) ≤ S.d1 := by have := S.sched.common.one_lt_d1; linarith
    have h3 : (1:ℝ) ≤ S.L2 ^ 2 := one_le_pow₀ (by linarith)
    calc (1:ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hd1P : S.d1 ≤ (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
    have h1 : (1:ℝ) ≤ (S.J : ℝ) ^ 3 := one_le_pow₀ hJ1
    have h3 : (1:ℝ) ≤ S.L2 ^ 2 := one_le_pow₀ (by linarith)
    calc S.d1 = 1 * S.d1 * 1 := by ring
      _ ≤ _ := by gcongr
  have hTM : S.tol hc0 / S.L2 ≤ S.d1 * S.L2 ^ 2 := by
    rw [hTC]
    have : (S.sched.n0 + S.L1) * S.L2 ^ 3 / S.L2 = (S.sched.n0 + S.L1) * S.L2 ^ 2 := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hTMP : S.tol hc0 / S.L2 ≤ (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
    refine hTM.trans ?_
    have h1 : (1:ℝ) ≤ (S.J : ℝ) ^ 3 := one_le_pow₀ hJ1
    calc S.d1 * S.L2 ^ 2 = 1 * S.d1 * S.L2 ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hQT : coarseTrajectoryQ (NN + 1) S.L2 * (12 * S.tol hc0) ≤ 192 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2) := by
    rw [hQ]
    have : 16 * (S.J : ℝ) ^ 3 / S.L2 * (12 * S.tol hc0) = 192 * ((S.J : ℝ) ^ 3 * (S.tol hc0 / S.L2)) := by ring
    rw [this]
    have h1 : (S.J : ℝ) ^ 3 * (S.tol hc0 / S.L2) ≤ (S.J : ℝ) ^ 3 * (S.d1 * S.L2 ^ 2) :=
      mul_le_mul_of_nonneg_left hTM (by positivity)
    nlinarith
  have hlog : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hEc2 : S.Ec hc0 ^ 2 ≤ (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
    have : S.Ec hc0 ^ 2 ≤ S.epsN hc0 ^ 2 := pow_le_pow_left₀ hEc0 hEce 2
    linarith
  unfold Knode retainedTrajCCBudget positiveTrajectoryBudget
  rw [← hNJ'] at *
  set P := (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 with hPdef
  set w := 4 * dirWireDataBound NN S.L2 (S.tol hc0) (S.Ec hc0) (S.epsN hc0) * hc0 with hwdef
  have hw0 : 0 ≤ w := by
    have : 0 ≤ dirWireDataBound NN S.L2 (S.tol hc0) (S.Ec hc0) (S.epsN hc0) := by
      unfold dirWireDataBound; positivity
    positivity
  have hsq : (S.Ec hc0 + w) ^ 2 ≤ 2 * S.Ec hc0 ^ 2 + 2 * w ^ 2 := by nlinarith [sq_nonneg (S.Ec hc0 - w)]
  have hw2 : w ^ 2 ≤ 1 := by nlinarith
  nlinarith [hQT, hdl, hlog, hEc2, hsq, hw2, hd1P, hP1]

end Num5

section Num6

lemma epsN_eq : S.epsN hc0 = S.E hc0 := by
  show S.A.Kest * S.E hc0 = S.E hc0
  show (1:ℝ) * S.E hc0 = S.E hc0
  ring

lemma yE2 : (hc0 * S.epsN hc0) ^ 2 = S.c.ca / (S.d1 * S.L2 ^ 14) := by
  have hE := S.sched.retainedCal_E_sq hc0
  have h2 := n0L1_pos
  have hL := S.L2_pos
  have hd1 := S.d1_pos
  rw [mul_pow, epsN_eq]
  show hc0 ^ 2 * (S.sched.retainedCalE hc0) ^ 2 = _
  rw [hE]
  have hT := tolC
  unfold ReferenceSchedule.eta
  rw [show S.sched.tolerance hc0 = S.tol hc0 from rfl, hT]
  show (1 / ((S.sched.n0 + S.L1) * S.L2 ^ 7)) ^ 2 * (S.c.ca * ((S.sched.n0 + S.L1) / S.d2) *
    ((S.sched.n0 + S.L1) * S.L2 ^ 3) / S.L2 ^ 2) = _
  have hd2 : S.d2 = S.L2 * S.d1 := rfl
  rw [hd2]
  field_simp


lemma Knode_nonneg : 0 ≤ Knode := by
  have h1 := Real.log_two_gt_d9
  have hd1 := S.d1_pos
  have hM0 := S.L2_pos
  have hQ0 : 0 ≤ coarseTrajectoryQ (NN + 1) S.L2 := by unfold coarseTrajectoryQ; positivity
  have hEc0 := S.Ec_nonneg hc0
  have hT := S.tol_pos hc0
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold Knode retainedTrajCCBudget positiveTrajectoryBudget
  positivity

lemma Knode_ge_one : 1 ≤ Knode := by
  have h1 := Real.log_two_gt_d9
  have hd1 := S.d1_pos
  have hM0 := S.L2_pos
  have hQ0 : 0 ≤ coarseTrajectoryQ (NN + 1) S.L2 := by unfold coarseTrajectoryQ; positivity
  have hEc0 := S.Ec_nonneg hc0
  have hT := S.tol_pos hc0
  have hlog4 : 1 ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hsq : 0 ≤ (S.Ec hc0 + 4 * dirWireDataBound NN S.L2 (S.tol hc0) (S.Ec hc0) (S.epsN hc0) * hc0) ^ 2 := sq_nonneg _
  have hQT : 0 ≤ coarseTrajectoryQ (NN + 1) S.L2 * (12 * S.tol hc0) := by positivity
  have hd : 0 ≤ (coarseTrajectoryDelta (NN + 1) S.L2 hc0 (S.tol hc0) S.X.Cstar) ^ 2 := sq_nonneg _
  unfold Knode retainedTrajCCBudget positiveTrajectoryBudget
  nlinarith [sq_nonneg (S.Ec hc0)]

lemma aKR : S.prec hc0 * S.L1 * (23040 * Knode) ≤ 1 / 4 := by
  have hK := Knode_le
  have haC := aC
  have hx := S.L1_ge
  have h8 := S.L1_pow_eight_le_L2
  have hd1 := S.d1_pos
  have hM0 := S.L2_pos
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ2 := J_le2
  have hca := S.c.ca_lt_tenth
  have hca0 := S.c.ca_pos
  have hJ3 : (S.J : ℝ) ^ 3 ≤ (2 * S.L1 ^ 2) ^ 3 := pow_le_pow_left₀ hJ0 hJ2 3
  have h48 : S.L1 ^ 48 ≤ S.L2 ^ 6 := by
    calc S.L1 ^ 48 = (S.L1 ^ 8) ^ 6 := by ring
      _ ≤ S.L2 ^ 6 := pow_le_pow_left₀ (by positivity) h8 6
  have h41 : (104:ℝ) ^ 41 ≤ S.L1 ^ 41 := pow_le_pow_left₀ (by norm_num) hx 41
  have hpos : 0 < S.prec hc0 * S.L1 := mul_pos (S.prec_pos hc0) S.L1_pos
  have e1 : S.prec hc0 * S.L1 * (23040 * Knode) ≤ S.prec hc0 * S.L1 * (23040 * (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hpos.le
    linarith
  have e2 : S.prec hc0 * S.L1 * (23040 * (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2)) =
      S.c.ca * (2.304e7 * S.L1 * (S.J : ℝ) ^ 3) / S.L2 ^ 6 := by
    rw [haC]
    have hd2 : S.d2 = S.L2 * S.d1 := rfl
    rw [hd2]
    field_simp
    ring
  rw [e2] at e1
  refine e1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have e3 : S.c.ca * (2.304e7 * S.L1 * (S.J : ℝ) ^ 3) ≤ 2.304e7 * S.L1 * (2 * S.L1 ^ 2) ^ 3 := by
    have : S.c.ca * (2.304e7 * S.L1 * (S.J : ℝ) ^ 3) ≤ 1 * (2.304e7 * S.L1 * (S.J : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2.304e7 * S.L1 * (S.J : ℝ) ^ 3 ≤ 2.304e7 * S.L1 * (2 * S.L1 ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left hJ3 (by positivity)
    linarith
  calc S.c.ca * (2.304e7 * S.L1 * (S.J : ℝ) ^ 3) ≤ 2.304e7 * S.L1 * (2 * S.L1 ^ 2) ^ 3 := e3
    _ = 1.8432e8 * S.L1 ^ 7 := by ring
    _ ≤ 1 / 4 * S.L1 ^ 48 := by
        have : S.L1 ^ 48 = S.L1 ^ 7 * S.L1 ^ 41 := by ring
        rw [this]
        have h7 : 0 ≤ S.L1 ^ 7 := by positivity
        have : (1.8432e8 : ℝ) ≤ 1 / 4 * 104 ^ 41 := by norm_num
        nlinarith
    _ ≤ 1 / 4 * S.L2 ^ 6 := by linarith

end Num6

section Num7

noncomputable def RsS : ℝ := Real.sqrt (5760 * (Knode + 1 + Real.log 11520))

lemma log11520_le : Real.log 11520 ≤ 10 := by
  have h2 : (11520:ℝ) ≤ Real.exp 10 := by
    have h3 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h5 : (2.7:ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h4 10
    rw [h3]; norm_num at h5 ⊢; linarith
  calc Real.log 11520 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) h2
    _ = 10 := Real.log_exp 10

lemma log11520_nonneg : 0 ≤ Real.log 11520 := Real.log_nonneg (by norm_num)

lemma RsS_sq : RsS ^ 2 = 5760 * (Knode + 1 + Real.log 11520) := by
  unfold RsS
  rw [Real.sq_sqrt]
  have := Knode_nonneg
  have := log11520_nonneg
  positivity

lemma hD0 : 56 / 3 * hc0 * S.epsN hc0 * RsS ≤ min (Real.log 2) (eulerTiltCommonRadius knS.c) := by
  have hM := hM16
  have hd1 := S.d1_pos
  have hM0 := S.L2_pos
  have hK := Knode_le
  have hK0 := Knode_nonneg
  have hye := yE2
  have hL := log11520_le
  have hL0 := log11520_nonneg
  have hx := S.L1_ge
  have h8 := S.L1_pow_eight_le_L2
  have hJ0 : 0 ≤ (S.J : ℝ) := Nat.cast_nonneg _
  have hJ2 := J_le2
  have hJ1 : (1:ℝ) ≤ (S.J : ℝ) := by have := J_ge; linarith
  have hca := S.c.ca_lt_tenth
  have hca0 := S.c.ca_pos
  have hJ3 : (S.J : ℝ) ^ 3 ≤ (2 * S.L1 ^ 2) ^ 3 := pow_le_pow_left₀ hJ0 hJ2 3
  have hz0 : 0 ≤ 56 / 3 * hc0 * S.epsN hc0 * RsS := by
    have := S.sched.hC_pos; have := S.epsN_nonneg hc0; unfold RsS; positivity
  have hP : (1:ℝ) ≤ (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2 := by
    have h1 : (1:ℝ) ≤ (S.J : ℝ) ^ 3 := one_le_pow₀ hJ1
    have h2 : (1:ℝ) ≤ S.d1 := by have := S.sched.common.one_lt_d1; linarith
    have h3 : (1:ℝ) ≤ S.L2 ^ 2 := one_le_pow₀ (by linarith)
    calc (1:ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  -- z^2 bound
  have hz2 : (56 / 3 * hc0 * S.epsN hc0 * RsS) ^ 2 ≤ 1e-20 := by
    have e1 : (56 / 3 * hc0 * S.epsN hc0 * RsS) ^ 2 = (56 / 3) ^ 2 * (hc0 * S.epsN hc0) ^ 2 * RsS ^ 2 := by ring
    rw [e1, hye, RsS_sq]
    have hKb : Knode + 1 + Real.log 11520 ≤ 1011 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2) := by nlinarith
    have e2 : (56 / 3) ^ 2 * (S.c.ca / (S.d1 * S.L2 ^ 14)) * (5760 * (Knode + 1 + Real.log 11520)) ≤
        (56 / 3) ^ 2 * (1 / (S.d1 * S.L2 ^ 14)) * (5760 * (1011 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2))) := by
      have hq : 0 ≤ 1 / (S.d1 * S.L2 ^ 14) := by positivity
      have : S.c.ca / (S.d1 * S.L2 ^ 14) ≤ 1 / (S.d1 * S.L2 ^ 14) := by
        rw [div_eq_mul_one_div S.c.ca]
        have : S.c.ca * (1 / (S.d1 * S.L2 ^ 14)) ≤ 1 * (1 / (S.d1 * S.L2 ^ 14)) :=
          mul_le_mul_of_nonneg_right (by linarith) hq
        linarith [div_eq_mul_one_div S.c.ca (S.d1 * S.L2 ^ 14)]
      have h5 : (56 / 3) ^ 2 * (S.c.ca / (S.d1 * S.L2 ^ 14)) ≤ (56 / 3) ^ 2 * (1 / (S.d1 * S.L2 ^ 14)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      have hKb' : 5760 * (Knode + 1 + Real.log 11520) ≤ 5760 * (1011 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2)) := by linarith
      exact mul_le_mul h5 hKb' (by have := Knode_nonneg; positivity) (by positivity)
    refine e2.trans ?_
    have e3 : (56 / 3) ^ 2 * (1 / (S.d1 * S.L2 ^ 14)) * (5760 * (1011 * ((S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2))) =
        (56 / 3) ^ 2 * 5760 * 1011 * (S.J : ℝ) ^ 3 / S.L2 ^ 12 := by
      field_simp
    rw [e3, div_le_iff₀ (by positivity)]
    have h6 : S.L1 ^ 6 ≤ S.L2 := by
      have : S.L1 ^ 6 ≤ S.L1 ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h7 : (S.J : ℝ) ^ 3 ≤ 8 * S.L2 := by nlinarith
    have h12 : S.L2 ^ 2 ≤ S.L2 ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h13 : (1e16:ℝ) ^ 2 ≤ S.L2 ^ 2 := pow_le_pow_left₀ (by norm_num) hM 2
    have hJ3' : 0 ≤ (S.J : ℝ) ^ 3 := by positivity
    calc (56 / 3) ^ 2 * 5760 * 1011 * (S.J : ℝ) ^ 3 ≤ (56 / 3) ^ 2 * 5760 * 1011 * (8 * S.L2) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 1e-20 * S.L2 ^ 12 := by
          have h11 : S.L2 ^ 2 ≤ S.L2 ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have h12' : S.L2 ^ 12 = S.L2 * S.L2 ^ 11 := by ring
          have h15 : (1e32:ℝ) ≤ S.L2 ^ 11 := by
            have : (1e16:ℝ) ^ 2 = 1e32 := by norm_num
            linarith
          have h16 : S.L2 * 1e32 ≤ S.L2 * S.L2 ^ 11 := mul_le_mul_of_nonneg_left h15 hM0.le
          rw [h12']
          nlinarith
  have hv : 56 / 3 * hc0 * S.epsN hc0 * RsS ≤ 1 / 6635520 := by
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith
  have hc : knS.c = 1 / 2880 := rfl
  have hlog2 := Real.log_two_gt_d9
  unfold eulerTiltCommonRadius
  rw [hc]
  refine le_min (by linarith) (le_min (by linarith) (le_min (by linarith) ?_))
  have hs : (1 / 2880 : ℝ) ≤ Real.sqrt (1 / 2880) := by
    calc (1 / 2880 : ℝ) = Real.sqrt ((1 / 2880) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 / 2880) := Real.sqrt_le_sqrt (by norm_num)
  linarith

lemma hDq0 : (56 / 3 * hc0 * S.epsN hc0) ^ 2 / knS.c ≤ 1 := by
  have hye := yE2
  have hM := hM16
  have hd1 := S.d1_pos
  have hca := S.c.ca_lt_tenth
  have hc : knS.c = 1 / 2880 := rfl
  rw [hc]
  have e1 : (56 / 3 * hc0 * S.epsN hc0) ^ 2 = (56 / 3) ^ 2 * (hc0 * S.epsN hc0) ^ 2 := by ring
  rw [e1, hye]
  have h1 : S.c.ca / (S.d1 * S.L2 ^ 14) ≤ 1 / S.L2 ^ 14 := by
    have hd1' : (1:ℝ) ≤ S.d1 := by have := S.sched.common.one_lt_d1; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos S.L2_pos 14]
  have h2 : 1 / S.L2 ^ 14 ≤ 1 / 1e16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : S.L2 ≤ S.L2 ^ 14 := pow_ge_self S.L2 (by linarith) 14 (by norm_num)
    linarith
  rw [div_le_one (by norm_num)]
  nlinarith

end Num7

section Num8

lemma gn_guards : DirKLNodeGuards Pc knS := by
  have hK0 := Knode_nonneg
  refine ⟨S.prec_pos hc0, (show (2:ℝ) ≤ S.L1 by linarith [S.L1_ge]), (by norm_num [knS]), Knode_ge_one,
    Real.sqrt_nonneg _, ?_, ?_, S.X.κp_gt⟩
  · show S.prec hc0 * S.L1 * Real.sqrt (23040 * Knode) ^ 2 ≤ 1 / 4
    rw [Real.sq_sqrt (by positivity)]
    exact aKR
  · show 8 * Knode / (1 / 2880) ≤ Real.sqrt (23040 * Knode) ^ 2
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)

lemma hKR0 : Knode ≤ RsS ^ 2 := by
  rw [RsS_sq]
  have := Knode_nonneg; have := log11520_nonneg
  nlinarith

lemma hrad0 : knS.K + 1 + Real.log (4 / knS.c) ≤ knS.c * RsS ^ 2 / 2 := by
  rw [RsS_sq]
  show Knode + 1 + Real.log (4 / (1 / 2880)) ≤ 1 / 2880 * (5760 * (Knode + 1 + Real.log 11520)) / 2
  have : (4 : ℝ) / (1 / 2880) = 11520 := by norm_num
  rw [this]
  linarith

end Num8
noncomputable def inputs0 (s : ℝ) : DirApproxV3KLAsmInputs S hc0 P0 (Channel.outputLaw P0 s) s sc NN where
  hNJ := hNJ'
  hscore := sc_meas
  hmu := le_rfl
  hcρJ := hcρJ0
  k := kS
  hGs := kS_guards
  hGf := kS_guards
  hkc := rfl
  hstart_exp := ⟨le_rfl, le_rfl⟩
  hexp_chain := ⟨le_rfl, le_rfl⟩
  kn := knS
  kv := knS
  hGn := gn_guards
  hGv := gn_guards
  hknc := rfl
  hkvc := rfl
  hκn := by have := S.X.κp_gt; show 0 ≤ S.X.κp; linarith
  hcn0 := by norm_num [knS]
  hcn := by norm_num [knS]
  hκv := by have := S.X.κp_gt; show 0 ≤ S.X.κp; linarith
  hcv0 := by norm_num [knS]
  hcv := by norm_num [knS]
  hKn := le_rfl
  hKv := le_rfl
  hεnB := hεnB_gen knS rfl rfl rfl rfl
  hεv := hεnB_gen knS rfl rfl rfl rfl
  hEcK := hEcK0
  Rs := RsS
  hK1 := Knode_ge_one
  hRs := Real.sqrt_nonneg _
  hKR := hKR0
  hradius := hrad0
  hD := hD0
  hDq := hDq0
  hκL := hκL0
  hh2 := hh2_0
  kl := klS
  hkl := schedKLGuards S S2_hF_le_hC le_rfl hFr0 (by norm_num) le_rfl (by have := S.L2_ge_big; show (12:ℝ) ≤ 1 / 32 * S.L2; linarith)
  hk0 := hk0_0
  hJc := S.sched.common.J_pos
  fail := fail0 knS knS kS klS s klS_eta

-- the program's decisions are all true at every history (Dirac, zero field)
theorem decisions0 (P : DirApproxParams) (hκm : 0 ≤ P.κmom * P.L) (hκk : 0 ≤ P.κmix * P.ℓmix)
    (hκr : 0 ≤ P.κres * P.ε) (s h : ℝ) (hJ : 2 ≤ P.J) (q : E × DirApproxV3KLFlat P (Fin S.data.d)) :
    ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h sc σ :=
  fun σ => wit_decisions P hκm hκk hκr s h q.1 hJ (dirApproxV3KLToSeeds q.2) σ


lemma hh0 : 0 ≤ hc0 := S.sched.hC_pos.le
lemma hκm0 : 0 ≤ Pc.κmom * Pc.L := by
  show 0 ≤ S.X.κ * S.tol hc0
  have := S.X.κ_pos; have := S.tol_pos hc0; positivity
lemma hκk0 : 0 ≤ Pc.κmix * Pc.ℓmix := by
  show 0 ≤ S.X.κmix * (1 / S.L2)
  have := S.X.κmix_pos; have := S.L2_pos; positivity
lemma hκr0 : 0 ≤ Pc.κres * Pc.ε := by
  show 0 ≤ approxResidualKappa S.A.CL (S.Jval - 1) * S.eps hc0
  unfold approxResidualKappa
  have h1 : (0:ℝ) ≤ S.A.CL := by show (0:ℝ) ≤ 11; norm_num
  have h2 : 0 ≤ Real.log (((S.Jval - 1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (S.Jval - 1); linarith)
  have h3 := S.sched.epsilon_pos hc0
  positivity
lemma hL0 : 0 ≤ Pc.L := (S.tol_pos hc0).le

lemma kS_R : 0 ≤ kS.R := Real.sqrt_nonneg _
lemma knS_R : 0 ≤ knS.R := Real.sqrt_nonneg _
lemma hcC : 0 ≤ S.X.cCov := S.X.cCov_pos.le

lemma klS_k0 : 0 ≤ klS.k0 Pc hc0 := by
  unfold DirKLKLParams.k0
  have hmix := hκk0
  have h1 : 0 ≤ klS.η := by show 0 ≤ (1 / S.L1) / S.L2; have := S.L1_pos; have := S.L2_pos; positivity
  have h2 : 0 ≤ klS.δ := by show 0 ≤ (1 / S.L1) / S.L2; have := S.L1_pos; have := S.L2_pos; positivity
  have h3 : Tests.klDyadicLower klS.κ klS.K0 klS.d1 hc0 = 0 := by
    show Tests.klDyadicLower (1 / 32) 0 0 hc0 = 0
    simp [Tests.klDyadicLower, Tests.klDyadicK]
  rw [h3]; linarith

lemma hprecS : ∀ j : Fin (Pc.J + 2), Tests.approxKLPrecision (Real.exp (3 * hc0)) Pc.a Pc.J j * 2 ^ 2 * klS.D ≤
      Posterior.conditioningPrecisionThreshold (klS.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (klS.c0 / 2) (klS.C0 + klS.c0) klS.rate) := by
  intro j
  exact S.klPrecision_ok S2_hF_le_hC le_rfl j

theorem good_univ (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :
    q ∈ dirKLAsmGood P0 Pc (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0 sc kS knS knS (S.Ec hc0) klS := by
  have hd1 := S.d1_pos
  have hd2 := S.d2_pos
  have ht := S.tol_pos hc0
  have hL1 := S.L1_pos
  have hL2 := S.L2_pos
  intro σ _
  refine ⟨side0 _ _ s hc0 kS knS knS (S.Ec hc0) klS hh0 (S.Ec_nonneg hc0) kS_R knS_R knS_R
    (by show 0 ≤ 16 * S.d1; positivity) (by show 0 ≤ 16 * S.d1; positivity) hcC hcC hcC hL0
    (by show 0 ≤ (1 / S.L1) / S.L2; positivity) (by show 0 ≤ 12 * S.tol hc0; positivity)
    (by show 0 ≤ 1 * (12 * S.d2); positivity) le_rfl le_rfl hprecS σ q,
    notBad0 _ _ s hc0 knS knS (S.Ec hc0) klS hκm0 hL0 (S.Ec_nonneg hc0) (by norm_num [knS]) (by have := S.X.κp_gt; show 0 ≤ S.X.κp; linarith) hcC
    (by norm_num [knS]) (by have := S.X.κp_gt; show 0 ≤ S.X.κp; linarith) hcC klS_k0 σ q⟩


instance (s : ℝ) : IsFiniteMeasure (Channel.outputLaw P0 s) := by rw [out0]; infer_instance

noncomputable def wit_certificates (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :=
  dirKLAsm_certificates_sched S P0 (Channel.outputLaw P0 s) s sc compBoundsX (inputs0 s) S2_hF_le_hC le_rfl q
    (good_univ s q) (decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q)

theorem klForward0 (s h : ℝ) (z cache : E) : Tests.approxKLForward P0 s h z cache = 0 := by
  simp [Tests.approxKLForward, post0]

theorem rej0 (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :
    q ∉ ⋃ σ, dirApproxV3KLReach Pc (schedParams_two_le_J S hc0) s hc0 sc σ ∩
      dirKLAsmRejFlag P0 Pc (schedParams_two_le_J S hc0) s hc0 sc kS (S.Ec hc0) σ := by
  intro hq
  obtain ⟨σ, hσ⟩ := mem_iUnion.1 hq
  exact hσ.2.1.2 (dirKLMomDecision_of_decision σ (decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q σ))

theorem rejKL0 (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :
    q ∉ dirKLKLRejFlag P0 Pc s hc0 sc klS 0 := by
  intro hq
  have hdec := decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q (.eulerCov (Fin.last Pc.J))
  have hdec' : dirApproxV3KLDecision Pc (schedParams_two_le_J S hc0) s hc0 sc q.1 (dirApproxV3KLToSeeds q.2)
      (.eulerCov (Fin.last Pc.J)) = true := hdec
  simp only [dirApproxV3KLDecision, Bool.and_eq_true] at hdec'
  have : dirApproxV3KLVKLDecision Pc s hc0 sc q.1 (dirApproxV3KLToSeeds q.2) = true := by simpa using hdec'.2
  have h2 := hq.1.1
  simp only [Set.mem_ofPred_eq] at h2
  rw [this] at h2
  exact Bool.noConfusion h2

theorem wit_completeness (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :
    (dirApproxV3KLCoarsePotential Pc (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0 q.1
      (dirApproxV3KLToSeeds q.2) sc).accepted = true :=
  dirKLAsm_completeness_wide S P0 (Channel.outputLaw P0 s) s sc compBoundsX (inputs0 s) S2_hF_le_hC le_rfl q
    (good_univ s q) (rej0 s q) (rejKL0 s q) (by rw [cov0, frob0, Real.sqrt_zero]; have := hκm0; show 0 ≤ Pc.κmom * Pc.L / 4; positivity)
    (fun l => by rw [cache0, target0]; have := hκm0; show 0 ≤ Pc.κmom * Pc.L / 20; positivity)
    (fun kk pp => by rw [cache0, target0]; have := hκm0; show 0 ≤ Pc.κmom * Pc.L / 20; positivity)
    (by rw [klForward0]) (wit_wide s hc0 q.1)


theorem hmarginS :
    2 * (0:ℝ) + Tests.klDyadicUpper (inputs0 0).kl.κ (inputs0 0).kl.K0 (inputs0 0).kl.d1 hc0 Pc.J +
      ((inputs0 0).kl.δ + (inputs0 0).kl.η) ≤ Pc.κmix * Pc.ℓmix := by
  have hL1 := S.L1_ge
  have hL2 := S.L2_pos
  have hmix : (1:ℝ) ≤ S.X.κmix := le_rfl
  show 2 * (0:ℝ) + Tests.klDyadicUpper (1 / 32) 0 0 hc0 Pc.J + ((1 / S.L1) / S.L2 + (1 / S.L1) / S.L2) ≤
    S.X.κmix * (1 / S.L2)
  have e : Tests.klDyadicUpper (1 / 32) 0 0 hc0 Pc.J = 0 := by simp [Tests.klDyadicUpper, Tests.klDyadicK]
  rw [e]
  have h1 : (1 / S.L1) / S.L2 + (1 / S.L1) / S.L2 ≤ 1 / S.L2 := by
    rw [← add_div, div_le_div_iff_of_pos_right hL2]
    rw [← two_mul, ← mul_one_div]
    have : 1 / S.L1 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h2 : 1 / S.L2 ≤ S.X.κmix * (1 / S.L2) := by nlinarith [one_div_pos.2 hL2]
  linarith

noncomputable def wit_package (s : ℝ) :=
  dirKL_predictorCertificate_coarse S P0 (Channel.outputLaw P0 s) s sc (inputs0 s) S2_hF_lt_hC le_rfl (c0' := 0) hmarginS

noncomputable def wit_residual (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :=
  dirKLAsm_residual_sched S P0 (Channel.outputLaw P0 s) s sc (inputs0 s) S2_hF_lt_hC le_rfl compBoundsX compExtraX q
    (good_univ s q) (decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q)
    (wit_resid Pc hκr0 s hc0 q.1 (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) (dirApproxV3KLToSeeds q.2))

end SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness
