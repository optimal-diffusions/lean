import SqrtDiffusion.Algorithm.V3ClaimAWireMain
import SqrtDiffusion.Algorithm.V3ClaimAWireCert
import SqrtDiffusion.Algorithm.V3ClaimAWireCertRec
import SqrtDiffusion.Algorithm.V3CoarseLagMargin
import SqrtDiffusion.Algorithm.V3ClaimAWireParams
import SqrtDiffusion.Algorithm.V3ClaimAWireTable
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundaryStep
import SqrtDiffusion.Parameters.V3ArithMain

/-!
# `claimA_main_instance`: Claim A for coarse and boundary rounds from the manuscript hypotheses

See `docs/implementation/V3-claimA-wire.md`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

noncomputable section
namespace SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram Filter Predictor
open scoped Topology ENNReal
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Parameters SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters.V3Arith
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards SqrtDiffusion.Algorithm.DirectApprox.KLParamTable

section Coarse
variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
  (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
  {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hκ hκmix hκlow hF hhi hprior hscore hass hu

/-- **Claim A for a certified coarse round** (the corrector after an accepted predictor outside the first exception). -/
theorem claimA_coarse_step (H : ClipHyp S) {D : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hq : q ∉ dirKLMsException S h prior score s)
    (hacc : (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true)
    (C εs : ℝ) (hC : 512 ≤ C) (hεs : 0 < εs) (hεs1 : εs < 1 / 4) (aLoc CA : ℝ)
    (haLoc : 9 * Real.exp (-S.L1) + 6 * εs ≤ aLoc) (hCA : 27 / 16 ≤ CA)
    (φ : ℝ → EuclideanSpace ℝ (Fin S.data.d) → ℝ≥0∞) (hφm : Measurable (Function.uncurry φ))
    (hφ : ∀ u x, ENNReal.ofReal (‖Oracle.normalizedField score u x - Channel.posteriorMean prior u x‖ ^ 2) ≤ φ u x)
    (T : ℝ → Measure (EuclideanSpace ℝ (Fin S.data.d)))
    (hT : ∀ u (hu : u ∈ Ioc s (s + h)),
      T u = Diffusion.reverseTransitionKernel prior hD hmom S.sched.eta_pos.le (hu.1.le : s ≤ u) q.1)
    (κi : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure κi]
    (hκi : κi = correctorLaw (schedParams_two_le_J S h) s h S.eta (S.sched.clipRadius h) q.1
      (dirApproxV3Cache score s q.1) (coarseStoredOf S h score s q) score C εs) :
    ENNReal.ofReal (squaredHellinger (Diffusion.reverseTransitionKernel prior hD hmom S.sched.eta_pos.le
        (le_add_of_nonneg_right (S.sched.hF_pos.trans hF).le : s ≤ s + h) q.1) κi) ≤
      ENNReal.ofReal aLoc + ENNReal.ofReal (CA / S.eta) * ∫⁻ u in Ioc s (s + h), ∫⁻ x, φ u x ∂(T u) := by
  have hh : 0 < h := S.sched.hF_pos.trans hF
  obtain ⟨hmoment, hcacheEc, hcache, hsel, hcov, hL⟩ :=
    coarse_certificates_of_accepted G hκ hκmix hκlow hF hhi prior hprior score hscore s umax εsc hass hu q hq hacc
  have hL1 := S.L1_ge
  -- the full Picard residual record of the accepted step
  obtain ⟨-, hmomcov, hpan⟩ :=
    (predictor_certificate_approx_firstExc G hκ hκmix hκlow hF hhi prior hprior score hscore s umax εsc
      hass hu).1 q hq hacc
  have hres : PicardResidual (schedParams_two_le_J S h) s h prior q.1 (dirApproxV3Cache score s q.1)
      (coarseStoredOf S h score s q) (S.eps h) := by
    rw [coarseStoredK_eq_of_accepted S h score s q hacc]
    exact (coarse_hyps_of_cert hF hhi prior score s q.1 q.2 hmoment hcacheEc hmomcov hpan).2.1
  -- Step 1: the Picard correction bound
  have hΩsel := picard_selected_le_omega (schedParams_two_le_J S h) s hh (coarse_h_le_one S hhi)
    (by norm_num : (0:ℝ) < 1/32) (by have := S.sched.common.one_lt_d1; linarith)
    hmoment hcache (coarse_tau S hhi) hres.selected
  have hΩpanel : ∀ values, coarseStoredOf S h score s q = some values → ∀ i : Fin S.J,
      ∀ y ∈ directCoarsePanel S.J s h i, ‖picardPiece (schedParams_two_le_J S h) s h values i y‖ ≤
        picardOmega (1 / 32) (16 * S.d1) (S.eps h) := by
    intro values hv i y hy
    rw [hv] at hres
    exact picard_panel_le_omega (schedParams_two_le_J S h) s hh (coarse_h_le_one S hhi)
      (by norm_num : (0:ℝ) < 1/32) (by have := S.sched.common.one_lt_d1; linarith)
      hmoment hcache (coarse_tau S hhi) hres i y hy
  have hsq16 : Real.sqrt (16 * S.d1) = 4 * Real.sqrt S.d1 := by
    rw [show (16 : ℝ) * S.d1 = 4 ^ 2 * S.d1 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  exact claimA_cost_form prior hD hmom (schedParams_two_le_J S h) s h S.eta score q.1 (dirApproxV3Cache score s q.1)
    (coarseStoredOf S h score s q) hh (coarse_h_le_one S hhi) S.sched.eta_pos (eta_le_half S)
    (κ := 1 / 32) (K0 := 16 * S.d1) (ε := S.eps h) (L := 7584 * S.tol h) (R := S.sched.clipRadius h)
    (Ra := Real.sqrt S.d2) (L1 := S.L1) (by norm_num)
    (by have := S.sched.common.one_lt_d1; linarith) (S.sched.epsilon_pos h).le (by linarith) hL
    (S.sched.clipRadius_pos h) (one_le_sqrt_d2 S) (coarse_tau S hhi) hmoment hcache hres
    (Ω := picardOmega (1 / 32) (16 * S.d1) (S.eps h)) (W := Real.sqrt (16 * S.d1) + S.eps h)
    (picardOmega_nonneg (S.sched.epsilon_pos h).le) le_rfl hΩsel hΩpanel
    (by have := (S.sched.epsilon_pos h).le; positivity) picardOmega_le_const hcov
    (coarse_hrad H h) (coarse_hprec hhi) (by rw [hsq16]; exact coarse_hclip_guiding H hhi)
    (coarse_rho H hh) (two_eta_h_le_log S hh hhi)
    hscore C εs hC hεs hεs1 aLoc CA haLoc hCA φ hφm hφ T hT κi hκi

end Coarse

section Boundary
variable {S : DirApproxSchedData}
open SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndConsumer SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndExecution
open SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary

/-- **Claim A for a boundary round**: the corrector with strength `η_b = 1/2` and clipping radius `R_b = C_clip √(𝔡₂/2)` after the Euler
predictor of a boundary interval `[s, s+h]`, `h ≤ h_f`, with the boundary certificate `BoundaryCertificateAt` (the conclusion of
`lem:boundary-step`: the starting moment bound, the cache error at most `4E_b`, the covariance and the residual of the Euler
curve; it holds outside the boundary first exception, `boundaryCertificateAt_of_not_ex`).  The cost is accounted at
`C_A/η ≥ C_A/η_b`. -/
theorem claimA_boundary_step_wire (H : ClipHyp S)
    (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior] {D : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (hscore : Measurable (Function.uncurry score)) {s h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF)
    (z : EuclideanSpace ℝ (Fin S.data.d)) (hcert : BoundaryCertificateAt S prior score s h z)
    (C εs : ℝ) (hC : 512 ≤ C) (hεs : 0 < εs) (hεs1 : εs < 1 / 4) (aLoc CA : ℝ)
    (haLoc : 9 * Real.exp (-S.L1) + 6 * εs ≤ aLoc) (hCA : 27 / 16 ≤ CA)
    (φ : ℝ → EuclideanSpace ℝ (Fin S.data.d) → ℝ≥0∞) (hφm : Measurable (Function.uncurry φ))
    (hφ : ∀ u x, ENNReal.ofReal (‖Oracle.normalizedField score u x - Channel.posteriorMean prior u x‖ ^ 2) ≤ φ u x)
    (T : ℝ → Measure (EuclideanSpace ℝ (Fin S.data.d)))
    (hT : ∀ u (hu : u ∈ Ioc s (s + h)),
      T u = Diffusion.reverseTransitionKernel prior hD hmom (by norm_num : (0 : ℝ) ≤ 1 / 2) (hu.1.le : s ≤ u) z)
    (κi : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure κi]
    (hκi : κi = correctorLaw S.sched.common.two_le_J s h (1 / 2) S.bndR z (Oracle.normalizedField score s z)
      (none : CoarseStored S.J (Fin S.data.d)) score C εs) :
    ENNReal.ofReal (squaredHellinger (Diffusion.reverseTransitionKernel prior hD hmom (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (le_add_of_nonneg_right hh.le : s ≤ s + h) z) κi) ≤
      ENNReal.ofReal aLoc + ENNReal.ofReal (CA / S.eta) * ∫⁻ u in Ioc s (s + h), ∫⁻ x, φ u x ∂(T u) := by
  have hs : s ∈ Icc s (s + h) := ⟨le_rfl, by linarith⟩
  obtain ⟨-, -, hmoms, -⟩ := hcert s hs
  obtain ⟨-, -, -, hres0⟩ := hcert s hs
  have hm : PosteriorExpMoment prior s z (S.X.cm / 72) ((18 + S.X.cm) * S.X.Cm * S.d1) := by
    have := hmoms
    simp only [returnedCurve_eq, directEulerCurve_self] at this
    exact this
  have hcache : ‖Oracle.normalizedField score s z - Channel.posteriorMean prior s z‖ ≤ 4 * S.bndE := by
    simpa [returnedVelocity_eq, returnedCurve_eq, directEulerCurve_self] using hres0
  have hcm : S.X.cm / 72 = 1 / 2304 := by rw [H.hcm]; norm_num
  have hCA2 : CA / (1 / 2) ≤ CA / S.eta := by
    have hη := S.sched.eta_pos
    have := eta_le_half S
    have hCA0 : 0 ≤ CA := by linarith
    exact div_le_div_of_nonneg_left hCA0 hη (by linarith)
  have hK0 : 1 ≤ (18 + S.X.cm) * S.X.Cm * S.d1 := by
    have := S.one_le_bndK0
    have h18 : (1 : ℝ) ≤ 18 + S.X.cm := by have := S.X.cm_pos; linarith
    unfold DirApproxSchedData.bndK0 at this
    nlinarith [S.X.cm_pos, S.d1_pos]
  refine (claimA_cost_form prior hD hmom S.sched.common.two_le_J s h (1 / 2) score z
    (Oracle.normalizedField score s z) (none : CoarseStored S.J (Fin S.data.d)) hh (bnd_h_le_one hf) (by norm_num)
    le_rfl (κ := S.X.cm / 72) (K0 := (18 + S.X.cm) * S.X.Cm * S.d1) (ε := 4 * S.bndE) (L := S.bndLcov)
    (R := S.bndR) (Ra := Real.sqrt S.d2) (L1 := S.L1) (by have := S.X.cm_pos; positivity) hK0
    (by have := S.bndE_pos; positivity) (by have := S.L1_ge; linarith) S.one_le_bndLcov S.bndR_pos
    (one_le_sqrt_d2 S) (by rw [hcm]; exact bnd_tau2 hf) hm hcache
    ⟨?_, by rintro values ⟨⟩, by rintro values ⟨⟩⟩ (Ω := 0) (W := 0) le_rfl
    (picardOmega_nonneg (by have := S.bndE_pos; positivity))
    (fun u _ => by simp [coarseCorrectionDerivative]) (by rintro values ⟨⟩) le_rfl (by simp)
    ?_ ?_ ?_ ?_ ?_ ?_ hscore C εs hC hεs hεs1 aLoc CA haLoc hCA
    φ hφm hφ T hT κi hκi).trans ?_
  · intro u hu
    obtain ⟨-, -, -, hres⟩ := hcert u hu
    simpa [coarseStoredDerivative, returnedVelocity_eq, returnedCurve_eq, coarseStoredEval_none] using hres
  · intro u hu
    obtain ⟨-, hcov, -, -⟩ := hcert u hu
    simp only [returnedCurve_eq] at hcov
    simpa [coarseStoredEval_none] using hcov.trans (by unfold DirApproxSchedData.bndLcov; linarith)
  · rw [hcm]; exact bnd_hrad H
  · exact bnd_hprec hh hf
  · rw [hcm]; simpa using bnd_hclip H hh hf
  · exact bnd_rho H hh hf
  · exact bnd_two_eta_h hf
  · gcongr

/-- The boundary certificate holds outside the boundary first exception. -/
theorem boundaryCertificateAt_of_not_ex {prior : Measure (EuclideanSpace ℝ (Fin S.data.d))} [IsProbabilityMeasure prior]
    {score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)} {s h : ℝ} (hh : 0 < h)
    (hf : h ≤ S.hF) {z : EuclideanSpace ℝ (Fin S.data.d)} (hz : z ∉ boundaryException S prior score s h) :
    BoundaryCertificateAt S prior score s h z := by
  have hz1 : z ∉ cacheFailureSet S prior score s h := fun h1 => hz (Or.inl h1)
  have hz2 : z ∉ startBad S prior s := fun h1 => hz (Or.inr h1)
  have hm : Posterior.LocalMoments prior s z S.X.cm S.X.Cm S.d1 := by
    by_contra hc; exact hz2 hc
  exact certificate S prior score s h hh hf z hm hz1

end Boundary

section Table
open SqrtDiffusion.Parameters.V3Arith SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
open SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- The simulation accuracy `ξ²/(𝔏₁^{C_tv} W²)` of the local step (`a_loc = C_a (e^{-𝔏₁} + ε_s)`). -/
def epsS : ℝ := data.xi ^ 2 / (sched.common.L1 ^ T.P.Ctv * (sched.common.W : ℝ) ^ 2)

theorem epsS_pos : 0 < epsS T data sched := by
  have := data.xi_pos
  have := sched.common.L1_pos
  have : (0 : ℝ) < sched.common.W := by exact_mod_cast sched.common.W_pos
  unfold epsS; positivity

theorem epsS_lt : epsS T data sched < 1 / 4 := by
  have hx := data.xi_pos
  have hx1 := data.xi_lt_quarter
  have hL : (1 : ℝ) ≤ sched.common.L1 := sched.common.one_lt_L1.le
  have hW : (1 : ℝ) ≤ sched.common.W := by exact_mod_cast sched.common.W_pos
  have h1 : (1 : ℝ) ≤ sched.common.L1 ^ T.P.Ctv * (sched.common.W : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hW)
  unfold epsS
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem aLoc_ok : 9 * Real.exp (-sched.common.L1) + 6 * epsS T data sched ≤ aLocOf T.toEarlyChoiceV3 data sched := by
  have h0 := epsS_pos T data sched
  have hc := T.hCaloc
  have : aLocOf T.toEarlyChoiceV3 data sched = T.P.Caloc * (Real.exp (-sched.common.L1) + epsS T data sched) := rfl
  rw [this]
  have e := Real.exp_pos (-sched.common.L1)
  nlinarith

/-- **`claimA_main_instance`, coarse rounds, from the table.**  For the schedule of the table `T`, a coarse step size
`h_f < h ≤ h_c`, every accepted history outside the first exception `dirKLMsException`, every cost `φ ≥ ‖m̂ - m‖²` and every
family `T_u` of exact transition laws from `(s, z)`, the squared Hellinger distance between the exact transition law
`reverseTransitionKernel … z` and the law `correctorLaw` of the corrector output is at most the `claimA` bound with
`a_loc = aLocOf` and `C_A = T.P.CA`. -/
theorem claimA_coarse_of_table {h s : ℝ} (hF : (T.S data sched).hF < h) (hhi : h ≤ (T.S data sched).hC)
    (prior : Measure (EuclideanSpace ℝ (Fin (T.S data sched).data.d))) [IsProbabilityMeasure prior]
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
    {D : ℝ} (hD : 0 ≤ D) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin (T.S data sched).data.d) → EuclideanSpace ℝ (Fin (T.S data sched).data.d))
    (hscore : Measurable (Function.uncurry score)) (umax εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s + 3 * h + Real.log (Oracle.queryScale ((T.S data sched).prec h)) ≤ umax)
    (q : EuclideanSpace ℝ (Fin (T.S data sched).data.d) × DirApproxV3KLFlat (schedParams (T.S data sched) h) (Fin (T.S data sched).data.d))
    (hq : q ∉ dirKLMsException (T.S data sched) h prior score s)
    (hacc : (dirApproxV3KLCoarsePotential (schedParams (T.S data sched) h) (schedParams_two_le_J (T.S data sched) h)
      (schedParams_Nval_pos (T.S data sched) h) s h q.1 (dirApproxV3KLToSeeds q.2) score).accepted = true)
    (φ : ℝ → EuclideanSpace ℝ (Fin (T.S data sched).data.d) → ℝ≥0∞) (hφm : Measurable (Function.uncurry φ))
    (hφ : ∀ u x, ENNReal.ofReal (‖Oracle.normalizedField score u x - Channel.posteriorMean prior u x‖ ^ 2) ≤ φ u x)
    (Tr : ℝ → Measure (EuclideanSpace ℝ (Fin (T.S data sched).data.d)))
    (hTr : ∀ u (hu : u ∈ Ioc s (s + h)),
      Tr u = Diffusion.reverseTransitionKernel prior hD hmom (T.S data sched).sched.eta_pos.le (hu.1.le : s ≤ u) q.1)
    (κi : Measure (EuclideanSpace ℝ (Fin (T.S data sched).data.d))) [IsProbabilityMeasure κi]
    (hκi : κi = correctorLaw (schedParams_two_le_J (T.S data sched) h) s h (T.S data sched).eta
      ((T.S data sched).sched.clipRadius h) q.1 (dirApproxV3Cache score s q.1)
      (coarseStoredOf (T.S data sched) h score s q) score 512 (epsS T data sched)) :
    ENNReal.ofReal (squaredHellinger (Diffusion.reverseTransitionKernel prior hD hmom
        (T.S data sched).sched.eta_pos.le
        (le_add_of_nonneg_right ((T.S data sched).sched.hF_pos.trans hF).le : s ≤ s + h) q.1) κi) ≤
      ENNReal.ofReal (aLocOf T.toEarlyChoiceV3 data sched) +
        ENNReal.ofReal (T.P.CA / (T.S data sched).eta) * ∫⁻ u in Ioc s (s + h), ∫⁻ x, φ u x ∂(Tr u) := by
  obtain ⟨hcal, -, hκ, hκlow, hκmix⟩ := T.toEarlyChoice.admissible data sched
  exact claimA_coarse_step hcal hκ hκmix hκlow hF hhi prior hprior score hscore s umax εsc hass hu
    (T.clipHyp data sched) hD hmom q hq hacc 512 (epsS T data sched) (by norm_num) (epsS_pos T data sched)
    (epsS_lt T data sched) _ T.P.CA (aLoc_ok T data sched) T.hCA φ hφm hφ Tr hTr κi hκi

/-- **`claimA_main_instance`, boundary rounds, from the table.** -/
theorem claimA_boundary_of_table {h s : ℝ} (hh : 0 < h) (hf : h ≤ (T.S data sched).hF)
    (prior : Measure (EuclideanSpace ℝ (Fin (T.S data sched).data.d))) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin (T.S data sched).data.d) → EuclideanSpace ℝ (Fin (T.S data sched).data.d))
    (hscore : Measurable (Function.uncurry score))
    (z : EuclideanSpace ℝ (Fin (T.S data sched).data.d))
    (hcert : DirApproxV3BndConsumer.BoundaryCertificateAt (T.S data sched) prior score s h z)
    (φ : ℝ → EuclideanSpace ℝ (Fin (T.S data sched).data.d) → ℝ≥0∞) (hφm : Measurable (Function.uncurry φ))
    (hφ : ∀ u x, ENNReal.ofReal (‖Oracle.normalizedField score u x - Channel.posteriorMean prior u x‖ ^ 2) ≤ φ u x)
    (Tr : ℝ → Measure (EuclideanSpace ℝ (Fin (T.S data sched).data.d)))
    (hTr : ∀ u (hu : u ∈ Ioc s (s + h)),
      Tr u = Diffusion.reverseTransitionKernel prior hD hmom (by norm_num : (0 : ℝ) ≤ 1 / 2) (hu.1.le : s ≤ u) z)
    (κi : Measure (EuclideanSpace ℝ (Fin (T.S data sched).data.d))) [IsProbabilityMeasure κi]
    (hκi : κi = correctorLaw (T.S data sched).sched.common.two_le_J s h (1 / 2) (T.S data sched).bndR z
      (Oracle.normalizedField score s z) (none : CoarseStored (T.S data sched).J (Fin (T.S data sched).data.d)) score 512
      (epsS T data sched)) :
    ENNReal.ofReal (squaredHellinger (Diffusion.reverseTransitionKernel prior hD hmom
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_add_of_nonneg_right hh.le : s ≤ s + h) z) κi) ≤
      ENNReal.ofReal (aLocOf T.toEarlyChoiceV3 data sched) +
        ENNReal.ofReal (T.P.CA / (T.S data sched).eta) * ∫⁻ u in Ioc s (s + h), ∫⁻ x, φ u x ∂(Tr u) :=
  claimA_boundary_step_wire (T.clipHyp data sched) prior hD hmom score hscore hh hf z hcert 512 (epsS T data sched)
    (by norm_num) (epsS_pos T data sched) (epsS_lt T data sched) _ T.P.CA (aLoc_ok T data sched) T.hCA φ hφm hφ Tr hTr κi hκi

end Table

end SqrtDiffusion.Algorithm.V3ClaimAWire
