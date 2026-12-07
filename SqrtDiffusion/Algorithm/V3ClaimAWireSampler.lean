import SqrtDiffusion.Algorithm.V3ClaimAWireInstance
import SqrtDiffusion.Algorithm.V3ClaimAWireKernel
import SqrtDiffusion.Algorithm.V3ClaimAWireCertRec
import SqrtDiffusion.Algorithm.V3SamplerCert
import SqrtDiffusion.Algorithm.V3SamplerMain
import SqrtDiffusion.Algorithm.V3SamplerFinal

/-!
# Claim A for the concrete sampler: the corrector kernels `Kc` and `ClaimAHyp`

`corrKc T data sched score : Item → Kernel (Pt S × Seeds S) (Pt S)`: the implemented corrector sample of the interval `c` as a
function of the starting state and of the predictor's seeds (`correctorKernel` with the cached estimate `m̂_s^cache`, the stored
array `coarseStoredK` of the unconditional recurrence for a coarse interval, `none` for a boundary interval, strength `η`
resp. `η_b = 1/2`, clipping radius `R_h` resp. `R_b`, `C = 512`, `ε_s = ξ²/(𝔏₁^{C_tv} W²)`).
`claimAHyp_of_table`: `ClaimAHyp` of `V3SamplerCert` (the hypothesis of `main_theorem_v3`) for `Kc = corrKc`, from the
manuscript hypotheses of the table.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 3200000

noncomputable section
namespace SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram Filter Predictor
open scoped Topology ENNReal Classical
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Parameters SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters.V3Arith
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
open SqrtDiffusion.Algorithm.V3Sampler

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- The corrector kernels of the concrete sampler. -/
def corrKc (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) (c : Item) :
    Kernel (Pt (T.S data sched) × Seeds (T.S data sched)) (Pt (T.S data sched)) :=
  if hc : Item.valid (T.S data sched) c ∧ c.1 = 0 then
    correctorKernel (schedParams_two_le_J (T.S data sched) ((Gr (T.S data sched)).mesh (Item.toCoarse c).1))
      ((Gr (T.S data sched)).start (Item.toCoarse c)) ((Gr (T.S data sched)).mesh (Item.toCoarse c).1)
      (T.S data sched).eta ((T.S data sched).sched.clipRadius ((Gr (T.S data sched)).mesh (Item.toCoarse c).1)) score
      (fun a => a.1)
      (fun a => dirApproxV3Cache score ((Gr (T.S data sched)).start (Item.toCoarse c)) a.1)
      (fun a => coarseStoredK (T.S data sched) ((Gr (T.S data sched)).mesh (Item.toCoarse c).1) score
        ((Gr (T.S data sched)).start (Item.toCoarse c)) a.1 (seedAt (T.S data sched) a.2 (Item.toCoarse c)))
      512 (epsS T data sched)
  else if hb : Item.valid (T.S data sched) c ∧ c.1 = 1 then
    correctorKernel (T.S data sched).sched.common.two_le_J ((Gr (T.S data sched)).boundaryPiece c.2.1).left
      ((Gr (T.S data sched)).boundaryPiece c.2.1).length (1 / 2) (T.S data sched).bndR score
      (fun a => a.1)
      (fun a => Oracle.normalizedField score ((Gr (T.S data sched)).boundaryPiece c.2.1).left a.1)
      (fun _ => (none : CoarseStored (T.S data sched).J (Fin (T.S data sched).data.d))) 512 (epsS T data sched)
  else Kernel.deterministic (fun a => a.1) measurable_fst

/-- The score is jointly measurable. -/
class ScoreMeasurable (S : DirApproxSchedData) (score : ℝ → Pt S → Pt S) : Prop where
  hscore : Measurable (Function.uncurry score)

theorem corrKc_isMarkov (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))
    (hscore : Measurable (Function.uncurry score)) (c : Item) : IsMarkovKernel (corrKc T data sched score c) := by
  unfold corrKc
  split_ifs with hc hb
  · exact correctorKernel_isMarkov _ _ _ _ _ score hscore _ _ _ measurable_fst
      (dirApproxV3Measurable_cache score hscore _ measurable_fst)
      ((measurable_coarseStoredK (T.S data sched) _ score hscore _).comp
        (measurable_fst.prodMk ((measurable_seedAt (S := T.S data sched) (Item.toCoarse c)).comp measurable_snd))) _ _
  · exact correctorKernel_isMarkov _ _ _ _ _ score hscore _ _ _ measurable_fst
      ((Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_fst))
      measurable_const _ _
  · infer_instance

instance [h : ScoreMeasurable (T.S data sched) score] (c : Item) : IsMarkovKernel (corrKc T data sched score c) :=
  corrKc_isMarkov T data sched score h.hscore c

open SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndConsumer SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndExecution
open SqrtDiffusion.Algorithm.V3Comparison


/-- The kernel of the exact transition depends only on the endpoints. -/
theorem reverseTransitionKernel_congr {ι : Type*} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {D η a a' b b' : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D) (hη : 0 ≤ η) (h : a = a') (h' : b = b')
    (hab : a ≤ b) (hab' : a' ≤ b') :
    reverseTransitionKernel prior hD hm hη hab = reverseTransitionKernel prior hD hm hη hab' := by
  subst h; subst h'; rfl

section HypsForm
variable {S : DirApproxSchedData}

/-- **Claim A for a coarse round from the premises**: the hypotheses `hmoment`, `hcache`, `hsel`, `hcov` (the output of the T5
adapter) for an arbitrary stored array. -/
theorem claimA_coarse_of_hyps (H : ClipHyp S) {s h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
    (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior] {D : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (hscore : Measurable (Function.uncurry score))
    (z m : EuclideanSpace ℝ (Fin S.data.d)) (stored : CoarseStored (schedParams S h).J (Fin S.data.d))
    (hmoment : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1))
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ S.eps h)
    (hres : PicardResidual (schedParams_two_le_J S h) s h prior z m stored (S.eps h))
    (hcov : ∀ u ∈ Icc s (s + h), Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
      (coarseStoredEval (schedParams_two_le_J S h) s h z m stored u))) ≤ 7584 * S.tol h)
    (C εs : ℝ) (hC : 512 ≤ C) (hεs : 0 < εs) (hεs1 : εs < 1 / 4) (aLoc CA : ℝ)
    (haLoc : 9 * Real.exp (-S.L1) + 6 * εs ≤ aLoc) (hCA : 27 / 16 ≤ CA)
    (φ : ℝ → EuclideanSpace ℝ (Fin S.data.d) → ℝ≥0∞) (hφm : Measurable (Function.uncurry φ))
    (hφ : ∀ u x, ENNReal.ofReal (‖Oracle.normalizedField score u x - Channel.posteriorMean prior u x‖ ^ 2) ≤ φ u x)
    (T : ℝ → Measure (EuclideanSpace ℝ (Fin S.data.d)))
    (hT : ∀ u (hu : u ∈ Ioc s (s + h)),
      T u = reverseTransitionKernel prior hD hmom S.sched.eta_pos.le (hu.1.le : s ≤ u) z)
    (κi : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure κi]
    (hκi : κi = correctorLaw (schedParams_two_le_J S h) s h S.eta (S.sched.clipRadius h) z m stored score C εs) :
    ENNReal.ofReal (squaredHellinger (reverseTransitionKernel prior hD hmom S.sched.eta_pos.le
        (le_add_of_nonneg_right (S.sched.hF_pos.trans hF).le : s ≤ s + h) z) κi) ≤
      ENNReal.ofReal aLoc + ENNReal.ofReal (CA / S.eta) * ∫⁻ u in Ioc s (s + h), ∫⁻ x, φ u x ∂(T u) := by
  have hh : 0 < h := S.sched.hF_pos.trans hF
  have hL1 := S.L1_ge
  have hL : 1 ≤ 7584 * S.tol h := by
    have h1 : 1 ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    linarith
  have hΩsel := picard_selected_le_omega (schedParams_two_le_J S h) s hh (coarse_h_le_one S hhi)
    (by norm_num : (0:ℝ) < 1/32) (by have := S.sched.common.one_lt_d1; linarith)
    hmoment hcache (coarse_tau S hhi) hres.selected
  have hΩpanel : ∀ values, stored = some values → ∀ i : Fin (schedParams S h).J,
      ∀ y ∈ directCoarsePanel (schedParams S h).J s h i,
      ‖picardPiece (schedParams_two_le_J S h) s h values i y‖ ≤
        picardOmega (1 / 32) (16 * S.d1) (S.eps h) := by
    intro values hv i y hy
    rw [hv] at hres
    exact picard_panel_le_omega (schedParams_two_le_J S h) s hh (coarse_h_le_one S hhi)
      (by norm_num : (0:ℝ) < 1/32) (by have := S.sched.common.one_lt_d1; linarith)
      hmoment hcache (coarse_tau S hhi) hres i y hy
  have hsq16 : Real.sqrt (16 * S.d1) = 4 * Real.sqrt S.d1 := by
    rw [show (16 : ℝ) * S.d1 = 4 ^ 2 * S.d1 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  exact claimA_cost_form prior hD hmom (schedParams_two_le_J S h) s h S.eta score z m stored hh
    (coarse_h_le_one S hhi) S.sched.eta_pos (eta_le_half S)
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

end HypsForm

variable {T data sched}

theorem corrKc_apply_coarse (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))
    (hscore : Measurable (Function.uncurry score)) {c : Item}
    (hvc : Item.valid (T.S data sched) c ∧ c.1 = 0) (z : Pt (T.S data sched)) (sd : Seeds (T.S data sched)) :
    corrKc T data sched score c (z, sd) =
      correctorLaw (schedParams_two_le_J (T.S data sched) ((Gr (T.S data sched)).mesh (Item.toCoarse c).1))
        ((Gr (T.S data sched)).start (Item.toCoarse c)) ((Gr (T.S data sched)).mesh (Item.toCoarse c).1)
        (T.S data sched).eta ((T.S data sched).sched.clipRadius ((Gr (T.S data sched)).mesh (Item.toCoarse c).1))
        z (dirApproxV3Cache score ((Gr (T.S data sched)).start (Item.toCoarse c)) z)
        (coarseStoredK (T.S data sched) ((Gr (T.S data sched)).mesh (Item.toCoarse c).1) score
          ((Gr (T.S data sched)).start (Item.toCoarse c)) z (seedAt (T.S data sched) sd (Item.toCoarse c)))
        score 512 (epsS T data sched) := by
  unfold corrKc
  rw [dif_pos hvc]
  exact correctorKernel_apply _ _ _ _ _ score hscore _ _ _ measurable_fst
      (dirApproxV3Measurable_cache score hscore _ measurable_fst)
      ((measurable_coarseStoredK (T.S data sched) _ score hscore _).comp
        (measurable_fst.prodMk ((measurable_seedAt (S := T.S data sched) (Item.toCoarse c)).comp measurable_snd))) _ _ _

theorem corrKc_apply_bnd (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))
    (hscore : Measurable (Function.uncurry score)) {c : Item}
    (hvc : Item.valid (T.S data sched) c ∧ c.1 = 1) (z : Pt (T.S data sched)) (sd : Seeds (T.S data sched)) :
    corrKc T data sched score c (z, sd) =
      correctorLaw (T.S data sched).sched.common.two_le_J ((Gr (T.S data sched)).boundaryPiece c.2.1).left
        ((Gr (T.S data sched)).boundaryPiece c.2.1).length (1 / 2) (T.S data sched).bndR z
        (Oracle.normalizedField score ((Gr (T.S data sched)).boundaryPiece c.2.1).left z)
        (none : CoarseStored (T.S data sched).J (Fin (T.S data sched).data.d)) score 512 (epsS T data sched) := by
  unfold corrKc
  have hn : ¬ (Item.valid (T.S data sched) c ∧ c.1 = 0) := fun h => by have := h.2; have := hvc.2; omega
  rw [dif_neg hn, dif_pos hvc]
  exact correctorKernel_apply _ _ _ _ _ score hscore _ _ _ measurable_fst
      ((Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_fst))
      measurable_const _ _ _

/-- The score cost dominates `‖m̂ - m‖²` (it is equal to it). -/
theorem scoreCost_ge {prior : Measure (Pt (T.S data sched))} [IsProbabilityMeasure prior]
    {score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)} (u : ℝ) (x : Pt (T.S data sched)) :
    ENNReal.ofReal (‖Oracle.normalizedField score u x - Channel.posteriorMean prior u x‖ ^ 2) ≤
      scoreCost prior score u x := le_rfl

theorem measurable_scoreCost {prior : Measure (Pt (T.S data sched))} [IsProbabilityMeasure prior]
    {score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)} (hscore : Measurable (Function.uncurry score)) :
    Measurable (Function.uncurry (scoreCost prior score)) := by
  have h1 : Measurable (fun p : ℝ × Pt (T.S data sched) => Oracle.normalizedField score p.1 p.2) :=
    Oracle.measurable_normalizedField hscore
  have h2 : Measurable (fun p : ℝ × Pt (T.S data sched) => Channel.posteriorMean prior p.1 p.2) :=
    Channel.measurable_posteriorMean prior
  unfold scoreCost Tests.meanHistoryScoreError
  exact ENNReal.measurable_ofReal.comp ((h1.sub h2).norm.pow_const 2)

/-- **`ClaimAHyp` of the concrete sampler** from the hypotheses of the table: for the kernels `corrKc` and a transition family
`tf` whose kernels are the exact transition kernels with strength `η` on coarse intervals and `η_b = 1/2` on boundary
intervals, for every certified starting point and candidate (`CoarseCert`, `BoundaryCertificateAt` and its residual conjunct),
the squared Hellinger distance between the corrector sample and the exact transition law is at most the bound of
`eq:local-error` with `a_loc = aLocOf`, `C_A = T.P.CA` and the cost `φ_u = ‖m̂_u - m_u‖²`. -/
theorem claimAHyp_of_table (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior] {D : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) [hs : ScoreMeasurable (T.S data sched) score]
    (tf : TransFamily (Channel.outputLaw prior) (Gr (T.S data sched)).uMin (Gr (T.S data sched)).uMax)
    (htfC : ∀ c, Item.valid (T.S data sched) c → c.1 = 0 →
      ∀ u (hu : u ∈ Ioc (Item.start (T.S data sched) c) (Item.stop (T.S data sched) c)) z,
        tf.Tr (Item.start (T.S data sched) c) (u, z) =
          reverseTransitionKernel prior hD hmom (T.S data sched).sched.eta_pos.le hu.1.le z)
    (htfB : ∀ c, Item.valid (T.S data sched) c → c.1 = 1 →
      ∀ u (hu : u ∈ Ioc (Item.start (T.S data sched) c) (Item.stop (T.S data sched) c)) z,
        tf.Tr (Item.start (T.S data sched) c) (u, z) =
          reverseTransitionKernel prior hD hmom (by norm_num : (0 : ℝ) ≤ 1 / 2) hu.1.le z) :
    ClaimAHyp prior score tf (corrKc T data sched score) T.P.CA (T.S data sched).eta
      (aLocOf T.toEarlyChoiceV3 data sched) := by
  intro c z sd hv hC hB
  have hscore := hs.hscore
  by_cases hc0 : c.1 = 0
  · have hvc : Item.valid (T.S data sched) c ∧ c.1 = 0 := ⟨hv, hc0⟩
    have hp : Item.toCoarse c ∈ (Gr (T.S data sched)).coarse := by
      rcases hv with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    have hF : (T.S data sched).hF < (Gr (T.S data sched)).mesh (Item.toCoarse c).1 := (Gr (T.S data sched)).hF_lt_mesh hp
    have hhi : (Gr (T.S data sched)).mesh (Item.toCoarse c).1 ≤ (T.S data sched).hC := (Gr (T.S data sched)).mesh_le_hC _
    have hh : 0 < (Gr (T.S data sched)).mesh (Item.toCoarse c).1 := (Gr (T.S data sched)).mesh_pos _
    have hstart : Item.start (T.S data sched) c = (Gr (T.S data sched)).start (Item.toCoarse c) := by
      simp [Item.start, hv, hc0]
    have hstop : Item.stop (T.S data sched) c = (Gr (T.S data sched)).start (Item.toCoarse c) +
        (Gr (T.S data sched)).mesh (Item.toCoarse c).1 := by
      simp [Item.stop, hv, hc0, (Gr (T.S data sched)).stop_eq_start_add]
    obtain ⟨hm, hca, hmc, hpn⟩ := hC hc0
    obtain ⟨-, hres, hcov⟩ := coarse_hyps_of_cert hF hhi prior score ((Gr (T.S data sched)).start (Item.toCoarse c)) z
      (seedAt (T.S data sched) sd (Item.toCoarse c)) hm hca hmc hpn
    have hcacheε := (coarse_hyps_of_cert hF hhi prior score ((Gr (T.S data sched)).start (Item.toCoarse c)) z
      (seedAt (T.S data sched) sd (Item.toCoarse c)) hm hca hmc hpn).1
    have e2 := corrKc_apply_coarse (T := T) (data := data) (sched := sched) score hscore hvc z sd
    have hPm := isProbabilityMeasure_correctorLaw (schedParams_two_le_J (T.S data sched)
      ((Gr (T.S data sched)).mesh (Item.toCoarse c).1)) ((Gr (T.S data sched)).start (Item.toCoarse c))
      ((Gr (T.S data sched)).mesh (Item.toCoarse c).1) (T.S data sched).eta
      ((T.S data sched).sched.clipRadius ((Gr (T.S data sched)).mesh (Item.toCoarse c).1)) z
      (dirApproxV3Cache score ((Gr (T.S data sched)).start (Item.toCoarse c)) z)
      (coarseStoredK (T.S data sched) ((Gr (T.S data sched)).mesh (Item.toCoarse c).1) score
        ((Gr (T.S data sched)).start (Item.toCoarse c)) z (seedAt (T.S data sched) sd (Item.toCoarse c)))
      score hscore 512 (epsS T data sched)
    have e1 := htfC c hv hc0 (Item.stop (T.S data sched) c) ⟨by rw [hstart, hstop]; linarith, le_rfl⟩ z
    have hab : (Gr (T.S data sched)).start (Item.toCoarse c) ≤
        (Gr (T.S data sched)).start (Item.toCoarse c) + (Gr (T.S data sched)).mesh (Item.toCoarse c).1 := by linarith
    have hη0 := (T.S data sched).sched.eta_pos.le
    have hT : ∀ u (hu : u ∈ Ioc ((Gr (T.S data sched)).start (Item.toCoarse c))
        ((Gr (T.S data sched)).start (Item.toCoarse c) + (Gr (T.S data sched)).mesh (Item.toCoarse c).1)),
        tf.Tr (Item.start (T.S data sched) c) (u, z) =
          reverseTransitionKernel prior hD hmom hη0 (hu.1.le : (Gr (T.S data sched)).start (Item.toCoarse c) ≤ u) z := by
      intro u hu
      have := htfC c hv hc0 u ⟨by rw [hstart]; exact hu.1, by rw [hstop]; exact hu.2⟩ z
      rw [this]
      exact congrArg (fun K => K z) (reverseTransitionKernel_congr prior hD hmom hη0 hstart rfl _ _)
    have key := claimA_coarse_of_hyps (T.clipHyp data sched) hF hhi prior hD hmom score hscore z
      (dirApproxV3Cache score ((Gr (T.S data sched)).start (Item.toCoarse c)) z)
      (coarseStoredK (T.S data sched) ((Gr (T.S data sched)).mesh (Item.toCoarse c).1) score
        ((Gr (T.S data sched)).start (Item.toCoarse c)) z (seedAt (T.S data sched) sd (Item.toCoarse c)))
      hm hcacheε hres hcov 512 (epsS T data sched) (by norm_num) (epsS_pos T data sched) (epsS_lt T data sched) _
      T.P.CA (aLoc_ok T data sched) T.hCA (scoreCost prior score) (measurable_scoreCost hscore)
      (fun u x => scoreCost_ge u x) (fun u => tf.Tr (Item.start (T.S data sched) c) (u, z)) hT
      (corrKc T data sched score c (z, sd)) e2
    have hK : tf.Tr (Item.start (T.S data sched) c) (Item.stop (T.S data sched) c, z) =
        reverseTransitionKernel prior hD hmom hη0 hab z :=
      e1.trans (congrArg (fun K => K z) (reverseTransitionKernel_congr prior hD hmom hη0 hstart hstop _ _))
    have hI : Set.Ioc (Item.start (T.S data sched) c) (Item.stop (T.S data sched) c) =
        Set.Ioc ((Gr (T.S data sched)).start (Item.toCoarse c))
          ((Gr (T.S data sched)).start (Item.toCoarse c) + (Gr (T.S data sched)).mesh (Item.toCoarse c).1) := by
      rw [hstart, hstop]
    rw [hI]
    have hsH : squaredHellinger (tf.Tr (Item.start (T.S data sched) c) (Item.stop (T.S data sched) c, z))
        (corrKc T data sched score c (z, sd)) =
        squaredHellinger (reverseTransitionKernel prior hD hmom hη0 hab z) (corrKc T data sched score c (z, sd)) :=
      squaredHellinger_congr hK rfl
    rw [hsH]
    exact key
  · have hc1 : c.1 = 1 := by
      rcases hv with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hc0
      · exact h
    have hvc : Item.valid (T.S data sched) c ∧ c.1 = 1 := ⟨hv, hc1⟩
    have hbnd : c.2.1 < (Gr (T.S data sched)).boundaryCount := by
      rcases hv with ⟨h, _⟩ | ⟨_, h, _⟩
      · exact absurd h hc0
      · exact h
    have hlt := boundaryPiece_left_lt (Gr (T.S data sched)) hbnd
    have hpos : 0 < ((Gr (T.S data sched)).boundaryPiece c.2.1).length := by
      have h1 := (Gr (T.S data sched)).initialPiece_left_lt_right (k := (Gr (T.S data sched)).rootCount + c.2.1) (by
        unfold V3Grid.initialCount; omega)
      rw [(Gr (T.S data sched)).initialPiece_boundary c.2.1 hbnd] at h1
      unfold V3Piece.length
      linarith
    have hf : ((Gr (T.S data sched)).boundaryPiece c.2.1).length ≤ (T.S data sched).hF :=
      (Gr (T.S data sched)).boundaryPiece_length_le c.2.1
    have hstart : Item.start (T.S data sched) c = ((Gr (T.S data sched)).boundaryPiece c.2.1).left := by
      simp [Item.start, hv, hc0]
    have hstop : Item.stop (T.S data sched) c = ((Gr (T.S data sched)).boundaryPiece c.2.1).left +
        ((Gr (T.S data sched)).boundaryPiece c.2.1).length := by
      simp [Item.stop, hv, hc0, V3Piece.length]
    have e2 := corrKc_apply_bnd (T := T) (data := data) (sched := sched) score hscore hvc z sd
    have e1 := htfB c hv hc1 (Item.stop (T.S data sched) c) ⟨by rw [hstart, hstop]; linarith, le_rfl⟩ z
    have hab : ((Gr (T.S data sched)).boundaryPiece c.2.1).left ≤
        ((Gr (T.S data sched)).boundaryPiece c.2.1).left + ((Gr (T.S data sched)).boundaryPiece c.2.1).length := by
      linarith
    have hη0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hT : ∀ u (hu : u ∈ Ioc ((Gr (T.S data sched)).boundaryPiece c.2.1).left
        (((Gr (T.S data sched)).boundaryPiece c.2.1).left + ((Gr (T.S data sched)).boundaryPiece c.2.1).length)),
        tf.Tr (Item.start (T.S data sched) c) (u, z) =
          reverseTransitionKernel prior hD hmom hη0 (hu.1.le : ((Gr (T.S data sched)).boundaryPiece c.2.1).left ≤ u) z := by
      intro u hu
      have := htfB c hv hc1 u ⟨by rw [hstart]; exact hu.1, by rw [hstop]; exact hu.2⟩ z
      rw [this]
      exact congrArg (fun K => K z) (reverseTransitionKernel_congr prior hD hmom hη0 hstart rfl _ _)
    have key := claimA_boundary_step_wire (T.clipHyp data sched) prior hD hmom score hscore hpos hf z (hB hc1).1
      512 (epsS T data sched) (by norm_num) (epsS_pos T data sched) (epsS_lt T data sched) _ T.P.CA
      (aLoc_ok T data sched) T.hCA (scoreCost prior score) (measurable_scoreCost hscore)
      (fun u x => scoreCost_ge u x) (fun u => tf.Tr (Item.start (T.S data sched) c) (u, z)) hT
      (corrKc T data sched score c (z, sd)) e2
    have hK : tf.Tr (Item.start (T.S data sched) c) (Item.stop (T.S data sched) c, z) =
        reverseTransitionKernel prior hD hmom hη0 hab z :=
      e1.trans (congrArg (fun K => K z) (reverseTransitionKernel_congr prior hD hmom hη0 hstart hstop _ _))
    have hI : Set.Ioc (Item.start (T.S data sched) c) (Item.stop (T.S data sched) c) =
        Set.Ioc ((Gr (T.S data sched)).boundaryPiece c.2.1).left
          (((Gr (T.S data sched)).boundaryPiece c.2.1).left + ((Gr (T.S data sched)).boundaryPiece c.2.1).length) := by
      rw [hstart, hstop]
    rw [hI]
    have hsH : squaredHellinger (tf.Tr (Item.start (T.S data sched) c) (Item.stop (T.S data sched) c, z))
        (corrKc T data sched score c (z, sd)) =
        squaredHellinger (reverseTransitionKernel prior hD hmom hη0 hab z) (corrKc T data sched score c (z, sd)) :=
      squaredHellinger_congr hK rfl
    rw [hsH]
    exact key

/-- **`ClaimAHyp` for the concrete transition family `v3TF` of the sampler** (strength `η` on `[u_min, termStart]`, `η_b = 1/2`
afterwards) and the corrector kernels `corrKc`: the only hypotheses are those of the table. -/
theorem claimAHyp_v3TF (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal (data.d : ℝ))
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) [hs : ScoreMeasurable (T.S data sched) score] :
    ClaimAHyp prior score (v3TF T.toEarlyChoiceV3 data sched prior hm) (corrKc T data sched score) T.P.CA
      (T.S data sched).eta (aLocOf T.toEarlyChoiceV3 data sched) := by
  refine claimAHyp_of_table prior (D := (data.d : ℝ)) (Nat.cast_nonneg _) hm score
    (v3TF T.toEarlyChoiceV3 data sched prior hm) ?_ ?_
  · intro c hv hc0 u hu z
    have hp : Item.toCoarse c ∈ (Gr (T.S data sched)).coarse := Item.mem_coarse_of_valid _ hv hc0
    have hstop : Item.stop (T.S data sched) c ≤ (Gr (T.S data sched)).termStart := by
      rw [Item.stop_coarse _ hv hc0]
      exact (Gr (T.S data sched)).stop_le_termStart hp
    exact pwTransFamily_apply_left prior (Nat.cast_nonneg _) hm _ _ _ _ (Item.uMin_le_start _ c) hu.1.le
      (hu.2.trans hstop) z
  · intro c hv hc1 u hu z
    have hb := Item.lt_boundaryCount_of_valid _ hv hc1
    have hleft : (Gr (T.S data sched)).termStart ≤ Item.start (T.S data sched) c := by
      rw [Item.start_bnd _ hv hc1]
      exact (Gr (T.S data sched)).boundaryPiece_left_ge _
    exact pwTransFamily_apply_right prior (Nat.cast_nonneg _) hm _ _ _ _ hleft hu.1.le
      (hu.2.trans (Item.stop_le_uMax _ c)) z

theorem scoreMeasurable_of_samplerHyp {S : DirApproxSchedData} {prior : Measure (Pt S)} {score : ℝ → Pt S → Pt S}
    (h : SamplerHyp S prior score) : ScoreMeasurable S score := ⟨h.hscore⟩

/-- **`thm:main` for the concrete v3 sampler with the concrete corrector `corrKc`**: `main_theorem_v3` with `Kc = corrKc` and
Claim A (`ClaimAHyp`) discharged by `claimAHyp_v3TF`.  The hypotheses are those of `main_theorem_v3` (for the table
`T : EarlyChoiceV3A`, i.e. with the lower bounds `C_clip ≥ clipMin`, `C_A ≥ 27/16`, `C_a ≥ 9`, `C_{𝔏₁} ≥ max (36K_r) (300K_r') (2C_clip)`)
and nothing else. -/
theorem main_theorem_v3_wired
    (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) [hSH : SamplerHyp (T.S data sched) prior score]
    [hSM : ScoreMeasurable (T.S data sched) score]
    (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (N : ℕ) (hN : 1 ≤ N) :
    totalVariationDistance
      ((finiteHistoryLaw (X := fun _ : ℕ => Rec (T.S data sched)) (mu0 (T.S data sched))
        (kap (T.S data sched) prior score N
          (v3TF T.toEarlyChoiceV3 data sched prior (lintegral_sq_le prior hmem _ hm)) (corrKc T data sched score) false)
        (nMax (T.S data sched))).map (outFun (nMax (T.S data sched))))
      ((prior.prod (stdGaussian (Pt (T.S data sched)))).map
        (fun q => q.1 + Real.sqrt data.delta • q.2)) ≤
      5 * data.xi + 4 * (Bof T.toEarlyChoiceV3 data sched * εsc) + 3 * (sched.n0 * Lc T.toEarlyChoiceV3 data sched) / N :=
  main_theorem_v3 T.toEarlyChoiceV3 data sched prior hmem hm score εsc hεsc hass hdim N hN (corrKc T data sched score)
    (claimAHyp_v3TF prior (lintegral_sq_le prior hmem _ hm) score)

end SqrtDiffusion.Algorithm.V3ClaimAWire
