import SqrtDiffusion.Algorithm.V3ClaimAWireCallsNum
import SqrtDiffusion.Algorithm.V3SamplerCapCount

/-!
# The corrector `corrKc` as a family of score programs with at most `B` evaluations

`docs/implementation/V3-corrector-calls.md`.  For an item `c` the corrector of `corrKc` is the typed subdivision sampler
`correctorSubdivisionOracle` driven by the seeds `v_c ∈ Fin k_c → Seed d M_c`, returned to physical coordinates by `retardedReturn`.
`corrProg` is this program (a `ScoreProgram` with output in `Pt S`); the internal randomness `ω ∈ Ω = Π_c (Fin k_c → Seed d M_c)` has the
law `ν = ⊗_c subdivisionSeedLaw d M_c k_c` (`Measure.infinitePi`).  `corrCP` is the resulting `CorrectorProgs` with
`B = Bcorr = ⌈Kb 𝔏₁²⌉`; `corrCP_kernel : (corrCP …).kernel = corrKc …`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024

noncomputable section
namespace SqrtDiffusion.Algorithm.V3ClaimAWire

-- The retarget of the corrector onto the unlagged guiding trajectory makes `retardedReturn`
-- unfold to `correctorGuide`, whose body is a `Sum.elim` on the stored tag.  Keeping the two
-- stored evaluators opaque here avoids an unfolding blow-up in the kernel identification below.
attribute [local irreducible] SqrtDiffusion.Algorithm.Execution.correctorStoredEval
  SqrtDiffusion.Algorithm.Execution.correctorGuide
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram Filter Predictor
open scoped Topology ENNReal Classical
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Parameters SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters.V3Arith
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Simulation.OneCoin

section Items

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
  (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))

/-- The starting time of the interval of the item `c` (coarse: `s`; boundary: left end of the boundary piece). -/
def cS (c : Item) : ℝ :=
  if c.1 = 0 then (Gr (T.S data sched)).start (Item.toCoarse c) else ((Gr (T.S data sched)).boundaryPiece c.2.1).left

/-- The step size of the item `c`. -/
def cH (c : Item) : ℝ :=
  if c.1 = 0 then (Gr (T.S data sched)).mesh (Item.toCoarse c).1 else ((Gr (T.S data sched)).boundaryPiece c.2.1).length

/-- The strength of the item `c` (`η` on coarse intervals, `1/2` on boundary intervals). -/
def cEta (c : Item) : ℝ := if c.1 = 0 then (T.S data sched).eta else 1 / 2

/-- The clipping radius of the item `c` (`R_h` coarse, `R_b` boundary). -/
def cR (c : Item) : ℝ :=
  if c.1 = 0 then (T.S data sched).sched.clipRadius ((Gr (T.S data sched)).mesh (Item.toCoarse c).1)
  else (T.S data sched).bndR

/-- The cached posterior mean estimate of the item `c` from the starting data. -/
def cMean (c : Item) (a : Pt (T.S data sched) × Seeds (T.S data sched)) : Pt (T.S data sched) :=
  if c.1 = 0 then dirApproxV3Cache score ((Gr (T.S data sched)).start (Item.toCoarse c)) a.1
  else Oracle.normalizedField score ((Gr (T.S data sched)).boundaryPiece c.2.1).left a.1

/-- The stored predictor of the item `c` (coarse: the stored array `coarseStoredK`; boundary: the Euler candidate `none`). -/
def cStored (c : Item) (a : Pt (T.S data sched) × Seeds (T.S data sched)) :
    CoarseStored (T.S data sched).J (Fin (T.S data sched).data.d) :=
  if c.1 = 0 then coarseStoredK (T.S data sched) ((Gr (T.S data sched)).mesh (Item.toCoarse c).1) score
    ((Gr (T.S data sched)).start (Item.toCoarse c)) a.1 (seedAt (T.S data sched) a.2 (Item.toCoarse c))
  else none

/-- The number of subintervals of the typed subdivision sampler of the item `c`. -/
abbrev cK (c : Item) : ℕ := corrK 512 (cR T data sched c) (cEta T data sched c) (cH T data sched c) (epsS T data sched)

/-- The truncation depth of the typed subdivision sampler of the item `c`. -/
abbrev cM (c : Item) : ℕ := corrM 512 (cR T data sched c) (cEta T data sched c) (cH T data sched c) (epsS T data sched)

/-- The internal randomness of the corrector calls: independent seeds of the subdivision sampler for every item. -/
abbrev CΩ : Type := ∀ c : Item, Fin (cK T data sched c) → Seed (T.S data sched).data.d (cM T data sched c)

/-- The law of the internal randomness. -/
def cν : Measure (CΩ T data sched) :=
  Measure.infinitePi (fun c : Item => subdivisionSeedLaw (T.S data sched).data.d (cM T data sched c) (cK T data sched c))

instance : IsProbabilityMeasure (cν T data sched) := by unfold cν; infer_instance

/-- **The corrector of the item `c` as a score program** (`correctorSubdivisionOracle` with the seeds `ω c`, returned to
physical coordinates by `retardedReturn`; the identity on items that are not valid). -/
def corrProg (c : Item) (a : Pt (T.S data sched) × Seeds (T.S data sched)) (ω : CΩ T data sched) :
    ScoreProgram (Fin (T.S data sched).data.d) (Pt (T.S data sched)) :=
  if Item.valid (T.S data sched) c then
    (correctorSubdivisionOracle (T.S data sched).data.d (cM T data sched c) (cK T data sched c)
      (T.S data sched).sched.common.two_le_J (cS T data sched c) (cH T data sched c) (cEta T data sched c)
      (cR T data sched c) a.1 (cMean T data sched score c a) (Sum.inr (cStored T data sched score c a))
      (correctorClock (cEta T data sched c) (cH T data sched c) / (cK T data sched c : ℝ)) 0 0 (ω c)).map
      (fun r => retardedReturn (T.S data sched).sched.common.two_le_J (cS T data sched c) (cH T data sched c)
        (cEta T data sched c) a.1 (cMean T data sched score c a) (Sum.inr (cStored T data sched score c a)) r.1)
  else .done a.1

/-- The bound `B = ⌈Kb 𝔏₁²⌉` on the number of score evaluations of a corrector call. -/
def Bcorr : ℕ :=
  ⌈Kb T.P.Ctv (T.S data sched).sched.common.constants.CL2 (T.S data sched).sched.common.constants.CW *
    (T.S data sched).sched.common.L1 ^ 2⌉₊

variable {T data sched}

theorem rho_le_two {η h R : ℝ} (hη : 0 < η) (hh : 0 < h) (hsmall : 2 * η * h ≤ Real.log 2)
    (hρ : R ^ 2 * h / η ≤ 1) : 0 < correctorClock η h ∧ R ^ 2 * correctorClock η h / η ≤ 2 := by
  refine ⟨correctorClock_pos hη hh, ?_⟩
  have hT2 : correctorClock η h ≤ 2 * h := correctorClock_le_two_mul hη hh.le hsmall
  calc R ^ 2 * correctorClock η h / η ≤ R ^ 2 * (2 * h) / η := by gcongr
    _ = 2 * (R ^ 2 * h / η) := by ring
    _ ≤ 2 := by linarith

/-- The parameters of a valid item satisfy the premises of the count bound. -/
theorem item_params (hT : ClipHyp (T.S data sched)) {c : Item} (hv : Item.valid (T.S data sched) c) :
    0 < cEta T data sched c ∧ 0 < cH T data sched c ∧ 2 * cEta T data sched c * cH T data sched c ≤ Real.log 2 ∧
      cR T data sched c ^ 2 * cH T data sched c / cEta T data sched c ≤ 1 := by
  by_cases hc0 : c.1 = 0
  · have hp : Item.toCoarse c ∈ (Gr (T.S data sched)).coarse := Item.mem_coarse_of_valid _ hv hc0
    have hhi : (Gr (T.S data sched)).mesh (Item.toCoarse c).1 ≤ (T.S data sched).hC := (Gr (T.S data sched)).mesh_le_hC _
    have hh : 0 < (Gr (T.S data sched)).mesh (Item.toCoarse c).1 := (Gr (T.S data sched)).mesh_pos _
    simp only [cEta, cH, cR, hc0, ↓reduceIte]
    exact ⟨(T.S data sched).sched.eta_pos, hh, two_eta_h_le_log _ hh hhi, coarse_rho hT hh⟩
  · have hc1 : c.1 = 1 := by
      rcases hv with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hc0
      · exact h
    have hbnd : c.2.1 < (Gr (T.S data sched)).boundaryCount := Item.lt_boundaryCount_of_valid _ hv hc1
    have hpos : 0 < ((Gr (T.S data sched)).boundaryPiece c.2.1).length := by
      have h1 := (Gr (T.S data sched)).initialPiece_left_lt_right (k := (Gr (T.S data sched)).rootCount + c.2.1) (by
        unfold V3Grid.initialCount; omega)
      rw [(Gr (T.S data sched)).initialPiece_boundary c.2.1 hbnd] at h1
      unfold V3Piece.length
      linarith
    have hf : ((Gr (T.S data sched)).boundaryPiece c.2.1).length ≤ (T.S data sched).hF :=
      (Gr (T.S data sched)).boundaryPiece_length_le c.2.1
    simp only [cEta, cH, cR, hc0, ↓reduceIte]
    exact ⟨by norm_num, hpos, bnd_two_eta_h hf, bnd_rho hT hpos hf⟩

/-- **The typed subdivision sampler of a valid item makes at most `B` score evaluations.** -/
theorem item_count_le (hT : ClipHyp (T.S data sched)) {c : Item} (hv : Item.valid (T.S data sched) c) :
    cK T data sched c * cM T data sched c ≤ Bcorr T data sched := by
  obtain ⟨hη, hh, hsm, hρ⟩ := item_params hT hv
  obtain ⟨hH, hρ2⟩ := rho_le_two hη hh hsm hρ
  have := corrCount_le (T.S data sched).sched.common T.P.Ctv (cR T data sched c) (cEta T data sched c)
    (correctorClock (cEta T data sched c) (cH T data sched c)) hη hH hρ2 (epsS_pos T data sched) (epsS_lt T data sched)
  have h2 : ((cK T data sched c * cM T data sched c : ℕ) : ℝ) ≤ Bcorr T data sched :=
    this.trans (Nat.le_ceil _)
  exact_mod_cast h2

theorem corrProg_calls (hT : ClipHyp (T.S data sched)) (c : Item) (a : Pt (T.S data sched) × Seeds (T.S data sched))
    (ω : CΩ T data sched) : CallsAtMost (Bcorr T data sched) (corrProg T data sched score c a ω) := by
  unfold corrProg
  by_cases hv : Item.valid (T.S data sched) c
  · simp only [hv, ↓reduceIte]
    obtain ⟨hη, hh, hsm, hρ⟩ := item_params hT hv
    obtain ⟨hH, hρ2⟩ := rho_le_two hη hh hsm hρ
    have hk : 0 < cK T data sched c := by
      have := SqrtDiffusion.Simulation.one_le_driftSubdivisionCount 512 ((cR T data sched c) / (cEta T data sched c))
        ((cEta T data sched c) * correctorClock (cEta T data sched c) (cH T data sched c))
        (sourceMomentOrder 512 (cR T data sched c) (cEta T data sched c)
          (correctorClock (cEta T data sched c) (cH T data sched c)) (epsS T data sched))
      exact this
    have hex := correctorEqualSubdivision_exactCalls (T.S data sched).data.d (cM T data sched c) (cK T data sched c)
      (T.S data sched).sched.common.two_le_J (cS T data sched c) (cH T data sched c) (cEta T data sched c)
      (cR T data sched c) a.1 (cMean T data sched score c a) (Sum.inr (cStored T data sched score c a))
      (correctorClock (cEta T data sched c) (cH T data sched c)) 0 (ω c) hk hH.le le_rfl
    have hle := subdivisionCalls_le (d := (T.S data sched).data.d) (M := cM T data sched c)
      (δ := correctorClock (cEta T data sched c) (cH T data sched c) / (cK T data sched c : ℝ))
      (List.ofFn (ω c))
    rw [List.length_ofFn] at hle
    have hB := item_count_le hT hv
    have hca := (hex.atMost).mono (hle.trans hB)
    have := CallsAtMost.bind hca (fun r => (ScoreProgram.done (retardedReturn (T.S data sched).sched.common.two_le_J
      (cS T data sched c) (cH T data sched c) (cEta T data sched c) a.1 (cMean T data sched score c a)
      (Sum.inr (cStored T data sched score c a)) r.1) : ScoreProgram (Fin (T.S data sched).data.d) _))
      (m := 0) (fun _ => CallsAtMost.done _ _)
    exact this
  · simp only [hv, ↓reduceIte]
    exact CallsAtMost.done _ _


theorem cMean_zero {c : Item} (hc0 : c.1 = 0) :
    cMean T data sched score c = fun a => dirApproxV3Cache score ((Gr (T.S data sched)).start (Item.toCoarse c)) a.1 := by
  funext a; simp only [cMean, hc0, ↓reduceIte]

theorem cMean_ne {c : Item} (hc0 : ¬ c.1 = 0) :
    cMean T data sched score c =
      fun a => Oracle.normalizedField score ((Gr (T.S data sched)).boundaryPiece c.2.1).left a.1 := by
  funext a; simp only [cMean, hc0, ↓reduceIte]

theorem cStored_zero {c : Item} (hc0 : c.1 = 0) :
    cStored T data sched score c = fun a => coarseStoredK (T.S data sched) ((Gr (T.S data sched)).mesh (Item.toCoarse c).1)
      score ((Gr (T.S data sched)).start (Item.toCoarse c)) a.1 (seedAt (T.S data sched) a.2 (Item.toCoarse c)) := by
  funext a; simp only [cStored, hc0, ↓reduceIte]; rfl

theorem cStored_ne {c : Item} (hc0 : ¬ c.1 = 0) :
    cStored T data sched score c = fun _ => (none : CoarseStored (T.S data sched).J (Fin (T.S data sched).data.d)) := by
  funext a; simp only [cStored, hc0, ↓reduceIte]

theorem measurable_cMean (hscore : Measurable (Function.uncurry score)) (c : Item) :
    Measurable (cMean T data sched score c) := by
  by_cases hc0 : c.1 = 0
  · rw [cMean_zero score hc0]
    exact dirApproxV3Measurable_cache score hscore _ measurable_fst
  · rw [cMean_ne score hc0]
    exact (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_fst)

theorem measurable_cStored (hscore : Measurable (Function.uncurry score)) (c : Item) :
    Measurable (cStored T data sched score c) := by
  by_cases hc0 : c.1 = 0
  · rw [cStored_zero score hc0]
    exact (measurable_coarseStoredK (T.S data sched) _ score hscore _).comp
      (measurable_fst.prodMk ((measurable_seedAt (S := T.S data sched) (Item.toCoarse c)).comp measurable_snd))
  · rw [cStored_ne score hc0]
    exact measurable_const

/-- The output of the program of the item `c` is a measurable function of the starting data and the internal randomness. -/
theorem measurable_corrProg_out (hscore : Measurable (Function.uncurry score)) (c : Item) :
    Measurable (fun p : (Pt (T.S data sched) × Seeds (T.S data sched)) × CΩ T data sched =>
      (run score (corrProg T data sched score c p.1 p.2)).1) := by
  by_cases hv : Item.valid (T.S data sched) c
  · have hF := measurable_correctorFun (T.S data sched).sched.common.two_le_J (cS T data sched c) (cH T data sched c)
      (cEta T data sched c) (cR T data sched c) score hscore
      (fun a : Pt (T.S data sched) × Seeds (T.S data sched) => a.1) (cMean T data sched score c)
      (cStored T data sched score c) measurable_fst (measurable_cMean score hscore c)
      (measurable_cStored score hscore c) 512 (epsS T data sched)
    have hg : Measurable (fun p : (Pt (T.S data sched) × Seeds (T.S data sched)) × CΩ T data sched => (p.1, p.2 c)) :=
      measurable_fst.prodMk ((measurable_pi_apply c).comp measurable_snd)
    have hcomp := hF.comp hg
    convert hcomp using 1
    funext p
    simp only [corrProg, hv, ↓reduceIte, run_map, Function.comp]
  · have e : (fun p : (Pt (T.S data sched) × Seeds (T.S data sched)) × CΩ T data sched =>
        (run score (corrProg T data sched score c p.1 p.2)).1) = fun p => p.1.1 := by
      funext p
      simp only [corrProg, hv, ↓reduceIte, run]
    rw [e]
    exact measurable_fst.comp measurable_fst

/-- **The corrector `corrKc` as a family of score programs with at most `B = Bcorr` score evaluations** (`CorrectorProgs` of the
cap development). -/
def corrCP (hscore : Measurable (Function.uncurry score)) :
    CorrectorProgs (T.S data sched) score (Bcorr T data sched) where
  Ω := CΩ T data sched
  mΩ := inferInstance
  ν := cν T data sched
  hν := inferInstance
  prog := corrProg T data sched score
  measurable_out := measurable_corrProg_out score hscore
  calls_le := fun c a ω => corrProg_calls score (T.clipHyp data sched) c a ω

/-- **`corrKc` is the kernel of the programs `corrCP`**: for every item. -/
theorem corrCP_kernel (hscore : Measurable (Function.uncurry score)) (c : Item) :
    (corrCP (T := T) (data := data) (sched := sched) score hscore).kernel c = corrKc T data sched score c := by
  refine Kernel.ext fun a => ?_
  rw [CorrectorProgs.kernel_apply]
  obtain ⟨z, sd⟩ := a
  by_cases hv : Item.valid (T.S data sched) c
  · have hF := measurable_correctorFun (T.S data sched).sched.common.two_le_J (cS T data sched c) (cH T data sched c)
      (cEta T data sched c) (cR T data sched c) score hscore
      (fun a : Pt (T.S data sched) × Seeds (T.S data sched) => a.1) (cMean T data sched score c)
      (cStored T data sched score c) measurable_fst (measurable_cMean score hscore c)
      (measurable_cStored score hscore c) 512 (epsS T data sched)
    have hF' : Measurable (fun v : Fin (cK T data sched c) → Seed (T.S data sched).data.d (cM T data sched c) =>
        retardedReturn (T.S data sched).sched.common.two_le_J (cS T data sched c) (cH T data sched c)
          (cEta T data sched c) z (cMean T data sched score c (z, sd))
          (Sum.inr (cStored T data sched score c (z, sd)))
          (run score (correctorSubdivisionOracle (T.S data sched).data.d (cM T data sched c) (cK T data sched c)
            (T.S data sched).sched.common.two_le_J (cS T data sched c) (cH T data sched c) (cEta T data sched c)
            (cR T data sched c) z (cMean T data sched score c (z, sd)) (Sum.inr (cStored T data sched score c (z, sd)))
            (correctorClock (cEta T data sched c) (cH T data sched c) / (cK T data sched c : ℝ)) 0 0 v)).1.1) :=
      hF.comp (measurable_prodMk_left (x := (z, sd)))
    have e1 : (fun ω : CΩ T data sched => (run score (corrProg T data sched score c (z, sd) ω)).1) =
        (fun v => retardedReturn (T.S data sched).sched.common.two_le_J (cS T data sched c) (cH T data sched c)
          (cEta T data sched c) z (cMean T data sched score c (z, sd))
          (Sum.inr (cStored T data sched score c (z, sd)))
          (run score (correctorSubdivisionOracle (T.S data sched).data.d (cM T data sched c) (cK T data sched c)
            (T.S data sched).sched.common.two_le_J (cS T data sched c) (cH T data sched c) (cEta T data sched c)
            (cR T data sched c) z (cMean T data sched score c (z, sd)) (Sum.inr (cStored T data sched score c (z, sd)))
            (correctorClock (cEta T data sched c) (cH T data sched c) / (cK T data sched c : ℝ)) 0 0 v)).1.1) ∘
        (fun ω : CΩ T data sched => ω c) := by
      funext ω
      simp only [corrProg, hv, ↓reduceIte, run_map, Function.comp]
    show Measure.map (fun ω : CΩ T data sched => (run score (corrProg T data sched score c (z, sd) ω)).1)
      (cν T data sched) = _
    rw [e1, ← Measure.map_map hF' (measurable_pi_apply c)]
    have hmap : (cν T data sched).map (fun ω : CΩ T data sched => ω c) =
        subdivisionSeedLaw (T.S data sched).data.d (cM T data sched c) (cK T data sched c) :=
      Measure.infinitePi_map_eval _ c
    rw [hmap]
    show correctorLaw (T.S data sched).sched.common.two_le_J (cS T data sched c) (cH T data sched c)
      (cEta T data sched c) (cR T data sched c) z (cMean T data sched score c (z, sd))
      (cStored T data sched score c (z, sd)) score 512 (epsS T data sched) = _
    by_cases hc0 : c.1 = 0
    · rw [corrKc_apply_coarse score hscore ⟨hv, hc0⟩ z sd]
      have e2 : cS T data sched c = (Gr (T.S data sched)).start (Item.toCoarse c) := by simp only [cS, hc0, ↓reduceIte]
      have e3 : cH T data sched c = (Gr (T.S data sched)).mesh (Item.toCoarse c).1 := by simp only [cH, hc0, ↓reduceIte]
      have e4 : cEta T data sched c = (T.S data sched).eta := by simp only [cEta, hc0, ↓reduceIte]
      have e5 : cR T data sched c = (T.S data sched).sched.clipRadius ((Gr (T.S data sched)).mesh (Item.toCoarse c).1) := by
        simp only [cR, hc0, ↓reduceIte]
      have e6 : cMean T data sched score c (z, sd) =
          dirApproxV3Cache score ((Gr (T.S data sched)).start (Item.toCoarse c)) z := by
        rw [cMean_zero score hc0]
      have e7 : cStored T data sched score c (z, sd) = coarseStoredK (T.S data sched)
          ((Gr (T.S data sched)).mesh (Item.toCoarse c).1) score ((Gr (T.S data sched)).start (Item.toCoarse c)) z
          (seedAt (T.S data sched) sd (Item.toCoarse c)) := by
        rw [cStored_zero score hc0]
      rw [e2, e3, e4, e5, e6, e7]
      rfl
    · have hc1 : c.1 = 1 := by
        rcases hv with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hc0
        · exact h
      rw [corrKc_apply_bnd score hscore ⟨hv, hc1⟩ z sd]
      have e2 : cS T data sched c = ((Gr (T.S data sched)).boundaryPiece c.2.1).left := by simp only [cS, hc0, ↓reduceIte]
      have e3 : cH T data sched c = ((Gr (T.S data sched)).boundaryPiece c.2.1).length := by simp only [cH, hc0, ↓reduceIte]
      have e4 : cEta T data sched c = 1 / 2 := by simp only [cEta, hc0, ↓reduceIte]
      have e5 : cR T data sched c = (T.S data sched).bndR := by simp only [cR, hc0, ↓reduceIte]
      have e6 : cMean T data sched score c (z, sd) =
          Oracle.normalizedField score ((Gr (T.S data sched)).boundaryPiece c.2.1).left z := by
        rw [cMean_ne score hc0]
      have e7 : cStored T data sched score c (z, sd) =
          (none : CoarseStored (T.S data sched).J (Fin (T.S data sched).data.d)) := by
        rw [cStored_ne score hc0]
      rw [e2, e3, e4, e5, e6, e7]
  · have hn0 : ¬ (Item.valid (T.S data sched) c ∧ c.1 = 0) := fun h => hv h.1
    have hn1 : ¬ (Item.valid (T.S data sched) c ∧ c.1 = 1) := fun h => hv h.1
    have e1 : (fun ω : CΩ T data sched => (run score (corrProg T data sched score c (z, sd) ω)).1) =
        fun _ => z := by
      funext ω
      simp only [corrProg, hv, ↓reduceIte, run]
    show Measure.map (fun ω : CΩ T data sched => (run score (corrProg T data sched score c (z, sd) ω)).1)
      (cν T data sched) = _
    rw [e1, Measure.map_const, measure_univ, one_smul]
    unfold corrKc
    simp only [hn0, hn1, ↓reduceDIte, Kernel.deterministic_apply]

end Items

end SqrtDiffusion.Algorithm.V3ClaimAWire
