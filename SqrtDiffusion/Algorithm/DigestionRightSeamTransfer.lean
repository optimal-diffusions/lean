import SqrtDiffusion.Algorithm.DigestionRightProgram
import SqrtDiffusion.Algorithm.DigestionRightSeamClock
import SqrtDiffusion.Algorithm.DigestionNativePaidLaw

/-! Exact right-to-left raw equality off the same physical tape's null
seams. The all-address guard is enough even for arbitrary raw reply trees:
which address a probe selects has no bearing on the pre-allocated clocks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation
namespace SqrtDiffusion.Algorithm.Digestion

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d N J q n r : ℕ}

set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000

theorem skeletonOracle_congr_seam
    (F G : ℝ → V[d] → ScoreProgram (Fin d) V[d])
    (η α : ℝ) (γ : ℝ → V[d]) (leaf : V[d])
    (t : ℝ) (qs : List (OneCoin.StepSeed d))
    (hSafe : SeamSafe d (fun u => ∀ y,F u y = G u y) t qs) :
    skeletonOracle d F η α γ leaf t qs = skeletonOracle d G η α γ leaf t qs := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih =>
    change (∀ y, F (t*(1-(gaussianCoin q.1)^2)) y = G (t*(1-(gaussianCoin q.1)^2)) y) ∧
      SeamSafe d (fun u => ∀ y,F u y = G u y) (t*(1-(gaussianCoin q.1)^2)) qs at hSafe
    simp only [skeletonOracle,ih _ hSafe.2,hSafe.1]

theorem executeOracle_congr_seam
    (F G : ℝ → V[d] → ScoreProgram (Fin d) V[d])
    (η α h : ℝ) (γ : ℝ → V[d]) (w : OneCoin.Seed d n)
    (hSafe : SeamSafe d (fun u => ∀ y,F u y = G u y) h (List.ofFn w.1)) :
    executeOracle d n F η α h γ w = executeOracle d n G η α h γ w := by
  classical
  unfold executeOracle
  split <;> simp only [skeletonOracle_congr_seam F G η α γ w.2.1 h _ hSafe]

theorem seamSafe_mono (good better : ℝ → Prop) (t : ℝ)
    (qs : List (OneCoin.StepSeed d)) (h : SeamSafe d good t qs)
    (imp : ∀ t, good t → better t) : SeamSafe d better t qs := by
  induction qs generalizing t with
  | nil => trivial
  | cons q l ih =>
    exact ⟨imp _ h.1,ih _ h.2⟩

theorem visitAfterCacheRight_eq_left (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (z cache : V[d]) (noise : ℕ → V[d]) (η R h : ℝ) (hh : 0 ≤ h)
    (tape : OneCoin.Seed d n)
    (hsafe : η = 1 ∨ SeamSafe d (fun t => ∀ i < cells, lag η t ≠ m.time i) h (List.ofFn tape.1)) :
    visitAfterCacheRight m w cells s a z cache noise η R h hh tape =
      visitAfterCache m w cells s a z cache noise η R h hh tape := by
  by_cases he : η = 1
  · subst η
    unfold visitAfterCacheRight visitAfterCache
    congr 1
    funext res
    dsimp only
    have H := funext (rightForce_eq_left_unit m w z cache (cachedTableOracle m cache res.2) cells)
    rw [H]
  · have hs := hsafe.resolve_left he
    unfold visitAfterCacheRight visitAfterCache
    congr 1
    funext res
    let O := cachedTableOracle m cache res.2
    let Fr := physicalLearnedResidualProgram s η R (computedGuideForceRight m w z cache O cells η)
    let Fl := physicalLearnedResidualProgram s η R (computedGuideForce m w z cache O cells η)
    let γ := fun u => computedGuideMean m w z cache O cells η (projIcc 0 h hh u)
    have H : SeamSafe d (fun u => ∀ y,Fr u y = Fl u y) h (List.ofFn tape.1) :=
      seamSafe_mono _ _ h _ hs (fun u hu y => by
        have hforce := rightForce_eq_left_of_not_knots m w z cache O cells η u hu
        simp [Fr,Fl,physicalLearnedResidualProgram,hforce])
    exact congrArg (fun t => t.map (fun out => out.2.1))
      (executeOracle_congr_seam Fr Fl η η h γ tape H)

theorem liveRowRight_eq_left (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (x : State N V[d]) (hx : x.1.val < N)
    (sel : Fin q → V[d]) (noise : ℕ → V[d])
    (tape : Level J → OneCoin.Seed d c.order)
    (htape : ∀ j : Level J, c.eta = 1 ∨
      SeamSafe d (fun t => ∀ i < (c.Jp+1)*c.m,
        lag c.eta t ≠ elapsedTime (c.stepAt N j) c.m c.Jp i)
        (c.stepAt N j) (List.ofFn (tape j).1)) :
    liveRowRight c hab hN hm hr x hx sel noise tape = liveRow c hab hN hm hr x hx sel noise tape := by
  unfold liveRowRight liveRow
  dsimp only
  congr 1
  funext u
  rw [visitAfterCacheRight_eq_left _ _ _ _ _ _ _ _ _ _ _ _ _ (htape u.1)]


theorem cappedScoreState_congr_prefix {V ι : Type} {N : ℕ}
    (F G : ℕ → State N V → ScoreProgram ι (State N V)) (n j : ℕ) (x : State N V)
    (h : ∀ k, j ≤ k → k < j+n → ∀ y, F k y = G k y) :
    cappedScoreState F n j x = cappedScoreState G n j x := by
  induction n generalizing j x with
  | zero => rfl
  | succ n ih =>
    have hs (y : State N V) :
        cappedScoreState F n (j+1) y = cappedScoreState G n (j+1) y :=
      ih _ _ (fun k hk hb => h k (by omega) (by omega))
    simp only [cappedScoreState,h j le_rfl (by omega),funext hs]

def ProgramConfig.nativeProgramRight (c : ProgramConfig) {d N J q : ℕ}
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (w : c.NativeTape d N J q) : ScoreProgram (Fin d) V[d] :=
  let f := c.extendTape w.2
  cappedProgramRight c hab hN hm hr w.1 (fun i => (f i).1.1) (fun i => (f i).1.2)
    (fun i => (f i).2)

set_option maxHeartbeats 520000 in
theorem ProgramConfig.nativeProgramRight_eq_ae (c : ProgramConfig) {d N J q : ℕ}
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (hη : c.eta ≤ 1) :
    ∀ᵐ w ∂c.nativeInputLaw d N J q,
      c.nativeProgramRight hab hN hm hr w = c.nativeProgram hab hN hm hr w := by
  have hevent : ∀ᵐ w ∂c.nativeInputLaw d N J q,
      ∀ k : Fin (c.cap N J), ∀ a : Addr N J, c.eta = 1 ∨
        SeamSafe d (fun t => ∀ i < (c.Jp+1)*c.m,
          lag c.eta t ≠ elapsedTime (c.stepAt N a.2) c.m c.Jp i)
          (c.stepAt N a.2) (List.ofFn ((w.2 k).2 a).1) := by
    by_cases he : c.eta = 1
    · exact Filter.Eventually.of_forall (fun _ _ _ => Or.inl he)
    · have hlt : c.eta < 1 := lt_of_le_of_ne hη he
      apply Filter.eventually_all.mpr
      intro k
      apply Filter.eventually_all.mpr
      intro a
      have h := actual_seamSafe_ae d c.order ((c.Jp+1)*c.m)
        (elapsedTime (c.stepAt N a.2) c.m c.Jp) (c.stepAt_pos hab hN a.2) hlt
      have hk := (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Addr N J => OneCoin.seedLaw d c.order) (i := a)).eventually h
      have hs : ∀ᵐ g ∂c.nativeSeedLaw d N J q, _ :=
        Measure.quasiMeasurePreserving_snd.ae hk
      have hrk := (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin (c.cap N J) => c.nativeSeedLaw d N J q) (i := k)).eventually hs
      exact (Measure.quasiMeasurePreserving_snd.ae hrk).mono (fun _ h => Or.inr h)
  refine hevent.mono ?_
  intro w hw
  unfold ProgramConfig.nativeProgramRight ProgramConfig.nativeProgram cappedProgramRight cappedProgram cappedScoreResult
  dsimp only
  congr 1
  apply cappedScoreState_congr_prefix
  intro k _ hk x
  have hkc : k < c.cap N J := by simpa only [Nat.zero_add] using hk
  by_cases hlive : x.1.val < N
  · simp only [dite_eq_left hlive]
    apply liveRowRight_eq_left
    intro j
    rw [show c.extendTape w.2 k = w.2 ⟨k,hkc⟩ from c.extendTape_fin w.2 ⟨k,hkc⟩]
    exact hw ⟨k,hkc⟩ (x.1,j)
  · simp only [dite_eq_right hlive]

theorem ProgramConfig.nativeProgramRight_output_law (c : ProgramConfig) {d N J q : ℕ}
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (hη : c.eta ≤ 1) (score : ℝ → V[d] → V[d]) :
    (c.nativeInputLaw d N J q).map (fun w => (run score (c.nativeProgramRight hab hN hm hr w)).1) =
      (c.nativeInputLaw d N J q).map (fun w => (run score (c.nativeProgram hab hN hm hr w)).1) :=
  Measure.map_congr ((c.nativeProgramRight_eq_ae hab hN hm hr hη).mono (fun _ h => congrArg (fun tree => (run score tree).1) h))

end SqrtDiffusion.Algorithm.Digestion
