import DiffusionLower.Backup.ScoreMachineExecution

/-!
# Fresh finite products for the actual score machine

The last forward-indexed stream is exposed as one product factor before
integrating the lower-index streams. Thus a state produced by an earlier
call never selects an exceptional set using the same randomness.
-/

noncomputable section
set_option synthInstance.maxSize 256
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Backup
variable {d K : ℕ}

abbrev ScorePrefixSeed (d n : ℕ) := Fin n → ScoreCallSeed d

def scorePrefixLaw (d : ℕ) (S : ScoreMachineProgram K) (n : ℕ) :
    Measure (ScorePrefixSeed d n) :=
  Measure.pi (fun _ => scoreCallLaw d (commonScoreParameters S.clipping S.clipping_pos))

instance (d : ℕ) (S : ScoreMachineProgram K) (n : ℕ) :
    IsProbabilityMeasure (scorePrefixLaw d S n) := by unfold scorePrefixLaw; infer_instance

def scoreSeedSplit (n : ℕ) (w : ScorePrefixSeed d (n+1)) :
    ScoreCallSeed d × ScorePrefixSeed d n := (w (Fin.last n), fun i => w i.castSucc)

theorem measurable_scoreSeedSplit (n : ℕ) : Measurable (scoreSeedSplit (d := d) n) :=
  (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr (fun _ => measurable_pi_apply _))

theorem scoreSeedSplit_preserving (S : ScoreMachineProgram K) (n : ℕ) :
    MeasurePreserving (scoreSeedSplit (d := d) n) (scorePrefixLaw d S (n+1))
      ((scoreCallLaw d (commonScoreParameters S.clipping S.clipping_pos)).prod (scorePrefixLaw d S n)) := by
  have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ScoreCallSeed d)
      (Fin.last n) : ScorePrefixSeed d (n+1) → ScoreCallSeed d × ScorePrefixSeed d n) =
        scoreSeedSplit (d := d) n := by
    funext w
    change (w (Fin.last n),fun i : Fin n => w ((Fin.last n).succAbove i)) =
      (w (Fin.last n),fun i : Fin n => w i.castSucc)
    congr 1
    funext i
    exact congrArg w (Fin.succAbove_last_apply i)
  simpa only [scorePrefixLaw,he] using
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => scoreCallLaw d (commonScoreParameters S.clipping S.clipping_pos))
      (Fin.last n))

def scorePrefixResult (S : ScoreMachineProgram K) (f : Query d → Euc d) :
    (n : ℕ) → n ≤ K → Euc d × ScorePrefixSeed d n → Euc d
  | 0, _, p => S.outputScale • p.1
  | n+1, hn, p => scorePrefixResult S f n (by omega)
      (scoreStepResult (d := d) (S.params ⟨n,by omega⟩) f (p.1,p.2 (Fin.last n)),
        fun i => p.2 i.castSucc)

def scorePrefixCount (S : ScoreMachineProgram K) (f : Query d → Euc d) :
    (n : ℕ) → n ≤ K → Euc d × ScorePrefixSeed d n → ℝ≥0∞
  | 0, _, _ => 0
  | n+1, hn, p => scoreStepCount (d := d) (S.params ⟨n,by omega⟩) f p.1 (p.2 (Fin.last n)) +
      scorePrefixCount S f n (by omega)
        (scoreStepResult (d := d) (S.params ⟨n,by omega⟩) f (p.1,p.2 (Fin.last n)),
          fun i => p.2 i.castSucc)

def scorePrefixHalts (S : ScoreMachineProgram K) (f : Query d → Euc d) :
    (n : ℕ) → n ≤ K → Euc d × ScorePrefixSeed d n → Prop
  | 0, _, _ => True
  | n+1, hn, p => scoreStepHalts (d := d) (S.params ⟨n,by omega⟩) f (p.1,p.2 (Fin.last n)) ∧
      scorePrefixHalts S f n (by omega)
        (scoreStepResult (d := d) (S.params ⟨n,by omega⟩) f (p.1,p.2 (Fin.last n)),
          fun i => p.2 i.castSucc)

theorem measurable_scorePrefixResult (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (hf : Measurable f) (n : ℕ) (hn : n ≤ K) :
    Measurable (scorePrefixResult (d := d) S f n hn) := by
  induction n with
  | zero =>
    change Measurable (fun p : Euc d × ScorePrefixSeed d 0 => S.outputScale • p.1)
    fun_prop
  | succ n ih =>
    have hcall : Measurable (fun p : Euc d × ScorePrefixSeed d (n+1) =>
        (p.1,p.2 (Fin.last n))) := measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)
    have hrest : Measurable (fun p : Euc d × ScorePrefixSeed d (n+1) =>
        fun i : Fin n => p.2 i.castSucc) :=
      measurable_pi_iff.mpr (fun _ => (measurable_pi_apply _).comp measurable_snd)
    exact (ih (by omega)).comp
      (((measurable_scoreStepResult (d := d) _ f hf).comp hcall).prodMk hrest)

theorem measurable_scorePrefixCount (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (hf : Measurable f) (n : ℕ) (hn : n ≤ K) :
    Measurable (scorePrefixCount (d := d) S f n hn) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hcall : Measurable (fun p : Euc d × ScorePrefixSeed d (n+1) =>
        (p.1,p.2 (Fin.last n))) := measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)
    have hrest : Measurable (fun p : Euc d × ScorePrefixSeed d (n+1) =>
        fun i : Fin n => p.2 i.castSucc) :=
      measurable_pi_iff.mpr (fun _ => (measurable_pi_apply _).comp measurable_snd)
    exact ((measurable_scoreStepCount (d := d) _ f hf).comp hcall).add
      ((ih (by omega)).comp
        (((measurable_scoreStepResult (d := d) _ f hf).comp hcall).prodMk hrest))

theorem measurableSet_scorePrefixHalts (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (hf : Measurable f) (n : ℕ) (hn : n ≤ K) :
    MeasurableSet {p | scorePrefixHalts (d := d) S f n hn p} := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    have hcall : Measurable (fun p : Euc d × ScorePrefixSeed d (n+1) =>
        (p.1,p.2 (Fin.last n))) := measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)
    have hrest : Measurable (fun p : Euc d × ScorePrefixSeed d (n+1) =>
        fun i : Fin n => p.2 i.castSucc) :=
      measurable_pi_iff.mpr (fun _ => (measurable_pi_apply _).comp measurable_snd)
    exact ((measurableSet_scoreStepHalts (d := d) _ f hf).preimage hcall).inter
      ((ih (by omega)).preimage
        (((measurable_scoreStepResult (d := d) _ f hf).comp hcall).prodMk hrest))

theorem scorePrefixHalts_ae (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (hf : Measurable f) (n : ℕ) (hn : n ≤ K) (x : Euc d) :
    ∀ᵐ w ∂scorePrefixLaw d S n, scorePrefixHalts S f n hn (x,w) := by
  induction n generalizing x with
  | zero => exact Filter.Eventually.of_forall (fun _ => trivial)
  | succ n ih =>
    let k : Fin K := ⟨n,by omega⟩
    let G : ScoreCallSeed d × ScorePrefixSeed d n → Prop := fun q =>
      scoreStepHalts (d := d) (S.params k) f (x,q.1) ∧
      scorePrefixHalts S f n (by omega)
        (scoreStepResult (d := d) (S.params k) f (x,q.1),q.2)
    have hpair : Measurable (fun q : ScoreCallSeed d × ScorePrefixSeed d n => (x,q.1)) :=
      measurable_const.prodMk measurable_fst
    have hG : MeasurableSet {q | G q} :=
      ((measurableSet_scoreStepHalts (d := d) _ f hf).preimage hpair).inter
        ((measurableSet_scorePrefixHalts S f hf n (by omega)).preimage
          (((measurable_scoreStepResult (d := d) _ f hf).comp hpair).prodMk measurable_snd))
    have hlocal : ∀ᵐ a ∂scoreCallLaw d (commonScoreParameters S.clipping S.clipping_pos),
        scoreStepHalts (d := d) (S.params k) f (x,a) := by
      rw [commonScoreCallLaw_eq d S k]
      exact ae_iff.mpr (scoreStepHalts_compl_null _ f hf x)
    have hprod : ∀ᵐ q ∂(scoreCallLaw d (commonScoreParameters S.clipping S.clipping_pos)).prod
        (scorePrefixLaw d S n), G q := by
      apply (Measure.ae_prod_iff_ae_ae hG).mpr
      filter_upwards [hlocal] with a ha
      filter_upwards [ih (by omega) (scoreStepResult (d := d) (S.params k) f (x,a))] with w hw
      exact ⟨ha,hw⟩
    rw [← (scoreSeedSplit_preserving (d := d) S n).map_eq] at hprod
    exact ae_of_ae_map (measurable_scoreSeedSplit n).aemeasurable hprod

def scoreCallCountBound (S : ScoreMachineProgram K) : ℝ≥0∞ :=
  1 + ENNReal.ofReal (2*S.clipping*Real.exp (2*S.clipping))

private theorem freshPairCost_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : A → ℝ≥0∞) (F : A × B → ℝ≥0∞) (hc : Measurable c) (hF : Measurable F)
    (C D : ℝ≥0∞) (hC : (∫⁻ a, c a ∂μ) ≤ C)
    (hD : ∀ a, (∫⁻ b, F (a,b) ∂ν) ≤ D) :
    (∫⁻ q, c q.1 + F q ∂μ.prod ν) ≤ C+D := by
  have hm : Measurable (fun q : A × B => c q.1 + F q) := (hc.comp measurable_fst).add hF
  rw [lintegral_prod (fun q : A × B => c q.1 + F q) hm.aemeasurable]
  calc
    _ ≤ ∫⁻ a, c a + D ∂μ := by
      apply lintegral_mono
      intro a
      change (∫⁻ b, c a + F (a,b) ∂ν) ≤ c a+D
      rw [lintegral_add_left measurable_const]
      simpa only [lintegral_const,measure_univ,mul_one] using
        add_le_add (le_refl (c a)) (hD a)
    _ ≤ C+D := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
      exact add_le_add hC le_rfl

theorem scorePrefixCount_integral_le (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (hf : Measurable f) (n : ℕ) (hn : n ≤ K) (x : Euc d) :
    (∫⁻ w, scorePrefixCount S f n hn (x,w) ∂scorePrefixLaw d S n) ≤
      (n : ℝ≥0∞) * scoreCallCountBound S := by
  induction n generalizing x with
  | zero => simp [scorePrefixCount]
  | succ n ih =>
    let k : Fin K := ⟨n,by omega⟩
    let C := scoreCallCountBound S
    let G : ScoreCallSeed d × ScorePrefixSeed d n → ℝ≥0∞ := fun q =>
      scoreStepCount (d := d) (S.params k) f x q.1 +
      scorePrefixCount S f n (by omega)
        (scoreStepResult (d := d) (S.params k) f (x,q.1),q.2)
    have hpair : Measurable (fun q : ScoreCallSeed d × ScorePrefixSeed d n => (x,q.1)) :=
      measurable_const.prodMk measurable_fst
    have hG : Measurable G :=
      ((measurable_scoreStepCount (d := d) _ f hf).comp hpair).add
        ((measurable_scorePrefixCount S f hf n (by omega)).comp
          (((measurable_scoreStepResult (d := d) _ f hf).comp hpair).prodMk measurable_snd))
    have hlocal : (∫⁻ a, scoreStepCount (d := d) (S.params k) f x a
        ∂scoreCallLaw d (commonScoreParameters S.clipping S.clipping_pos)) ≤ C := by
      rw [commonScoreCallLaw_eq d S k]
      simpa only [C,scoreCallCountBound,S.common_clipping k] using
        (scoreStepCount_integral_le (S.params k) f hf x)
    change (∫⁻ w, G (scoreSeedSplit n w) ∂scorePrefixLaw d S (n+1)) ≤ _
    rw [(scoreSeedSplit_preserving (d := d) S n).lintegral_comp hG]
    have hc : Measurable (fun a : ScoreCallSeed d => scoreStepCount (d := d) (S.params k) f x a) :=
      (measurable_scoreStepCount (d := d) (S.params k) f hf).of_uncurry_left
    have htail : Measurable (fun q : ScoreCallSeed d × ScorePrefixSeed d n =>
        scorePrefixCount S f n (by omega)
          (scoreStepResult (d := d) (S.params k) f (x,q.1),q.2)) :=
      (measurable_scorePrefixCount S f hf n (by omega)).comp
        (((measurable_scoreStepResult (d := d) (S.params k) f hf).comp hpair).prodMk measurable_snd)
    calc
      _ ≤ C + (n : ℝ≥0∞)*C := freshPairCost_bound _ _ _ _ hc htail _ _ hlocal
        (fun a => ih (by omega) (scoreStepResult (d := d) (S.params k) f (x,a)))
      _ = ((n+1 : ℕ) : ℝ≥0∞)*scoreCallCountBound S := by
        simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,C,add_comm]

theorem scoreDirectResult_eq_prefix (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (n : ℕ) (hn : n ≤ K) (x : Euc d) :
    scoreDirectResult S f seed n hn x = scorePrefixResult S f n hn
      (x,fun i => seed.2 ⟨i.val,lt_of_lt_of_le i.isLt hn⟩) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change scoreDirectResult S f seed n _ _ = _
    rw [ih]
    rfl

theorem scoreDirectCount_eq_prefix (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (n : ℕ) (hn : n ≤ K) (x : Euc d) :
    scoreDirectCount S f seed n hn x = scorePrefixCount S f n hn
      (x,fun i => seed.2 ⟨i.val,lt_of_lt_of_le i.isLt hn⟩) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change _ + scoreDirectCount S f seed n _ _ = _ + _
    rw [ih]
    rfl

theorem scoreDirectHalts_eq_prefix (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (n : ℕ) (hn : n ≤ K) (x : Euc d) :
    scoreDirectHalts S f seed n hn x ↔ scorePrefixHalts S f n hn
      (x,fun i => seed.2 ⟨i.val,lt_of_lt_of_le i.isLt hn⟩) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (_ ∧ scoreDirectHalts S f seed n _ _) ↔ (_ ∧ _)
    rw [ih]
    rfl

def scoreSamplerDirectResult (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) : Euc d :=
  scorePrefixResult S f K (le_refl K) (Real.sqrt S.initialVariance • seed.1,seed.2)

theorem measurable_scoreSamplerDirectResult (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (hf : Measurable f) :
    Measurable (scoreSamplerDirectResult (d := d) S f) := by
  have hp : Measurable (fun seed : ScoreSamplerSeed d K =>
      (Real.sqrt S.initialVariance • seed.1,seed.2)) := by fun_prop
  exact (measurable_scorePrefixResult S f hf K (le_refl K)).comp hp

theorem scoreSamplerAlgorithm_halts_ae (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (hf : Measurable f) : ∀ᵐ seed ∂scoreSamplerLaw d S, (scoreSamplerAlgorithm S).Halts f seed := by
  have hp : Measurable (fun seed : ScoreSamplerSeed d K =>
      (Real.sqrt S.initialVariance • seed.1,seed.2)) := by fun_prop
  have hset := (measurableSet_scorePrefixHalts S f hf K (le_refl K)).preimage hp
  have h : ∀ᵐ seed ∂scoreSamplerLaw d S, scorePrefixHalts S f K (le_refl K)
      (Real.sqrt S.initialVariance • seed.1,seed.2) := by
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    apply Filter.Eventually.of_forall
    intro g
    exact scorePrefixHalts_ae S f hf K (le_refl K) (Real.sqrt S.initialVariance • g)
  filter_upwards [h] with seed hs
  apply (scoreSamplerAlgorithm_direct_halts_iff S f seed).mpr
  exact (scoreDirectHalts_eq_prefix S f seed K (le_refl K) _).mpr hs

theorem scoreSamplerAlgorithm_queryCount_integral_le (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (hf : Measurable f) :
    (∫⁻ seed, (scoreSamplerAlgorithm S).queryCount f seed ∂scoreSamplerLaw d S) ≤
      (K : ℝ≥0∞)*scoreCallCountBound S := by
  have he : (fun seed : ScoreSamplerSeed d K => (scoreSamplerAlgorithm S).queryCount f seed) =
      fun seed => scorePrefixCount S f K (le_refl K)
        (Real.sqrt S.initialVariance • seed.1,seed.2) := by
    funext seed
    rw [scoreSamplerAlgorithm_queryCount_eq_direct,scoreDirectCount_eq_prefix]
  rw [he]
  have hp : Measurable (fun seed : ScoreSamplerSeed d K =>
      (Real.sqrt S.initialVariance • seed.1,seed.2)) := by fun_prop
  have hm : Measurable (fun seed : ScoreSamplerSeed d K => scorePrefixCount S f K (le_refl K)
      (Real.sqrt S.initialVariance • seed.1,seed.2)) :=
    (measurable_scorePrefixCount S f hf K (le_refl K)).comp hp
  rw [show scoreSamplerLaw d S = (stdGaussian (Euc d)).prod (scorePrefixLaw d S K) from rfl,
    lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : Euc d, (K : ℝ≥0∞)*scoreCallCountBound S ∂stdGaussian (Euc d) :=
      lintegral_mono (fun _ => scorePrefixCount_integral_le S f hf K (le_refl K) _)
    _ = _ := by simp

theorem scoreSamplerAlgorithm_result_ae_eq_direct (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (hf : Measurable f) :
    (scoreSamplerAlgorithm S).result f =ᵐ[scoreSamplerLaw d S] scoreSamplerDirectResult S f := by
  filter_upwards [scoreSamplerAlgorithm_halts_ae S f hf] with seed hs
  rw [scoreSamplerAlgorithm_result_eq_direct S f seed
    ((scoreSamplerAlgorithm_direct_halts_iff S f seed).mp hs),scoreDirectResult_eq_prefix]
  rfl

theorem scoreSamplerAlgorithm_result_law_eq_direct (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (hf : Measurable f) :
    (scoreSamplerLaw d S).map ((scoreSamplerAlgorithm S).result f) =
      (scoreSamplerLaw d S).map (scoreSamplerDirectResult S f) :=
  Measure.map_congr (scoreSamplerAlgorithm_result_ae_eq_direct S f hf)

/-- The row kernel is the actual fixed-seed score call, with its one cache evaluation. -/
def scoreStepKernel (P : ScoreStepParameters) (f : Query d → Euc d) : Kernel (Euc d) (Euc d) :=
  ((Kernel.id : Kernel (Euc d) (Euc d)).prod
    (Kernel.const (Euc d) (scoreCallLaw d P))).map (scoreStepResult (d := d) P f)

theorem scoreStepKernel_isMarkov (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) : IsMarkovKernel (scoreStepKernel (d := d) P f) := by
  unfold scoreStepKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_scoreStepResult P f hf)

theorem scoreStepKernel_apply (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) (x : Euc d) :
    scoreStepKernel (d := d) P f x =
      (scoreCallLaw d P).map (fun w => scoreStepResult (d := d) P f (x,w)) := by
  rw [scoreStepKernel,Kernel.map_apply _ (measurable_scoreStepResult P f hf),Kernel.prod_apply,
    Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map (measurable_scoreStepResult P f hf) measurable_prodMk_left]
  rfl

theorem scoreStepKernel_eq_tilt (P : ScoreStepParameters) (f : Query d → Euc d)
    (hf : Measurable f) (xPlus : Euc d) :
    scoreStepKernel (d := d) P f xPlus =
      (arcGaussian (scoreCenter (d := d) P (stepCachedState (d := d) P f xPlus)) P.variance).tilted
        (fun x => ∫ a, oracleRowWeight (d := d) P f
          ((stepCachedState (d := d) P f xPlus,x),a) ∂scoreRowLaw d) := by
  rw [scoreStepKernel_apply P f hf,scoreStepResult_law P f hf]

/-- Chronological execution of forward indices `n-1,...,0`, then output dilation. -/
def scorePrefixKernel (S : ScoreMachineProgram K) (f : Query d → Euc d) :
    (n : ℕ) → n ≤ K → Kernel (Euc d) (Euc d)
  | 0, _ => Kernel.deterministic (fun x => S.outputScale • x) (by fun_prop)
  | n+1, hn => (scorePrefixKernel S f n (by omega)) ∘ₖ (scoreStepKernel (S.params ⟨n,by omega⟩) f)

theorem scorePrefixKernel_isMarkov (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (hf : Measurable f) (n : ℕ) (hn : n ≤ K) :
    IsMarkovKernel (scorePrefixKernel (d := d) S f n hn) := by
  induction n with
  | zero => change IsMarkovKernel (Kernel.deterministic _ _); infer_instance
  | succ n ih =>
    change IsMarkovKernel (_ ∘ₖ _)
    have := ih (by omega)
    have := scoreStepKernel_isMarkov (d := d) (S.params ⟨n,by omega⟩) f hf
    infer_instance

theorem scorePrefixResult_law (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (hf : Measurable f) (n : ℕ) (hn : n ≤ K) (x : Euc d) :
    (scorePrefixLaw d S n).map (fun w => scorePrefixResult S f n hn (x,w)) =
      scorePrefixKernel (d := d) S f n hn x := by
  induction n generalizing x with
  | zero => simp [scorePrefixResult,scorePrefixKernel,Kernel.deterministic_apply]
  | succ n ih =>
    let k : Fin K := ⟨n,by omega⟩
    let G : ScoreCallSeed d × ScorePrefixSeed d n → Euc d := fun q =>
      scorePrefixResult S f n (by omega)
        (scoreStepResult (d := d) (S.params k) f (x,q.1),q.2)
    have hpair : Measurable (fun q : ScoreCallSeed d × ScorePrefixSeed d n => (x,q.1)) :=
      measurable_const.prodMk measurable_fst
    have hG : Measurable G := (measurable_scorePrefixResult S f hf n (by omega)).comp
      (((measurable_scoreStepResult (d := d) (S.params k) f hf).comp hpair).prodMk measurable_snd)
    have he : (scorePrefixLaw d S (n+1)).map (fun w => scorePrefixResult S f (n+1) hn (x,w)) =
        ((scoreCallLaw d (commonScoreParameters S.clipping S.clipping_pos)).prod
          (scorePrefixLaw d S n)).map G := by
      rw [← (scoreSeedSplit_preserving (d := d) S n).map_eq,
        Measure.map_map hG (measurable_scoreSeedSplit n)]
      rfl
    rw [he]
    ext t ht
    rw [Measure.map_apply hG ht,Measure.prod_apply (hG ht)]
    change _ = ((scorePrefixKernel S f n (by omega)) ∘ₖ (scoreStepKernel (S.params k) f)) x t
    have hfixed : Measurable (fun a : ScoreCallSeed d => (x,a)) := measurable_const.prodMk measurable_id
    have hlocal : Measurable (fun a : ScoreCallSeed d => scoreStepResult (d := d) (S.params k) f (x,a)) :=
      (measurable_scoreStepResult (S.params k) f hf).comp hfixed
    rw [Kernel.comp_apply' _ _ _ ht,scoreStepKernel_apply _ f hf,
      lintegral_map (Kernel.measurable_coe _ ht) hlocal,
      ← commonScoreCallLaw_eq d S k]
    apply lintegral_congr
    intro a
    have hfixed' : Measurable (fun w : ScorePrefixSeed d n =>
        (scoreStepResult (d := d) (S.params k) f (x,a),w)) := measurable_const.prodMk measurable_id
    have hrest : Measurable (fun w : ScorePrefixSeed d n => scorePrefixResult S f n (by omega)
        (scoreStepResult (d := d) (S.params k) f (x,a),w)) :=
      (measurable_scorePrefixResult S f hf n (by omega)).comp hfixed'
    rw [← ih (by omega) (scoreStepResult (d := d) (S.params k) f (x,a)),Measure.map_apply hrest ht]
    rfl

theorem scoreSamplerAlgorithm_result_law (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (hf : Measurable f) :
    (scoreSamplerLaw d S).map ((scoreSamplerAlgorithm S).result f) =
      (scorePrefixKernel (d := d) S f K (le_refl K)) ∘ₘ
        ((stdGaussian (Euc d)).map (fun g => Real.sqrt S.initialVariance • g)) := by
  rw [scoreSamplerAlgorithm_result_law_eq_direct S f hf]
  let μ := (stdGaussian (Euc d)).map (fun g => Real.sqrt S.initialVariance • g)
  have hi : Measurable (fun g : Euc d => Real.sqrt S.initialVariance • g) := by fun_prop
  have hp : Measurable (fun seed : ScoreSamplerSeed d K =>
      (Real.sqrt S.initialVariance • seed.1,seed.2)) := by fun_prop
  have hprod : μ.prod (scorePrefixLaw d S K) = (scoreSamplerLaw d S).map
      (fun seed => (Real.sqrt S.initialVariance • seed.1,seed.2)) := by
    have heq : (Prod.map (fun g : Euc d => Real.sqrt S.initialVariance • g)
        (id : ScorePrefixSeed d K → ScorePrefixSeed d K)) =
        (fun seed : ScoreSamplerSeed d K => (Real.sqrt S.initialVariance • seed.1,seed.2)) := by
      funext ⟨g,w⟩
      rfl
    simpa only [μ,scoreSamplerLaw,scorePrefixLaw,Measure.map_id,heq] using
      (Measure.map_prod_map (stdGaussian (Euc d)) (scorePrefixLaw d S K) hi measurable_id)
  have he : (scoreSamplerLaw d S).map (scoreSamplerDirectResult S f) =
      (μ.prod (scorePrefixLaw d S K)).map (scorePrefixResult S f K (le_refl K)) := by
    rw [hprod,Measure.map_map (measurable_scorePrefixResult S f hf K (le_refl K)) hp]
    rfl
  rw [he]
  ext t ht
  rw [Measure.map_apply (measurable_scorePrefixResult S f hf K (le_refl K)) ht,
    Measure.prod_apply ((measurable_scorePrefixResult S f hf K (le_refl K)) ht),
    Measure.bind_apply ht (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro x
  have hfixed : Measurable (fun w : ScorePrefixSeed d K => (x,w)) := measurable_const.prodMk measurable_id
  have hm : Measurable (fun w : ScorePrefixSeed d K => scorePrefixResult S f K (le_refl K) (x,w)) :=
    (measurable_scorePrefixResult S f hf K (le_refl K)).comp hfixed
  rw [← scorePrefixResult_law S f hf K (le_refl K) x,Measure.map_apply hm ht]
  rfl

theorem scoreSamplerAlgorithm_nonhalting_null (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (hf : Measurable f) :
    scoreSamplerLaw d S {seed | ¬ (scoreSamplerAlgorithm S).Halts f seed} = 0 :=
  ae_iff.mp (scoreSamplerAlgorithm_halts_ae S f hf)

theorem scoreSamplerAlgorithm_expected_count_le (S : ScoreMachineProgram K)
    (f : Query d → Euc d) (hf : Measurable f) :
    (∫⁻ seed, (scoreSamplerAlgorithm S).queryCount f seed ∂scoreSamplerLaw d S) ≤
      ENNReal.ofReal ((K : ℝ)*(1+2*S.clipping*Real.exp (2*S.clipping))) := by
  have hB := S.clipping_pos
  convert scoreSamplerAlgorithm_queryCount_integral_le S f hf using 1
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (K : ℝ)),ENNReal.ofReal_natCast,
    ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity),ENNReal.ofReal_one]
  rfl

end DiffusionLower.Backup
