import SqrtDiffusion.Algorithm.V3ClaimAWireKernel
import SqrtDiffusion.Algorithm.V3KLAuxiliaryArith
import SqrtDiffusion.Algorithm.V3KLAuxChain
import SqrtDiffusion.Algorithm.V3KLAuxiliary
import SqrtDiffusion.Algorithm.V3KLRun
import SqrtDiffusion.Simulation.NestedOneCoinPrescribedBudget

/-! # The concrete auxiliary sampler (`top_down_proof.tex`, Section 3.6 and 8.3)

`docs/implementation/V3-kl-aux.md`.  The auxiliary sampler is the corrector of Section 3.5 with strength one,
the Euler candidate (`stored = none`, so the guiding mean is `e^{-τ}(z-m)+e^τ m`), clipping radius `R_aux`, on
`M_aux` intervals of length `h_aux`, with cached estimate `m = m̂_s(z)` (one score evaluation per interval).
-/

set_option linter.unusedSectionVars false
noncomputable section
namespace SqrtDiffusion.Algorithm.V3KL.Aux
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.CorrectorV3
open SqrtDiffusion.Algorithm.V3ClaimAWire
open MeasureTheory ProbabilityTheory ScoreProgram
open scoped ENNReal
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.OneCoin

variable {d : ℕ}

/-- Length of one interval `h_aux = L_u / M_aux`. -/
def auxH (Lu : ℝ) : ℝ := Lu / auxM Lu
/-- Per-interval accuracy `ε / (4 M_aux)`. -/
def auxEps (Lu ε : ℝ) : ℝ := ε / (4 * auxM Lu)
/-- Starting time of the `j`-th interval. -/
def auxTime (umin Lu : ℝ) (j : ℕ) : ℝ := umin + j * auxH Lu

/-- Number of subintervals and truncation depth of the bounded-drift simulation on one interval. -/
abbrev auxK (C R Lu ε : ℝ) : ℕ := corrK C R 1 (auxH Lu) (auxEps Lu ε)
abbrev auxMd (C R Lu ε : ℝ) : ℕ := corrM C R 1 (auxH Lu) (auxEps Lu ε)
abbrev AuxSeed (d : ℕ) (C R Lu ε : ℝ) := Fin (auxK C R Lu ε) → Seed d (auxMd C R Lu ε)

/-- One interval as a score program: the cached evaluation, then the typed subdivision sampler of the
strength-one corrector with the Euler candidate, returned to physical coordinates. -/
def auxStep (C R umin Lu ε : ℝ) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (v : AuxSeed d C R Lu ε) :
    ScoreProgram (Fin d) (EuclideanSpace ℝ (Fin d)) :=
  (normalizedAsk (⟨auxTime umin Lu j, z⟩ : Oracle.ScoreEvaluation (ι := Fin d))).bind fun m =>
    (correctorSubdivisionOracle d (auxMd C R Lu ε) (auxK C R Lu ε) (le_refl 2) (auxTime umin Lu j) (auxH Lu) 1 R z m
      (Sum.inr (none : CoarseStored 2 (Fin d))) (correctorClock 1 (auxH Lu) / (auxK C R Lu ε : ℝ)) 0 0 v).map
      (fun r => retardedReturn (le_refl 2) (auxTime umin Lu j) (auxH Lu) 1 z m (Sum.inr (none : CoarseStored 2 (Fin d))) r.1)

/-- The number of score evaluations of one interval, as a function of the seeds only. -/
def auxCalls (C R Lu ε : ℝ) (v : AuxSeed d C R Lu ε) : ℕ :=
  1 + subdivisionCalls d (auxMd C R Lu ε) (correctorClock 1 (auxH Lu) / (auxK C R Lu ε : ℝ)) (List.ofFn v)

theorem run_auxStep_value (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (C R umin Lu ε : ℝ)
    (j : ℕ) (z : EuclideanSpace ℝ (Fin d)) (v : AuxSeed d C R Lu ε) :
    (run score (auxStep C R umin Lu ε j z v)).1 =
      retardedReturn (le_refl 2) (auxTime umin Lu j) (auxH Lu) 1 z
        (Oracle.normalizedField score (auxTime umin Lu j) z) (Sum.inr (none : CoarseStored 2 (Fin d)))
        (run score (correctorSubdivisionOracle d (auxMd C R Lu ε) (auxK C R Lu ε) (le_refl 2) (auxTime umin Lu j)
          (auxH Lu) 1 R z (Oracle.normalizedField score (auxTime umin Lu j) z) (Sum.inr (none : CoarseStored 2 (Fin d)))
          (correctorClock 1 (auxH Lu) / (auxK C R Lu ε : ℝ)) 0 0 v)).1.1 := by
  unfold auxStep
  rw [run_bind, run_normalizedAsk]
  simp only [run_map]
  rfl


theorem auxK_pos (C R Lu ε : ℝ) : 0 < auxK C R Lu ε :=
  subdivisionCount_pos _ _ _ _ _

/-- The trace of one interval has length `auxCalls`, whatever the oracle replies. -/
theorem run_auxStep_length (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C R umin Lu ε : ℝ) (hh : 0 < auxH Lu) (j : ℕ) (z : EuclideanSpace ℝ (Fin d)) (v : AuxSeed d C R Lu ε) :
    (run score (auxStep C R umin Lu ε j z v)).2.length = auxCalls C R Lu ε v := by
  have hk : (0 : ℝ) < auxK C R Lu ε := by exact_mod_cast auxK_pos C R Lu ε
  have hT : 0 < correctorClock 1 (auxH Lu) := correctorClock_pos one_pos hh
  have hex := executeSubdivisionOracle_exactCalls d (auxMd C R Lu ε)
    (CorrectorV3.driftProgram (le_refl 2) (auxTime umin Lu j) (auxH Lu) 1 R z
      (Oracle.normalizedField score (auxTime umin Lu j) z) (Sum.inr (none : CoarseStored 2 (Fin d))))
    1 (correctorClock 1 (auxH Lu) / (auxK C R Lu ε : ℝ)) 0
    (0 : EuclideanSpace ℝ (Fin d)) (auxK C R Lu ε) v (correctorClock 1 (auxH Lu)) (div_nonneg hT.le hk.le) le_rfl
    (by rw [zero_add, mul_div_cancel₀ _ hk.ne'])
    (correctorDrift_exactCalls_on d (le_refl 2) (auxTime umin Lu j) (auxH Lu) 1 R z
      (Oracle.normalizedField score (auxTime umin Lu j) z) (Sum.inr (none : CoarseStored 2 (Fin d)))
      (correctorClock 1 (auxH Lu)) le_rfl)
  have hl := hex.run_length score
  unfold auxStep auxCalls
  rw [run_bind, run_normalizedAsk]
  simp only [run_map, List.length_append, List.length_singleton]
  refine congrArg (fun n => 1 + n) ?_
  exact hl


section Laws

variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

theorem sum_localSeedCalls (δ : ℝ) (M : ℕ) : ∀ (k : ℕ) (v : Fin k → Seed d M),
    subdivisionCalls d M δ (List.ofFn v) = ∑ i, localSeedCalls d M δ (v i)
  | 0, v => by simp [subdivisionCalls]
  | k + 1, v => by
    rw [List.ofFn_succ, subdivisionCalls, Fin.sum_univ_succ, sum_localSeedCalls δ M k (fun i => v i.succ)]

theorem measurable_localSeedCalls (δ : ℝ) (M : ℕ) :
    Measurable (fun q : Seed d M => localSeedCalls d M δ q) := by
  classical
  have hg : MeasurableSet {q : Seed d M | valid d δ (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1} :=
    (measurableSet_valid M (fun _ => δ) Prod.fst measurable_const measurable_fst).inter
      (measurableSet_gaussianCoinValid.preimage measurable_snd.snd.fst)
  unfold localSeedCalls
  exact Measurable.ite hg measurable_const measurable_const

theorem measurable_auxCalls (C R Lu ε : ℝ) : Measurable (fun v : AuxSeed d C R Lu ε => auxCalls C R Lu ε v) := by
  unfold auxCalls
  simp_rw [sum_localSeedCalls]
  refine measurable_const.add ?_
  exact Finset.measurable_sum _ (fun i _ => (measurable_localSeedCalls _ _).comp (measurable_pi_apply i))

theorem auxCalls_le (C R Lu ε : ℝ) (v : AuxSeed d C R Lu ε) :
    auxCalls C R Lu ε v ≤ 1 + auxK C R Lu ε * auxMd C R Lu ε := by
  unfold auxCalls
  have := subdivisionCalls_le d (auxMd C R Lu ε) (correctorClock 1 (auxH Lu) / (auxK C R Lu ε : ℝ)) (List.ofFn v)
  simp only [List.length_ofFn] at this
  omega

/-- The numerical transition kernel of the `j`-th interval: the law of the output of `auxStep` on fresh seeds. -/
def auxKernel (C R umin Lu ε : ℝ) (j : ℕ) : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  correctorKernel (le_refl 2) (auxTime umin Lu j) (auxH Lu) 1 R score id
    (fun z => Oracle.normalizedField score (auxTime umin Lu j) z)
    (fun _ => (none : CoarseStored 2 (Fin d))) C (auxEps Lu ε)

theorem measurable_normalizedField_at (hscore : Measurable (Function.uncurry score)) (t : ℝ) : Measurable (fun z : EuclideanSpace ℝ (Fin d) => Oracle.normalizedField score t z) :=
  (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_id)

theorem auxKernel_isMarkov (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (j : ℕ) : IsMarkovKernel (auxKernel score C R umin Lu ε j) := by
  unfold auxKernel
  exact V3ClaimAWire.correctorKernel_isMarkov _ _ _ _ _ score hscore _ _ _ measurable_id
    (measurable_normalizedField_at score hscore _) measurable_const _ _

theorem measurable_auxValue (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (j : ℕ) :
    Measurable (fun w : EuclideanSpace ℝ (Fin d) × AuxSeed d C R Lu ε =>
      (run score (auxStep C R umin Lu ε j w.1 w.2)).1) := by
  have := measurable_correctorFun (α := EuclideanSpace ℝ (Fin d)) (le_refl 2) (auxTime umin Lu j) (auxH Lu) 1 R score hscore
    id (fun z => Oracle.normalizedField score (auxTime umin Lu j) z) (fun _ => (none : CoarseStored 2 (Fin d)))
    measurable_id (measurable_normalizedField_at score hscore _) measurable_const C (auxEps Lu ε)
  convert this using 1
  funext w
  rw [run_auxStep_value]
  rfl


theorem auxKernel_apply (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    auxKernel score C R umin Lu ε j z =
      (subdivisionSeedLaw d (auxMd C R Lu ε) (auxK C R Lu ε)).map
        (fun v : AuxSeed d C R Lu ε => (run score (auxStep C R umin Lu ε j z v)).1) := by
  unfold auxKernel
  rw [correctorKernel_apply (le_refl 2) _ _ 1 R score hscore id
    (fun z => Oracle.normalizedField score (auxTime umin Lu j) z) (fun _ => (none : CoarseStored 2 (Fin d)))
    measurable_id (measurable_normalizedField_at score hscore _) measurable_const C (auxEps Lu ε) z]
  unfold correctorLaw
  congr 1
  funext v
  rw [run_auxStep_value]
  rfl

/-- One interval of the run law: the new state together with the running score evaluation count. -/
def auxStepKernel (C R umin Lu ε : ℝ) (j : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin d) × ℕ) (EuclideanSpace ℝ (Fin d) × ℕ) :=
  (Kernel.id ×ₖ Kernel.const _ (subdivisionSeedLaw d (auxMd C R Lu ε) (auxK C R Lu ε))).map
    (fun p : (EuclideanSpace ℝ (Fin d) × ℕ) × AuxSeed d C R Lu ε =>
      ((run score (auxStep C R umin Lu ε j p.1.1 p.2)).1, p.1.2 + auxCalls C R Lu ε p.2))

theorem measurable_auxStepMap (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (j : ℕ) :
    Measurable (fun p : (EuclideanSpace ℝ (Fin d) × ℕ) × AuxSeed d C R Lu ε =>
      ((run score (auxStep C R umin Lu ε j p.1.1 p.2)).1, p.1.2 + auxCalls C R Lu ε p.2)) := by
  have h0 := measurable_correctorFun (α := EuclideanSpace ℝ (Fin d) × ℕ) (le_refl 2) (auxTime umin Lu j) (auxH Lu) 1 R
    score hscore (fun x => x.1) (fun x => Oracle.normalizedField score (auxTime umin Lu j) x.1)
    (fun _ => (none : CoarseStored 2 (Fin d))) measurable_fst
    ((measurable_normalizedField_at score hscore _).comp measurable_fst) measurable_const C (auxEps Lu ε)
  have h1 : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × ℕ) × AuxSeed d C R Lu ε =>
      (run score (auxStep C R umin Lu ε j p.1.1 p.2)).1) := by
    convert h0 using 1
    funext p
    rw [run_auxStep_value]
  have h2 : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × ℕ) × AuxSeed d C R Lu ε =>
      p.1.2 + auxCalls C R Lu ε p.2) :=
    (measurable_snd.comp measurable_fst).add ((measurable_auxCalls C R Lu ε).comp measurable_snd)
  exact h1.prodMk h2

instance auxSeedLaw_prob (C R Lu ε : ℝ) :
    IsProbabilityMeasure (subdivisionSeedLaw d (auxMd C R Lu ε) (auxK C R Lu ε)) := by
  unfold subdivisionSeedLaw; infer_instance

theorem auxStepKernel_isMarkov (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (j : ℕ) :
    IsMarkovKernel (auxStepKernel score C R umin Lu ε j) := by
  unfold auxStepKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_auxStepMap score hscore C R umin Lu ε j)

theorem auxStepKernel_apply (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin d) × ℕ) :
    auxStepKernel score C R umin Lu ε j x =
      (subdivisionSeedLaw d (auxMd C R Lu ε) (auxK C R Lu ε)).map
        (fun v => ((run score (auxStep C R umin Lu ε j x.1 v)).1, x.2 + auxCalls C R Lu ε v)) := by
  unfold auxStepKernel
  rw [Kernel.map_apply _ (measurable_auxStepMap score hscore C R umin Lu ε j), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_auxStepMap score hscore C R umin Lu ε j) measurable_prodMk_left]
  rfl

/-- The run law of the auxiliary sampler with `n` intervals: the joint law of the state (initialized at
`N(0,I_d)`) and of the number of score evaluations made so far. -/
def auxRunLaw (C R umin Lu ε : ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d) × ℕ) :=
  chainLaw ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => (z, 0)))
    (fun j => auxStepKernel score C R umin Lu ε j) n

theorem measurable_auxStepVec (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) (c : ℕ) :
    Measurable (fun v : AuxSeed d C R Lu ε =>
      ((run score (auxStep C R umin Lu ε j z v)).1, c + auxCalls C R Lu ε v)) :=
  ((measurable_auxValue score hscore C R umin Lu ε j).comp (measurable_prodMk_left (x := z))).prodMk
    (measurable_const.add (measurable_auxCalls C R Lu ε))

theorem auxStepKernel_map_fst (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin d) × ℕ) :
    (auxStepKernel score C R umin Lu ε j x).map Prod.fst = auxKernel score C R umin Lu ε j x.1 := by
  obtain ⟨z, c⟩ := x
  have hF : Measurable (fun v : AuxSeed d C R Lu ε =>
      ((run score (auxStep C R umin Lu ε j z v)).1, c + auxCalls C R Lu ε v)) :=
    ((measurable_auxValue score hscore C R umin Lu ε j).comp (measurable_prodMk_left (x := z))).prodMk
      (measurable_const.add (measurable_auxCalls C R Lu ε))
  rw [auxStepKernel_apply score hscore, auxKernel_apply score hscore, Measure.map_map measurable_fst hF]
  rfl


theorem map_fst_bind {X : Type*} [MeasurableSpace X] (K : Kernel X (EuclideanSpace ℝ (Fin d) × ℕ))
    (L : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (f : X → EuclideanSpace ℝ (Fin d)) (hf : Measurable f)
    (hK : ∀ x, (K x).map Prod.fst = L (f x)) (μ : Measure X) :
    (K ∘ₘ μ).map Prod.fst = L ∘ₘ (μ.map f) := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, Measure.bind_apply (measurable_fst hA) K.aemeasurable,
    Measure.bind_apply hA L.aemeasurable, lintegral_map (L.measurable_coe hA) hf]
  refine lintegral_congr fun x => ?_
  rw [← Measure.map_apply measurable_fst hA, hK x]

theorem auxRunLaw_map_fst (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (n : ℕ) :
    (auxRunLaw score C R umin Lu ε n).map Prod.fst =
      chainLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (auxKernel score C R umin Lu ε) n := by
  induction n with
  | zero =>
    simp only [auxRunLaw, chainLaw_zero]
    rw [Measure.map_map measurable_fst
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) => (z, (0 : ℕ)))]
    exact Measure.map_id
  | succ n ih =>
    unfold auxRunLaw at ih ⊢
    simp only [chainLaw_succ]
    rw [map_fst_bind _ (auxKernel score C R umin Lu ε n) Prod.fst measurable_fst
      (fun x => auxStepKernel_map_fst score hscore C R umin Lu ε n x), ih]

theorem isProbabilityMeasure_auxRunLaw (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (n : ℕ) :
    IsProbabilityMeasure (auxRunLaw score C R umin Lu ε n) := by
  have : ∀ j, IsMarkovKernel (auxStepKernel score C R umin Lu ε j) :=
    fun j => auxStepKernel_isMarkov score hscore C R umin Lu ε j
  have : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => (z, (0 : ℕ)))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) => (z, (0 : ℕ))).aemeasurable).mpr inferInstance
  unfold auxRunLaw
  infer_instance


/-- At most `n (1 + k M)` score evaluations after `n` intervals, on almost every execution. -/
theorem auxRunLaw_ae_count_le (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂(auxRunLaw score C R umin Lu ε n),
      ω.2 ≤ n * (1 + auxK C R Lu ε * auxMd C R Lu ε) := by
  have hmk : ∀ j, IsMarkovKernel (auxStepKernel score C R umin Lu ε j) :=
    fun j => auxStepKernel_isMarkov score hscore C R umin Lu ε j
  induction n with
  | zero =>
    unfold auxRunLaw
    simp only [chainLaw_zero, Nat.zero_mul, nonpos_iff_eq_zero]
    rw [ae_map_iff (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) => (z, (0 : ℕ))).aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)]
    exact Filter.Eventually.of_forall fun _ => rfl
  | succ n ih =>
    set B := 1 + auxK C R Lu ε * auxMd C R Lu ε
    have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin d) × ℕ | ¬ y.2 ≤ (n + 1) * B} :=
      (measurableSet_le measurable_snd measurable_const).compl
    rw [ae_iff]
    unfold auxRunLaw at ih ⊢
    simp only [chainLaw_succ]
    rw [Measure.bind_apply hset (auxStepKernel score C R umin Lu ε n).aemeasurable]
    refine (lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_).trans lintegral_zero
    filter_upwards [ih] with x hx
    obtain ⟨z, c⟩ := x
    rw [auxStepKernel_apply score hscore, Measure.map_apply (measurable_auxStepVec score hscore C R umin Lu ε n z c) hset]
    have : (fun v : AuxSeed d C R Lu ε =>
        ((run score (auxStep C R umin Lu ε n z v)).1, c + auxCalls C R Lu ε v)) ⁻¹'
        {y | ¬ y.2 ≤ (n + 1) * B} = ∅ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have h1 := auxCalls_le C R Lu ε v
      have h2 : c ≤ n * B := hx
      calc c + auxCalls C R Lu ε v ≤ n * B + B := Nat.add_le_add h2 h1
        _ = (n + 1) * B := by ring
    rw [this]; exact measure_empty

end Laws


section Arith

theorem clock_one_le (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : correctorClock 1 h ≤ 8 * h := by
  unfold correctorClock
  have h2 : Real.exp (2 * 1 * h) - 1 ≤ (2 * 1 * h) * Real.exp (2 * 1 * h) := by
    have := Real.add_one_le_exp (-(2 * 1 * h))
    have hh : Real.exp (-(2 * 1 * h)) * Real.exp (2 * 1 * h) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (2 * 1 * h)]
  have h3 : Real.exp (2 * 1 * h) ≤ 8 := by
    have : Real.exp (2 * 1 * h) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    exact this.trans SqrtDiffusion.Algorithm.V3KL.exp_two_le_eight
  have h4 : (2 * 1 * h) * Real.exp (2 * 1 * h) ≤ (2 * 1 * h) * 8 := mul_le_mul_of_nonneg_left h3 (by linarith)
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem calls_le_perInterval (C R h εs : ℝ) (hC : 512 ≤ C) (h0 : 0 < h) (h1 : h ≤ 1)
    (hε : 0 < εs) (hε1 : εs < 1 / 4) :
    ((corrK C R 1 h εs * corrM C R 1 h εs : ℕ) : ℝ) ≤
      (8 * C + 1) * sourceMomentOrder (8 * C) R 1 h εs +
        8 * C * (8 * C + 1) * (R ^ 2 * h) * (sourceMomentOrder (8 * C) R 1 h εs) ^ 2 := by
  set T := correctorClock 1 h with hTdef
  have hT : 0 < T := correctorClock_pos one_pos h0
  have hT8 : T ≤ 8 * h := clock_one_le h h0.le h1
  have hC0 : 0 < C := by linarith
  have hprod := subdivision_depth_product_bound C R 1 T (sourceMomentOrder C R 1 T εs) (by linarith) one_pos hT
    (sourceMomentOrder_ge_two C R 1 T εs (by linarith) one_pos hT hε hε1)
  have e1 : ((corrK C R 1 h εs * corrM C R 1 h εs : ℕ) : ℝ) =
      (subdivisionCount C R 1 T (sourceMomentOrder C R 1 T εs) : ℝ) *
        (truncationDepth C (sourceMomentOrder C R 1 T εs) : ℝ) := by
    push_cast; rfl
  rw [e1]
  refine hprod.trans ?_
  have hp := sourceMomentOrder_literal C R 1 T εs one_ne_zero
  have hp' := sourceMomentOrder_literal (8 * C) R 1 h εs one_ne_zero
  set p := sourceMomentOrder C R 1 T εs
  set p' := sourceMomentOrder (8 * C) R 1 h εs
  have hp0 : 0 ≤ p := by
    have := sourceMomentOrder_ge_two C R 1 T εs (by linarith) one_pos hT hε hε1
    linarith
  have hpp : p ≤ p' := by
    rw [hp, hp']
    have harg : C * (1 + R ^ 2 * T / 1) / εs ≤ 8 * C * (1 + R ^ 2 * h / 1) / εs := by
      apply div_le_div_of_nonneg_right _ hε.le
      have : R ^ 2 * T ≤ R ^ 2 * (8 * h) := mul_le_mul_of_nonneg_left hT8 (sq_nonneg R)
      simp only [div_one]
      nlinarith [sq_nonneg R, mul_nonneg (sq_nonneg R) h0.le]
    have hpos : 0 < C * (1 + R ^ 2 * T / 1) / εs := by positivity
    have hlog := Real.log_le_log hpos harg
    have hlog0 : 0 ≤ Real.log (C * (1 + R ^ 2 * T / 1) / εs) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hε]
      have : 1 ≤ C * (1 + R ^ 2 * T / 1) := by
        have : 0 ≤ R ^ 2 * T / 1 := by positivity
        nlinarith
      linarith
    nlinarith
  have hp'0 : 0 ≤ p' := hp0.trans hpp
  have hq : p ^ 2 ≤ p' ^ 2 := pow_le_pow_left₀ hp0 hpp 2
  have t1 : (C + 1) * p ≤ (8 * C + 1) * p' :=
    mul_le_mul (by linarith) hpp hp0 (by linarith)
  have hb : R ^ 2 * T / 1 ≤ 8 * (R ^ 2 * h) := by
    rw [div_one]; nlinarith [sq_nonneg R]
  have hb0 : 0 ≤ R ^ 2 * T / 1 := by positivity
  have ha0 : 0 ≤ C * (C + 1) := by positivity
  have t2 : C * (C + 1) * (R ^ 2 * T / 1) * p ^ 2 ≤ 8 * C * (8 * C + 1) * (R ^ 2 * h) * p' ^ 2 := by
    calc C * (C + 1) * (R ^ 2 * T / 1) * p ^ 2 ≤ C * (C + 1) * (8 * (R ^ 2 * h)) * p' ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb ha0) hq (by positivity) (by positivity)
      _ ≤ 8 * C * (8 * C + 1) * (R ^ 2 * h) * p' ^ 2 := by
          have : C * (C + 1) * 8 ≤ 8 * C * (8 * C + 1) := by nlinarith
          have h2 : 0 ≤ R ^ 2 * h * p' ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this h2]
  linarith


/-- The number of score evaluations of the auxiliary sampler: `CountLE` against `auxCountBound`
(`eq:auxiliary-count`), with the moment constant `8 C` (the bounded-drift horizon is the clock `clock(h_aux) ≤ 8 h_aux`). -/
theorem auxRunLaw_countLE (hscore : Measurable (Function.uncurry score)) (C R umin Lu ε : ℝ)
    (hC : 512 ≤ C) (hLu : 0 < Lu) (hε : 0 < ε) (hε1 : ε < 1) :
    CountLE (auxRunLaw score C R umin Lu ε (max 1 ⌈Lu⌉₊)) (auxCountBound (8 * C) R Lu ε) := by
  have hM1 := one_le_auxM Lu
  have hM0 := auxM_pos Lu
  have hh0 : 0 < auxH Lu := div_pos hLu hM0
  have hh1 : auxH Lu ≤ 1 := by unfold auxH; rw [div_le_one hM0]; exact le_auxM Lu
  have hεs0 : 0 < auxEps Lu ε := by unfold auxEps; positivity
  have hεs1 : auxEps Lu ε < 1 / 4 := by
    unfold auxEps
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb := calls_le_perInterval C R (auxH Lu) (auxEps Lu ε) hC hh0 hh1 hεs0 hεs1
  have hcast : (((max 1 ⌈Lu⌉₊ : ℕ)) : ℝ) = auxM Lu := rfl
  filter_upwards [auxRunLaw_ae_count_le score hscore C R umin Lu ε (max 1 ⌈Lu⌉₊)] with ω hω
  have h1 : (ω.2 : ℝ) ≤ ((max 1 ⌈Lu⌉₊ : ℕ) : ℝ) * (1 + ((auxK C R Lu ε * auxMd C R Lu ε : ℕ) : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hω
    push_cast at this ⊢
    exact this
  rw [hcast] at h1
  refine h1.trans ?_
  unfold auxCountBound auxP
  apply mul_le_mul_of_nonneg_left _ hM0.le
  have : (corrK C R 1 (auxH Lu) (auxEps Lu ε) * corrM C R 1 (auxH Lu) (auxEps Lu ε) : ℕ) = auxK C R Lu ε * auxMd C R Lu ε := rfl
  have h2 : ((auxK C R Lu ε * auxMd C R Lu ε : ℕ) : ℝ) ≤ _ := hb
  simp only [auxH, auxEps] at h2
  linarith

end Arith

end SqrtDiffusion.Algorithm.V3KL.Aux
