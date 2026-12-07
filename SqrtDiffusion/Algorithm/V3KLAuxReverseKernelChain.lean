import SqrtDiffusion.Algorithm.V3KLAuxReverseKernelCK
import SqrtDiffusion.Diffusion.ResamplingChannelLaw

/-! # Pair law of the strength-one dyadic posterior resampling chain

For strength one, the pair law of the initial state and the `k`-th node state of the dyadic
posterior resampling experiment started from the channel law `q_a` is the explicit
Gaussian-channel pair law `chanPair prior a (t_k - a)`. The proof is an induction over the
steps, using that each step draws from the posterior at the current state with a fresh
Gaussian noise, and the Chapman–Kolmogorov identity `pairStep_chanPair`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.V3KL.Aux
open MeasureTheory ProbabilityTheory Set Preorder SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E
local notation "Base" => E × VectorPath a b ι
local notation "History" => RecordedHistory Base E

private theorem compProd_map_state' {H K D : Type*} [MeasurableSpace H] [MeasurableSpace K]
    [MeasurableSpace D] (μ : Measure H) [IsFiniteMeasure μ] (f : H → K) (hf : Measurable f)
    (κ : Kernel K D) [IsMarkovKernel κ] :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hm : Measurable (fun p : H × D => g (f p.1, p.2)) :=
    hg.comp (hf.prodMap measurable_id)
  rw [lintegral_map hg (hf.prodMap measurable_id)]
  change (∫⁻ p : H × D, g (f p.1, p.2) ∂μ ⊗ₘ κ.comap f hf) = _
  rw [Measure.lintegral_compProd hm,
    Measure.lintegral_compProd hg,
    lintegral_map (hg.lintegral_kernel_prod_right' (κ := κ)) hf]
  rfl

/-- The initial state and the state at node `k`. -/
def initStatePair (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (k : ℕ) (hk : k ≤ N)
    (h : History k) : E × E :=
  ((recordedBase k h).1, resamplingState eta delta times k hk h)

theorem measurable_initStatePair (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (k : ℕ)
    (hk : k ≤ N) : Measurable (initStatePair (ι := ι) eta delta times k hk) :=
  (measurable_fst.comp (measurable_recordedBase k)).prodMk
    (measurable_resamplingState eta delta times k hk)

/-- The initial state, the state at node `k`, and the posterior draw made there. -/
def initCurrentTriple (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (k : ℕ) (hk : k ≤ N)
    (h : History (k+1)) : (E × E) × E :=
  (initStatePair eta delta times k hk (frestrictLe₂ (Nat.le_succ k) h),
    h ⟨k+1, Finset.mem_Iic.mpr le_rfl⟩)

theorem measurable_initCurrentTriple (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (k : ℕ)
    (hk : k ≤ N) : Measurable (initCurrentTriple (ι := ι) eta delta times k hk) :=
  ((measurable_initStatePair eta delta times k hk).comp
    (measurable_frestrictLe₂ (Nat.le_succ k))).prodMk (measurable_pi_apply _)

/-- The draw at node `k` is a posterior draw given the state at node `k`, jointly with the
initial state. -/
theorem resamplingHistory_initCurrentTriple_law
    (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (μ : Measure Base) [IsFiniteMeasure μ]
    (k : ℕ) (hk : k ≤ N) :
    (resamplingHistoryLaw prior eta delta times μ (k+1)).map
      (initCurrentTriple eta delta times k hk) =
      ((resamplingHistoryLaw prior eta delta times μ k).map
        (initStatePair eta delta times k hk)) ⊗ₘ
        (Channel.posterior prior (times ⟨k, by omega⟩).val).comap Prod.snd measurable_snd := by
  have : IsFiniteMeasure (resamplingHistoryLaw prior eta delta times μ k) := by
    unfold resamplingHistoryLaw finiteHistoryLaw
    infer_instance
  calc
    _ = ((resamplingHistoryLaw prior eta delta times μ (k+1)).map (recordedAppend k).symm).map
        (Prod.map (initStatePair eta delta times k hk) id) := by
      rw [Measure.map_map ((measurable_initStatePair eta delta times k hk).prodMap measurable_id)
        (recordedAppend k).symm.measurable]
      rfl
    _ = _ := by
      rw [resamplingHistoryLaw_next]
      have he : resamplingStep prior eta delta times k =
          ((Channel.posterior prior (times ⟨k, by omega⟩).val).comap Prod.snd measurable_snd).comap
            (initStatePair eta delta times k hk) (measurable_initStatePair eta delta times k hk) := by
        ext1 h
        exact resamplingStep_apply prior eta delta times hk h
      rw [he, compProd_map_state']

/-- The fresh Gaussian noise of step `k` is independent of the initial state, the state at
node `k`, and the posterior draw there. -/
theorem resamplingHistory_initCurrentTriple_noise_product
    (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (hab : a ≤ b) (times : Fin (N+1) → Icc a b)
    (hmono : Monotone (fun j => (times j).val)) (i : Fin (N+1))
    (t : Icc a b) (ht : times i < t) :
    (resamplingHistoryLaw prior eta delta times
      ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) (i.val+1)).map
      (fun h => (initCurrentTriple eta delta times i.val (by have := i.isLt; omega) h,
        normalizedBrownianIncrement (times i) t (recordedBase (i.val+1) h).2)) =
      ((resamplingHistoryLaw prior eta delta times
        ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) (i.val+1)).map
          (initCurrentTriple eta delta times i.val (by have := i.isLt; omega))).prod γ := by
  let F := resamplingCurrentPair eta delta (resamplingCutTimes times hmono i) i.val le_rfl ∘
    (recordedFlat (H := E × VectorPath a (times i).val ι) («E» := E) (i.val+1)).symm
  have hf : Measurable F := (measurable_resamplingCurrentPair eta delta
    (resamplingCutTimes times hmono i) i.val le_rfl).comp (recordedFlat _).symm.measurable
  let F' : (E × VectorPath a (times i).val ι) × (Fin (i.val+1) → E) → (E × E) × E :=
    fun q => ((q.1.1, (F q).1), (F q).2)
  have hf' : Measurable F' :=
    (measurable_fst.fst.prodMk (measurable_fst.comp hf)).prodMk (measurable_snd.comp hf)
  have he (h : History (i.val+1)) :
      F' (resamplingBasePast (times i) (recordedBase (i.val+1) h), recordedDraws (i.val+1) h) =
        initCurrentTriple eta delta times i.val (by have := i.isLt; omega) h := by
    have hF : F (resamplingBasePast (times i) (recordedBase (i.val+1) h),
        recordedDraws (i.val+1) h) =
        resamplingCurrentPair eta delta times i.val (by have := i.isLt; omega) h :=
      resamplingCurrentPair_cut eta delta times hmono i h
    change (((recordedBase (i.val+1) h).1,
      (F (resamplingBasePast (times i) (recordedBase (i.val+1) h), recordedDraws (i.val+1) h)).1),
      (F (resamplingBasePast (times i) (recordedBase (i.val+1) h), recordedDraws (i.val+1) h)).2) = _
    rw [hF]
    rfl
  have hm : Measurable (fun h : History (i.val+1) =>
      ((resamplingBasePast (times i) (recordedBase (i.val+1) h), recordedDraws (i.val+1) h),
        normalizedBrownianIncrement (times i) t (recordedBase (i.val+1) h).2)) :=
    (((measurable_resamplingBasePast (times i)).comp (measurable_recordedBase _)).prodMk
      (measurable_recordedDraws _)).prodMk
      ((measurable_normalizedBrownianIncrement (times i) t).comp
        (measurable_snd.comp (measurable_recordedBase _)))
  have hn := congrArg (Measure.map (Prod.map F' id))
    (resamplingHistory_normalizedNoise_factorization prior eta delta hab times hmono i
      (i.val+1) le_rfl t ht)
  rw [Measure.map_map (hf'.prodMap measurable_id) hm,
    ← Measure.map_prod_map _ _ hf' measurable_id, Measure.map_id] at hn
  have hfun : Prod.map F' id ∘ (fun h : History (i.val+1) =>
      ((resamplingBasePast (times i) (recordedBase (i.val+1) h), recordedDraws (i.val+1) h),
        normalizedBrownianIncrement (times i) t (recordedBase (i.val+1) h).2)) =
      (fun h => (initCurrentTriple eta delta times i.val (by have := i.isLt; omega) h,
        normalizedBrownianIncrement (times i) t (recordedBase (i.val+1) h).2)) := by
    funext h
    exact Prod.ext (he h) rfl
  rw [hfun] at hn
  have hm2 : Measurable (fun h : History (i.val+1) =>
      (initCurrentTriple eta delta times i.val (by have := i.isLt; omega) h,
        normalizedBrownianIncrement (times i) t (recordedBase (i.val+1) h).2)) :=
    (measurable_initCurrentTriple eta delta times i.val (by have := i.isLt; omega)).prodMk
      ((measurable_normalizedBrownianIncrement (times i) t).comp
        (measurable_snd.comp (measurable_recordedBase _)))
  have hp := congrArg (Measure.map Prod.fst) hn
  rw [Measure.map_map measurable_fst hm2, Measure.map_fst_prod, measure_univ, one_smul] at hp
  change (resamplingHistoryLaw prior eta delta times
    ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) (i.val+1)).map
      (initCurrentTriple eta delta times i.val (by have := i.isLt; omega)) = _ at hp
  rw [← hp] at hn
  exact hn

/-- One posterior resampling step, from the second coordinate of a pair law, is `pairStep`. -/
theorem compProd_posterior_prod_map_eq_pairStep (prior : Measure E) [IsProbabilityMeasure prior]
    (π : Measure (E × E)) [IsProbabilityMeasure π] (eta u delta : ℝ) :
    ((π ⊗ₘ (Channel.posterior prior u).comap Prod.snd measurable_snd).prod γ).map
      (fun q : ((E × E) × E) × E =>
        (q.1.1.1, posteriorResamplingValue eta u delta q.1.1.2 q.1.2 q.2)) =
      pairStep π (posteriorResamplingKernel prior eta u delta) := by
  have hv : Measurable (fun q : ((E × E) × E) × E =>
      (q.1.1.1, posteriorResamplingValue eta u delta q.1.1.2 q.1.2 q.2)) := by
    unfold posteriorResamplingValue; fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  have hfv : Measurable (fun q : ((E × E) × E) × E =>
      f (q.1.1.1, posteriorResamplingValue eta u delta q.1.1.2 q.1.2 q.2)) := hf.comp hv
  have h1 : Measurable (fun r : (E × E) × E => f (r.1.1, r.2)) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  rw [lintegral_map hf hv, lintegral_prod _ hfv.aemeasurable,
    Measure.lintegral_compProd (Measurable.lintegral_prod_right hfv),
    pairStep, lintegral_map hf (measurable_fst.fst.prodMk measurable_snd),
    Measure.lintegral_compProd (f := fun r : (E × E) × E => f (r.1.1, r.2)) h1]
  apply lintegral_congr
  intro p
  simp only [Kernel.comap_apply]
  have hx : Measurable (fun y : E => f (p.1, y)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [posteriorResamplingKernel_apply, lintegral_map hx (by unfold posteriorResamplingValue; fun_prop),
    lintegral_prod]
  exact (hf.comp (show Measurable (fun r : E × E =>
    (p.1, posteriorResamplingValue eta u delta p.2 r.1 r.2)) from by
      unfold posteriorResamplingValue; fun_prop)).aemeasurable

/-- The initial pair is the diagonal of `q_a`, which is `chanPair` at step zero. -/
theorem chanPair_zero (prior : Measure E) [IsProbabilityMeasure prior] (s : ℝ) :
    chanPair prior s 0 = (Channel.outputLaw prior s).map (fun x => (x, x)) := by
  have hout : Channel.outputLaw prior s =
      (prior.prod ((γ).prod γ)).map (fun p : E × (E × E) => Real.exp s • p.1 + p.2.1) := by
    have h := congrArg (Measure.map Prod.fst) (observation_noise_product prior s)
    rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod, measure_univ,
      one_smul] at h
    exact h.symm
  rw [hout, Measure.map_map (by fun_prop) (by fun_prop), chanPair]
  congr 1
  funext p
  simp [oneNoise]

/-- The pair law of the initial state and every node state of the strength-one dyadic chain. -/
theorem dyadicResampling_initStatePair_law
    (prior : Measure E) [IsProbabilityMeasure prior] (hab : a < b) (n k : ℕ) (hk : k ≤ 2^n) :
    (dyadicResamplingHistoryLaw prior 1 hab.le n k).map
      (initStatePair 1 (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) k hk) =
      chanPair prior a (dyadicMeshPoint a b n k - a) := by
  induction k with
  | zero =>
    rw [dyadicResamplingHistoryLaw, resamplingHistoryLaw, finiteHistoryLaw_zero,
      Measure.map_map (measurable_initStatePair _ _ _ _ _) initialRecorded.measurable,
      dyadicMeshPoint_zero, sub_self, chanPair_zero]
    change ((Channel.outputLaw prior a).prod (vectorPathLaw hab.le ι)).map
      ((fun x => (x, x)) ∘ Prod.fst) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
  | succ k ih =>
    have hd : 0 < dyadicMeshWidth a b n := by
      unfold dyadicMeshWidth
      exact div_pos (sub_pos.mpr hab) (by positivity)
    set δ := dyadicMeshWidth a b n
    set times := dyadicResamplingTimes hab.le n
    set tk := (times ⟨k, by omega⟩).val
    have htk : tk = dyadicMeshPoint a b n k := rfl
    have htk1 : (times ⟨k+1, by omega⟩).val = dyadicMeshPoint a b n (k+1) := rfl
    have hstep : (times ⟨k+1, by omega⟩).val - (times ⟨k, by omega⟩).val = δ :=
      dyadicMeshPoint_succ_sub a b n k
    have ht : times ⟨k, by omega⟩ < times ⟨k+1, by omega⟩ := by
      change (times ⟨k, by omega⟩).val < (times ⟨k+1, by omega⟩).val
      linarith
    have hnoise := resamplingHistory_initCurrentTriple_noise_product prior 1 δ hab.le times
      (monotone_dyadicResamplingTimes hab.le n) ⟨k, by omega⟩ (times ⟨k+1, by omega⟩) ht
    rw [resamplingHistory_initCurrentTriple_law] at hnoise
    change _ = (((dyadicResamplingHistoryLaw prior 1 hab.le n k).map
      (initStatePair 1 δ times k (by omega))) ⊗ₘ _).prod γ at hnoise
    rw [ih (by omega)] at hnoise
    have hm : Measurable (fun h : History (k+1) =>
        (initCurrentTriple 1 δ times k (by omega) h,
          normalizedBrownianIncrement (times ⟨k, by omega⟩) (times ⟨k+1, by omega⟩)
            (recordedBase (k+1) h).2)) :=
      (measurable_initCurrentTriple 1 δ times k (by omega)).prodMk
        ((measurable_normalizedBrownianIncrement _ _).comp
          (measurable_snd.comp (measurable_recordedBase _)))
    have hv : Measurable (fun q : ((E × E) × E) × E =>
        (q.1.1.1, posteriorResamplingValue 1 tk δ q.1.1.2 q.1.2 q.2)) := by
      unfold posteriorResamplingValue; fun_prop
    have ho := congrArg (Measure.map (fun q : ((E × E) × E) × E =>
        (q.1.1.1, posteriorResamplingValue 1 tk δ q.1.1.2 q.1.2 q.2))) hnoise
    rw [Measure.map_map hv hm, compProd_posterior_prod_map_eq_pairStep] at ho
    have hck := pairStep_chanPair prior a (dyadicMeshPoint a b n k - a) δ
      (sub_nonneg.mpr (dyadicMeshPoint_mem hab.le n k (by omega)).1) hd
    rw [show a + (dyadicMeshPoint a b n k - a) = tk by rw [htk]; ring] at hck
    rw [hck] at ho
    rw [show dyadicMeshPoint a b n (k+1) - a = dyadicMeshPoint a b n k - a + δ by
      rw [← htk1, ← htk]; linarith]
    rw [← ho]
    change (dyadicResamplingHistoryLaw prior 1 hab.le n (k+1)).map _ = _
    congr 1
    funext h
    apply Prod.ext
    · rfl
    exact resamplingState_succ_value 1 δ zero_le_one hd times k hk hstep h

end SqrtDiffusion.Algorithm.V3KL.Aux
