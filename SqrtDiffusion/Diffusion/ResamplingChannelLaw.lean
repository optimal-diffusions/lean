import SqrtDiffusion.Diffusion.ResamplingGaussianNoise
import SqrtDiffusion.Diffusion.ResamplingCoefficients

/-! # Actual channel laws of the finite posterior-resampling experiment -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Preorder Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Base" => E × VectorPath a b ι
local notation "History" => RecordedHistory Base E

private theorem compProd_map_state {H K D : Type*} [MeasurableSpace H] [MeasurableSpace K]
    [MeasurableSpace D] (μ : Measure H) [IsFiniteMeasure μ] (f : H → K) (hf : Measurable f)
    (κ : Kernel K D) [IsMarkovKernel κ] :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hm : Measurable (fun p : H × D => g (f p.1,p.2)) :=
    hg.comp (hf.prodMap measurable_id)
  rw [lintegral_map hg (hf.prodMap measurable_id)]
  change (∫⁻ p : H × D,g (f p.1,p.2) ∂μ ⊗ₘ κ.comap f hf) = _
  rw [Measure.lintegral_compProd hm,
    Measure.lintegral_compProd hg,
    lintegral_map (hg.lintegral_kernel_prod_right' (κ := κ)) hf]
  rfl

/-- The state is measured before draw k, which is the next recorded coordinate. -/
def resamplingCurrentPair (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (k : ℕ) (hk : k≤N) (h : History (k+1)) : E × E :=
  (resamplingState eta delta times k hk (frestrictLe₂ (Nat.le_succ k) h),
    h ⟨k+1,Finset.mem_Iic.mpr le_rfl⟩)

theorem measurable_resamplingCurrentPair (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (k : ℕ) (hk : k≤N) : Measurable (resamplingCurrentPair (ι := ι) eta delta times k hk) :=
  ((measurable_resamplingState eta delta times k hk).comp
    (measurable_frestrictLe₂ (Nat.le_succ k))).prodMk (measurable_pi_apply _)

/-- Actual current observation/draw law, prior to any channel-law induction hypothesis. -/
theorem resamplingHistory_currentPair_law
    (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (μ : Measure Base) [IsFiniteMeasure μ]
    (k : ℕ) (hk : k≤N) :
    (resamplingHistoryLaw prior eta delta times μ (k+1)).map
      (resamplingCurrentPair eta delta times k hk) =
      ((resamplingHistoryLaw prior eta delta times μ k).map (resamplingState eta delta times k hk)) ⊗ₘ
        Channel.posterior prior (times ⟨k,by omega⟩).val := by
  let : IsFiniteMeasure (resamplingHistoryLaw prior eta delta times μ k) := by
    unfold resamplingHistoryLaw finiteHistoryLaw
    infer_instance
  calc
    _ = ((resamplingHistoryLaw prior eta delta times μ (k+1)).map (recordedAppend k).symm).map
        (Prod.map (resamplingState eta delta times k hk) id) := by
      rw [Measure.map_map ((measurable_resamplingState eta delta times k hk).prodMap measurable_id)
        (recordedAppend k).symm.measurable]
      rfl
    _ = _ := by
      rw [resamplingHistoryLaw_next]
      have he : resamplingStep prior eta delta times k =
          (Channel.posterior prior (times ⟨k,by omega⟩).val).comap
            (resamplingState eta delta times k hk) (measurable_resamplingState eta delta times k hk) := by
        ext1 h
        exact resamplingStep_apply prior eta delta times hk h
      rw [he,compProd_map_state]

theorem resamplingCurrentPair_cut (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (hmono : Monotone (fun j => (times j).val)) (i : Fin (N+1))
    (h : History (i.val+1)) :
    resamplingCurrentPair eta delta (resamplingCutTimes times hmono i) i.val le_rfl
      (recordedMap (resamplingBasePast (times i)) (i.val+1) h) =
      resamplingCurrentPair eta delta times i.val (by have := i.isLt; omega) h := by
  apply Prod.ext
  · change resamplingState eta delta (resamplingCutTimes times hmono i) i.val le_rfl
      (frestrictLe₂ (Nat.le_succ i.val) (recordedMap (resamplingBasePast (times i)) (i.val+1) h)) = _
    rw [←recordedMap_restrict,resamplingState_cut eta delta times hmono i le_rfl]
    rfl
  · rfl

/-- Actual current observation/draw and the full fresh Gaussian are jointly a product,
without any hypothesis about the law of the current state. -/
theorem resamplingHistory_currentPair_noise_product
    (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (hab : a≤b) (times : Fin (N+1) → Icc a b)
    (hmono : Monotone (fun j => (times j).val)) (i : Fin (N+1))
    (t : Icc a b) (ht : times i<t) :
    (resamplingHistoryLaw prior eta delta times
      ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) (i.val+1)).map
      (fun h => (resamplingCurrentPair eta delta times i.val (by have := i.isLt; omega) h,
        normalizedBrownianIncrement (times i) t (recordedBase (i.val+1) h).2)) =
      ((resamplingHistoryLaw prior eta delta times
        ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) (i.val+1)).map
          (resamplingCurrentPair eta delta times i.val (by have := i.isLt; omega))).prod (stdGaussian E) := by
  let F := resamplingCurrentPair eta delta (resamplingCutTimes times hmono i) i.val le_rfl ∘
    (recordedFlat (H := E × VectorPath a (times i).val ι) («E» := E) (i.val+1)).symm
  have hf : Measurable F := (measurable_resamplingCurrentPair eta delta
    (resamplingCutTimes times hmono i) i.val le_rfl).comp (recordedFlat _).symm.measurable
  have he (h : History (i.val+1)) :
      F (resamplingBasePast (times i) (recordedBase (i.val+1) h),recordedDraws (i.val+1) h) =
        resamplingCurrentPair eta delta times i.val (by have := i.isLt; omega) h :=
    resamplingCurrentPair_cut eta delta times hmono i h
  have hm : Measurable (fun h : History (i.val+1) =>
      ((resamplingBasePast (times i) (recordedBase (i.val+1) h),recordedDraws (i.val+1) h),
        normalizedBrownianIncrement (times i) t (recordedBase (i.val+1) h).2)) :=
    (((measurable_resamplingBasePast (times i)).comp (measurable_recordedBase _)).prodMk
      (measurable_recordedDraws _)).prodMk
      ((measurable_normalizedBrownianIncrement (times i) t).comp
        (measurable_snd.comp (measurable_recordedBase _)))
  have hn := congrArg (Measure.map (Prod.map F id))
    (resamplingHistory_normalizedNoise_factorization prior eta delta hab times hmono i
      (i.val+1) le_rfl t ht)
  rw [Measure.map_map (hf.prodMap measurable_id) hm,
    ←Measure.map_prod_map _ _ hf measurable_id,Measure.map_id] at hn
  have hfun : Prod.map F id ∘ (fun h : History (i.val+1) =>
      ((resamplingBasePast (times i) (recordedBase (i.val+1) h),recordedDraws (i.val+1) h),
        normalizedBrownianIncrement (times i) t (recordedBase (i.val+1) h).2)) =
      (fun h => (resamplingCurrentPair eta delta times i.val (by have := i.isLt; omega) h,
        normalizedBrownianIncrement (times i) t (recordedBase (i.val+1) h).2)) := by
    funext h
    exact Prod.ext (he h) rfl
  rw [hfun] at hn
  have hm2 : Measurable (fun h : History (i.val+1) =>
      (resamplingCurrentPair eta delta times i.val (by have := i.isLt; omega) h,
        normalizedBrownianIncrement (times i) t (recordedBase (i.val+1) h).2)) :=
    (measurable_resamplingCurrentPair eta delta times i.val (by have := i.isLt; omega)).prodMk
      ((measurable_normalizedBrownianIncrement (times i) t).comp
        (measurable_snd.comp (measurable_recordedBase _)))
  have hp := congrArg (Measure.map Prod.fst) hn
  rw [Measure.map_map measurable_fst hm2,Measure.map_fst_prod,measure_univ,one_smul] at hp
  change (resamplingHistoryLaw prior eta delta times
    ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) (i.val+1)).map
      (resamplingCurrentPair eta delta times i.val (by have := i.isLt; omega)) = _ at hp
  rw [←hp] at hn
  exact hn

/-- The literal state update equals the already proved exact one-step transport map. -/
theorem resamplingState_succ_value
    (eta delta : ℝ) (heta : 0≤eta) (hd : 0<delta) (times : Fin (N+1) → Icc a b)
    (k : ℕ) (hk : k+1≤N)
    (hstep : (times ⟨k+1,by omega⟩).val-(times ⟨k,by omega⟩).val=delta)
    (h : History (k+1)) :
    resamplingState eta delta times (k+1) hk h =
      posteriorResamplingValue eta (times ⟨k,by omega⟩).val delta
        (resamplingCurrentPair eta delta times k (by omega) h).1
        (resamplingCurrentPair eta delta times k (by omega) h).2
        (normalizedBrownianIncrement (times ⟨k,by omega⟩) (times ⟨k+1,by omega⟩)
          (recordedBase (k+1) h).2) := by
  have hs := resamplingNoiseCoefficient_scale heta hd
  rw [resamplingNoiseCoefficient,←resamplingRho_sq,resamplingRho] at hs
  have hb : Real.sqrt ((1-(Real.exp (-eta*delta))^2)/delta) =
      Real.sqrt (1-(Real.exp (-eta*delta))^2)*(Real.sqrt delta)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (Real.sqrt_pos.mpr hd).ne').mpr hs
  simp only [resamplingState,resamplingCurrentPair,posteriorResamplingValue,
    normalizedBrownianIncrement,hstep,smul_smul]
  rw [hb]

/-- Honest one-step induction helper; the final dyadic theorem discharges its current-law input. -/
theorem resamplingHistory_nextPair_law_of_current
    (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (heta : 0≤eta) (hd : 0<delta) (hab : a≤b)
    (times : Fin (N+1) → Icc a b) (hmono : Monotone (fun j => (times j).val))
    (k : ℕ) (hk : k+1≤N)
    (hstep : (times ⟨k+1,by omega⟩).val-(times ⟨k,by omega⟩).val=delta)
    (hcurrent : (resamplingHistoryLaw prior eta delta times
      ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) k).map
        (resamplingState eta delta times k (by omega)) = Channel.outputLaw prior (times ⟨k,by omega⟩).val) :
    (resamplingHistoryLaw prior eta delta times
      ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) (k+1)).map
      (fun h => (resamplingState eta delta times (k+1) hk h,h ⟨k+1,Finset.mem_Iic.mpr le_rfl⟩)) =
      Channel.jointLaw prior (times ⟨k+1,by omega⟩).val := by
  have ht : times ⟨k,by omega⟩ < times ⟨k+1,by omega⟩ := by
    change (times ⟨k,by omega⟩).val < (times ⟨k+1,by omega⟩).val
    apply sub_pos.mp
    rw [hstep]
    exact hd
  have hnoise := resamplingHistory_currentPair_noise_product prior eta delta hab times hmono
    ⟨k,by omega⟩ (times ⟨k+1,by omega⟩) ht
  rw [resamplingHistory_currentPair_law,hcurrent] at hnoise
  have hm : Measurable (fun h : History (k+1) =>
      (resamplingCurrentPair eta delta times k (by omega) h,
        normalizedBrownianIncrement (times ⟨k,by omega⟩) (times ⟨k+1,by omega⟩)
          (recordedBase (k+1) h).2)) :=
    (measurable_resamplingCurrentPair eta delta times k (by omega)).prodMk
      ((measurable_normalizedBrownianIncrement _ _).comp
        (measurable_snd.comp (measurable_recordedBase _)))
  have ho := congrArg (Measure.map (posteriorResamplingPair eta (times ⟨k,by omega⟩).val delta)) hnoise
  rw [Measure.map_map (measurable_posteriorResamplingPair _ _ _) hm,
    posteriorResampling_jointLaw prior _ _ _ heta hd.le] at ho
  have htime : (times ⟨k,by omega⟩).val+delta=(times ⟨k+1,by omega⟩).val := by linarith
  rw [htime] at ho
  convert ho using 1
  congr 1
  funext h
  exact Prod.ext (resamplingState_succ_value eta delta heta hd times k hk hstep h) rfl

/-- Every actual dyadic state has its true channel law; no marginal law is assumed. -/
theorem dyadicResamplingState_law
    (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta)
    (hab : a<b) (n k : ℕ) (hk : k≤2^n) :
    (dyadicResamplingHistoryLaw prior eta hab.le n k).map
      (resamplingState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) k hk) =
      Channel.outputLaw prior (dyadicMeshPoint a b n k) := by
  induction k with
  | zero =>
    rw [dyadicResamplingHistoryLaw,resamplingHistoryLaw,finiteHistoryLaw_zero,
      Measure.map_map (measurable_resamplingState _ _ _ _ _) initialRecorded.measurable,
      dyadicMeshPoint_zero]
    change ((Channel.outputLaw prior a).prod (vectorPathLaw hab.le ι)).map Prod.fst = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  | succ k ih =>
    have hd : 0<dyadicMeshWidth a b n := by
      unfold dyadicMeshWidth
      exact div_pos (sub_pos.mpr hab) (by positivity)
    have hpair := resamplingHistory_nextPair_law_of_current prior eta (dyadicMeshWidth a b n)
      heta hd hab.le (dyadicResamplingTimes hab.le n) (monotone_dyadicResamplingTimes hab.le n)
        k hk (dyadicMeshPoint_succ_sub a b n k) (ih (by omega))
    have hout := congrArg (Measure.map Prod.fst) hpair
    rw [Measure.map_map measurable_fst
      ((measurable_resamplingState _ _ _ _ _).prodMk (measurable_pi_apply _)),
      Channel.jointLaw_eq_map,Measure.map_map measurable_fst (by fun_prop)] at hout
    exact hout

/-- Every earlier state has the same channel law under any later actual history. -/
theorem dyadicResamplingState_law_prefix
    (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta)
    (hab : a<b) (n j k : ℕ) (hj : j≤2^n) (hjk : j≤k) :
    (dyadicResamplingHistoryLaw prior eta hab.le n k).map
      (fun h => resamplingState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) j hj
        (frestrictLe₂ hjk h)) = Channel.outputLaw prior (dyadicMeshPoint a b n j) := by
  change (dyadicResamplingHistoryLaw prior eta hab.le n k).map
    (resamplingState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) j hj ∘
      frestrictLe₂ hjk) = _
  rw [←Measure.map_map (measurable_resamplingState _ _ _ _ _) (measurable_frestrictLe₂ hjk)]
  have hp : (dyadicResamplingHistoryLaw prior eta hab.le n k).map (frestrictLe₂ hjk) =
      dyadicResamplingHistoryLaw prior eta hab.le n j := resamplingHistoryLaw_prefix _ _ _ _ _ hjk
  rw [hp]
  exact dyadicResamplingState_law prior eta heta hab n j hj

/-- At the current time, the newly recorded draw has the actual observation/data joint law. -/
theorem dyadicResamplingCurrentPair_law
    (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta)
    (hab : a<b) (n k : ℕ) (hk : k≤2^n) :
    (dyadicResamplingHistoryLaw prior eta hab.le n (k+1)).map
      (resamplingCurrentPair eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) k hk) =
        Channel.jointLaw prior (dyadicMeshPoint a b n k) := by
  rw [dyadicResamplingHistoryLaw,resamplingHistory_currentPair_law]
  change (dyadicResamplingHistoryLaw prior eta hab.le n k).map
    (resamplingState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) k hk) ⊗ₘ
      Channel.posterior prior (dyadicMeshPoint a b n k) = _
  rw [dyadicResamplingState_law prior eta heta hab n k hk,Channel.posterior_disintegration]

/-- The source terminal history carries all earlier actual posterior pairs. -/
theorem dyadicResamplingCurrentPair_law_terminal
    (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta)
    (hab : a<b) (n k : ℕ) (hk : k<2^n) :
    (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).map
      (fun h => resamplingCurrentPair eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) k hk.le
        (frestrictLe₂ (show k+1≤2^n by omega) h)) =
        Channel.jointLaw prior (dyadicMeshPoint a b n k) := by
  change (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).map
    (resamplingCurrentPair eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) k hk.le ∘
      frestrictLe₂ (show k+1≤2^n by omega)) = _
  rw [←Measure.map_map (measurable_resamplingCurrentPair _ _ _ _ _) (measurable_frestrictLe₂ _)]
  have hp : (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).map
      (frestrictLe₂ (show k+1≤2^n by omega)) = dyadicResamplingHistoryLaw prior eta hab.le n (k+1) :=
    resamplingHistoryLaw_prefix _ _ _ _ _ _
  rw [hp]
  exact dyadicResamplingCurrentPair_law prior eta heta hab n k hk.le

/-- The transported observation and the same original data draw retain their full joint law. -/
theorem dyadicResamplingNextPair_law
    (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta)
    (hab : a<b) (n k : ℕ) (hk : k<2^n) :
    (dyadicResamplingHistoryLaw prior eta hab.le n (k+1)).map
      (fun h => (resamplingState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n)
        (k+1) (by omega) h,h ⟨k+1,Finset.mem_Iic.mpr le_rfl⟩)) =
      Channel.jointLaw prior (dyadicMeshPoint a b n (k+1)) := by
  have hd : 0<dyadicMeshWidth a b n := by
    unfold dyadicMeshWidth
    exact div_pos (sub_pos.mpr hab) (by positivity)
  exact resamplingHistory_nextPair_law_of_current prior eta (dyadicMeshWidth a b n)
    heta hd hab.le (dyadicResamplingTimes hab.le n) (monotone_dyadicResamplingTimes hab.le n)
    k (by omega) (dyadicMeshPoint_succ_sub a b n k)
      (dyadicResamplingState_law prior eta heta hab n k hk.le)

/-- The same transported pair law holds on the source terminal carrier. -/
theorem dyadicResamplingNextPair_law_terminal
    (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta)
    (hab : a<b) (n k : ℕ) (hk : k<2^n) :
    (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).map
      (fun h => let old := frestrictLe₂ (show k+1≤2^n by omega) h
        (resamplingState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n)
          (k+1) (by omega) old,old ⟨k+1,Finset.mem_Iic.mpr le_rfl⟩)) =
      Channel.jointLaw prior (dyadicMeshPoint a b n (k+1)) := by
  have hm : Measurable (fun h : History (k+1) =>
      (resamplingState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n)
        (k+1) (by omega) h,h ⟨k+1,Finset.mem_Iic.mpr le_rfl⟩)) :=
    (measurable_resamplingState _ _ _ _ _).prodMk (measurable_pi_apply _)
  change (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).map
    ((fun h : History (k+1) =>
      (resamplingState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n)
        (k+1) (by omega) h,h ⟨k+1,Finset.mem_Iic.mpr le_rfl⟩)) ∘
        frestrictLe₂ (show k+1≤2^n by omega)) = _
  rw [←Measure.map_map hm (measurable_frestrictLe₂ _)]
  have hp : (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).map
      (frestrictLe₂ (show k+1≤2^n by omega)) = dyadicResamplingHistoryLaw prior eta hab.le n (k+1) :=
    resamplingHistoryLaw_prefix _ _ _ _ _ _
  rw [hp]
  exact dyadicResamplingNextPair_law prior eta heta hab n k hk

end SqrtDiffusion.Diffusion
