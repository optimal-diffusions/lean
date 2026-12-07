import SqrtDiffusion.Probability.FiniteHistory
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Finite recorded prefixes under a measurable change of the original base

The finite experiment is Mathlib's actual partialTraj. Its zero coordinate is
retained literally; all later coordinates are draws on a fixed measurable space.
-/
noncomputable section
namespace SqrtDiffusion
open MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal

universe u
variable {H K E : Type u} [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace E]

abbrev RecordedCarrier (H E : Type u) : ℕ → Type u
  | 0 => H
  | _+1 => E

@[reducible] instance recordedCarrier_measurableSpace (H E : Type u) [MeasurableSpace H] [MeasurableSpace E]
    (n : ℕ) : MeasurableSpace (RecordedCarrier H E n) := by
  cases n <;> dsimp [RecordedCarrier] <;> infer_instance

abbrev RecordedHistory (H E : Type u) (n : ℕ) := (j : Finset.Iic n) → RecordedCarrier H E j.val

def recordedBase (n : ℕ) (h : RecordedHistory H E n) : H := h ⟨0,Finset.mem_Iic.mpr (Nat.zero_le n)⟩

def recordedDraws (n : ℕ) (h : RecordedHistory H E n) (i : Fin n) : E :=
  h ⟨i.val+1,Finset.mem_Iic.mpr (by have := i.isLt; omega)⟩

def recordedUnflat (n : ℕ) (p : H × (Fin n → E)) : RecordedHistory H E n
  | ⟨0,_⟩ => p.1
  | ⟨j+1,hj⟩ => p.2 ⟨j,by have := Finset.mem_Iic.mp hj; omega⟩

def recordedFlat (n : ℕ) : RecordedHistory H E n ≃ᵐ H × (Fin n → E) where
  toFun h := (recordedBase n h,recordedDraws n h)
  invFun := recordedUnflat n
  left_inv h := by
    funext j
    rcases j with ⟨j,hj⟩
    cases j <;> rfl
  right_inv p := by
    rcases p with ⟨h,d⟩
    rfl
  measurable_toFun := by
    exact (measurable_pi_apply _).prodMk (Measurable.of_eval (fun i => measurable_pi_apply _))
  measurable_invFun := by
    apply Measurable.of_eval
    intro j
    rcases j with ⟨j,hj⟩
    cases j with
    | zero => exact measurable_fst
    | succ j =>
      change Measurable (fun p : H × (Fin n → E) => p.2 ⟨j,by have := Finset.mem_Iic.mp hj; omega⟩)
      exact (measurable_pi_apply _).comp measurable_snd

def initialRecorded : H ≃ᵐ RecordedHistory H E 0 where
  toFun h := recordedUnflat 0 (h,Fin.elim0)
  invFun := recordedBase 0
  left_inv h := rfl
  right_inv h := by
    funext j
    rcases j with ⟨j,hj⟩
    have : j=0 := by have := Finset.mem_Iic.mp hj; omega
    subst j
    rfl
  measurable_toFun := by
    exact (recordedFlat 0).symm.measurable.comp (measurable_id.prodMk measurable_const)
  measurable_invFun := measurable_pi_apply _

def recordedMap (f : H → K) (n : ℕ) (h : RecordedHistory H E n) : RecordedHistory K E n :=
  recordedUnflat n (f (recordedBase n h),recordedDraws n h)

theorem measurable_recordedMap {f : H → K} (hf : Measurable f) (n : ℕ) :
    Measurable (recordedMap (E := E) f n) :=
  (recordedFlat n).symm.measurable.comp
    ((hf.comp (measurable_pi_apply _)).prodMk
      (Measurable.of_eval (fun _ => measurable_pi_apply _)))

omit [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace E] in
@[simp] theorem recordedMap_base (f : H → K) (n : ℕ) (h : RecordedHistory H E n) :
    recordedBase n (recordedMap f n h) = f (recordedBase n h) := rfl

omit [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace E] in
@[simp] theorem recordedMap_draw (f : H → K) (n : ℕ) (h : RecordedHistory H E n) (i : Fin n) :
    recordedDraws n (recordedMap f n h) i = recordedDraws n h i := rfl

omit [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace E] in
theorem recordedMap_restrict (f : H → K) {i n : ℕ} (hin : i≤n)
    (h : RecordedHistory H E n) :
    recordedMap f i (frestrictLe₂ hin h) = frestrictLe₂ hin (recordedMap f n h) := by
  funext j
  rcases j with ⟨j,hj⟩
  cases j <;> rfl

def recordedAppend (n : ℕ) : (RecordedHistory H E n × E) ≃ᵐ RecordedHistory H E (n+1) :=
  ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piSingleton n)).trans
    (MeasurableEquiv.IicProdIoc (Nat.le_succ n))

@[simp] theorem recordedAppend_restrict (n : ℕ) (p : RecordedHistory H E n × E) :
    frestrictLe₂ (Nat.le_succ n) (recordedAppend n p) = p.1 := by
  exact congrFun (frestrictLe₂_comp_IicProdIoc (X := RecordedCarrier H E) (Nat.le_succ n))
    (p.1,MeasurableEquiv.piSingleton n p.2)

@[simp] theorem recordedAppend_last (n : ℕ) (p : RecordedHistory H E n × E) :
    recordedAppend n p ⟨n+1,Finset.mem_Iic.mpr le_rfl⟩ = p.2 := by
  dsimp [recordedAppend,MeasurableEquiv.trans,MeasurableEquiv.prodCongr,MeasurableEquiv.refl,
    MeasurableEquiv.IicProdIoc]
  simp [MeasurableEquiv.piSingleton]

theorem recordedMap_append (f : H → K) (n : ℕ) (p : RecordedHistory H E n × E) :
    recordedMap f (n+1) (recordedAppend n p) =
      recordedAppend n (recordedMap f n p.1,p.2) := by
  apply (recordedAppend n).symm.injective
  apply Prod.ext
  · change frestrictLe₂ (Nat.le_succ n) (recordedMap f (n+1) (recordedAppend n p)) = _
    rw [←recordedMap_restrict,recordedAppend_restrict]
    simp
  · change recordedAppend n p ⟨n+1,Finset.mem_Iic.mpr le_rfl⟩ = _
    rw [recordedAppend_last]
    simp

private theorem map_id_prod_naturality {A B D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    (f : A → B) (hf : Measurable f) (κA : Kernel A D) (κB : Kernel B D)
    [IsMarkovKernel κA] [IsMarkovKernel κB]
    (hk : κA=κB.comap f hf) :
    (Kernel.id.prod κA).map (Prod.map f id) = (Kernel.id.prod κB).comap f hf := by
  ext1 x
  rw [Kernel.map_apply _ (hf.prodMap measurable_id),Kernel.prod_apply,Kernel.comap_apply,
    Kernel.prod_apply,Kernel.id_apply,Kernel.id_apply,←Measure.map_prod_map _ _ hf measurable_id,
    Measure.map_dirac' hf,Measure.map_id,hk,Kernel.comap_apply]

private theorem recordedStep_naturality
    (f : H → K) (hf : Measurable f) (n : ℕ)
    (κH : Kernel (RecordedHistory H E n) E) (κK : Kernel (RecordedHistory K E n) E)
    [IsMarkovKernel κH] [IsMarkovKernel κK]
    (hk : κH=κK.comap (recordedMap f n) (measurable_recordedMap hf n)) :
    ((Kernel.id.prod κH).map (recordedAppend n)).map (recordedMap f (n+1)) =
      ((Kernel.id.prod κK).map (recordedAppend n)).comap
        (recordedMap f n) (measurable_recordedMap hf n) := by
  rw [←Kernel.map_comp_right _ (recordedAppend n).measurable (measurable_recordedMap hf (n+1))]
  have he : recordedMap (E := E) f (n+1) ∘ recordedAppend n =
      recordedAppend n ∘ Prod.map (recordedMap f n) id := by
    funext p
    exact recordedMap_append f n p
  rw [he,Kernel.map_comp_right _ ((measurable_recordedMap hf n).prodMap measurable_id)
    (recordedAppend n).measurable,
    map_id_prod_naturality _ (measurable_recordedMap hf n) κH κK hk,
    ←Kernel.comap_map_comm _ (measurable_recordedMap hf n) (recordedAppend n).measurable]

private theorem partialTraj_recorded_succ
    (κ : (j : ℕ) → Kernel (RecordedHistory H E j) E) [∀ j,IsMarkovKernel (κ j)] (n : ℕ) :
    Kernel.partialTraj κ 0 (n+1) =
      ((Kernel.id.prod (κ n)).map (recordedAppend n)) ∘ₖ Kernel.partialTraj κ 0 n := by
  rw [Kernel.partialTraj_succ_of_le (Nat.zero_le n),Kernel.map_comp]
  congr 1
  rw [recordedAppend,MeasurableEquiv.coe_trans,Kernel.map_comp_right _
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piSingleton n)).measurable
    (MeasurableEquiv.IicProdIoc (Nat.le_succ n)).measurable]
  congr 1
  have hp := Kernel.map_prod_map
    (Kernel.id : Kernel (RecordedHistory H E n) (RecordedHistory H E n)) (κ n)
    measurable_id (MeasurableEquiv.piSingleton (X := RecordedCarrier H E) n).measurable
  have he : ⇑((MeasurableEquiv.refl (RecordedHistory H E n)).prodCongr
      (MeasurableEquiv.piSingleton (X := RecordedCarrier H E) n)) =
      Prod.map id (MeasurableEquiv.piSingleton (X := RecordedCarrier H E) n) := by
    funext p
    rfl
  rw [he]
  simpa only [Kernel.map_id] using hp

/-- Splitting the last coordinate recovers the genuine next-draw compProd. -/
theorem finiteHistoryLaw_recorded_next
    (μ : Measure H) [IsFiniteMeasure μ]
    (κ : (j : ℕ) → Kernel (RecordedHistory H E j) E) [∀ j,IsMarkovKernel (κ j)] (n : ℕ) :
    (finiteHistoryLaw (μ.map initialRecorded) κ (n+1)).map (recordedAppend n).symm =
      finiteHistoryLaw (μ.map initialRecorded) κ n ⊗ₘ κ n := by
  unfold finiteHistoryLaw
  rw [partialTraj_recorded_succ,←Measure.comp_assoc,
    ←Measure.map_comp _ _ (recordedAppend n).measurable,
    Measure.map_map (recordedAppend n).symm.measurable (recordedAppend n).measurable,
    MeasurableEquiv.symm_comp_self,Measure.map_id,←Measure.compProd_eq_comp_prod]

/-- Naturality only requires equality of the finitely many kernels actually used. -/
theorem partialTraj_recordedMap
    (f : H → K) (hf : Measurable f)
    (κH : (j : ℕ) → Kernel (RecordedHistory H E j) E)
    (κK : (j : ℕ) → Kernel (RecordedHistory K E j) E)
    [∀ j,IsMarkovKernel (κH j)] [∀ j,IsMarkovKernel (κK j)] (n : ℕ)
    (hk : ∀ j<n,κH j=(κK j).comap (recordedMap f j) (measurable_recordedMap hf j)) :
    (Kernel.partialTraj κH 0 n).map (recordedMap f n) =
      (Kernel.partialTraj κK 0 n).comap
        (recordedMap f 0) (measurable_recordedMap hf 0) := by
  induction n with
  | zero =>
    rw [Kernel.partialTraj_self,Kernel.partialTraj_self,Kernel.id_map,Kernel.id_comap]
  | succ n ih =>
    rw [partialTraj_recorded_succ,Kernel.map_comp,
      recordedStep_naturality f hf n (κH n) (κK n) (hk n (Nat.lt_succ_self n)),
      ←Kernel.comp_map _ _ (measurable_recordedMap hf n),ih (fun j hj => hk j (Nat.lt_trans hj (Nat.lt_succ_self n))),
      partialTraj_recorded_succ]
    ext1 x
    rfl

theorem measurable_recordedBase (n : ℕ) : Measurable (recordedBase (H := H) (E := E) n) :=
  measurable_pi_apply _

theorem measurable_recordedDraws (n : ℕ) : Measurable (recordedDraws (H := H) (E := E) n) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

/-- Draw-only kernel of the same partial trajectory; it is not a second experiment. -/
def recordedDrawKernel
    (κ : (j : ℕ) → Kernel (RecordedHistory H E j) E) (n : ℕ) : Kernel H (Fin n → E) :=
  ((Kernel.partialTraj κ 0 n).comap initialRecorded initialRecorded.measurable).map (recordedDraws n)

instance recordedDrawKernel_isMarkov
    (κ : (j : ℕ) → Kernel (RecordedHistory H E j) E) [∀ j,IsMarkovKernel (κ j)] (n : ℕ) :
    IsMarkovKernel (recordedDrawKernel κ n) :=
  Kernel.IsMarkovKernel.map _ (measurable_recordedDraws n)

theorem recordedDrawKernel_naturality
    (f : H → K) (hf : Measurable f)
    (κH : (j : ℕ) → Kernel (RecordedHistory H E j) E)
    (κK : (j : ℕ) → Kernel (RecordedHistory K E j) E)
    [∀ j,IsMarkovKernel (κH j)] [∀ j,IsMarkovKernel (κK j)] (n : ℕ)
    (hk : ∀ j<n,κH j=(κK j).comap (recordedMap f j) (measurable_recordedMap hf j)) :
    recordedDrawKernel κH n = (recordedDrawKernel κK n).comap f hf := by
  ext1 h
  have hp := congrArg (fun κ => κ (initialRecorded h))
    (partialTraj_recordedMap f hf κH κK n hk)
  rw [Kernel.map_apply _ (measurable_recordedMap hf n),Kernel.comap_apply] at hp
  have hproj := congrArg (Measure.map (recordedDraws n)) hp
  rw [Measure.map_map (measurable_recordedDraws n) (measurable_recordedMap hf n)] at hproj
  simp only [recordedDrawKernel,Kernel.map_apply _ (measurable_recordedDraws n),Kernel.comap_apply]
  have he : recordedMap (E := E) f 0 (initialRecorded h) = initialRecorded (f h) := by
    funext j
    rcases j with ⟨j,hj⟩
    have : j=0 := by have := Finset.mem_Iic.mp hj; omega
    subst j
    rfl
  rw [he] at hproj
  exact hproj

private def recordedTailDraws (n : ℕ)
    (h : (j : Finset.Ioc 0 n) → RecordedCarrier H E j.val) (i : Fin n) : E :=
  h ⟨i.val+1,Finset.mem_Ioc.mpr ⟨by omega,by have := i.isLt; omega⟩⟩

private theorem measurable_recordedTailDraws (n : ℕ) :
    Measurable (recordedTailDraws (H := H) (E := E) n) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

private theorem recordedFlat_concat (n : ℕ) :
    (recordedFlat (H := H) (E := E) n) ∘ IicProdIoc 0 n =
      Prod.map (recordedBase 0) (recordedTailDraws n) := by
  funext p
  apply Prod.ext
  · simp [recordedFlat,recordedBase,IicProdIoc]
  · funext i
    change (IicProdIoc 0 n p) ⟨i.val+1,_⟩ = p.2 ⟨i.val+1,_⟩
    simp [IicProdIoc]

private theorem partialTraj_recordedFlat
    (κ : (j : ℕ) → Kernel (RecordedHistory H E j) E) [∀ j,IsMarkovKernel (κ j)] (n : ℕ) :
    (Kernel.partialTraj κ 0 n).map (recordedFlat n) =
      (Kernel.id.map (recordedBase 0)).prod
        ((Kernel.partialTraj κ 0 n).map (recordedDraws n)) := by
  nth_rw 1 [Kernel.partialTraj_eq_prod (κ := κ) 0 n]
  rw [←Kernel.map_comp_right _ (by fun_prop) (recordedFlat n).measurable,
    recordedFlat_concat,←Kernel.map_prod_map _ _ (measurable_recordedBase 0)
      (measurable_recordedTailDraws n),
    ←Kernel.map_comp_right _ (by fun_prop) (measurable_recordedTailDraws n)]
  rfl

private theorem partialTraj_recordedFlat_initial
    (κ : (j : ℕ) → Kernel (RecordedHistory H E j) E) [∀ j,IsMarkovKernel (κ j)] (n : ℕ) :
    ((Kernel.partialTraj κ 0 n).map (recordedFlat n)).comap
      initialRecorded initialRecorded.measurable = Kernel.id.prod (recordedDrawKernel κ n) := by
  rw [partialTraj_recordedFlat,Kernel.comap_prod]
  congr 1
  · ext1 h
    rw [Kernel.comap_apply,Kernel.map_apply _ (measurable_recordedBase 0),Kernel.id_apply,
      Measure.map_dirac' (measurable_recordedBase 0),Kernel.id_apply]
    rfl
  · exact Kernel.comap_map_comm _ initialRecorded.measurable (measurable_recordedDraws n)

/-- The flat history is exactly the base together with its actual draw-prefix kernel. -/
theorem finiteHistoryLaw_recordedFlat
    (μ : Measure H) [IsFiniteMeasure μ]
    (κ : (j : ℕ) → Kernel (RecordedHistory H E j) E) [∀ j,IsMarkovKernel (κ j)] (n : ℕ) :
    (finiteHistoryLaw (μ.map initialRecorded) κ n).map (recordedFlat n) =
      μ ⊗ₘ recordedDrawKernel κ n := by
  rw [finiteHistoryLaw,Measure.map_comp _ _ (recordedFlat n).measurable,
    ←Measure.deterministic_comp_eq_map initialRecorded.measurable,Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap,partialTraj_recordedFlat_initial,
    ←Measure.compProd_eq_comp_prod]

/-- Genuine vector integrability is preserved by every earlier-prefix projection. -/
theorem integrable_finiteHistoryLaw_prefix
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (μ : Measure H)
    (κ : (j : ℕ) → Kernel (RecordedHistory H E j) E) [∀ j,IsMarkovKernel (κ j)]
    {i n : ℕ} (hin : i≤n) (f : RecordedHistory H E i → Z)
    (hf : Integrable f (finiteHistoryLaw (μ.map initialRecorded) κ i)) :
    Integrable (f ∘ frestrictLe₂ hin) (finiteHistoryLaw (μ.map initialRecorded) κ n) ∧
      (∫ h,f (frestrictLe₂ hin h) ∂finiteHistoryLaw (μ.map initialRecorded) κ n) =
        ∫ h,f h ∂finiteHistoryLaw (μ.map initialRecorded) κ i := by
  have hm := finiteHistoryLaw_map_frestrictLe₂ (μ.map initialRecorded) κ hin
  have hfi : Integrable f ((finiteHistoryLaw (μ.map initialRecorded) κ n).map (frestrictLe₂ hin)) := by
    rw [hm]
    exact hf
  refine ⟨hfi.comp_measurable (measurable_frestrictLe₂ hin),?_⟩
  rw [←integral_map (measurable_frestrictLe₂ hin).aemeasurable hfi.aestronglyMeasurable,hm]

section Factorization
variable {F D : Type*} [MeasurableSpace F] [MeasurableSpace D]

/-- A prefix-dependent kernel preserves a literal independent future factor.
No normalization of a retained base mass occurs. -/
theorem compProd_prefix_future_factorization
    (μ : Measure H) [IsFiniteMeasure μ]
    (ν : Measure K) [IsFiniteMeasure ν]
    (τ : Measure F) [IsProbabilityMeasure τ]
    (f : H → K) (q : H → F) (hf : Measurable f) (hq : Measurable q)
    (κ : Kernel K D) [IsMarkovKernel κ]
    (hcut : μ.map (fun h => (f h,q h))=ν.prod τ) :
    (μ ⊗ₘ κ.comap f hf).map (fun p => ((f p.1,p.2),q p.1)) =
      (ν ⊗ₘ κ).prod τ := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hm : Measurable (fun p : H × D => ((f p.1,p.2),q p.1)) :=
    ((hf.comp measurable_fst).prodMk measurable_snd).prodMk (hq.comp measurable_fst)
  have htest : Measurable (fun p : (K × F) × D => g ((p.1.1,p.2),p.1.2)) :=
    hg.comp (by fun_prop)
  have hsection : Measurable (fun p : K × F => ∫⁻ d,g ((p.1,d),p.2) ∂κ p.1) :=
    htest.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
  rw [lintegral_map hg hm]
  rw [Measure.lintegral_compProd (show Measurable (fun p : H × D => g ((f p.1,p.2),q p.1)) from hg.comp hm)]
  simp only [Kernel.comap_apply]
  calc
    _ = ∫⁻ p : K × F, ∫⁻ d,g ((p.1,d),p.2) ∂κ p.1 ∂μ.map (fun h => (f h,q h)) := by
      rw [lintegral_map hsection (hf.prodMk hq)]
    _ = ∫⁻ p : K × F, ∫⁻ d,g ((p.1,d),p.2) ∂κ p.1 ∂ν.prod τ := by rw [hcut]
    _ = ∫⁻ k, ∫⁻ t, ∫⁻ d,g ((k,d),t) ∂κ k ∂τ ∂ν :=
      lintegral_prod _ hsection.aemeasurable
    _ = ∫⁻ k, ∫⁻ d, ∫⁻ t,g ((k,d),t) ∂τ ∂κ k ∂ν := by
      apply lintegral_congr
      intro k
      exact lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
      rw [lintegral_prod _ hg.aemeasurable]
      exact (Measure.lintegral_compProd
        (Measurable.lintegral_prod_right (f := fun p : K × D => fun t : F => g (p,t)) hg)).symm

end Factorization
end SqrtDiffusion
