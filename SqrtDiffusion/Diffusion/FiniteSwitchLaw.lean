import SqrtDiffusion.Diffusion.FiniteSwitchPath
import SqrtDiffusion.Diffusion.ReverseChannelMarginals
import SqrtDiffusion.Diffusion.BrownianHistoryIndependence

/-! # Marginals of the finite-switch reverse path for arbitrarily many switches

`top_down_proof.tex`, `lem:reverse-diffusion`: for a bounded deterministic piecewise-constant
strength with finitely many switching times, the marginals are still `q_u`.

The probability space is `E × VectorPath A B ι` with the law `q_{c_0} ⊗ Wiener`. All panels are
driven by the centered restrictions of the SAME global path `p.2`; the panel noises are thus the
independent increments of one Wiener path.  The proof is an induction on the number of panels.
The state at the last cut is a measurable function of the label and the history of `p.2` up to that
cut (`measurable_finiteReversePath_last_at`), hence independent of the future of `p.2`
(`indepFun_history_measurable_future`), and the centered restriction to the next panel is a
function of that future.
-/
set_option maxHeartbeats 800000
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set MeasureTheory ProbabilityTheory Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)

/-- The path built from the first `n` panels of an `(n+1)`-panel cut sequence. -/
abbrev finiteReversePathInit {A B : ℝ} (n : ℕ) (cuts : Fin (n+2) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin (n+1) → ℝ) (he : ∀ i,0≤strength i)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι) :
    VectorPath (cuts 0) (cuts (Fin.last n).castSucc) ι :=
  finiteReversePath prior hD hm n (fun i => cuts i.castSucc)
    (by intro i j hij;exact hc hij) (fun i => hd i.castSucc)
    (fun i => strength i.castSucc) (fun i => he i.castSucc) p

theorem finiteReversePath_succ_left {A B : ℝ} (n : ℕ) (cuts : Fin (n+2) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin (n+1) → ℝ) (he : ∀ i,0≤strength i)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι) (v : Icc (cuts 0) (cuts (Fin.last n).castSucc)) :
    finiteReversePath prior hD hm (n+1) cuts hc hd strength he p
      ⟨v,v.2.1,v.2.2.trans (hc (Fin.le_last _))⟩ =
      finiteReversePathInit prior hD hm n cuts hc hd strength he p v := by
  let prePath := finiteReversePathInit prior hD hm n cuts hc hd strength he p
  let ci : Fin (n+2) := (Fin.last n).castSucc
  let di : Fin (n+2) := Fin.last (n+1)
  let hac := hc (Fin.zero_le ci)
  let hcd := hc (Fin.le_last ci)
  let pair := (prePath ⟨cuts ci,hac,le_rfl⟩,vectorCenteredRestriction (hd ci).1 (hd di).2 hcd p.2)
  have hmatch : prePath ⟨cuts ci,hac,le_rfl⟩ =
      reverseSolutionPath prior hD hm (he (Fin.last n)) hcd pair ⟨cuts ci,le_rfl,hcd⟩ :=
    (reverseSolutionPath_initial prior hD hm (he (Fin.last n)) hcd pair).symm
  exact glueForcingPaths_left hac hcd prePath _ hmatch v

theorem finiteReversePath_succ_right {A B : ℝ} (n : ℕ) (cuts : Fin (n+2) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin (n+1) → ℝ) (he : ∀ i,0≤strength i)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι)
    (v : Icc (cuts (Fin.last n).castSucc) (cuts (Fin.last (n+1)))) :
    finiteReversePath prior hD hm (n+1) cuts hc hd strength he p
      ⟨v,(hc (Fin.zero_le _)).trans v.2.1,v.2.2⟩ =
      reverseSolutionPath prior hD hm (he (Fin.last n)) (hc (Fin.le_last _))
        (finiteReversePathInit prior hD hm n cuts hc hd strength he p
          ⟨cuts (Fin.last n).castSucc,hc (Fin.zero_le _),le_rfl⟩,
         vectorCenteredRestriction (hd (Fin.last n).castSucc).1 (hd (Fin.last (n+1))).2
          (hc (Fin.le_last _)) p.2) v :=
  glueForcingPaths_right _ _ _ _ v

section Causal
variable {A B : ℝ} (hAB : A ≤ B)

/-- The centered restriction to `[c,d]` of the global path is determined by its history up to any
time `t ≥ d`. -/
theorem measurable_vectorCenteredRestriction_at {c d : ℝ} (hac : A ≤ c) (hdb : d ≤ B) (hcd : c ≤ d)
    (t : Icc A B) (hdt : d ≤ t.1) :
    Measurable[brownianHistoryFiltration (H := EuclideanSpace ℝ ι) (ι := ι) hAB t]
      (fun ω : EuclideanSpace ℝ ι × VectorPath A B ι =>
        vectorCenteredRestriction hac hdb hcd ω.2) := by
  have h := (measurable_vectorCenteredRestriction (ι := ι) hac hdt hcd).comp
    (measurable_snd.comp (measurable_prefixObservation_at (H := EuclideanSpace ℝ ι) (ι := ι) hAB t))
  have heq : (fun ω : EuclideanSpace ℝ ι × VectorPath A B ι =>
        vectorCenteredRestriction hac hdb hcd ω.2) =
      (vectorCenteredRestriction (ι := ι) hac hdt hcd) ∘ (Prod.snd ∘
        prefixObservation (H := EuclideanSpace ℝ ι) (ι := ι) t) := by
    funext ω
    apply ContinuousMap.ext
    intro s
    rfl
  rw [heq]
  exact h

/-- The state of the finite-switch path at its last cut is determined by the label and the history
of the global driver up to that cut. -/
theorem measurable_finiteReversePath_last_at (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin n → ℝ) (he : ∀ i,0≤strength i) :
    Measurable[brownianHistoryFiltration (H := EuclideanSpace ℝ ι) (ι := ι) hAB
        ⟨cuts (Fin.last n),hd _⟩]
      (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
        finiteReversePath prior hD hm n cuts hc hd strength he p
          ⟨cuts (Fin.last n),hc (Fin.zero_le _),le_rfl⟩) := by
  induction n with
  | zero =>
    exact measurable_label_at (H := EuclideanSpace ℝ ι) (ι := ι) hAB _ id measurable_id
  | succ n ih =>
    let ci : Fin (n+2) := (Fin.last n).castSucc
    let di : Fin (n+2) := Fin.last (n+1)
    have hcd : cuts ci ≤ cuts di := hc (Fin.le_last ci)
    have hstate := ih (fun i => cuts i.castSucc) (by intro i j hij;exact hc hij)
      (fun i => hd i.castSucc) (fun i => strength i.castSucc) (fun i => he i.castSucc)
    have hmono : brownianHistoryFiltration (H := EuclideanSpace ℝ ι) (ι := ι) hAB ⟨cuts ci,hd ci⟩ ≤
        brownianHistoryFiltration (H := EuclideanSpace ℝ ι) (ι := ι) hAB ⟨cuts di,hd di⟩ :=
      (brownianHistoryFiltration (H := EuclideanSpace ℝ ι) (ι := ι) hAB).mono hcd
    have hR := measurable_vectorCenteredRestriction_at (ι := ι) hAB (hd ci).1 (hd di).2 hcd
      ⟨cuts di,hd di⟩ le_rfl
    have heq : (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
        finiteReversePath prior hD hm (n+1) cuts hc hd strength he p
          ⟨cuts (Fin.last (n+1)),hc (Fin.zero_le _),le_rfl⟩) =
        fun p => reverseSolutionPath prior hD hm (he (Fin.last n)) hcd
          (finiteReversePathInit prior hD hm n cuts hc hd strength he p
            ⟨cuts ci,hc (Fin.zero_le _),le_rfl⟩,
           vectorCenteredRestriction (hd ci).1 (hd di).2 hcd p.2) ⟨cuts di,hcd,le_rfl⟩ := by
      funext p
      exact finiteReversePath_succ_right prior hD hm n cuts hc hd strength he p ⟨cuts di,hcd,le_rfl⟩
    rw [heq]
    exact (measurable_reverseSolutionPath_eval prior hD hm (he (Fin.last n)) hcd
      ⟨cuts di,hcd,le_rfl⟩).comp ((hstate.mono hmono le_rfl).prodMk hR)

/-- The state at every cut `cuts k` is determined by the label and the history of the global driver
up to `cuts k`. -/
theorem measurable_finiteReversePath_cut_at (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin n → ℝ) (he : ∀ i,0≤strength i) (k : Fin (n+1)) :
    Measurable[brownianHistoryFiltration (H := EuclideanSpace ℝ ι) (ι := ι) hAB ⟨cuts k,hd k⟩]
      (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
        finiteReversePath prior hD hm n cuts hc hd strength he p
          ⟨cuts k,hc (Fin.zero_le _),hc (Fin.le_last _)⟩) := by
  induction n with
  | zero =>
    have hk : k = Fin.last 0 := Fin.ext (by have := k.2; simp)
    subst hk
    exact measurable_finiteReversePath_last_at prior hD hm hAB 0 cuts hc hd strength he
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ k
    · exact measurable_finiteReversePath_last_at prior hD hm hAB (n+1) cuts hc hd strength he
    · intro j
      have hfun : (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
          finiteReversePath prior hD hm (n+1) cuts hc hd strength he p
            ⟨cuts j.castSucc,hc (Fin.zero_le _),hc (Fin.le_last _)⟩) =
          fun p => finiteReversePathInit prior hD hm n cuts hc hd strength he p
            ⟨cuts j.castSucc,hc (Fin.zero_le _),hc (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))⟩ :=
        funext fun p => finiteReversePath_succ_left prior hD hm n cuts hc hd strength he p
          ⟨cuts j.castSucc,hc (Fin.zero_le _),hc (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))⟩
      rw [hfun]
      exact ih (fun i => cuts i.castSucc) (by intro i j hij;exact hc hij)
        (fun i => hd i.castSucc) (fun i => strength i.castSucc) (fun i => he i.castSucc) j

end Causal

section Marginals
variable {A B : ℝ} (hAB : A ≤ B)

/-- The probability space of the finite-switch path: initial state `q_{c_0}`, independent of the
global Wiener driver. -/
abbrev finiteSwitchLaw (c₀ : ℝ) : Measure (EuclideanSpace ℝ ι × VectorPath A B ι) :=
  (Channel.outputLaw prior c₀).prod (vectorPathLaw hAB ι)

/-- The centered restriction of the global driver to a panel has the Wiener law of the panel. -/
theorem finiteSwitchLaw_map_centeredRestriction (c₀ : ℝ) {c d : ℝ} (hac : A ≤ c) (hdb : d ≤ B)
    (hcd : c ≤ d) :
    (finiteSwitchLaw prior hAB c₀).map
      (fun p => vectorCenteredRestriction (ι := ι) hac hdb hcd p.2) = vectorPathLaw hcd ι := by
  change (finiteSwitchLaw prior hAB c₀).map
    ((vectorCenteredRestriction (ι := ι) hac hdb hcd) ∘ Prod.snd) = _
  rw [← Measure.map_map (measurable_vectorCenteredRestriction hac hdb hcd) measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul,vectorPathLaw_centeredRestriction hac hdb hcd hAB]

/-- The centered restriction to the panel `[c,d]` is a function of the future after `c`. -/
theorem vectorCenteredRestriction_eq_future {c d : ℝ} (hac : A ≤ c) (hdb : d ≤ B) (hcd : c ≤ d)
    (w : VectorPath A B ι) :
    vectorCenteredRestriction (ι := ι) hac hdb hcd w =
      vectorCenteredRestriction (ι := ι) (le_refl c) hdb hcd (vectorFuture hac (hcd.trans hdb) w) := by
  apply ContinuousMap.ext
  intro s
  simp [vectorCenteredRestriction,vectorFuture,forcingRestriction]

/-- **Key independence.** Under the product law, the state at a cut, a function of the label and the
history up to the cut, is independent of the centered restriction of the global driver to any later
panel. -/
theorem indepFun_history_centeredRestriction (c₀ : ℝ) (t : Icc A B) {d : ℝ} (hdb : d ≤ B)
    (htd : t.1 ≤ d) {X : Type*} [MeasurableSpace X]
    (f : EuclideanSpace ℝ ι × VectorPath A B ι → X)
    (hf : Measurable[brownianHistoryFiltration (H := EuclideanSpace ℝ ι) (ι := ι) hAB t] f) :
    IndepFun f (fun p => vectorCenteredRestriction (ι := ι) t.2.1 hdb htd p.2)
      (finiteSwitchLaw prior hAB c₀) := by
  have h := (indepFun_history_measurable_future hAB (Channel.outputLaw prior c₀) t f hf).comp
    measurable_id (measurable_vectorCenteredRestriction (ι := ι) (le_refl t.1) hdb htd)
  have hfun : (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
      vectorCenteredRestriction (ι := ι) t.2.1 hdb htd p.2) =
      (vectorCenteredRestriction (ι := ι) (le_refl t.1) hdb htd) ∘ futureObservation t :=
    funext fun p => vectorCenteredRestriction_eq_future t.2.1 hdb htd p.2
  rw [hfun]
  exact h

/-- **Marginals of the finite-switch reverse path for arbitrarily many switches**
(`lem:reverse-diffusion`, piecewise-constant strength). Started from `q_{c_0}`, independently of the
global Wiener driver on `[A,B]`, the path with strength `strength i` on the `i`-th panel
`[cuts i, cuts (i+1)]`, each panel driven by the centered restriction of the same global driver,
has law `q_u` at every deterministic time `u ∈ [cuts 0, cuts n]`. Cuts may repeat. -/
theorem finiteReversePath_eval_law (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin n → ℝ) (he : ∀ i,0≤strength i)
    (u : Icc (cuts 0) (cuts (Fin.last n))) :
    (finiteSwitchLaw prior hAB (cuts 0)).map
      (fun p => finiteReversePath prior hD hm n cuts hc hd strength he p u) =
      Channel.outputLaw prior u := by
  induction n with
  | zero =>
    have hu : (u : ℝ) = cuts 0 := le_antisymm u.2.2 u.2.1
    have hmeas : Measurable (fun p : EuclideanSpace ℝ ι × VectorPath A B ι => p.1) := measurable_fst
    change (finiteSwitchLaw prior hAB (cuts 0)).map Prod.fst = _
    rw [Measure.map_fst_prod,measure_univ,one_smul,hu]
  | succ n ih =>
    let ci : Fin (n+2) := (Fin.last n).castSucc
    let di : Fin (n+2) := Fin.last (n+1)
    have hac : cuts 0 ≤ cuts ci := hc (Fin.zero_le ci)
    have hcd : cuts ci ≤ cuts di := hc (Fin.le_last ci)
    by_cases hu : (u : ℝ) ≤ cuts ci
    · have hleft := finiteReversePath_succ_left prior hD hm n cuts hc hd strength he
      have hfun : (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
          finiteReversePath prior hD hm (n+1) cuts hc hd strength he p u) =
          fun p => finiteReversePathInit prior hD hm n cuts hc hd strength he p ⟨u,u.2.1,hu⟩ :=
        funext fun p => hleft p ⟨u,u.2.1,hu⟩
      rw [hfun]
      exact ih (fun i => cuts i.castSucc) (by intro i j hij;exact hc hij)
        (fun i => hd i.castSucc) (fun i => strength i.castSucc) (fun i => he i.castSucc)
        ⟨u,u.2.1,hu⟩
    · have hu' : cuts ci ≤ (u : ℝ) := (not_le.mp hu).le
      let state : EuclideanSpace ℝ ι × VectorPath A B ι → EuclideanSpace ℝ ι := fun p =>
        finiteReversePathInit prior hD hm n cuts hc hd strength he p ⟨cuts ci,hac,le_rfl⟩
      let noise : EuclideanSpace ℝ ι × VectorPath A B ι → VectorPath (cuts ci) (cuts di) ι :=
        fun p => vectorCenteredRestriction (hd ci).1 (hd di).2 hcd p.2
      have hstate_meas : Measurable state :=
        (continuous_eval_const _).measurable.comp (measurable_finiteReversePath prior hD hm n _ _ _ _ _)
      have hnoise_meas : Measurable noise :=
        (measurable_vectorCenteredRestriction (hd ci).1 (hd di).2 hcd).comp measurable_snd
      have hindep : IndepFun state noise (finiteSwitchLaw prior hAB (cuts 0)) :=
        indepFun_history_centeredRestriction prior hAB (cuts 0) ⟨cuts ci,hd ci⟩ (hd di).2 hcd _
          (measurable_finiteReversePath_last_at prior hD hm hAB n (fun i => cuts i.castSucc)
            (by intro i j hij;exact hc hij) (fun i => hd i.castSucc)
            (fun i => strength i.castSucc) (fun i => he i.castSucc))
      have hstate_law : (finiteSwitchLaw prior hAB (cuts 0)).map state =
          Channel.outputLaw prior (cuts ci) :=
        ih (fun i => cuts i.castSucc) (by intro i j hij;exact hc hij)
          (fun i => hd i.castSucc) (fun i => strength i.castSucc) (fun i => he i.castSucc)
          ⟨cuts ci,hac,le_rfl⟩
      have hpair := (indepFun_iff_map_prod_eq_prod_map_map hstate_meas.aemeasurable
        hnoise_meas.aemeasurable).1 hindep
      rw [hstate_law,finiteSwitchLaw_map_centeredRestriction prior hAB (cuts 0) (hd ci).1
        (hd di).2 hcd] at hpair
      have hfun : (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
          finiteReversePath prior hD hm (n+1) cuts hc hd strength he p u) =
          (fun q => reverseSolutionPath prior hD hm (he (Fin.last n)) hcd q ⟨u,hu',u.2.2⟩) ∘
            (fun p => (state p,noise p)) :=
        funext fun p => finiteReversePath_succ_right prior hD hm n cuts hc hd strength he p
          ⟨u,hu',u.2.2⟩
      rw [hfun,← Measure.map_map
        (measurable_reverseSolutionPath_eval prior hD hm (he (Fin.last n)) hcd ⟨u,hu',u.2.2⟩)
        (hstate_meas.prodMk hnoise_meas),hpair]
      exact reverseSolutionPath_eval_law prior hD hm (he (Fin.last n)) hcd ⟨u,hu',u.2.2⟩

/-- Abstract form of independence of an adapted sequence of increments: if `X i` is `F j`-measurable
for `i < j` and `X j` is independent of `F j`, then the family `X` is independent. -/
theorem iIndepFun_of_adapted_indep {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {β : Fin n → Type*} [∀ i,MeasurableSpace (β i)]
    (X : ∀ i,Ω → β i) (F : Fin n → MeasurableSpace Ω)
    (hadapt : ∀ i j,i<j → Measurable[F j] (X i))
    (hindep : ∀ j,Indep (F j) (MeasurableSpace.comap (X j) inferInstance) μ) :
    iIndepFun X μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro sets _
    simp
  | insert a s hlt ih =>
    intro sets hsets
    have hna : a∉s := fun h => lt_irrefl _ (hlt a h)
    have hs : MeasurableSet[F a] (⋂ i∈s,X i ⁻¹' sets i) :=
      Finset.measurableSet_biInter s (fun i hi =>
        hadapt i a (hlt i hi) (hsets i (Finset.mem_insert_of_mem hi)))
    have ha : MeasurableSet[MeasurableSpace.comap (X a) inferInstance] (X a ⁻¹' sets a) :=
      ⟨sets a,hsets a (Finset.mem_insert_self _ _),rfl⟩
    rw [Finset.set_biInter_insert,Finset.prod_insert hna,Set.inter_comm,
      (Indep_iff _ _ _).1 (hindep a) _ _ hs ha,
      ih (fun i hi => hsets i (Finset.mem_insert_of_mem hi)),mul_comm]

/-- The noises of the panels are independent, with the product of their Wiener laws: they are the
independent increments of the one global Wiener path. -/
theorem iIndepFun_panelNoise (c₀ : ℝ) (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) :
    iIndepFun (fun (i : Fin n) (p : EuclideanSpace ℝ ι × VectorPath A B ι) =>
      vectorCenteredRestriction (ι := ι) (hd i.castSucc).1 (hd i.succ).2
        (hc (Fin.castSucc_le_succ i)) p.2) (finiteSwitchLaw prior hAB c₀) := by
  have hmono (i j : Fin n) (hij : i<j) : (⟨cuts i.succ,hd i.succ⟩ : Icc A B) ≤
      ⟨cuts j.castSucc,hd j.castSucc⟩ :=
    hc (Fin.succ_le_castSucc_iff.mpr hij)
  refine iIndepFun_of_adapted_indep (fun (i : Fin n) (p : EuclideanSpace ℝ ι × VectorPath A B ι) =>
      vectorCenteredRestriction (ι := ι) (hd i.castSucc).1 (hd i.succ).2
        (hc (Fin.castSucc_le_succ i)) p.2)
    (fun j => brownianHistoryFiltration (H := EuclideanSpace ℝ ι) (ι := ι) hAB
      ⟨cuts j.castSucc,hd j.castSucc⟩) ?_ ?_
  · intro i j hij
    exact (measurable_vectorCenteredRestriction_at (ι := ι) hAB (hd i.castSucc).1 (hd i.succ).2
      (hc (Fin.castSucc_le_succ i)) ⟨cuts i.succ,hd i.succ⟩ le_rfl).mono
        ((brownianHistoryFiltration (H := EuclideanSpace ℝ ι) (ι := ι) hAB).mono (hmono i j hij))
        le_rfl
  · intro j
    refine indep_of_indep_of_le_right
      (indep_history_future hAB (Channel.outputLaw prior c₀) ⟨cuts j.castSucc,hd j.castSucc⟩) ?_
    have hfun : (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
        vectorCenteredRestriction (ι := ι) (hd j.castSucc).1 (hd j.succ).2
          (hc (Fin.castSucc_le_succ j)) p.2) =
        (vectorCenteredRestriction (ι := ι) (le_refl (cuts j.castSucc)) (hd j.succ).2
          (hc (Fin.castSucc_le_succ j))) ∘
          futureObservation (H := EuclideanSpace ℝ ι) (ι := ι) ⟨cuts j.castSucc,hd j.castSucc⟩ :=
      funext fun p => vectorCenteredRestriction_eq_future _ _ _ p.2
    rw [hfun,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_vectorCenteredRestriction _ _ _).comap_le

/-- The finite product law of the panel noises: the joint law of the centered restrictions of the
global driver to the disjoint panels is the product of the Wiener laws of the panels. -/
theorem map_panelNoise_eq_pi (c₀ : ℝ) (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) :
    (finiteSwitchLaw prior hAB c₀).map (fun (p : EuclideanSpace ℝ ι × VectorPath A B ι)
      (i : Fin n) => vectorCenteredRestriction (ι := ι) (hd i.castSucc).1 (hd i.succ).2
        (hc (Fin.castSucc_le_succ i)) p.2) =
      Measure.pi (fun i : Fin n => vectorPathLaw (hc (Fin.castSucc_le_succ i)) ι) := by
  have hmeas : ∀ i : Fin n, Measurable (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
      vectorCenteredRestriction (ι := ι) (hd i.castSucc).1 (hd i.succ).2
        (hc (Fin.castSucc_le_succ i)) p.2) := fun i =>
    (measurable_vectorCenteredRestriction (hd i.castSucc).1 (hd i.succ).2
      (hc (Fin.castSucc_le_succ i))).comp measurable_snd
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)).1
    (iIndepFun_panelNoise prior hAB c₀ n cuts hc hd)]
  congr 1
  funext i
  exact finiteSwitchLaw_map_centeredRestriction prior hAB c₀ (hd i.castSucc).1 (hd i.succ).2
    (hc (Fin.castSucc_le_succ i))

end Marginals

end SqrtDiffusion.Diffusion
