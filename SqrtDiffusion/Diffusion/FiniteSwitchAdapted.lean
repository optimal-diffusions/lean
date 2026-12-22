import SqrtDiffusion.Diffusion.FiniteSwitchLaw
import SqrtDiffusion.Diffusion.ReverseAdapted
import SqrtDiffusion.Diffusion.FilteredBrownianPath

/-! The finite-switch construction is adapted to the original global Brownian
history, enlarged only by its independent initial label. The Brownian assertions
retain that filtration, including when the source window starts after the
global driver's initial time. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set MeasureTheory ProbabilityTheory Brownian
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {A B c d : ℝ}

/-- The original global driver is Brownian for its genuine label-enlarged
full-prefix filtration, not just a path with Wiener marginal law. -/
theorem isFilteredBrownianPath_original (hAB : A ≤ B) (mu : Measure H)
    [IsProbabilityMeasure mu] :
    IsFilteredBrownianPath hAB (brownianHistoryFiltration (H := H) hAB)
      (mu.prod (vectorPathLaw hAB ι)) (Prod.snd : H × VectorPath A B ι → VectorPath A B ι) := by
  refine ⟨inferInstance, measurable_snd, stronglyAdapted_brownianValue hAB, ?_, ?_⟩
  · exact Measure.quasiMeasurePreserving_snd.ae (vectorPathLaw_initial (ι := ι) hAB)
  · intro t E hE
    change ((mu.prod (vectorPathLaw hAB ι)).restrict E).map (futureObservation t) =
      (mu.prod (vectorPathLaw hAB ι)) E • vectorPathLaw t.2.2 ι
    apply Measure.ext
    intro C hC
    rw [Measure.map_apply (measurable_futureObservation t) hC,
      Measure.restrict_apply ((measurable_futureObservation t) hC), Measure.smul_apply]
    simpa only [smul_eq_mul, Set.inter_comm] using brownianHistory_freshness hAB mu t hE hC

/-- The source-window filtration is the unchanged original global past,
indexed by times of the smaller closed interval. -/
def restrictedBrownianHistoryFiltration (hAB : A ≤ B) (hAc : A ≤ c) (hdB : d ≤ B)
    (_hcd : c ≤ d) : Filtration (Icc c d)
      (inferInstance : MeasurableSpace (H × VectorPath A B ι)) where
  seq t := brownianHistoryFiltration hAB ⟨t,hAc.trans t.2.1,t.2.2.trans hdB⟩
  mono' _ _ hst := (brownianHistoryFiltration hAB).mono hst
  le' _t := (brownianHistoryFiltration hAB).le _

/-- A centered restriction of the same original driver is Brownian relative
to the original global past at source times. In particular, no pre-source
information is removed from the filtration. -/
theorem isFilteredBrownianPath_original_centeredRestriction (hAB : A ≤ B)
    (hAc : A ≤ c) (hdB : d ≤ B) (hcd : c ≤ d) (mu : Measure H) [IsProbabilityMeasure mu] :
    IsFilteredBrownianPath hcd (restrictedBrownianHistoryFiltration (H := H) hAB hAc hdB hcd)
      (mu.prod (vectorPathLaw hAB ι))
      (fun p => vectorCenteredRestriction hAc hdB hcd p.2) := by
  refine ⟨inferInstance, (measurable_vectorCenteredRestriction hAc hdB hcd).comp measurable_snd,
    ?_, Filter.Eventually.of_forall (fun _ => ?_), ?_⟩
  · intro t
    have ht : Measurable[brownianHistoryFiltration (H := H) hAB
        ⟨t,hAc.trans t.2.1,t.2.2.trans hdB⟩]
        (fun p : H × VectorPath A B ι => vectorCenteredRestriction hAc hdB hcd p.2 t) := by
      exact (measurable_brownianValue_at hAB le_rfl).sub
        (measurable_brownianValue_at hAB (s := ⟨c,hAc,hcd.trans hdB⟩) t.2.1)
    exact ht.stronglyMeasurable
  · simp [vectorCenteredRestriction]
  · intro t E hE
    let t' : Icc A B := ⟨t,hAc.trans t.2.1,t.2.2.trans hdB⟩
    let R : VectorPath t.val B ι → VectorPath t.val d ι := vectorPast hdB
    have hR : Measurable R := measurable_vectorPast hdB
    have heq : (fun p : H × VectorPath A B ι =>
        vectorFuture t.2.1 t.2.2 (vectorCenteredRestriction hAc hdB hcd p.2)) =
        R ∘ futureObservation t' := by
      funext p
      apply ContinuousMap.ext
      intro u
      simp [R,vectorPast,vectorFuture,vectorCenteredRestriction,forcingRestriction,futureObservation,t']
    have hf := (isFilteredBrownianPath_original (ι := ι) hAB mu).future t' E hE
    change ((mu.prod (vectorPathLaw hAB ι)).restrict E).map (futureObservation t') =
      (mu.prod (vectorPathLaw hAB ι)) E • vectorPathLaw t'.2.2 ι at hf
    rw [heq, ← Measure.map_map hR (measurable_futureObservation t'), hf,
      Measure.map_smul _ hR.aemeasurable]
    congr 1
    exact vectorPathLaw_prefix hdB t.2.2

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)

/-- Every time value, including interior panel times, depends only on the
original initial label and the original Brownian history through that time. -/
theorem measurable_finiteReversePath_at (hAB : A ≤ B) (n : ℕ)
    (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts) (hd : ∀ i,cuts i∈Icc A B)
    (strength : Fin n → ℝ) (he : ∀ i,0≤strength i)
    (u : Icc (cuts 0) (cuts (Fin.last n))) :
    Measurable[brownianHistoryFiltration (H := EuclideanSpace ℝ ι) hAB
        ⟨u,(hd 0).1.trans u.2.1,u.2.2.trans (hd (Fin.last n)).2⟩]
      (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
        finiteReversePath prior hD hm n cuts hc hd strength he p u) := by
  induction n with
  | zero =>
    exact measurable_label_at hAB _ id measurable_id
  | succ n ih =>
    let ci : Fin (n+2) := (Fin.last n).castSucc
    let di : Fin (n+2) := Fin.last (n+1)
    have hac : cuts 0 ≤ cuts ci := hc (Fin.zero_le ci)
    have hcd : cuts ci ≤ cuts di := hc (Fin.le_last ci)
    by_cases hu : (u : ℝ) ≤ cuts ci
    · have hfun : (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
          finiteReversePath prior hD hm (n+1) cuts hc hd strength he p u) =
          fun p => finiteReversePathInit prior hD hm n cuts hc hd strength he p ⟨u,u.2.1,hu⟩ :=
        funext fun p => finiteReversePath_succ_left prior hD hm n cuts hc hd strength he p
          ⟨u,u.2.1,hu⟩
      rw [hfun]
      exact ih (fun i => cuts i.castSucc) (by intro i j hij;exact hc hij)
        (fun i => hd i.castSucc) (fun i => strength i.castSucc) (fun i => he i.castSucc)
        ⟨u,u.2.1,hu⟩
    · have hcu : cuts ci ≤ (u : ℝ) := (not_le.mp hu).le
      let t : Icc A B := ⟨u,(hd 0).1.trans u.2.1,u.2.2.trans (hd di).2⟩
      have hstate := measurable_finiteReversePath_last_at prior hD hm hAB n
        (fun i => cuts i.castSucc) (by intro i j hij;exact hc hij) (fun i => hd i.castSucc)
        (fun i => strength i.castSucc) (fun i => he i.castSucc)
      have hstate' := hstate.mono
        ((brownianHistoryFiltration (H := EuclideanSpace ℝ ι) hAB).mono
          (show (⟨cuts ci,hd ci⟩ : Icc A B) ≤ t from hcu)) le_rfl
      have hnoise := measurable_vectorCenteredRestriction_at (ι := ι) hAB (hd ci).1
        t.2.2 hcu t le_rfl
      have hfun : (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
          finiteReversePath prior hD hm (n+1) cuts hc hd strength he p u) =
          fun p => reverseSolutionPath prior hD hm (he (Fin.last n)) hcu
            (finiteReversePathInit prior hD hm n cuts hc hd strength he p
              ⟨cuts ci,hac,le_rfl⟩,
             vectorCenteredRestriction (hd ci).1 t.2.2 hcu p.2) ⟨u,hcu,le_rfl⟩ := by
        funext p
        rw [finiteReversePath_succ_right prior hD hm n cuts hc hd strength he p
          ⟨u,hcu,u.2.2⟩]
        rw [reverseSolutionPath_cut_value prior hD hm (he (Fin.last n)) hcu u.2.2]
        congr 1
      exact hfun ▸ (measurable_reverseSolutionPath_eval prior hD hm (he (Fin.last n)) hcu
        ⟨u,hcu,le_rfl⟩).comp (hstate'.prodMk hnoise)

end SqrtDiffusion.Diffusion
