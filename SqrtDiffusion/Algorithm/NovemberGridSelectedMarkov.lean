import SqrtDiffusion.Algorithm.NovemberGridSinglePath

/-! The finite-dispatch Markov argument: split by the pair (current grid
site, freshly selected next site), on which the recorded data factor
through the current cut. The assumed Markov identity is only at fixed
deterministic grid times, not at any adaptive visit. -/

open MeasureTheory ProbabilityTheory Finset Preorder Set
open scoped ENNReal Function
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z A Ξ : Type u} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

def clampPath (t : Site N) (x : Path N Z) : Path N Z :=
  fun s => if s ≤ t then x s else x t

omit [MeasurableSpace Z] in
@[simp] theorem clampPath_eq (t s : Site N) (x : Path N Z) (h : s ≤ t) :
    clampPath t x s = x s := by simp [clampPath, h]

theorem measurable_clampPath (t : Site N) : Measurable (clampPath (Z := Z) t) := by
  apply Measurable.of_eval
  intro s
  by_cases h : s ≤ t
  · simpa [clampPath, h] using (measurable_pi_apply s : Measurable (fun x : Path N Z => x s))
  · simpa [clampPath, h] using (measurable_pi_apply t : Measurable (fun x : Path N Z => x t))

/-- Deterministic Markov readout identity on an already supplied single grid
path. Clamping only packages its measurable prefix in the original type. -/
def DeterministicMarkov (P : Measure (Path N Z))
    (K : Site N × Site N → Kernel Z Z) : Prop :=
  ∀ a b : Site N, a ≤ b → ∀ F : Path N Z × Z → ℝ≥0∞, Measurable F →
    (∫⁻ x, F (clampPath a x,x b) ∂P) =
      ∫⁻ x, ∫⁻ z, F (clampPath a x,z) ∂K (a,b) (x a) ∂P

variable (D : State N Z × Ξ → Draw J A) (pad : Draw J A)

abbrev Observed (N J : ℕ) (Z A : Type u) (i : ℕ) :=
  History N J Z A i × Draw J A

def observed (v : Sample N Z Ξ) (i : ℕ) : Observed N J Z A i :=
  (recorded D pad v i,drawAt D pad v i (siteRun D pad v i))

theorem measurable_observed (hD : Measurable D) (i : ℕ) :
    Measurable (fun v : Sample N Z Ξ => observed D pad v i) :=
  (measurable_recorded D pad hD i).prodMk
    ((measurable_drawAt D pad hD i).comp
      (measurable_id.prodMk (measurable_siteRun D pad hD i)))

def sitePair (v : Sample N Z Ξ) (i : ℕ) : Site N × Site N :=
  (siteRun D pad v i,siteRun D pad v (i+1))

theorem measurable_sitePair (hD : Measurable D) (i : ℕ) : Measurable (fun v : Sample N Z Ξ => sitePair D pad v i) :=
  (measurable_siteRun D pad hD i).prodMk (measurable_siteRun D pad hD (i+1))

omit [MeasurableSpace Ξ] in
private theorem observed_causal (x y : Path N Z) (ξ : ℕ → Ξ) (a : Site N)
    (hxy : ∀ s ≤ a,x s = y s) (i : ℕ) (hx : siteRun D pad (x,ξ) i ≤ a) :
    observed D pad (x,ξ) i = observed D pad (y,ξ) i := by
  apply Prod.ext (recorded_causal D pad x y ξ a hxy i hx)
  have h := siteRun_causal D pad x y ξ a hxy i hx
  have hv := hxy _ hx
  change drawAt D pad (x,ξ) i (siteRun D pad (x,ξ) i) =
    drawAt D pad (y,ξ) i (siteRun D pad (y,ξ) i)
  rw [← h]
  simp [drawAt, readState, hv]

omit [MeasurableSpace Ξ] in
private theorem sitePair_causal (x y : Path N Z) (ξ : ℕ → Ξ) (a : Site N)
    (hxy : ∀ s ≤ a,x s = y s) (i : ℕ) (hx : siteRun D pad (x,ξ) i ≤ a) :
    sitePair D pad (x,ξ) i = sitePair D pad (y,ξ) i := by
  have h := siteRun_causal D pad x y ξ a hxy i hx
  have ho := congrArg Prod.snd (observed_causal D pad x y ξ a hxy i hx)
  apply Prod.ext h
  change nextSite (siteRun D pad (x,ξ) i) (observed D pad (x,ξ) i).2.1 =
    nextSite (siteRun D pad (y,ξ) i) (observed D pad (y,ξ) i).2.1
  rw [h, ho]

omit [MeasurableSpace Ξ] in
private theorem sitePair_clamp_iff (x : Path N Z) (ξ : ℕ → Ξ)
    (ab : Site N × Site N) (i : ℕ) :
    sitePair D pad (clampPath ab.1 x,ξ) i = ab ↔ sitePair D pad (x,ξ) i = ab := by
  constructor
  · intro e
    have h : siteRun D pad (clampPath ab.1 x,ξ) i ≤ ab.1 :=
      le_of_eq (congrArg Prod.fst e)
    have hc := sitePair_causal D pad (clampPath ab.1 x) x ξ ab.1
      (fun s hs => clampPath_eq _ _ _ hs) i h
    exact hc.symm.trans e
  · intro e
    have h : siteRun D pad (x,ξ) i ≤ ab.1 := le_of_eq (congrArg Prod.fst e)
    have hc := sitePair_causal D pad x (clampPath ab.1 x) ξ ab.1
      (fun s hs => (clampPath_eq _ _ _ hs).symm) i h
    exact hc.symm.trans e

variable (hD : Measurable D) (P : Measure (Path N Z)) (K : Site N × Site N → Kernel Z Z)

include hD in
/-- A fresh draw selects the read time without anticipation of the endpoint. -/
theorem selected_lintegral_fixed_tape (hK : DeterministicMarkov P K)
    (ξ : ℕ → Ξ) (i : ℕ) (U : Observed N J Z A i × Z → ℝ≥0∞) (hU : Measurable U) :
    (∫⁻ x, U (observed D pad (x,ξ) i,x (siteRun D pad (x,ξ) (i+1))) ∂P) =
      ∫⁻ x, ∫⁻ z, U (observed D pad (x,ξ) i,z)
        ∂K (sitePair D pad (x,ξ) i) (current D pad (x,ξ) i).2 ∂P := by
  let S : Path N Z → Site N × Site N := fun x => sitePair D pad (x,ξ) i
  have hS : Measurable S := (measurable_sitePair D pad hD i).comp
    (measurable_id.prodMk measurable_const)
  let E : Site N × Site N → Set (Path N Z) := fun ab => S ⁻¹' {ab}
  have hEm (ab) : MeasurableSet (E ab) := (MeasurableSet.singleton ab).preimage hS
  have hDsj : Pairwise (Disjoint on E) := by
    intro a b hab
    apply Set.disjoint_left.2
    intro x ha hb
    exact hab (ha.symm.trans hb)
  have hUnion : ⋃ ab,E ab = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact mem_iUnion.2 ⟨S x,rfl⟩
  let φ : Path N Z → ℝ≥0∞ := fun x =>
    U (observed D pad (x,ξ) i,x (siteRun D pad (x,ξ) (i+1)))
  let ψ : Path N Z → ℝ≥0∞ := fun x =>
    ∫⁻ z,U (observed D pad (x,ξ) i,z) ∂K (S x) (current D pad (x,ξ) i).2
  have hbranch (ab : Site N × Site N) : (∫⁻ x in E ab,φ x ∂P) = ∫⁻ x in E ab,ψ x ∂P := by
    by_cases hab : ab.1 ≤ ab.2
    · let F : Path N Z × Z → ℝ≥0∞ := (Prod.fst ⁻¹' E ab).indicator
        (fun p => U (observed D pad (p.1,ξ) i,p.2))
      have hF : Measurable F :=
        (hU.comp (((measurable_observed D pad hD i).comp
          (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)).indicator
            ((hEm ab).preimage measurable_fst)
      have hObs (x : Path N Z) (hx : x ∈ E ab) :
          observed D pad (clampPath ab.1 x,ξ) i = observed D pad (x,ξ) i := by
        have e : S x = ab := hx
        exact (observed_causal D pad x (clampPath ab.1 x) ξ ab.1
          (fun s hs => (clampPath_eq _ _ _ hs).symm) i (le_of_eq (congrArg Prod.fst e))).symm
      have hL : (∫⁻ x,F (clampPath ab.1 x,x ab.2) ∂P) = ∫⁻ x in E ab,φ x ∂P := by
        rw [← lintegral_indicator (hEm ab)]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ E ab
        · have e : S x = ab := hx
          have hd : siteRun D pad (x,ξ) (i+1) = ab.2 := congrArg Prod.snd e
          have he : clampPath ab.1 x ∈ E ab := (sitePair_clamp_iff D pad x ξ ab i).2 e
          simp only [F, Set.indicator_of_mem (show (clampPath ab.1 x,x ab.2) ∈
            Prod.fst ⁻¹' E ab from he), Set.indicator_of_mem hx, hObs x hx, φ, hd]
        · have he : clampPath ab.1 x ∉ E ab := fun e =>
            hx ((sitePair_clamp_iff D pad x ξ ab i).1 e)
          simp only [F, Set.indicator_of_notMem (show (clampPath ab.1 x,x ab.2) ∉
            Prod.fst ⁻¹' E ab from he), Set.indicator_of_notMem hx]
      have hR : (∫⁻ x, ∫⁻ z,F (clampPath ab.1 x,z) ∂K ab (x ab.1) ∂P) =
          ∫⁻ x in E ab,ψ x ∂P := by
        rw [← lintegral_indicator (hEm ab)]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ E ab
        · have e : S x = ab := hx
          have hs : siteRun D pad (x,ξ) i = ab.1 := congrArg Prod.fst e
          have he : clampPath ab.1 x ∈ E ab := (sitePair_clamp_iff D pad x ξ ab i).2 e
          simp only [F, Set.indicator_of_mem hx, ψ, e, current, readState, hs]
          exact lintegral_congr fun z => by
            simp only [Set.indicator_of_mem (show (clampPath ab.1 x,z) ∈ Prod.fst ⁻¹' E ab
              from he), hObs x hx]
        · have he : clampPath ab.1 x ∉ E ab := fun e =>
            hx ((sitePair_clamp_iff D pad x ξ ab i).1 e)
          rw [Set.indicator_of_notMem hx]
          have hz (z : Z) : F (clampPath ab.1 x,z) = 0 :=
            Set.indicator_of_notMem (show (clampPath ab.1 x,z) ∉ Prod.fst ⁻¹' E ab from he) _
          simp only [hz, lintegral_zero]
      exact hL.symm.trans ((hK ab.1 ab.2 hab F hF).trans hR)
    · have he : E ab = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro x hx
        have e : S x = ab := hx
        have hm : (S x).1 ≤ (S x).2 := siteRun_mono D pad (x,ξ) (Nat.le_succ i)
        exact hab (e ▸ hm)
      simp [he]
  change (∫⁻ x,φ x ∂P) = ∫⁻ x,ψ x ∂P
  calc
    _ = ∫⁻ x in ⋃ ab,E ab,φ x ∂P := by rw [hUnion, Measure.restrict_univ]
    _ = ∑' ab,∫⁻ x in E ab,φ x ∂P := lintegral_iUnion hEm hDsj _
    _ = ∑' ab,∫⁻ x in E ab,ψ x ∂P := tsum_congr hbranch
    _ = ∫⁻ x in ⋃ ab,E ab,ψ x ∂P := (lintegral_iUnion hEm hDsj _).symm
    _ = _ := by rw [hUnion, Measure.restrict_univ]

end SqrtDiffusion.NovemberGridPadding.SinglePath
