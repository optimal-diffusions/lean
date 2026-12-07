import SqrtDiffusion.Algorithm.NovemberGridSeededRows
import SqrtDiffusion.Algorithm.UniformDyadicSelector

/-! The finite Gaussian probe selector in eq:start-selector and eq:grid-selector
of the revised sampler. The oracle itself is a deterministic measurable function.
No probability bound on the quality of its answers is used in this module. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

open SqrtDiffusion.Algorithm.UniformDyadicSelector

universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A bank of independently drawn standard Gaussian probes. -/
def probeLaw (q : ℕ) : Measure (Fin q → E) :=
  Measure.pi (fun _ => stdGaussian E)

instance {q : ℕ} : IsProbabilityMeasure (probeLaw (ι := ι) q) := by
  unfold probeLaw
  infer_instance

def probe (oracle : ℝ × E → E) (s a : ℝ) (z cache g : E) : E :=
  let b := Real.sqrt (1+a)
  b⁻¹ • oracle (s + Real.log b, b⁻¹ • (z + a • cache + Real.sqrt a • g))

def estimate {q : ℕ} (oracle : ℝ × E → E) (s a : ℝ) (z : E) (g : Fin q → E) : ℝ :=
  let cache := oracle (s,z)
  Real.sqrt ((∑ j : Fin q, ‖probe oracle s a z cache (g j) - cache‖ ^ 2) / ((q : ℝ)*a))

theorem estimate_nonneg {q : ℕ} (oracle : ℝ × E → E) (s a : ℝ) (z : E) (g : Fin q → E) :
    0 ≤ estimate oracle s a z g := Real.sqrt_nonneg _

theorem measurable_estimate {q : ℕ} (oracle : ℝ × E → E) (ho : Measurable oracle)
    (s a : ℝ) : Measurable (fun x : E × (Fin q → E) => estimate oracle s a x.1 x.2) := by
  unfold estimate
  dsimp only
  apply Real.continuous_sqrt.measurable.comp
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j _
  have hc : Measurable (fun x : E × (Fin q → E) => oracle (s,x.1)) :=
    ho.comp (measurable_const.prodMk measurable_fst)
  have hg : Measurable (fun x : E × (Fin q → E) => x.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hp : Measurable (fun x : E × (Fin q → E) => probe oracle s a x.1 (oracle (s,x.1)) (x.2 j)) := by
    unfold probe
    dsimp only
    exact (ho.comp (measurable_const.prodMk
      ((measurable_fst.add (hc.const_smul a)).add (hg.const_smul (Real.sqrt a)) |>.const_smul (Real.sqrt (1+a))⁻¹))).const_smul (Real.sqrt (1+a))⁻¹
  exact ((hp.sub hc).norm).pow_const 2

theorem choose_eq_iff {N J i : ℕ} (hi : i < N) (hf σ F : ℝ) (j : ℕ) :
    chooseLevel J i hi hf σ F = j ↔
      (Allowed N J i j ∧ Pass hf σ F j) ∧
      ∀ k : ℕ, (Allowed N J i k ∧ Pass hf σ F k) → k ≤ j := by
  constructor
  · rintro rfl
    exact ⟨chooseLevel_valid hi hf σ F, fun k hk => le_chooseLevel hi hk.1 hk.2⟩
  · intro h
    exact le_antisymm (h.2 _ (chooseLevel_valid hi hf σ F)) (le_chooseLevel hi h.1.1 h.1.2)

theorem measurable_choice {N J i : ℕ} (hi : i < N) (hf σ : ℝ) :
    Measurable (chooseLevel J i hi hf σ) := by
  apply measurable_to_countable'
  intro j
  have hpass (k : ℕ) : MeasurableSet {F : ℝ | Allowed N J i k ∧ Pass hf σ F k} :=
    (MeasurableSet.const _).inter ((MeasurableSet.const _).union
      (measurableSet_le (measurable_const.mul measurable_id) measurable_const))
  have hset : {F : ℝ | chooseLevel J i hi hf σ F = j} =
      {F : ℝ | Allowed N J i j ∧ Pass hf σ F j} ∩
        ⋂ k : ℕ, ({F : ℝ | Allowed N J i k ∧ Pass hf σ F k}ᶜ ∪ {F : ℝ | k ≤ j}) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
      choose_eq_iff hi]
    exact and_congr_right (fun _ => forall_congr' fun _ => imp_iff_not_or)
  change MeasurableSet {F : ℝ | chooseLevel J i hi hf σ F = j}
  rw [hset]
  exact (hpass j).inter (MeasurableSet.iInter fun k => (hpass k).compl.union (MeasurableSet.const _))

/-- The forced finest-site branch does not evaluate any covariance probes.
On terminal rows we use the dummy level zero, which is never a live visit. -/
def selectAt {N J i q : ℕ} (hi : i < N) (hf σa σh s : ℝ)
    (oracle : ℝ × E → E) (z : E) (g : Fin q → E) : Level J :=
  if capacity J i hi = 0 then 0 else
    let a := σa * step hf (capacity J i hi)
    let F := estimate oracle s a z g
    ⟨chooseLevel J i hi hf σh F, Nat.lt_succ_of_le (chooseLevel_valid hi hf σh F).1.1⟩

theorem selectAt_admissible {N J q : ℕ} {i : Site N} (hi : i.val < N)
    (hf σa σh s : ℝ) (oracle : ℝ × E → E) (z : E) (g : Fin q → E) :
    admissible i (selectAt (J := J) hi hf σa σh s oracle z g) := by
  unfold selectAt
  split
  · exact (allowed_zero (J := J) hi).2
  · exact (chooseLevel_valid hi hf σh _).1.2

theorem measurable_selectAt {N J i q : ℕ} (hi : i < N) (hf σa σh s : ℝ)
    (oracle : ℝ × E → E) (ho : Measurable oracle) :
    Measurable (fun x : E × (Fin q → E) => selectAt (J := J) hi hf σa σh s oracle x.1 x.2) := by
  by_cases hc : capacity J i hi = 0
  · simp only [selectAt, ite_eq_left hc]
    exact measurable_const
  · let a := σa * step hf (capacity J i hi)
    have hv := (measurable_choice (J := J) hi hf σh).comp (measurable_estimate (q := q) oracle ho s a)
    apply measurable_to_countable'
    intro j
    have hs : (fun x : E × (Fin q → E) => selectAt (J := J) hi hf σa σh s oracle x.1 x.2) ⁻¹' {j} =
        (fun x : E × (Fin q → E) => chooseLevel J i hi hf σh (estimate oracle s a x.1 x.2)) ⁻¹' {j.val} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, selectAt, ite_eq_right hc, Fin.ext_iff]
      rfl
    rw [hs]
    exact hv (measurableSet_singleton _)

def select {N J q : ℕ} (siteTime : Site N → ℝ) (hf σa σh : ℝ)
    (oracle : ℝ × E → E) (x : State N E × (Fin q → E)) : Level J :=
  if h : x.1.1.val < N then selectAt h hf σa σh (siteTime x.1.1) oracle x.1.2 x.2 else 0

theorem measurable_select {N J q : ℕ} (siteTime : Site N → ℝ) (hf σa σh : ℝ)
    (oracle : ℝ × E → E) (ho : Measurable oracle) :
    Measurable (select (J := J) (q := q) siteTime hf σa σh oracle) := by
  have hfib (i : Site N) :
      Measurable (fun y : E × (Fin q → E) =>
        select (J := J) siteTime hf σa σh oracle ((i,y.1),y.2)) := by
    by_cases hi : i.val < N
    · simpa only [select, dite_eq_left hi] using measurable_selectAt (J := J) (q := q)
        hi hf σa σh (siteTime i) oracle ho
    · simp only [select, dite_eq_right hi]
      exact measurable_const
  apply measurable_to_countable'
  intro j
  rw [show select (J := J) (q := q) siteTime hf σa σh oracle ⁻¹' {j} =
      ⋃ i : Site N, ({x : State N E × (Fin q → E) | x.1.1 = i} ∩
      {x : State N E × (Fin q → E) |
        select (J := J) siteTime hf σa σh oracle ((i,x.1.2),x.2) = j}) by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    rcases x with ⟨⟨i,z⟩,g⟩
    exact ⟨fun h => ⟨i,rfl,h⟩, fun ⟨_,rfl,h⟩ => h⟩]
  apply MeasurableSet.iUnion
  intro i
  exact ((measurable_fst.comp measurable_fst) (measurableSet_singleton i)).inter
    (((hfib i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (measurableSet_singleton j))

theorem select_admissible {N J q : ℕ} (siteTime : Site N → ℝ) (hf σa σh : ℝ)
    (oracle : ℝ × E → E) (x : State N E) (g : Fin q → E) (hx : x.1.val < N) :
    admissible x.1 (select (J := J) siteTime hf σa σh oracle (x,g)) := by
  simp only [select, dite_eq_left hx]
  exact selectAt_admissible hx _ _ _ _ _ _ _

theorem selectAt_forced {N J i q : ℕ} (hi : i < N) (hf σa σh s : ℝ)
    (oracle : ℝ × E → E) (z : E) (g : Fin q → E) (hc : capacity J i hi = 0) :
    selectAt (J := J) hi hf σa σh s oracle z g = 0 := by
  simp [selectAt, hc]

theorem selectAt_zero_estimate {N J i q : ℕ} (hi : i < N) (hf σa σh s : ℝ)
    (oracle : ℝ × E → E) (z : E) (g : Fin q → E) (hσ : 0 ≤ σh)
    (hzero : estimate oracle s (σa * step hf (capacity J i hi)) z g = 0) :
    (selectAt (J := J) hi hf σa σh s oracle z g).val = capacity J i hi := by
  by_cases hc : capacity J i hi = 0
  · simp [selectAt, hc]
  · simp [selectAt, hc, hzero, chooseLevel_zero_estimate hi hf hσ]

/-- The exact live selector row, with the law of independent normal probes. -/
def selectorKernel {N J : ℕ} (q : ℕ) (siteTime : Site N → ℝ) (hf σa σh : ℝ)
    (oracle : ℝ × E → E) (ho : Measurable oracle) : Kernel (State N E) (Level J) :=
  SinglePath.seededReadout (probeLaw q) (select siteTime hf σa σh oracle)
    (measurable_select siteTime hf σa σh oracle ho)

theorem selectorKernel_inadmissible_null {N J : ℕ} (q : ℕ) (siteTime : Site N → ℝ)
    (hf σa σh : ℝ) (oracle : ℝ × E → E) (ho : Measurable oracle) (x : State N E)
    (hx : x.1.val < N) :
    selectorKernel (J := J) q siteTime hf σa σh oracle ho x {j | ¬ admissible x.1 j} = 0 :=
  SinglePath.seededSelector_inadmissible_null _ _ _ x
    (fun g => select_admissible siteTime hf σa σh oracle x g hx)

theorem selectorKernel_forced {N J : ℕ} (q : ℕ) (siteTime : Site N → ℝ)
    (hf σa σh : ℝ) (oracle : ℝ × E → E) (ho : Measurable oracle) (x : State N E)
    (hx : x.1.val < N) (hc : capacity J x.1.val hx = 0) :
    selectorKernel (J := J) q siteTime hf σa σh oracle ho x = Measure.dirac 0 := by
  rw [selectorKernel, SinglePath.seededReadout_apply]
  have he : (fun w => select (J := J) (q := q) siteTime hf σa σh oracle (x,w)) = fun _ => 0 := by
    funext w
    simp [select, hx, selectAt, hc]
  rw [he, Measure.map_const, measure_univ, one_smul]

/-- The positive-estimate case chooses exactly the largest aligned candidate
below the floored reciprocal cap in the manuscript. -/
theorem selectAt_reciprocal {N J i q : ℕ} (hi : i < N)
    {hf σa σh s : ℝ} (hhf : 0 < hf)
    (oracle : ℝ × E → E) (z : E) (g : Fin q → E)
    (hc : capacity J i hi ≠ 0)
    (hpos : 0 < estimate oracle s (σa * step hf (capacity J i hi)) z g) :
    let F := estimate oracle s (σa * step hf (capacity J i hi)) z g
    let j := (selectAt (J := J) hi hf σa σh s oracle z g).val
    step hf j ≤ max (σh / F) hf ∧
    ∀ k, Allowed N J i k → step hf k ≤ max (σh / F) hf → k ≤ j := by
  dsimp only
  simp only [selectAt, ite_eq_right hc]
  constructor
  · exact (pass_iff_reciprocal hhf hpos _).1 (chooseLevel_valid hi hf σh _).2
  · intro k hk h
    exact le_chooseLevel hi hk ((pass_iff_reciprocal hhf hpos k).2 h)

open SinglePath SqrtDiffusion.Diffusion in
/-- Substitution of the concrete Gaussian probe selector at the exact
uniform clock. This is the terminal law for the exact comparison chain,
not an accuracy assertion about the learned predictor or corrector. -/
theorem analyticPanel_gaussianSelector_terminal
    {V A : Type u} [MeasurableSpace V] [MeasurableSpace A] {N J n : ℕ}
    (q : ℕ) (ν : Measure V) [IsProbabilityMeasure ν]
    (σa σh : ℝ) (oracle : ℝ × E → E) (ho : Measurable oracle)
    (P : (State N E × Level J) × V → A) (hP : Measurable P)
    (pad : Draw J A) (hN : 0 < N) (hn : N ≤ n)
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C eta a δ : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hδ : 0 < δ) (hab : a ≤ -Real.log δ / 2) :
    let b := -Real.log δ / 2
    let S := selectorKernel q (uniformClock (N := N) a b) ((b - a) / N) σa σh oracle ho
    (exactLaw S (seededReadout ν P hP) pad
      (pairRows (analyticPanelGridKernel prior (a := a) (b := b) hC hm heta N))
      (initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)) n).map
      (fun h => Real.sqrt δ • (stateAt n h).2) = gaussianVarianceTarget prior δ := by
  exact analyticPanel_seeded_terminal_gaussianVarianceTarget (probeLaw q) ν
    (select _ _ σa σh oracle) P (measurable_select _ _ σa σh oracle ho) hP pad
    hN hn prior hC hm heta hδ hab

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
