import SqrtDiffusion.Algorithm.NovemberGridAnalyticPanelInput
import Mathlib.Probability.Independence.InfinitePi

/-! The exact factorization of one seeded selector and predictor round.
Each program has its own fresh seed. The cache can be read by both
programs because it is a deterministic measurable function of the
incoming state, not an additional shared random seed. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z W V A : Type u}
  [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace A]

def seededReadout {X : Type*} {Y : Type*} {S : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (F : X × S → Y) (_hF : Measurable F) : Kernel X Y :=
  (Kernel.id ×ₖ Kernel.const X μ).map F

instance seededReadout_isMarkov {X : Type*} {Y : Type*} {S : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (F : X × S → Y) (hF : Measurable F) : IsMarkovKernel (seededReadout μ F hF) := by
  unfold seededReadout
  exact Kernel.IsMarkovKernel.map _ hF

theorem seededReadout_apply {X : Type*} {Y : Type*} {S : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (F : X × S → Y) (hF : Measurable F) (x : X) :
    seededReadout μ F hF x = μ.map (fun w => F (x,w)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hfx : Measurable (fun w : S => F (x,w)) := hF.comp measurable_prodMk_left
  rw [seededReadout, Kernel.map_apply _ hF, lintegral_map hg hF,
    Kernel.lintegral_id_prod (f := fun a => g (F a)) (hg.comp hF), Kernel.const_apply,
    lintegral_map hg hfx]

def seededRound (S : State N Z × W → Level J)
    (P : (State N Z × Level J) × V → A) :
    State N Z × (W × V) → Draw J A :=
  fun q => let j := S (q.1,q.2.1); (j,P ((q.1,j),q.2.2))

theorem measurable_seededRound (S : State N Z × W → Level J)
    (P : (State N Z × Level J) × V → A) (hS : Measurable S) (hP : Measurable P) :
    Measurable (seededRound S P) := by
  have m : Measurable (fun q : State N Z × (W × V) => S (q.1,q.2.1)) := hS.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact m.prodMk (hP.comp ((measurable_fst.prodMk m).prodMk
    (measurable_snd.comp measurable_snd)))

theorem seededRound_joint_row (μ : Measure W) [IsProbabilityMeasure μ]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (S : State N Z × W → Level J) (P : (State N Z × Level J) × V → A)
    (hS : Measurable S) (hP : Measurable P) (x : State N Z) :
    (μ.prod ν).map (fun w => seededRound S P (x,w)) =
      (seededReadout (X := State N Z) (Y := Level J) μ S hS ⊗ₖ
        seededReadout (X := State N Z × Level J) (Y := A) ν P hP) x := by
  apply Measure.ext_of_lintegral
  intro g hg
  have m : Measurable (fun w : W × V => seededRound S P (x,w)) :=
    (measurable_seededRound S P hS hP).comp
    (measurable_prodMk_left (x := x))
  have ms : Measurable (fun w : W => S (x,w)) := hS.comp measurable_prodMk_left
  rw [lintegral_map hg m, lintegral_prod (fun w : W × V => g (seededRound S P (x,w))) (hg.comp m).aemeasurable,
    Kernel.lintegral_compProd _ _ _ hg, seededReadout_apply μ S hS,
    lintegral_map (hg.lintegral_kernel_prod_right'' (η := seededReadout ν P hP) (a := x))
      ms]
  apply lintegral_congr
  intro w
  have g' : Measurable (fun y : A => g (S (x,w),y)) := hg.comp measurable_prodMk_left
  have mp : Measurable (fun v : V => P ((x,S (x,w)),v)) := hP.comp measurable_prodMk_left
  rw [seededReadout_apply ν P hP, lintegral_map g' mp]
  rfl

/-- The selector kernel inherits admissibility from the actual per-seed calculation. -/
theorem seededSelector_inadmissible_null (μ : Measure W) [IsProbabilityMeasure μ]
    (S : State N Z × W → Level J) (hS : Measurable S) (x : State N Z)
    (hs : ∀ w, admissible x.1 (S (x,w))) :
    seededReadout μ S hS x {j | ¬ admissible x.1 j} = 0 := by
  have hm : MeasurableSet {j : Level J | ¬ admissible x.1 j} :=
    (Set.toFinite _).measurableSet
  have hSx : Measurable (fun w : W => S (x,w)) := hS.comp measurable_prodMk_left
  rw [seededReadout_apply μ S hS, Measure.map_apply hSx hm]
  have he : (fun w : W => S (x,w)) ⁻¹' {j | ¬ admissible x.1 j} = ∅ := by
    ext w
    simp [hs]
  rw [he, measure_empty]

/-- Deterministic freshness for the actual infinite independent tape. -/
theorem freshCuts_infinitePi {Q : Type*} [MeasurableSpace Q]
    (τ : Measure Q) [IsProbabilityMeasure τ] :
    FreshCuts (Measure.infinitePi (fun _ : ℕ => τ)) τ := by
  intro i
  let L := Finset.range i
  let R : Finset ℕ := {i}
  have hd : Disjoint L R := by simp [L, R]
  have hi : i ∈ R := by simp [R]
  have hh : iIndepFun (fun j (f : ℕ → Q) => f j)
      (Measure.infinitePi (fun _ : ℕ => τ)) :=
    iIndepFun_infinitePi (X := fun _ q => q) (fun _ => measurable_id)
  have h := hh.indepFun_finset L R hd (fun j => measurable_pi_apply j)
  let left : (L → Q) → Fin i → Q :=
    fun f j => f ⟨j.val, Finset.mem_range.mpr j.isLt⟩
  have hl : Measurable left :=
    Measurable.of_eval (fun j => measurable_pi_apply (⟨j.val,Finset.mem_range.mpr j.isLt⟩ : L))
  have hr : Measurable (fun f : R → Q => f ⟨i,hi⟩) := measurable_pi_apply _
  have hab : IndepFun (tapePrefix (Ξ := Q) i) (fun f : ℕ → Q => f i)
      (Measure.infinitePi (fun _ : ℕ => τ)) := h.comp hl hr
  rw [hab.map_prod_eq_prod_map_map (measurable_tapePrefix i).aemeasurable
    (measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval]

open SqrtDiffusion.Diffusion in
/-- Specialization with independent selector and predictor seeds:
no separate measurable round or one-round distribution premise remains. -/
theorem analyticPanel_seeded_terminal_gaussianVarianceTarget
    {ι : Type u} [Fintype ι] {N J n : ℕ}
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : Measure V) [IsProbabilityMeasure ν]
    (S : State N (EuclideanSpace ℝ ι) × W → Level J)
    (P : (State N (EuclideanSpace ℝ ι) × Level J) × V → A)
    (hS : Measurable S) (hP : Measurable P) (pad : Draw J A)
    (hN : 0 < N) (hn : N ≤ n)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {C eta a δ : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hδ : 0 < δ) (hab : a ≤ -Real.log δ / 2) :
    (exactLaw (seededReadout μ S hS) (seededReadout ν P hP) pad
      (pairRows (analyticPanelGridKernel prior (a := a) (b := -Real.log δ / 2)
        hC hm heta N))
      (initialMarginal (analyticPanelGridLaw prior hC hm heta hab N)) n).map
      (fun h => Real.sqrt δ • (stateAt n h).2) = gaussianVarianceTarget prior δ := by
  exact analyticPanel_exact_terminal_gaussianVarianceTarget (seededRound S P) pad
    (Measure.infinitePi (fun _ : ℕ => μ.prod ν)) (μ.prod ν)
    (seededReadout μ S hS) (seededReadout ν P hP)
    (measurable_seededRound S P hS hP) (freshCuts_infinitePi (μ.prod ν))
    (fun x _ => seededRound_joint_row μ ν S P hS hP x)
    hN hn prior hC hm heta hδ hab

end SqrtDiffusion.NovemberGridPadding.SinglePath
