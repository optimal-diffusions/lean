import SqrtDiffusion.Algorithm.V3SingleDiffusionInterface
import SqrtDiffusion.Diffusion.ReverseTransitionComposition
import SqrtDiffusion.Diffusion.BrownianHistoryIndependence
import SqrtDiffusion.Diffusion.ReverseAdapted
import SqrtDiffusion.Diffusion.BrownianVectorRestriction

/-! # Single-strength region Markov lemma (SRM)

Slice S0 of the package P-C (`lem:comparison-exact`, clause (a)).  On one panel `[a, b]` of the constructed reverse
solution path with strength `eta` and initial value `x ω.1` (a measurable function of the initial label), the process
`Z_u(ω) = reverseSolutionPath (x ω.1, ω.2) u` is Markov with respect to the label-enlarged Brownian history
filtration, with transition kernel `reverseTransitionKernel`, in the joint (history-dependent test function) form.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3Sampler

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta) (hab : a ≤ b)

/-- The process of one panel on all of `ℝ`, with time clamped to `[a, b]`. -/
def panelProc (x : H → EuclideanSpace ℝ ι) (u : ℝ) (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι :=
  reverseSolutionPath prior hD hm heta hab (x ω.1, ω.2) (projIcc a b hab u)

omit [MeasurableSpace H] in
theorem panelProc_of_mem (x : H → EuclideanSpace ℝ ι) {u : ℝ} (hu : u ∈ Icc a b)
    (ω : H × VectorPath a b ι) :
    panelProc prior hD hm heta hab x u ω = reverseSolutionPath prior hD hm heta hab (x ω.1, ω.2) ⟨u, hu⟩ := by
  simp only [panelProc, projIcc_of_mem hab hu]

/-- Joint measurability of the clamped panel process. -/
theorem measurable_panelProc (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    Measurable (fun p : ℝ × (H × VectorPath a b ι) => panelProc prior hD hm heta hab x p.1 p.2) := by
  have hp : Measurable (fun ω : H × VectorPath a b ι =>
      reverseSolutionPath prior hD hm heta hab (x ω.1, ω.2)) :=
    (measurable_reverseSolutionPath prior hD hm heta hab).comp ((hx.comp measurable_fst).prodMk measurable_snd)
  have hc : Continuous (fun q : (VectorPath a b ι) × ℝ => q.1 (projIcc a b hab q.2)) :=
    continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h := hab)).comp continuous_snd))
  exact hc.measurable.comp ((hp.comp measurable_snd).prodMk measurable_fst)

/-- The clamped transition kernel of the fixed-strength panel started at `τ`:  `(s, z) ↦ law(Z_s | Z_τ = z)`,
for the panel `[τ, b]`. -/
def panelTr (τ : ℝ) (hτb : τ ≤ b) : Kernel (ℝ × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (Kernel.prod Kernel.id (Kernel.const _ (vectorPathLaw hτb ι))).map
    (fun p : (ℝ × EuclideanSpace ℝ ι) × VectorPath τ b ι =>
      reverseSolutionPath prior hD hm heta hτb (p.1.2, p.2) (projIcc τ b hτb p.1.1))

omit [MeasurableSpace H] in
/-- **Restart identity**: the panel process at `s ≥ τ` is the solution on `[τ, b]` started at `Z_τ` and driven by the
Brownian future after `τ`. -/
theorem panelProc_restart (x : H → EuclideanSpace ℝ ι) {τ s : ℝ} (hτ : a ≤ τ) (hτs : τ ≤ s) (hsb : s ≤ b)
    (ω : H × VectorPath a b ι) :
    panelProc prior hD hm heta hab x s ω =
      reverseSolutionPath prior hD hm heta (hτs.trans hsb)
        (panelProc prior hD hm heta hab x τ ω, vectorFuture hτ (hτs.trans hsb) ω.2) ⟨s, hτs, hsb⟩ := by
  have hsm : s ∈ Icc a b := ⟨hτ.trans hτs, hsb⟩
  have hτm : τ ∈ Icc a b := ⟨hτ, hτs.trans hsb⟩
  rw [panelProc_of_mem prior hD hm heta hab x hsm, panelProc_of_mem prior hD hm heta hab x hτm]
  have h := congrArg (fun z : VectorPath τ b ι => z ⟨s, hτs, hsb⟩)
    (reverseSolutionPath_future prior hD hm heta hτ (hτs.trans hsb) (x ω.1) ω.2)
  simp only [forcingRestriction_apply] at h
  rw [h, reverseSolutionPath_cut_value prior hD hm heta hτ (hτs.trans hsb)]

/-- The transition kernel of the panel `[τ, s]` is the law of the `s`-value of the solution on `[τ, b]`. -/
theorem map_future_value (z : EuclideanSpace ℝ ι) {τ s : ℝ} (hτs : τ ≤ s) (hsb : s ≤ b) :
    (vectorPathLaw (hτs.trans hsb) ι).map
        (fun v => reverseSolutionPath prior hD hm heta (hτs.trans hsb) (z, v) ⟨s, hτs, hsb⟩) =
      reverseTransitionKernel prior hD hm heta hτs z := by
  have hz : Measurable (fun w : VectorPath τ s ι => reverseSolutionPath prior hD hm heta hτs (z, w) ⟨s, hτs, le_rfl⟩) := by
    simpa only [Function.comp_def] using
      (measurable_reverseSolutionPath_eval prior hD hm heta hτs ⟨s, hτs, le_rfl⟩).comp measurable_prodMk_left
  rw [reverseTransitionKernel_apply, ← vectorPathLaw_prefix (ι := ι) hsb hτs,
    Measure.map_map hz (measurable_forcingRestriction le_rfl hsb)]
  congr 1
  funext v
  exact reverseSolutionPath_cut_value prior hD hm heta hτs hsb z v

/-- **SRM** (single-strength region Markov lemma), joint form: for `a ≤ τ ≤ s ≤ b`, every `F_τ`-measurable
`Y` (for the label-enlarged Brownian history filtration) and measurable `Γ`,
`E Γ(Y, Z_s) = E ∫ Γ(Y, w) reverseTransitionKernel_{[τ,s]}(Z_τ, dw)`. -/
theorem panel_markov (μ : Measure H) [IsProbabilityMeasure μ] (x : H → EuclideanSpace ℝ ι) (hx : Measurable x)
    {τ s : ℝ} (hτ : a ≤ τ) (hτs : τ ≤ s) (hsb : s ≤ b)
    {Y' : Type*} [MeasurableSpace Y'] (Y : H × VectorPath a b ι → Y')
    (hY : Measurable[brownianHistoryFiltration hab ⟨τ, hτ, hτs.trans hsb⟩] Y)
    (Γ : Y' × EuclideanSpace ℝ ι → ℝ≥0∞) (hΓ : Measurable Γ) :
    ∫⁻ ω, Γ (Y ω, panelProc prior hD hm heta hab x s ω) ∂μ.prod (vectorPathLaw hab ι) =
      ∫⁻ ω, ∫⁻ w, Γ (Y ω, w) ∂reverseTransitionKernel prior hD hm heta hτs
          (panelProc prior hD hm heta hab x τ ω) ∂μ.prod (vectorPathLaw hab ι) := by
  have hτb : τ ≤ b := hτs.trans hsb
  let t : Icc a b := ⟨τ, hτ, hτb⟩
  let P := μ.prod (vectorPathLaw hab ι)
  let Zτ : H × VectorPath a b ι → EuclideanSpace ℝ ι := panelProc prior hD hm heta hab x τ
  let F : H × VectorPath a b ι → VectorPath τ b ι := futureObservation t
  have hZτ : Measurable[brownianHistoryFiltration hab t] Zτ := by
    have e : Zτ = reverseHistoryValue prior hD hm heta hab x t :=
      funext (fun ω => panelProc_of_mem prior hD hm heta hab x ⟨hτ, hτb⟩ ω)
    rw [e]
    exact adapted_reverseHistoryValue prior hD hm heta hab x hx t
  have hF : Measurable F := measurable_futureObservation t
  have hA : Measurable[brownianHistoryFiltration hab t] (fun ω => (Y ω, Zτ ω)) := hY.prodMk hZτ
  have hind : IndepFun (fun ω => (Y ω, Zτ ω)) F P :=
    indepFun_history_measurable_future hab μ t _ hA
  have hAm : Measurable (fun ω => (Y ω, Zτ ω)) := hA.mono ((brownianHistoryFiltration hab).le t) le_rfl
  let Ψ : EuclideanSpace ℝ ι × VectorPath τ b ι → EuclideanSpace ℝ ι :=
    fun p => reverseSolutionPath prior hD hm heta hτb p ⟨s, hτs, hsb⟩
  have hΨ : Measurable Ψ := measurable_reverseSolutionPath_eval prior hD hm heta hτb ⟨s, hτs, hsb⟩
  let f : (Y' × EuclideanSpace ℝ ι) × VectorPath τ b ι → ℝ≥0∞ := fun p => Γ (p.1.1, Ψ (p.1.2, p.2))
  have hf : Measurable f := hΓ.comp ((measurable_fst.comp measurable_fst).prodMk
    (hΨ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hLHS : ∀ ω, Γ (Y ω, panelProc prior hD hm heta hab x s ω) = f ((Y ω, Zτ ω), F ω) := by
    intro ω
    simp only [f, Ψ]
    rw [panelProc_restart prior hD hm heta hab x hτ hτs hsb ω]
    rfl
  rw [lintegral_congr hLHS, ← lintegral_map hf (hAm.prodMk hF),
    (indepFun_iff_map_prod_eq_prod_map_map hAm.aemeasurable hF.aemeasurable).1 hind,
    brownianHistory_future_law hab μ t, lintegral_prod _ hf.aemeasurable]
  have hinner : ∀ a : Y' × EuclideanSpace ℝ ι, ∫⁻ v, f (a, v) ∂vectorPathLaw hτb ι =
      ∫⁻ w, Γ (a.1, w) ∂reverseTransitionKernel prior hD hm heta hτs a.2 := by
    intro a
    exact (lintegral_map (hΓ.comp (measurable_const.prodMk measurable_id))
        (hΨ.comp (measurable_const.prodMk measurable_id))).symm.trans
      (congrArg (fun ν => ∫⁻ w, Γ (a.1, w) ∂ν) (map_future_value prior hD hm heta a.2 hτs hsb))
  simp_rw [hinner]
  have hg : Measurable (fun a : Y' × EuclideanSpace ℝ ι =>
      ∫⁻ w, Γ (a.1, w) ∂reverseTransitionKernel prior hD hm heta hτs a.2) :=
    Measurable.lintegral_kernel_prod_right'
      (κ := (reverseTransitionKernel prior hD hm heta hτs).comap Prod.snd measurable_snd)
      (f := fun p : (Y' × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι => Γ (p.1.1, p.2))
      (hΓ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  rw [lintegral_map hg hAm]

/-! ### The panel as a `PathMarkov` -/

theorem measurable_panelEval {τ : ℝ} (hτb : τ ≤ b) :
    Measurable (fun p : (ℝ × EuclideanSpace ℝ ι) × VectorPath τ b ι =>
      reverseSolutionPath prior hD hm heta hτb (p.1.2, p.2) (projIcc τ b hτb p.1.1)) := by
  have hc : Continuous (fun q : (VectorPath τ b ι) × ℝ => q.1 (projIcc τ b hτb q.2)) :=
    continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h := hτb)).comp continuous_snd))
  exact hc.measurable.comp (((measurable_reverseSolutionPath prior hD hm heta hτb).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk (measurable_fst.comp measurable_fst))

theorem panelTr_apply {τ : ℝ} (hτb : τ ≤ b) (s : ℝ) (z : EuclideanSpace ℝ ι) :
    panelTr prior hD hm heta τ hτb (s, z) =
      (vectorPathLaw hτb ι).map (fun v => reverseSolutionPath prior hD hm heta hτb (z, v) (projIcc τ b hτb s)) := by
  rw [panelTr, Kernel.map_apply _ (measurable_panelEval prior hD hm heta hτb), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (measurable_panelEval prior hD hm heta hτb)
      measurable_prodMk_left]
  rfl

instance panelTr_isMarkov {τ : ℝ} (hτb : τ ≤ b) : IsMarkovKernel (panelTr prior hD hm heta τ hτb) :=
  Kernel.IsMarkovKernel.map _ (measurable_panelEval prior hD hm heta hτb)

/-- On `τ ≤ s ≤ b` the clamped kernel is the transition kernel `reverseTransitionKernel` of the panel `[τ, s]`. -/
theorem panelTr_eq {τ s : ℝ} (hτs : τ ≤ s) (hsb : s ≤ b) (z : EuclideanSpace ℝ ι) :
    panelTr prior hD hm heta τ (hτs.trans hsb) (s, z) = reverseTransitionKernel prior hD hm heta hτs z := by
  rw [panelTr_apply]
  have hp : projIcc τ b (hτs.trans hsb) s = ⟨s, hτs, hsb⟩ := projIcc_of_mem _ ⟨hτs, hsb⟩
  simp only [hp]
  exact map_future_value prior hD hm heta z hτs hsb

/-- The family of kernels `Tr τ`, `τ ∈ ℝ` (arbitrary, namely `δ_0`, for `τ > b`). -/
def panelTrAll (b : ℝ) (τ : ℝ) : Kernel (ℝ × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  if h : τ ≤ b then panelTr prior hD hm heta τ h else Kernel.const _ (Measure.dirac 0)

theorem panelTrAll_eq {τ s : ℝ} (hτs : τ ≤ s) (hsb : s ≤ b) (z : EuclideanSpace ℝ ι) :
    panelTrAll prior hD hm heta b τ (s, z) = reverseTransitionKernel prior hD hm heta hτs z := by
  have h : τ ≤ b := hτs.trans hsb
  simp only [panelTrAll, h, ↓reduceDIte]
  exact panelTr_eq prior hD hm heta hτs hsb z

/-- **The single-strength panel is `PathMarkov`** (Fil `t` = the label-enlarged Brownian history filtration at the
clamped time `t`; `Tr = panelTrAll`). -/
def panelPathMarkov (μ : Measure H) [IsProbabilityMeasure μ] (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    PathMarkov (μ.prod (vectorPathLaw hab ι)) (panelTrAll prior hD hm heta b) a b where
  Fil t := brownianHistoryFiltration hab (projIcc a b hab t)
  Fil_le t _ _ := (brownianHistoryFiltration hab).le _
  Fil_mono s t _ _ _ := (brownianHistoryFiltration hab).mono (monotone_projIcc hab (by assumption))
  Zp := panelProc prior hD hm heta hab x
  measurable_Zp := measurable_panelProc prior hD hm heta hab x hx
  adapted u τ hu huτ hτ := by
    have hτm : τ ∈ Icc a b := ⟨hu.trans huτ, hτ⟩
    have hum : u ∈ Icc a b := ⟨hu, huτ.trans hτ⟩
    have e : panelProc prior hD hm heta hab x u = reverseHistoryValue prior hD hm heta hab x ⟨u, hum⟩ :=
      funext (fun ω => panelProc_of_mem prior hD hm heta hab x hum ω)
    have hp : projIcc a b hab τ = ⟨τ, hτm⟩ := projIcc_of_mem _ hτm
    show Measurable[brownianHistoryFiltration hab (projIcc a b hab τ)] (panelProc prior hD hm heta hab x u)
    rw [e, hp]
    exact (adapted_reverseHistoryValue prior hD hm heta hab x hx ⟨u, hum⟩).mono
      ((brownianHistoryFiltration hab).mono (show (⟨u, hum⟩ : Icc a b) ≤ ⟨τ, hτm⟩ from huτ)) le_rfl
  markov τ s hτ hτs hs Γ hΓ := by
    have hτm : τ ∈ Icc a b := ⟨hτ, hτs.trans hs⟩
    have hp : projIcc a b hab τ = ⟨τ, hτm⟩ := projIcc_of_mem _ hτm
    have hY : @Measurable _ _ (brownianHistoryFiltration hab (⟨τ, hτm⟩ : Icc a b))
        (brownianHistoryFiltration hab (projIcc a b hab τ)) (id : H × VectorPath a b ι → H × VectorPath a b ι) := by
      rw [hp]
      exact @measurable_id _ (brownianHistoryFiltration hab (⟨τ, hτm⟩ : Icc a b))
    have h := @panel_markov ι H _ _ prior _ D eta a b hD hm heta hab μ _ x hx τ s hτ hτs hs
      (H × VectorPath a b ι) (brownianHistoryFiltration hab (projIcc a b hab τ)) id hY Γ hΓ
    simp only [panelTrAll_eq prior hD hm heta hτs hs]
    exact h

end SqrtDiffusion.Algorithm.V3Sampler
