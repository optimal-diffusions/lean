import SqrtDiffusion.Algorithm.NovemberGridSelectedMarkov

/-! Restrict an already verified continuous-filtration Markov process
to the November deterministic grid. In particular the supplier fields
have the exact shapes of the repository's historical `PathMarkov.markov`
and `PathMarkov.adapted`; no adaptive Markov premise is used. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u v
variable {N : ℕ} {E : Type u} {Ω : Type v}
variable [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]

def sampleGrid (time : Site N → ℝ) (Z : ℝ → Ω → E) (ω : Ω) : Path N E :=
  fun i => Z (time i) ω

theorem measurable_sampleGrid (time : Site N → ℝ) (Z : ℝ → Ω → E)
    (hm : ∀ t, Measurable (Z t)) : Measurable (sampleGrid time Z) :=
  Measurable.of_eval fun i => hm (time i)

def sampledGridLaw (P : Measure Ω) (time : Site N → ℝ) (Z : ℝ → Ω → E) :
    Measure (Path N E) :=
  P.map (sampleGrid time Z)

instance (P : Measure Ω) [IsProbabilityMeasure P] (time : Site N → ℝ) (Z : ℝ → Ω → E) :
    IsProbabilityMeasure (sampledGridLaw P time Z) := by
  unfold sampledGridLaw
  infer_instance

/-- Each finite-grid marginal is the original process marginal at that
site's deterministic time, with the exact same process and base law. -/
theorem sampledGridLaw_map_eval (P : Measure Ω) (time : Site N → ℝ)
    (Z : ℝ → Ω → E) (hm : ∀ t, Measurable (Z t)) (i : Site N) :
    (sampledGridLaw P time Z).map (fun p => p i) = P.map (Z (time i)) := by
  unfold sampledGridLaw
  rw [Measure.map_map (measurable_pi_apply i) (measurable_sampleGrid time Z hm)]
  rfl

/-- Freeze the deterministic pair of time arguments in the process
transition kernel. There is no observation of any path coordinates
after the earlier site in this operation. -/
def frozenGridKernel (time : Site N → ℝ) (Tr : ℝ → Kernel (ℝ × E) E)
    (ij : Site N × Site N) : Kernel E E :=
  (Tr (time ij.1)).comap (fun z => (time ij.2,z)) (measurable_const.prodMk measurable_id)

instance (time : Site N → ℝ) (Tr : ℝ → Kernel (ℝ × E) E)
    [∀ t, IsMarkovKernel (Tr t)] (ij : Site N × Site N) :
    IsMarkovKernel (frozenGridKernel time Tr ij) := by
  unfold frozenGridKernel
  infer_instance

theorem frozenGridKernel_apply (time : Site N → ℝ) (Tr : ℝ → Kernel (ℝ × E) E)
    (ij : Site N × Site N) (z : E) :
    frozenGridKernel time Tr ij z = Tr (time ij.1) (time ij.2,z) := rfl

/-- Pull back the grid-prefix test to the actual continuous-time filtration.
Only adaptedness at deterministic times and the continuous fixed-time
Markov tower are assumptions; the finite-grid Markov identity is proved. -/
theorem deterministicMarkov_sampledGridLaw
    (P : Measure Ω) (time : Site N → ℝ) {uMin uMax : ℝ}
    (ht : Monotone time) (hl : ∀ i, uMin ≤ time i) (hu : ∀ i, time i ≤ uMax)
    (Fil : ℝ → MeasurableSpace Ω) (Z : ℝ → Ω → E)
    (hm : ∀ t, Measurable (Z t))
    (had : ∀ u τ, uMin ≤ u → u ≤ τ → τ ≤ uMax → Measurable[Fil τ] (Z u))
    (Tr : ℝ → Kernel (ℝ × E) E) [∀ t, IsMarkovKernel (Tr t)]
    (hM : ∀ τ s, uMin ≤ τ → τ ≤ s → s ≤ uMax → ∀ G : Ω × E → ℝ≥0∞,
      Measurable[(Fil τ).prod mE] G →
      (∫⁻ ω, G (ω,Z s ω) ∂P) = ∫⁻ ω, ∫⁻ z, G (ω,z) ∂Tr τ (s,Z τ ω) ∂P) :
    DeterministicMarkov (sampledGridLaw P time Z) (frozenGridKernel time Tr) := by
  intro a b hab F hF
  let path := sampleGrid time Z
  have hp : Measurable path := measurable_sampleGrid time Z hm
  let past : Ω → Path N E := fun ω => clampPath a (path ω)
  have hpa : Measurable[Fil (time a)] past := by
    let : MeasurableSpace Ω := Fil (time a)
    apply Measurable.of_eval
    intro i
    by_cases hi : i ≤ a
    · simpa [past, path, clampPath, sampleGrid, hi] using
        had (time i) (time a) (hl i) (ht hi) (hu a)
    · simpa [past, path, clampPath, sampleGrid, hi] using
        had (time a) (time a) (hl a) le_rfl (hu a)
  let G : Ω × E → ℝ≥0∞ := fun q => F (past q.1,q.2)
  have hG : Measurable[(Fil (time a)).prod mE] G :=
    hF.comp ((hpa.comp (@measurable_fst Ω E (Fil (time a)) mE)).prodMk
      (@measurable_snd Ω E (Fil (time a)) mE))
  let K : Kernel (Path N E) E :=
    (frozenGridKernel time Tr (a,b)).comap (fun q => q a) (measurable_pi_apply a)
  have hK : IsMarkovKernel K := by dsimp [K]; infer_instance
  have hf : Measurable (fun p : Path N E => F (clampPath a p,p b)) :=
    hF.comp ((measurable_clampPath a).prodMk (measurable_pi_apply b))
  have hFcut : Measurable (fun q : Path N E × E => F (clampPath a q.1,q.2)) :=
    hF.comp (((measurable_clampPath a).comp measurable_fst).prodMk measurable_snd)
  have hg : Measurable (fun p : Path N E => ∫⁻ z,F (clampPath a p,z)
      ∂frozenGridKernel time Tr (a,b) (p a)) :=
    hFcut.lintegral_kernel_prod_right' (κ := K)
  unfold sampledGridLaw
  rw [lintegral_map hf hp, lintegral_map hg hp]
  exact hM (time a) (time b) (hl a) (ht hab) (hu b) G hG

end SqrtDiffusion.NovemberGridPadding.SinglePath
