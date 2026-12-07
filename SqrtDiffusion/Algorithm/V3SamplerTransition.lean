import SqrtDiffusion.Algorithm.V3SamplerChainDef
import SqrtDiffusion.Diffusion.ReverseTransitionComposition
import SqrtDiffusion.Diffusion.ReverseChannelMarginals

/-! # The exact transition family of the reverse diffusion with a piecewise-constant strength

`docs/implementation/V3-sampler.md`.  We instantiate `TransFamily` for the constructed reverse diffusion with
strength `η₁` on `[a, c]` and `η₂` on `[c, b]`.  The transition from time `t` to time `u` is the law of the value
at `u` of the constructed path: it is `T_{η₁}(t → u)` for `t ≤ u ≤ c`, `T_{η₂}(t → u)` for `c ≤ t ≤ u`, and
`T_{η₂}(c → u) ∘ T_{η₁}(t → c)` for `t ≤ c ≤ u` (`T_η` is `Diffusion.reverseTransitionKernel`).

To make `Tr t : Kernel (ℝ × E) E` jointly measurable in `(u, z)`, the time `u` is not a dependent argument: the
kernel `pathEvalKernel` evaluates the path kernel on a fixed interval at the (clamped) time `u`
(`forcingExtension`), and `pathEvalKernel_apply_of_le` identifies it with `T_η(t → u)`.
-/

noncomputable section

namespace SqrtDiffusion.Algorithm.V3Sampler
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

section Eval

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D η : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (hη : 0 ≤ η)

/-- Evaluation of a path on `[s, e]` at a time, clamped into the interval, is jointly measurable. -/
theorem measurable_forcingExtension_eval {s e : ℝ} (hse : s ≤ e) :
    Measurable (fun p : ℝ × VectorPath s e ι => forcingExtension hse p.2 p.1) := by
  have : Continuous (fun p : ℝ × VectorPath s e ι => forcingExtension hse p.2 p.1) := by
    change Continuous (fun p : ℝ × VectorPath s e ι => p.2 (projIcc s e hse p.1))
    exact continuous_eval.comp
      (continuous_snd.prodMk ((continuous_projIcc (h := hse)).comp continuous_fst))
  exact this.measurable

/-- `(u, z) ↦` the law of the value at the clamped time `u` of the path started at `z` on `[s, e]`. -/
def pathEvalKernel {s e : ℝ} (hse : s ≤ e) : Kernel (ℝ × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  ((Kernel.deterministic (Prod.fst : ℝ × EuclideanSpace ℝ ι → ℝ) measurable_fst).prod
    ((reversePathKernel prior hD hm hη hse).comap Prod.snd measurable_snd)).map
      (fun p : ℝ × VectorPath s e ι => forcingExtension hse p.2 p.1)

instance pathEvalKernel_isMarkov {s e : ℝ} (hse : s ≤ e) :
    IsMarkovKernel (pathEvalKernel prior hD hm hη hse) :=
  Kernel.IsMarkovKernel.map _ (measurable_forcingExtension_eval hse)

theorem pathEvalKernel_apply {s e : ℝ} (hse : s ≤ e) (u : ℝ) (z : EuclideanSpace ℝ ι) :
    pathEvalKernel prior hD hm hη hse (u, z) =
      (reversePathKernel prior hD hm hη hse z).map (fun γ => forcingExtension hse γ u) := by
  rw [pathEvalKernel, Kernel.map_apply _ (measurable_forcingExtension_eval hse), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (measurable_forcingExtension_eval hse) measurable_prodMk_left]
  rfl

/-- The value at an interior time `u ∈ [s, e]` of the path on `[s, e]` is the endpoint of the path on `[s, u]`:
`pathEvalKernel` at `(u, z)` is the returned-endpoint kernel `T_η(s → u)`. -/
theorem pathEvalKernel_apply_of_le {s u e : ℝ} (hsu : s ≤ u) (hue : u ≤ e) (z : EuclideanSpace ℝ ι) :
    pathEvalKernel prior hD hm hη (hsu.trans hue) (u, z) =
      reverseTransitionKernel prior hD hm hη hsu z := by
  have hev : Measurable (fun γ : VectorPath s e ι => forcingExtension (hsu.trans hue) γ u) :=
    (measurable_forcingExtension_eval (hsu.trans hue)).comp
      (measurable_const.prodMk measurable_id : Measurable (fun γ : VectorPath s e ι => (u, γ)))
  have h1 : Measurable (fun w : VectorPath s e ι =>
      reverseSolutionPath prior hD hm hη (hsu.trans hue) (z, w)) := by
    simpa only [Function.comp_def] using
      (measurable_reverseSolutionPath prior hD hm hη (hsu.trans hue)).comp
        (measurable_prodMk_left (x := z))
  have hy : Measurable (fun w : VectorPath s u ι =>
      reverseSolutionPath prior hD hm hη hsu (z, w) ⟨u, hsu, le_rfl⟩) := by
    simpa only [Function.comp_def] using
      (measurable_reverseSolutionPath_eval prior hD hm hη hsu ⟨u, hsu, le_rfl⟩).comp
        (measurable_prodMk_left (x := z))
  rw [pathEvalKernel_apply, reversePathKernel_apply, reverseTransitionKernel_apply,
    Measure.map_map hev h1, ← vectorPathLaw_prefix (ι := ι) (a := s) hue hsu,
    Measure.map_map hy (measurable_forcingRestriction (E := EuclideanSpace ℝ ι) le_rfl hue)]
  congr 1
  funext w
  simp only [Function.comp_apply]
  rw [forcingExtension_of_mem _ _ ⟨hsu, hue⟩]
  exact reverseSolutionPath_cut_value prior hD hm hη hsu hue z w

end Eval

section Piecewise

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)

variable {η₁ η₂ a c b : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)

/-- The two-step transition `T_{η₂}(c → u) ∘ T_{η₁}(t → c)`, as a kernel of `(u, z)`, through the time `c`:
the first step ignores `u`, the second is `pathEvalKernel` on `[c, b]`. -/
def straddleKernel {t : ℝ} (htc : t ≤ c) (hcb : c ≤ b) :
    Kernel (ℝ × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (pathEvalKernel prior hD hm hη₂ hcb) ∘ₖ
    ((Kernel.deterministic (Prod.fst : ℝ × EuclideanSpace ℝ ι → ℝ) measurable_fst).prod
      ((reverseTransitionKernel prior hD hm hη₁ htc).comap Prod.snd measurable_snd))

instance straddleKernel_isMarkov {t : ℝ} (htc : t ≤ c) (hcb : c ≤ b) :
    IsMarkovKernel (straddleKernel prior hD hm hη₁ hη₂ htc hcb) := by
  unfold straddleKernel
  infer_instance

/-- The transition kernel `(u, z) ↦ Tr t (u, z)` of the piecewise-constant strength (`η₁` on `[·, c]`,
`η₂` on `[c, b]`); for `u < t` or `t > b` the values are irrelevant. -/
def pwKernel (hcb : c ≤ b) (t : ℝ) : Kernel (ℝ × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  if htc : t ≤ c then
    Kernel.piecewise (measurableSet_le measurable_fst measurable_const :
        MeasurableSet {p : ℝ × EuclideanSpace ℝ ι | p.1 ≤ c})
      (pathEvalKernel prior hD hm hη₁ htc) (straddleKernel prior hD hm hη₁ hη₂ htc hcb)
  else if htb : t ≤ b then pathEvalKernel prior hD hm hη₂ htb
  else Kernel.deterministic Prod.snd measurable_snd

instance pwKernel_isMarkov (hcb : c ≤ b) (t : ℝ) : IsMarkovKernel (pwKernel prior hD hm hη₁ hη₂ hcb t) := by
  unfold pwKernel
  split_ifs <;> infer_instance

theorem pwKernel_left (hcb : c ≤ b) {t u : ℝ} (htu : t ≤ u) (huc : u ≤ c) (z : EuclideanSpace ℝ ι) :
    pwKernel prior hD hm hη₁ hη₂ hcb t (u, z) = reverseTransitionKernel prior hD hm hη₁ htu z := by
  have htc : t ≤ c := htu.trans huc
  rw [pwKernel]
  simp only [htc, ↓reduceDIte, Kernel.piecewise_apply, Set.mem_ofPred_eq, huc, ↓reduceIte]
  exact pathEvalKernel_apply_of_le prior hD hm hη₁ htu huc z

theorem pwKernel_straddle (hcb : c ≤ b) {t u : ℝ} (htc : t ≤ c) (hcu : c ≤ u) (hub : u ≤ b)
    (z : EuclideanSpace ℝ ι) :
    pwKernel prior hD hm hη₁ hη₂ hcb t (u, z) =
      (reverseTransitionKernel prior hD hm hη₂ hcu ∘ₖ reverseTransitionKernel prior hD hm hη₁ htc) z := by
  rw [pwKernel]
  simp only [htc, ↓reduceDIte, Kernel.piecewise_apply, Set.mem_ofPred_eq]
  by_cases huc : u ≤ c
  · have hu : u = c := le_antisymm huc hcu
    subst hu
    simp only [le_refl, ↓reduceIte]
    rw [reverseTransitionKernel_singleton, Kernel.id_comp]
    exact pathEvalKernel_apply_of_le prior hD hm hη₁ htc le_rfl z
  · simp only [huc, ↓reduceIte]
    ext A hA
    rw [straddleKernel, Kernel.comp_apply' _ _ _ hA, Kernel.comp_apply' _ _ _ hA, Kernel.prod_apply,
      Kernel.deterministic_apply, Kernel.comap_apply, Measure.dirac_prod]
    dsimp only
    rw [lintegral_map (Kernel.measurable_coe _ hA) measurable_prodMk_left]
    apply lintegral_congr
    intro z'
    rw [pathEvalKernel_apply_of_le prior hD hm hη₂ hcu hub z']

theorem pwKernel_right (hcb : c ≤ b) {t u : ℝ} (hct : c ≤ t) (htu : t ≤ u) (hub : u ≤ b)
    (z : EuclideanSpace ℝ ι) :
    pwKernel prior hD hm hη₁ hη₂ hcb t (u, z) = reverseTransitionKernel prior hD hm hη₂ htu z := by
  rcases hct.eq_or_lt with h | h
  · subst h
    rw [pwKernel_straddle prior hD hm hη₁ hη₂ hcb le_rfl htu hub z,
      reverseTransitionKernel_singleton, Kernel.comp_id]
  · have htc : ¬ t ≤ c := not_le.mpr h
    have htb : t ≤ b := htu.trans hub
    rw [pwKernel]
    simp only [htc, ↓reduceDIte, htb]
    exact pathEvalKernel_apply_of_le prior hD hm hη₂ htu hub z

/-- Chapman-Kolmogorov for `pwKernel`, given the three kernels realizing the transitions. -/
theorem pwKernel_comp_of (hcb : c ≤ b) {t s u : ℝ} {K₁ K₂ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)}
    (K₃ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    (h₁ : ∀ z, pwKernel prior hD hm hη₁ hη₂ hcb t (s, z) = K₁ z)
    (h₂ : ∀ z, pwKernel prior hD hm hη₁ hη₂ hcb s (u, z) = K₂ z)
    (h₃ : ∀ z, pwKernel prior hD hm hη₁ hη₂ hcb t (u, z) = K₃ z) (hK : K₃ = K₂ ∘ₖ K₁)
    (z : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z', (∫⁻ w, f w ∂pwKernel prior hD hm hη₁ hη₂ hcb s (u, z')) ∂pwKernel prior hD hm hη₁ hη₂ hcb t (s, z) =
      ∫⁻ w, f w ∂pwKernel prior hD hm hη₁ hη₂ hcb t (u, z) := by
  simp only [h₁, h₂, h₃, hK]
  rw [Kernel.lintegral_comp _ _ _ hf]

theorem pwKernel_comp (hcb : c ≤ b) {t s u : ℝ} (hts : t ≤ s) (hsu : s ≤ u) (hub : u ≤ b)
    (z : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z', (∫⁻ w, f w ∂pwKernel prior hD hm hη₁ hη₂ hcb s (u, z')) ∂pwKernel prior hD hm hη₁ hη₂ hcb t (s, z) =
      ∫⁻ w, f w ∂pwKernel prior hD hm hη₁ hη₂ hcb t (u, z) := by
  by_cases huc : u ≤ c
  · refine pwKernel_comp_of prior hD hm hη₁ hη₂ hcb _ (fun z => pwKernel_left prior hD hm hη₁ hη₂ hcb hts (hsu.trans huc) z)
      (fun z => pwKernel_left prior hD hm hη₁ hη₂ hcb hsu huc z)
      (fun z => pwKernel_left prior hD hm hη₁ hη₂ hcb (hts.trans hsu) huc z) ?_ z f hf
    exact reverseTransitionKernel_comp prior hD hm hη₁ hts hsu
  have hcu : c ≤ u := (not_le.mp huc).le
  by_cases hct : c ≤ t
  · refine pwKernel_comp_of prior hD hm hη₁ hη₂ hcb _ (fun z => pwKernel_right prior hD hm hη₁ hη₂ hcb hct hts (hsu.trans hub) z)
      (fun z => pwKernel_right prior hD hm hη₁ hη₂ hcb (hct.trans hts) hsu hub z)
      (fun z => pwKernel_right prior hD hm hη₁ hη₂ hcb hct (hts.trans hsu) hub z) ?_ z f hf
    exact reverseTransitionKernel_comp prior hD hm hη₂ hts hsu
  have htc : t ≤ c := (not_le.mp hct).le
  by_cases hsc : s ≤ c
  · refine pwKernel_comp_of prior hD hm hη₁ hη₂ hcb _ (fun z => pwKernel_left prior hD hm hη₁ hη₂ hcb hts hsc z)
      (fun z => pwKernel_straddle prior hD hm hη₁ hη₂ hcb hsc hcu hub z)
      (fun z => pwKernel_straddle prior hD hm hη₁ hη₂ hcb htc hcu hub z) ?_ z f hf
    rw [reverseTransitionKernel_comp prior hD hm hη₁ hts hsc]
    exact (Kernel.comp_assoc _ _ _).symm
  · have hcs : c ≤ s := (not_le.mp hsc).le
    refine pwKernel_comp_of prior hD hm hη₁ hη₂ hcb _
      (fun z => pwKernel_straddle prior hD hm hη₁ hη₂ hcb htc hcs (hsu.trans hub) z)
      (fun z => pwKernel_right prior hD hm hη₁ hη₂ hcb hcs hsu hub z)
      (fun z => pwKernel_straddle prior hD hm hη₁ hη₂ hcb htc hcu hub z) ?_ z f hf
    rw [reverseTransitionKernel_comp prior hD hm hη₂ hcs hsu]
    exact Kernel.comp_assoc _ _ _

theorem pwKernel_marg (hcb : c ≤ b) {t u : ℝ} (htu : t ≤ u) (hub : u ≤ b)
    (f : EuclideanSpace ℝ ι → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, (∫⁻ w, f w ∂pwKernel prior hD hm hη₁ hη₂ hcb t (u, z)) ∂Channel.outputLaw prior t =
      ∫⁻ w, f w ∂Channel.outputLaw prior u := by
  have key : ∀ K : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι),
      (∀ z, pwKernel prior hD hm hη₁ hη₂ hcb t (u, z) = K z) →
        K ∘ₘ Channel.outputLaw prior t = Channel.outputLaw prior u →
      ∫⁻ z, (∫⁻ w, f w ∂pwKernel prior hD hm hη₁ hη₂ hcb t (u, z)) ∂Channel.outputLaw prior t =
        ∫⁻ w, f w ∂Channel.outputLaw prior u := by
    intro K hK hq
    simp only [hK]
    rw [← hq, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  by_cases huc : u ≤ c
  · exact key _ (fun z => pwKernel_left prior hD hm hη₁ hη₂ hcb htu huc z)
      (reverseTransitionKernel_channel_transport prior hD hm hη₁ htu)
  by_cases hct : c ≤ t
  · exact key _ (fun z => pwKernel_right prior hD hm hη₁ hη₂ hcb hct htu hub z)
      (reverseTransitionKernel_channel_transport prior hD hm hη₂ htu)
  have hcu : c ≤ u := (not_le.mp huc).le
  have htc : t ≤ c := (not_le.mp hct).le
  refine key _ (fun z => pwKernel_straddle prior hD hm hη₁ hη₂ hcb htc hcu hub z) ?_
  rw [← Measure.comp_assoc, reverseTransitionKernel_channel_transport prior hD hm hη₁ htc,
    reverseTransitionKernel_channel_transport prior hD hm hη₂ hcu]

end Piecewise

/-- **The exact transition family of the reverse diffusion with strength `η₁` on `[a, c]` and `η₂` on `[c, b]`**
(`T_{η₁}(t → u)` for `u ≤ c`, `T_{η₂}(t → u)` for `c ≤ t`, and `T_{η₂}(c → u) ∘ T_{η₁}(t → c)` for
`t ≤ c ≤ u`), with the marginals `q_t = Channel.outputLaw prior t`. -/
def pwTransFamily {ι : Type*} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    {η₁ η₂ a c b : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (_hac : a ≤ c) (hcb : c ≤ b) :
    TransFamily (Channel.outputLaw prior) a b where
  Tr := pwKernel prior hD hm hη₁ hη₂ hcb
  markov := fun t => pwKernel_isMarkov prior hD hm hη₁ hη₂ hcb t
  refl := by
    intro t _ htb z
    by_cases htc : t ≤ c
    · rw [pwKernel_left prior hD hm hη₁ hη₂ hcb le_rfl htc z, reverseTransitionKernel_singleton]
      rfl
    · rw [pwKernel_right prior hD hm hη₁ hη₂ hcb (not_le.mp htc).le le_rfl htb z,
        reverseTransitionKernel_singleton]
      rfl
  comp := by
    intro t s u _ hts hsu hub z f hf
    exact pwKernel_comp prior hD hm hη₁ hη₂ hcb hts hsu hub z f hf
  marg := by
    intro t u _ htu hub f hf
    exact pwKernel_marg prior hD hm hη₁ hη₂ hcb htu hub f hf

theorem pwTransFamily_apply_left {ι : Type*} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {D : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    {η₁ η₂ a c b : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hac : a ≤ c) (hcb : c ≤ b)
    {t u : ℝ} (_hat : a ≤ t) (htu : t ≤ u) (huc : u ≤ c) (z : EuclideanSpace ℝ ι) :
    (pwTransFamily prior hD hm hη₁ hη₂ hac hcb).Tr t (u, z) =
      reverseTransitionKernel prior hD hm hη₁ htu z :=
  pwKernel_left prior hD hm hη₁ hη₂ hcb htu huc z

theorem pwTransFamily_apply_right {ι : Type*} [Fintype ι] (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {D : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    {η₁ η₂ a c b : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hac : a ≤ c) (hcb : c ≤ b)
    {t u : ℝ} (hct : c ≤ t) (htu : t ≤ u) (hub : u ≤ b) (z : EuclideanSpace ℝ ι) :
    (pwTransFamily prior hD hm hη₁ hη₂ hac hcb).Tr t (u, z) =
      reverseTransitionKernel prior hD hm hη₂ htu z :=
  pwKernel_right prior hD hm hη₁ hη₂ hcb hct htu hub z

end SqrtDiffusion.Algorithm.V3Sampler
