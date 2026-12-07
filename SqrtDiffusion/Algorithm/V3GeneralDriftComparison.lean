import SqrtDiffusion.Diffusion.BrownianStoppedDensityLocality
import SqrtDiffusion.Algorithm.V3CorrectorTwoTilt
import SqrtDiffusion.Probability.MeasurableEntropyLimit

/-!
# General drift comparison (`lem:drift-comparison`), localized Girsanov form
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage SqrtDiffusion.Probability
open scoped ENNReal

section Stopped
variable {I Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Zero E]
  [LinearOrder I] [TopologicalSpace I] [OrderTopology I]
  [SecondCountableTopology I] [MeasurableSpace I] [BorelSpace I]

/-- A coefficient stopped at `τ`: it vanishes from the stopping time on. -/
def stopCoeff (τ : Ω → WithTop I) (θ : I → Ω → E) (t : I) (ω : Ω) : E := by
  classical
  exact if τ ω ≤ (t : WithTop I) then 0 else θ t ω

theorem isProgressive_stopCoeff (F : Filtration I (inferInstance : MeasurableSpace Ω))
    (τ : Ω → WithTop I) (hτ : IsStoppingTime F τ) (θ : I → Ω → E)
    (hθ : IsProgressive F θ) : IsProgressive F (stopCoeff τ θ) := by
  classical
  intro u
  let : MeasurableSpace Ω := F u
  have hcap : Measurable (fun omega => min (τ omega) (u : WithTop I)) :=
    (hτ.min_const u).measurable_of_le (fun _ => min_le_right _ _)
  have hgraph : MeasurableSet {p : Iic u × Ω |
      min (τ p.2) (u : WithTop I) ≤ (p.1.1 : WithTop I)} :=
    measurableSet_le (hcap.comp measurable_snd)
      ((measurable_subtype_coe.comp measurable_fst).withTop_coe)
  have hτu : MeasurableSet {omega | τ omega ≤ (u : WithTop I)} := hτ.measurableSet_le u
  have hB : MeasurableSet {p : Iic u × Ω | τ p.2 ≤ (p.1.1 : WithTop I)} := by
    have he : {p : Iic u × Ω | τ p.2 ≤ (p.1.1 : WithTop I)} =
        (Prod.snd ⁻¹' {omega | τ omega ≤ (u : WithTop I)}) ∩
          {p : Iic u × Ω | min (τ p.2) (u : WithTop I) ≤ (p.1.1 : WithTop I)} := by
      ext p
      constructor
      · intro ht
        have htu : τ p.2 ≤ (u : WithTop I) :=
          ht.trans (WithTop.coe_le_coe.mpr p.1.property)
        refine ⟨htu, ?_⟩
        change min (τ p.2) (u : WithTop I) ≤ (p.1.1 : WithTop I)
        exact (min_le_left _ _).trans ht
      · rintro ⟨htu, ht⟩
        change τ p.2 ≤ (u : WithTop I) at htu
        change min (τ p.2) (u : WithTop I) ≤ (p.1.1 : WithTop I) at ht
        change τ p.2 ≤ (p.1.1 : WithTop I)
        simpa only [min_eq_left htu] using ht
    rw [he]
    exact (hτu.preimage measurable_snd).inter hgraph
  have hm : Measurable (fun p : Iic u × Ω =>
      if τ p.2 ≤ (p.1.1 : WithTop I) then (0 : E) else θ p.1 p.2) :=
    Measurable.ite hB measurable_const (hθ u)
  convert hm using 1
  funext p
  simp only [stopCoeff]

end Stopped

section Wiener
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

theorem ambient_le_filtration_top (hab : a ≤ b) :
    (inferInstance : MeasurableSpace (H × VectorPath a b ι)) ≤
      brownianHistoryFiltration hab ⟨b, hab, le_rfl⟩ := by
  let t : Icc a b := ⟨b, hab, le_rfl⟩
  have hid : Measurable[MeasurableSpace.comap (prefixObservation (H := H) (ι := ι) t) inferInstance]
      (fun ω : H × VectorPath a b ι => ω) := by
    have hp : Measurable[MeasurableSpace.comap (prefixObservation (H := H) (ι := ι) t) inferInstance]
        (prefixObservation (H := H) (ι := ι) t) := comap_measurable _
    have : (fun ω : H × VectorPath a b ι => ω) = fun ω => prefixObservation t ω := by
      funext ω
      refine Prod.ext rfl ?_
      ext u
      rfl
    rw [this]
    exact hp
  have := hid.comap_le
  rw [show (fun ω : H × VectorPath a b ι => ω) = id from rfl, MeasurableSpace.comap_id] at this
  exact this

theorem ambient_le_iSup_filtration (hab : a ≤ b) :
    (inferInstance : MeasurableSpace (H × VectorPath a b ι)) ≤
      ⨆ t, brownianHistoryFiltration hab t :=
  (ambient_le_filtration_top hab).trans (le_iSup (fun t => brownianHistoryFiltration (H := H) (ι := ι) hab t) _)

theorem measurableSet_inter_eq_top (hab : a ≤ b) {τ : H × VectorPath a b ι → WithTop (Icc a b)}
    (hτ : IsStoppingTime (brownianHistoryFiltration hab) τ) {A : Set (H × VectorPath a b ι)}
    (hA : MeasurableSet A) :
    MeasurableSet[hτ.measurableSpace] (A ∩ {ω | τ ω = ⊤}) := by
  refine ⟨ambient_le_iSup_filtration hab _ (hA.inter hτ.measurableSet_eq_top), fun u => ?_⟩
  have : A ∩ {ω | τ ω = ⊤} ∩ {ω | τ ω ≤ (u : WithTop (Icc a b))} = ∅ := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h1⟩, h2⟩
    rw [h1] at h2
    exact absurd h2 (by simp)
  rw [this]
  exact @MeasurableSet.empty _ (brownianHistoryFiltration hab u)

theorem measurableSet_ne_top {τ : H × VectorPath a b ι → WithTop (Icc a b)}
    (hab : a ≤ b) (hτ : IsStoppingTime (brownianHistoryFiltration hab) τ) :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
  ((measurableSet_singleton (⊤ : WithTop (Icc a b))).preimage hτ.measurable).compl

/-- Two probability measures agreeing on the set `Sᶜ` have close integrals of bounded tests. -/
theorem abs_integral_sub_le_of_restrict_eq {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (S : Set Ω) (hS : MeasurableSet S)
    (hag : ∀ A, MeasurableSet A → μ (A ∩ Sᶜ) = ν (A ∩ Sᶜ)) (f : Ω → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 2 * B * μ.real S := by
  have hr : μ.restrict Sᶜ = ν.restrict Sᶜ := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact hag A hA
  have hfi : ∀ (ρ : Measure Ω) [IsProbabilityMeasure ρ], Integrable f ρ := fun ρ _ =>
    (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)
  have hSμν : μ.real S = ν.real S := by
    have h1 := hag univ MeasurableSet.univ
    simp only [univ_inter] at h1
    have h2 : μ.real Sᶜ = ν.real Sᶜ := by simp [measureReal_def, h1]
    rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at h2
    linarith
  have hμ := integral_add_compl hS (hfi μ)
  have hν := integral_add_compl hS (hfi ν)
  have hc : ∫ x in Sᶜ, f x ∂μ = ∫ x in Sᶜ, f x ∂ν := by rw [hr]
  have hdiff : ∫ x, f x ∂μ - ∫ x, f x ∂ν = (∫ x in S, f x ∂μ) - ∫ x in S, f x ∂ν := by
    rw [← hμ, ← hν, hc]; ring
  rw [hdiff]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S) (f := f) (measure_lt_top _ _)
    (fun x _ => hB x)
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := S) (f := f) (measure_lt_top _ _)
    (fun x _ => hB x)
  rw [← Real.norm_eq_abs]
  calc ‖(∫ x in S, f x ∂μ) - ∫ x in S, f x ∂ν‖
      ≤ ‖∫ x in S, f x ∂μ‖ + ‖∫ x in S, f x ∂ν‖ := norm_sub_le _ _
    _ ≤ B * μ.real S + B * ν.real S := add_le_add h1 h2
    _ = 2 * B * μ.real S := by rw [← hSμν]; ring

/-- The partial time integral of a progressive real process is `F t`-measurable. -/
theorem measurable_prefixIntegral (hab : a ≤ b) (g : Icc a b → H × VectorPath a b ι → ℝ)
    (hg : IsProgressive (brownianHistoryFiltration hab) g) (t : Icc a b) :
    Measurable[brownianHistoryFiltration hab t]
      (fun ω => ∫ u in Icc a (t : ℝ), intervalZero g u ω) := by
  have hp := measurable_prefix (brownianHistoryFiltration hab) g hg t
  let : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab t
  have hm := measurable_intervalZero (pastCoefficient g t) hp
  have h1 : Measurable (fun ω : H × VectorPath a b ι =>
      ∫ u in Icc a (t : ℝ), intervalZero (pastCoefficient g t) u ω) := by
    have := hm.comp (measurable_swap : Measurable (fun p : (H × VectorPath a b ι) × ℝ => (p.2, p.1)))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc a (t : ℝ)))).measurable
  convert h1 using 2 with ω
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  exact (intervalZero_prefix g t hu.2 ω).symm

/-- The total time integral of a progressive process that vanishes from `τ` on is
measurable for the stopped σ-algebra of `τ`. -/
theorem measurable_stopped_integral (hab : a ≤ b)
    {τ : H × VectorPath a b ι → WithTop (Icc a b)}
    (hτ : IsStoppingTime (brownianHistoryFiltration hab) τ)
    (g : Icc a b → H × VectorPath a b ι → ℝ)
    (hg : IsProgressive (brownianHistoryFiltration hab) g)
    (hzero : ∀ (t : Icc a b) ω, τ ω ≤ (t : WithTop (Icc a b)) → g t ω = 0) :
    Measurable[hτ.measurableSpace] (fun ω => ∫ u in Icc a b, intervalZero g u ω) := by
  have hamb : Measurable (fun ω : H × VectorPath a b ι => ∫ u in Icc a b, intervalZero g u ω) := by
    have hm := measurable_intervalZero g (measurable_process _ hab g hg)
    exact (hm.comp (measurable_swap : Measurable (fun p : (H × VectorPath a b ι) × ℝ => (p.2, p.1)))
      |>.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc a b))).measurable
  refine measurable_of_Iic fun x => ?_
  refine ⟨ambient_le_iSup_filtration hab _ (hamb measurableSet_Iic), fun u => ?_⟩
  have hP := (measurable_prefixIntegral hab g hg u) (measurableSet_Iic (a := x))
  have hset : (fun ω : H × VectorPath a b ι => ∫ v in Icc a b, intervalZero g v ω) ⁻¹' Iic x ∩
      {ω | τ ω ≤ (u : WithTop (Icc a b))} =
      (fun ω : H × VectorPath a b ι => ∫ v in Icc a (u : ℝ), intervalZero g v ω) ⁻¹' Iic x ∩
      {ω | τ ω ≤ (u : WithTop (Icc a b))} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, and_congr_left_iff]
    intro hτu
    have hint : ∫ v in Icc a b, intervalZero g v ω = ∫ v in Icc a (u : ℝ), intervalZero g v ω := by
      have hsub : Icc a (u : ℝ) ⊆ Icc a b := Icc_subset_Icc_right u.2.2
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub ?_
      intro v hv
      obtain ⟨hvb, hvu⟩ := hv
      have hvab : v ∈ Icc a b := hvb
      have hvu' : (u : ℝ) < v := by
        by_contra hcon
        exact hvu ⟨hvb.1, not_lt.mp hcon⟩
      have hle : τ ω ≤ ((⟨v, hvab⟩ : Icc a b) : WithTop (Icc a b)) :=
        hτu.trans (WithTop.coe_le_coe.mpr hvu'.le)
      simp only [intervalZero, dite_eq_left hvab]
      exact hzero ⟨v, hvab⟩ ω hle
    rw [hint]
  rw [hset]
  exact hP.inter (hτ u)

/-- Integrals of `F_τ`-measurable functions do not see the difference of two measures that agree on `F_τ`. -/
theorem lintegral_eq_of_agree {Ω : Type*} {m0 : MeasurableSpace Ω} (Q P : Measure Ω)
    (m : MeasurableSpace Ω) (hm : m ≤ m0) (h : ∀ A, MeasurableSet[m] A → Q A = P A)
    (f : Ω → ℝ≥0∞) (hf : Measurable[m] f) : ∫⁻ x, f x ∂Q = ∫⁻ x, f x ∂P := by
  rw [← lintegral_trim hm hf, ← lintegral_trim hm hf]
  congr 1
  ext A hA
  rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA]
  exact h A hA

theorem ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf0)]
  · rw [integral_undef hi]; simp

end Wiener

section Main
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "Ω" => H × VectorPath a b ι
local notation "E" => EuclideanSpace ℝ ι

/-- A progressive coefficient `θ` is *locally bounded along* the stopping times `τ n`:
it is bounded by `K n` strictly before `τ n`. -/
structure LocalBound (τ : ℕ → Ω → WithTop (Icc a b)) (θ : Icc a b → Ω → E) where
  K : ℕ → ℝ
  K_nonneg : ∀ n, 0 ≤ K n
  bound : ∀ n (t : Icc a b) ω, (t : WithTop (Icc a b)) < τ n ω → ‖θ t ω‖ ≤ K n

omit [MeasurableSpace H] in
theorem LocalBound.norm_stopCoeff_le {τ : ℕ → Ω → WithTop (Icc a b)} {θ : Icc a b → Ω → E}
    (lb : LocalBound τ θ) (n : ℕ) (t : Icc a b) (ω : Ω) : ‖stopCoeff (τ n) θ t ω‖ ≤ lb.K n := by
  classical
  unfold stopCoeff
  split_ifs with h
  · simpa using lb.K_nonneg n
  · exact lb.bound n t ω (lt_of_not_ge h)

variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]

/-- The Girsanov tilt of the reference law by the coefficient `θ` stopped at `τ n`
(the stopped exponential of the change of measure). -/
def stoppedTilt {τ : ℕ → Ω → WithTop (Icc a b)}
    (hτ : ∀ n, IsStoppingTime (brownianHistoryFiltration hab) (τ n))
    {θ : Icc a b → Ω → E} (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (lb : LocalBound τ θ) (n : ℕ) : Measure Ω :=
  brownianEndpointTiltedMeasure hab μ (stopCoeff (τ n) θ)
    (isProgressive_stopCoeff _ _ (hτ n) θ hθ) (lb.K_nonneg n) (lb.norm_stopCoeff_le n) 1

/-- `Q` is the law of the non-explosive solution with coefficient `θ`, relative to the labelled
Wiener reference, localized by `τ`: on every stopped σ-algebra `F_{τ n}` it agrees with the
stopped Girsanov tilt, and `τ n` is eventually infinite with probability tending to one. -/
structure IsLocalSolutionLaw {τ : ℕ → Ω → WithTop (Icc a b)}
    (hτ : ∀ n, IsStoppingTime (brownianHistoryFiltration hab) (τ n))
    {θ : Icc a b → Ω → E} (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (lb : LocalBound τ θ) (Q : Measure Ω) : Prop where
  agree : ∀ n A, MeasurableSet[(hτ n).measurableSpace] A → Q A = stoppedTilt hab μ hτ hθ lb n A
  nonexplosive : Tendsto (fun n => Q {ω | τ n ω ≠ ⊤}) atTop (𝓝 0)

instance isProbabilityMeasure_stoppedTilt {τ : ℕ → Ω → WithTop (Icc a b)}
    (hτ : ∀ n, IsStoppingTime (brownianHistoryFiltration hab) (τ n))
    {θ : Icc a b → Ω → E} (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (lb : LocalBound τ θ) (n : ℕ) : IsProbabilityMeasure (stoppedTilt hab μ hτ hθ lb n) :=
  isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ _ _ _ _ _

/-- Bounded tests converge along the stopped tilts of a non-explosive solution law. -/
theorem tendsto_integral_stoppedTilt {τ : ℕ → Ω → WithTop (Icc a b)}
    (hτ : ∀ n, IsStoppingTime (brownianHistoryFiltration hab) (τ n))
    {θ : Icc a b → Ω → E} (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (lb : LocalBound τ θ) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (h : IsLocalSolutionLaw hab μ hτ hθ lb Q) (f : Ω → ℝ) (hf : Measurable f) (B : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B) :
    Tendsto (fun n => ∫ x, f x ∂(stoppedTilt hab μ hτ hθ lb n)) atTop (𝓝 (∫ x, f x ∂Q)) := by
  have hbd : ∀ n, |∫ x, f x ∂Q - ∫ x, f x ∂(stoppedTilt hab μ hτ hθ lb n)| ≤
      2 * B * Q.real {ω | τ n ω ≠ ⊤} := by
    intro n
    refine abs_integral_sub_le_of_restrict_eq Q _ {ω | τ n ω ≠ ⊤}
      (((hτ n).measurableSpace_le _ (measurableSet_ne_top hab (hτ n)))) ?_ f hf B hB
    intro A hA
    have hc : {ω | τ n ω ≠ ⊤}ᶜ = {ω | τ n ω = ⊤} := by
      ext ω; simp
    rw [hc]
    exact h.agree n _ (measurableSet_inter_eq_top hab (hτ n) hA)
  have hreal : Tendsto (fun n => Q.real {ω | τ n ω ≠ ⊤}) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.nonexplosive
    simpa [measureReal_def, Function.comp_def] using this
  have h0 : Tendsto (fun n => |∫ x, f x ∂Q - ∫ x, f x ∂(stoppedTilt hab μ hτ hθ lb n)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => abs_nonneg _) hbd ?_
    simpa using hreal.const_mul (2 * B)
  have h1 : Tendsto (fun n => ∫ x, f x ∂Q - ∫ x, f x ∂(stoppedTilt hab μ hτ hθ lb n)) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr h0
  have h2 := (tendsto_const_nhds (x := ∫ x, f x ∂Q)).sub h1
  simpa using h2

omit [MeasurableSpace H] in
theorem stopCoeff_sub {I : Type*} [LinearOrder I] (τ : Ω → WithTop I) (θ₁ θ₂ : I → Ω → E)
    (t : I) (ω : Ω) :
    stopCoeff τ θ₁ t ω - stopCoeff τ θ₂ t ω = stopCoeff τ (fun t ω => θ₁ t ω - θ₂ t ω) t ω := by
  classical
  unfold stopCoeff
  split_ifs <;> simp

/-- The stopped energy of the difference of two coefficients. -/
def stoppedEnergy {τ : Ω → WithTop (Icc a b)} (θ₁ θ₂ : Icc a b → Ω → E) (ω : Ω) : ℝ :=
  brownianFieldEnergy (intervalZero (fun t ω => stopCoeff τ θ₁ t ω - stopCoeff τ θ₂ t ω)) ω

theorem measurable_stoppedEnergy (hab : a ≤ b) {τ : Ω → WithTop (Icc a b)}
    (hτ : IsStoppingTime (brownianHistoryFiltration hab) τ) {θ₁ θ₂ : Icc a b → Ω → E}
    (hθ₁ : IsProgressive (brownianHistoryFiltration hab) θ₁)
    (hθ₂ : IsProgressive (brownianHistoryFiltration hab) θ₂) :
    Measurable[hτ.measurableSpace] (stoppedEnergy (τ := τ) θ₁ θ₂) := by
  classical
  let g : Icc a b → Ω → ℝ := fun t ω =>
    ‖stopCoeff τ θ₁ t ω - stopCoeff τ θ₂ t ω‖ ^ 2
  have hg : IsProgressive (brownianHistoryFiltration hab) g := by
    intro u
    have p₁ := isProgressive_stopCoeff _ τ hτ θ₁ hθ₁ u
    have p₂ := isProgressive_stopCoeff _ τ hτ θ₂ hθ₂ u
    let : MeasurableSpace Ω := brownianHistoryFiltration hab u
    exact ((p₁.sub p₂).norm).pow_const 2
  have hzero : ∀ (t : Icc a b) ω, τ ω ≤ (t : WithTop (Icc a b)) → g t ω = 0 := by
    intro t ω ht
    simp [g, stopCoeff, ht]
  have := measurable_stopped_integral hab hτ g hg hzero
  convert this using 2 with ω
  unfold stoppedEnergy brownianFieldEnergy
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Icc a b
  · simp [intervalZero, hu, g]
  · simp [intervalZero, hu]

omit [MeasurableSpace H] in
theorem ofReal_stoppedEnergy_le {τ : Ω → WithTop (Icc a b)} (θ₁ θ₂ : Icc a b → Ω → E) (ω : Ω) :
    ENNReal.ofReal (stoppedEnergy (τ := τ) θ₁ θ₂ ω) ≤
      ∫⁻ t in Icc a b, ENNReal.ofReal
        (‖intervalZero (fun t ω => θ₁ t ω - θ₂ t ω) t ω‖ ^ 2) := by
  unfold stoppedEnergy brownianFieldEnergy
  refine (ofReal_integral_le_lintegral_ofReal _ _ (fun u => sq_nonneg _)).trans ?_
  refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  by_cases hu : u ∈ Icc a b
  · simp only [intervalZero, hu, dite_true]
    rw [stopCoeff_sub]
    classical
    unfold stopCoeff
    split_ifs
    · simp
    · exact le_rfl
  · simp [intervalZero, hu]

/-- **Drift comparison, general form** (`lem:drift-comparison`), on the labelled Wiener space.
If `Q₁, Q₂` are the laws of the non-explosive solutions with coefficients `θ₁, θ₂`
(`IsLocalSolutionLaw`: stopped Girsanov tilts of the common Wiener reference, localized by the
common stopping times `τ n` along which both coefficients are bounded), then
`KL(Q₁ ‖ Q₂) ≤ (1/2) E_{Q₁} ∫ |θ₁ - θ₂|²`, with no integrability assumption (the right side is
an extended nonnegative real). -/
theorem drift_comparison_general {τ : ℕ → Ω → WithTop (Icc a b)}
    (hτ : ∀ n, IsStoppingTime (brownianHistoryFiltration hab) (τ n))
    {θ₁ θ₂ : Icc a b → Ω → E}
    (hθ₁ : IsProgressive (brownianHistoryFiltration hab) θ₁)
    (hθ₂ : IsProgressive (brownianHistoryFiltration hab) θ₂)
    (lb₁ : LocalBound τ θ₁) (lb₂ : LocalBound τ θ₂)
    (Q₁ Q₂ : Measure Ω) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (h₁ : IsLocalSolutionLaw hab μ hτ hθ₁ lb₁ Q₁) (h₂ : IsLocalSolutionLaw hab μ hτ hθ₂ lb₂ Q₂) :
    klDiv Q₁ Q₂ ≤ ENNReal.ofReal (1 / 2) * ∫⁻ ω, (∫⁻ t in Icc a b, ENNReal.ofReal
      (‖intervalZero (fun t ω => θ₁ t ω - θ₂ t ω) t ω‖ ^ 2)) ∂Q₁ := by
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / 2) * ∫⁻ ω, (∫⁻ t in Icc a b, ENNReal.ofReal
      (‖intervalZero (fun t ω => θ₁ t ω - θ₂ t ω) t ω‖ ^ 2)) ∂Q₁ with hc
  have hstep : ∀ n, klDiv (stoppedTilt hab μ hτ hθ₁ lb₁ n) (stoppedTilt hab μ hτ hθ₂ lb₂ n) ≤ c := by
    intro n
    obtain ⟨_, hkl⟩ := brownianEndpointTiltedMeasure_two_tilt_kl hab μ
      (stopCoeff (τ n) θ₁) (stopCoeff (τ n) θ₂)
      (isProgressive_stopCoeff _ _ (hτ n) θ₁ hθ₁) (isProgressive_stopCoeff _ _ (hτ n) θ₂ hθ₂)
      (lb₁.K_nonneg n) (lb₂.K_nonneg n) (lb₁.norm_stopCoeff_le n) (lb₂.norm_stopCoeff_le n)
    have hkl' : klDiv (stoppedTilt hab μ hτ hθ₁ lb₁ n) (stoppedTilt hab μ hτ hθ₂ lb₂ n) =
        ENNReal.ofReal (1 / 2 * ∫ ω, stoppedEnergy (τ := τ n) θ₁ θ₂ ω
          ∂(stoppedTilt hab μ hτ hθ₁ lb₁ n)) := hkl
    rw [hkl', ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_right ?_ _
    calc ENNReal.ofReal (∫ ω, stoppedEnergy (τ := τ n) θ₁ θ₂ ω ∂(stoppedTilt hab μ hτ hθ₁ lb₁ n))
        ≤ ∫⁻ ω, ENNReal.ofReal (stoppedEnergy (τ := τ n) θ₁ θ₂ ω)
            ∂(stoppedTilt hab μ hτ hθ₁ lb₁ n) :=
          ofReal_integral_le_lintegral_ofReal _ _ (fun ω => integral_nonneg (fun u => sq_nonneg _))
      _ = ∫⁻ ω, ENNReal.ofReal (stoppedEnergy (τ := τ n) θ₁ θ₂ ω) ∂Q₁ :=
          (lintegral_eq_of_agree Q₁ _ (hτ n).measurableSpace ((hτ n).measurableSpace_le)
            (h₁.agree n) _ (ENNReal.measurable_ofReal.comp
              (measurable_stoppedEnergy hab (hτ n) hθ₁ hθ₂))).symm
      _ ≤ ∫⁻ ω, (∫⁻ t in Icc a b, ENNReal.ofReal
            (‖intervalZero (fun t ω => θ₁ t ω - θ₂ t ω) t ω‖ ^ 2)) ∂Q₁ :=
          lintegral_mono fun ω => ofReal_stoppedEnergy_le θ₁ θ₂ ω
  refine (klDiv_le_liminf_of_bounded_tests Q₁ Q₂ _ _
    (tendsto_integral_stoppedTilt hab μ hτ hθ₁ lb₁ Q₁ h₁)
    (tendsto_integral_stoppedTilt hab μ hτ hθ₂ lb₂ Q₂ h₂)).trans ?_
  exact liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall hstep))

/-- Data processing: the same bound for the laws of any measurable functional of the path
(for instance the diffusion path `Z`). -/
theorem drift_comparison_general_map {Ξ : Type*} [MeasurableSpace Ξ] (Φ : Ω → Ξ)
    (hΦ : Measurable Φ) {τ : ℕ → Ω → WithTop (Icc a b)}
    (hτ : ∀ n, IsStoppingTime (brownianHistoryFiltration hab) (τ n))
    {θ₁ θ₂ : Icc a b → Ω → E}
    (hθ₁ : IsProgressive (brownianHistoryFiltration hab) θ₁)
    (hθ₂ : IsProgressive (brownianHistoryFiltration hab) θ₂)
    (lb₁ : LocalBound τ θ₁) (lb₂ : LocalBound τ θ₂)
    (Q₁ Q₂ : Measure Ω) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (h₁ : IsLocalSolutionLaw hab μ hτ hθ₁ lb₁ Q₁) (h₂ : IsLocalSolutionLaw hab μ hτ hθ₂ lb₂ Q₂) :
    klDiv (Q₁.map Φ) (Q₂.map Φ) ≤ ENNReal.ofReal (1 / 2) * ∫⁻ ω, (∫⁻ t in Icc a b, ENNReal.ofReal
      (‖intervalZero (fun t ω => θ₁ t ω - θ₂ t ω) t ω‖ ^ 2)) ∂Q₁ :=
  (klDiv_map_le_of_measurable Q₁ Q₂ Φ hΦ).trans
    (drift_comparison_general hab μ hτ hθ₁ hθ₂ lb₁ lb₂ Q₁ Q₂ h₁ h₂)

/-- Sanity check: a bounded coefficient is its own non-explosive solution law (`τ n = ⊤`). -/
theorem isLocalSolutionLaw_tilt {θ : Icc a b → Ω → E}
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ t ω, ‖θ t ω‖ ≤ K) :
    let τ : ℕ → Ω → WithTop (Icc a b) := fun _ _ => ⊤
    let hτ : ∀ n, IsStoppingTime (brownianHistoryFiltration hab) (τ n) := fun _ i => by
      simp only [τ, top_le_iff, WithTop.coe_ne_top, ofPred_false]
      exact @MeasurableSet.empty _ (brownianHistoryFiltration hab i)
    let lb : LocalBound τ θ := ⟨fun _ => K, fun _ => hK, fun n t ω _ => hb t ω⟩
    IsLocalSolutionLaw hab μ hτ hθ lb (brownianEndpointTiltedMeasure hab μ θ hθ hK hb 1) := by
  intro τ hτ lb
  have hstop : ∀ n, stopCoeff (τ n) θ = θ := by
    intro n; funext t ω; simp [stopCoeff, τ]
  refine ⟨fun n A _ => ?_, ?_⟩
  · unfold stoppedTilt
    simp only [hstop]
  · simp [τ]

/-- The normalized coefficient of a Markov drift `f(label, t, x)` evaluated along the
reference process `Y_t = √(2η) W_t`: `θ_t = (√(2η))⁻¹ f(label, t, Y_t)`. -/
def markovCoeff (η : ℝ) (f : H → ℝ → E → E) (t : Icc a b) (ω : Ω) : E :=
  (Real.sqrt (2 * η))⁻¹ • f ω.1 t.val (Real.sqrt (2 * η) • brownianValue t ω)

theorem isProgressive_markovCoeff (hab : a ≤ b) (η : ℝ) (f : H → ℝ → E → E)
    (hf : Measurable (fun p : (H × ℝ) × E => f p.1.1 p.1.2 p.2)) :
    IsProgressive (brownianHistoryFiltration hab) (markovCoeff (a := a) (b := b) (ι := ι) η f) := by
  intro u
  have hY := (isProgressive_brownianValue hab (H := H) (ι := ι)) u
  let : MeasurableSpace Ω := brownianHistoryFiltration hab u
  have hl : Measurable (fun p : Iic u × Ω => p.2.1) :=
    (measurable_label_at hab u (fun l : H => l) measurable_id).comp measurable_snd
  have ht : Measurable (fun p : Iic u × Ω => (p.1.1.val : ℝ)) :=
    measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)
  have hy : Measurable (fun p : Iic u × Ω =>
      Real.sqrt (2 * η) • brownianValue (H := H) (ι := ι) p.1 p.2) := hY.const_smul (Real.sqrt (2 * η))
  exact (hf.comp ((hl.prodMk ht).prodMk hy)).const_smul ((Real.sqrt (2 * η))⁻¹)

/-- Local boundedness of a Markov drift along stopping times at which the reference state is
at most `n` in norm before `τ n`. -/
def markovLocalBound (η : ℝ) {τ : ℕ → Ω → WithTop (Icc a b)} (f : H → ℝ → E → E)
    (hexit : ∀ n (t : Icc a b) ω, (t : WithTop (Icc a b)) < τ n ω →
      ‖Real.sqrt (2 * η) • brownianValue t ω‖ ≤ n)
    (hloc : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ l u x, ‖x‖ ≤ n → ‖f l u x‖ ≤ K) :
    LocalBound τ (markovCoeff (a := a) (b := b) (ι := ι) η f) where
  K n := (Real.sqrt (2 * η))⁻¹ * Classical.choose (hloc n)
  K_nonneg n := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Classical.choose_spec (hloc n)).1
  bound n t ω ht := by
    unfold markovCoeff
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      ((Classical.choose_spec (hloc n)).2 _ _ _ (hexit n t ω ht)) (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- **Drift comparison for Markov drifts** (`lem:drift-comparison` with `f_i(τ, Z_τ)` and
strength `η`): for locally bounded Borel drifts `f₁, f₂` and the laws `Q₁, Q₂` of their
non-explosive solutions (localized by the exit times `τ n` of the reference state from the ball
of radius `n`),
`KL(Q₁ ‖ Q₂) ≤ (1/(4η)) E_{Q₁} ∫ |f₁ - f₂|²(t, Z_t) dt`. -/
theorem drift_comparison_markov (η : ℝ) (hη : 0 < η)
    {τ : ℕ → Ω → WithTop (Icc a b)}
    (hτ : ∀ n, IsStoppingTime (brownianHistoryFiltration hab) (τ n))
    (f₁ f₂ : H → ℝ → E → E)
    (hf₁ : Measurable (fun p : (H × ℝ) × E => f₁ p.1.1 p.1.2 p.2))
    (hf₂ : Measurable (fun p : (H × ℝ) × E => f₂ p.1.1 p.1.2 p.2))
    (hexit : ∀ n (t : Icc a b) ω, (t : WithTop (Icc a b)) < τ n ω →
      ‖Real.sqrt (2 * η) • brownianValue t ω‖ ≤ n)
    (hloc₁ : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ l u x, ‖x‖ ≤ n → ‖f₁ l u x‖ ≤ K)
    (hloc₂ : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ l u x, ‖x‖ ≤ n → ‖f₂ l u x‖ ≤ K)
    (Q₁ Q₂ : Measure Ω) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (h₁ : IsLocalSolutionLaw hab μ hτ (isProgressive_markovCoeff hab η f₁ hf₁)
      (markovLocalBound η f₁ hexit hloc₁) Q₁)
    (h₂ : IsLocalSolutionLaw hab μ hτ (isProgressive_markovCoeff hab η f₂ hf₂)
      (markovLocalBound η f₂ hexit hloc₂) Q₂) :
    klDiv Q₁ Q₂ ≤ ENNReal.ofReal (1 / (4 * η)) * ∫⁻ ω, (∫⁻ t in Icc a b, ENNReal.ofReal
      (‖intervalZero (fun t ω => f₁ ω.1 t.val (Real.sqrt (2 * η) • brownianValue t ω) -
        f₂ ω.1 t.val (Real.sqrt (2 * η) • brownianValue t ω)) t ω‖ ^ 2)) ∂Q₁ := by
  refine (drift_comparison_general hab μ hτ _ _ _ _ Q₁ Q₂ h₁ h₂).trans ?_
  have hs : (Real.sqrt (2 * η)) ^ 2 = 2 * η := Real.sq_sqrt (by positivity)
  have hpt : ∀ (ω : Ω) (t : ℝ), ENNReal.ofReal (‖intervalZero (fun t ω => markovCoeff η f₁ t ω -
      markovCoeff η f₂ t ω) t ω‖ ^ 2) = ENNReal.ofReal (1 / (2 * η)) * ENNReal.ofReal
      (‖intervalZero (fun t ω => f₁ ω.1 t.val (Real.sqrt (2 * η) • brownianValue t ω) -
        f₂ ω.1 t.val (Real.sqrt (2 * η) • brownianValue t ω)) t ω‖ ^ 2) := by
    intro ω t
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    by_cases ht : t ∈ Icc a b
    · simp only [intervalZero, ht, dite_true, markovCoeff, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, hs]
      ring
    · simp [intervalZero, ht]
  have hint : ∀ ω : Ω, (∫⁻ t in Icc a b, ENNReal.ofReal (‖intervalZero (fun t ω => markovCoeff η f₁ t ω -
      markovCoeff η f₂ t ω) t ω‖ ^ 2)) = ENNReal.ofReal (1 / (2 * η)) *
      ∫⁻ t in Icc a b, ENNReal.ofReal
      (‖intervalZero (fun t ω => f₁ ω.1 t.val (Real.sqrt (2 * η) • brownianValue t ω) -
        f₂ ω.1 t.val (Real.sqrt (2 * η) • brownianValue t ω)) t ω‖ ^ 2) := by
    intro ω
    simp_rw [hpt ω]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  simp_rw [hint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  refine le_of_eq ?_
  congr 2
  field_simp
  ring

end Main

end SqrtDiffusion.Algorithm.V3General
