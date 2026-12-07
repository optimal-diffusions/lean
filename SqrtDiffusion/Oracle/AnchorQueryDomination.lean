import SqrtDiffusion.Oracle.GaussianQueryLaw

/-! # Retained anchor queries from pre-draw nominal domination

The history measure is unnormalized and may already contain a retained weight.
Only its own almost-everywhere displacement margin is used. The nominal law
must be dominated before the fresh Gaussian, independently of this query.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def anchorDisplacement (a : ℝ) (Δ : E) : E := (Real.sqrt a)⁻¹ • Δ

lemma norm_sq_anchorDisplacement (a : ℝ) (ha : 0 < a) (Δ : E) :
    ‖anchorDisplacement a Δ‖ ^ 2 = ‖Δ‖ ^ 2 / a := by
  unfold anchorDisplacement
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt ha.le]
  ring

def anchorQueryRetention (a : ℝ) (Δ : H → E) : Set (H × E) :=
  {p | ⟪p.2, anchorDisplacement a (Δ p.1)⟫ ≤ 1}

def displacedAnchorQuery (a : ℝ) (barX Δ : H → E) (p : H × E) : E :=
  anchorQuery a (barX p.1 + Δ p.1) p.2

lemma measurableSet_anchorQueryRetention (a : ℝ) (Δ : H → E) (hΔ : Measurable Δ) :
    MeasurableSet (anchorQueryRetention a Δ) := by
  unfold anchorQueryRetention anchorDisplacement
  measurability

lemma measurable_displacedAnchorQuery (a : ℝ) (barX Δ : H → E)
    (hx : Measurable barX) (hΔ : Measurable Δ) : Measurable (displacedAnchorQuery a barX Δ) := by
  unfold displacedAnchorQuery anchorQuery
  fun_prop

lemma displaced_anchor_fixed_law_le (a L c : ℝ) (ha : 0 < a) (barX Δ : E)
    (hΔ : ‖Δ‖ ^ 2 / a ≤ c / L) :
    ((γ).restrict (retainedGaussianTranslation (anchorDisplacement a Δ))).map
      (fun g => anchorQuery a (barX + Δ) g) ≤
    ENNReal.ofReal (Real.exp (1 + c / (2 * L))) •
      (γ).map (fun g => anchorQuery a barX g) := by
  let ζ := anchorDisplacement a Δ
  have hζ : ‖ζ‖ ^ 2 ≤ c / L := by simpa [ζ, norm_sq_anchorDisplacement a ha Δ] using hΔ
  have halg (g : E) : anchorQuery a (barX + Δ) g = anchorQuery a barX (ζ + g) := by
    unfold anchorQuery ζ anchorDisplacement
    simp only [smul_add, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne', one_smul]
    module
  have h := Measure.map_mono (shifted_retained_gaussian_le ζ)
    (show Measurable (fun g => anchorQuery a barX g) from by unfold anchorQuery; fun_prop)
  rw [Measure.map_map (by unfold anchorQuery; fun_prop) (by fun_prop),
    Measure.map_smul _ (by unfold anchorQuery; fun_prop)] at h
  have he : (fun g => anchorQuery a barX (ζ + g)) = (fun g => anchorQuery a (barX + Δ) g) :=
    funext (fun g => (halg g).symm)
  change ((γ).restrict (retainedGaussianTranslation ζ)).map
    (fun g => anchorQuery a barX (ζ + g)) ≤ _ at h
  rw [he] at h
  apply h.trans
  have hscale : ENNReal.ofReal (Real.exp (1 + ‖ζ‖ ^ 2 / 2)) ≤
      ENNReal.ofReal (Real.exp (1 + c / (2 * L))) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hediv : c / (2 * L) = (c / L) / 2 := by ring
    rw [hediv]
    linarith
  apply Measure.le_iff.mpr
  intro B _
  simp only [Measure.smul_apply]
  exact mul_le_mul' hscale le_rfl

theorem anchor_query_exception_mass (μ : Measure H) [IsFiniteMeasure μ]
    (a L c : ℝ) (ha : 0 < a) (hL : 0 < L) (hc : 0 < c)
    (Δ : H → E) (hΔ : Measurable Δ)
    (hsmall : ∀ᵐ h ∂μ, ‖Δ h‖ ^ 2 / a ≤ c / L) :
    (μ.prod γ) (anchorQueryRetention a Δ)ᶜ ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) := by
  rw [Measure.prod_apply (measurableSet_anchorQueryRetention a Δ hΔ).compl]
  calc
    _ ≤ ∫⁻ _ : H, ENNReal.ofReal (Real.exp (-L / (2 * c))) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hsmall] with h hh
      have hz : ‖anchorDisplacement a (Δ h)‖ ^ 2 ≤ c / L := by
        rw [norm_sq_anchorDisplacement a ha]
        exact hh
      simpa [anchorQueryRetention, Set.compl_ofPred, not_le] using
        gaussian_translation_exception_bound (anchorDisplacement a (Δ h)) L c hL hc hz
    _ = _ := by rw [lintegral_const]; exact mul_comm _ _

/-- Actual retained query domination, using only a pre-draw nominal-law premise. -/
theorem retained_anchor_query_domination (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (u a L c C0 : ℝ)
    (ha : 0 < a) (_hL : 0 < L) (_hc : 0 < c) (hC0 : 0 ≤ C0)
    (barX Δ : H → E) (hx : Measurable barX) (hΔ : Measurable Δ)
    (hsmall : ∀ᵐ h ∂μ, ‖Δ h‖ ^ 2 / a ≤ c / L)
    (hnom : μ.map barX ≤ ENNReal.ofReal C0 • Channel.outputLaw prior u) :
    ((μ.prod γ).restrict (anchorQueryRetention a Δ)).map (displacedAnchorQuery a barX Δ) ≤
      ENNReal.ofReal (C0 * Real.exp (1 + c / (2 * L))) •
        Channel.outputLaw prior (u - Real.log (queryScale a)) := by
  let Q0 : H × E → E := fun p => anchorQuery a (barX p.1) p.2
  have hQ0 : Measurable Q0 := by unfold Q0 anchorQuery; fun_prop
  have hQ := measurable_displacedAnchorQuery a barX Δ hx hΔ
  have hA := measurableSet_anchorQueryRetention a Δ hΔ
  have hrelative : ((μ.prod γ).restrict (anchorQueryRetention a Δ)).map
      (displacedAnchorQuery a barX Δ) ≤
      ENNReal.ofReal (Real.exp (1 + c / (2 * L))) • (μ.prod γ).map Q0 := by
    apply Measure.le_iff.mpr
    intro B hB
    rw [Measure.map_apply hQ hB, Measure.restrict_apply (hB.preimage hQ),
      Measure.prod_apply ((hB.preimage hQ).inter hA), Measure.smul_apply,
      Measure.map_apply hQ0 hB, Measure.prod_apply (hB.preimage hQ0),
      smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hsmall] with h hh
    have hfix := Measure.le_iff.mp (displaced_anchor_fixed_law_le a L c ha (barX h) (Δ h) hh) B hB
    rw [Measure.map_apply (by unfold anchorQuery; fun_prop) hB,
      Measure.restrict_apply (hB.preimage (by unfold anchorQuery; fun_prop)),
      Measure.smul_apply, Measure.map_apply (by unfold anchorQuery; fun_prop) hB] at hfix
    simpa [Q0, displacedAnchorQuery, anchorQueryRetention, retainedGaussianTranslation,
      Set.preimage, Set.inter_def] using hfix
  have hprodmap : (μ.map barX).prod γ = (μ.prod γ).map (Prod.map barX id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ γ hx measurable_id
  have hQref : (μ.prod γ).map Q0 = ((μ.map barX).prod γ).map
      (fun p : E × E => anchorQuery a p.1 p.2) := by
    rw [hprodmap, Measure.map_map (by unfold anchorQuery; fun_prop) (by fun_prop)]
    rfl
  have hreference : (μ.prod γ).map Q0 ≤ ENNReal.ofReal C0 •
      Channel.outputLaw prior (u - Real.log (queryScale a)) := by
    rw [hQref]
    have h := Measure.map_mono (Measure.prod_mono (ν := γ) (ν' := γ) hnom le_rfl)
      (show Measurable (fun p : E × E => anchorQuery a p.1 p.2) from by unfold anchorQuery; fun_prop)
    rw [Measure.prod_smul_left, Measure.map_smul _ (by unfold anchorQuery; fun_prop),
      anchor_query_reference_law prior u a ha] at h
    exact h
  apply hrelative.trans
  calc
    _ ≤ ENNReal.ofReal (Real.exp (1 + c / (2 * L))) • (ENNReal.ofReal C0 •
        Channel.outputLaw prior (u - Real.log (queryScale a))) := by gcongr
    _ = _ := by rw [smul_smul, mul_comm, ← ENNReal.ofReal_mul hC0]

end SqrtDiffusion.Oracle
