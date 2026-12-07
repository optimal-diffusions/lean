import SqrtDiffusion.Algorithm.V3CorrectorExitProb
import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedPhysicalWeakSolution
import SqrtDiffusion.Diffusion.PosteriorLinearGrowth

/-!
# Non-explosion of the clipped corrector states, uniformly in the clipping radius

For the exact score the physical state `Z` of the clipped corrector (`physicalState`) solves
`Z_t = z + √(2η) B_t + ∫_0^t b` with the literal physical drift `b = physicalDrift`
(`physicalState_integralEquation`).  The posterior mean has linear growth
(`Diffusion.posteriorMean_linear_growth`) and the clipping does not increase norms, so
`‖b_u‖ ≤ c₀ + c₁ ‖Z_u‖` with constants independent of the clipping radius and of the path.  The Grönwall
inequality (`norm_le_mul_exp_of_integral_le`) gives the pathwise bound
`sup_t ‖Z_t‖ ≤ N(‖z‖ + √(2η) ‖B‖)` (`norm_physicalState_le`).  The guiding mean `M = retardedMean`
is bounded on `[0, h]` for fixed data (`exists_norm_retardedMean_le`).
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Predictor
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage

universe u v
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)

theorem exists_norm_le_of_continuous {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Continuous g) (T : ℝ) : ∃ A, ∀ t ∈ Icc 0 T, ‖g t‖ ≤ A := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, hC⟩

omit [Fintype ι] in
theorem norm_ite_le {E : Type*} [NormedAddCommGroup E] (p : Prop) [Decidable p] (x : E) :
    ‖if p then x else 0‖ ≤ ‖x‖ := by
  split_ifs <;> simp

/-- The stored derivative along a continuous time change is bounded on a compact interval. -/
theorem exists_norm_correctorStoredDerivative_comp_le (m : EuclideanSpace ℝ ι)
    (stored : CorrectorStored J ι) {q : ℝ → ℝ} (hq : Continuous q) (T : ℝ) :
    ∃ A, ∀ t ∈ Icc 0 T, ‖correctorStoredDerivative hJ s h m stored (q t)‖ ≤ A := by
  have he : Continuous (fun t => Real.exp (q t - s) • m) :=
    (Real.continuous_exp.comp (hq.sub continuous_const)).smul continuous_const
  have hp (a b : ℝ) (v : Fin J → EuclideanSpace ℝ ι) :
      Continuous (fun t => lobattoInterpolate hJ a b v (q t)) :=
    (continuous_lobattoInterpolate hJ a b v).comp hq
  obtain ⟨A0, hA0⟩ := exists_norm_le_of_continuous he T
  rcases stored with stored | stored
  · cases stored with
    | none =>
      refine ⟨A0, fun t ht => ?_⟩
      simpa [correctorStoredDerivative, fineStoredDerivative] using hA0 t ht
    | some v =>
      obtain ⟨A1, hA1⟩ := exists_norm_le_of_continuous (hp s (s + h) v) T
      refine ⟨A0 + A1, fun t ht => ?_⟩
      simp only [correctorStoredDerivative, fineStoredDerivative, Sum.elim_inl]
      exact (norm_add_le _ _).trans (add_le_add (hA0 t ht) (hA1 t ht))
  · cases stored with
    | none =>
      refine ⟨A0, fun t ht => ?_⟩
      simpa [correctorStoredDerivative, coarseStoredDerivative] using hA0 t ht
    | some values =>
      have hc : ∃ B, ∀ t ∈ Icc 0 T, ‖coarseSelectedCorrection hJ s h values (q t)‖ ≤ B := by
        let L : Fin J → ℝ → EuclideanSpace ℝ ι := fun i t =>
          lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
            (directCoarseEndpoint J s h i.succ) (values i) (q t)
        have hL : ∀ i, ∃ C, ∀ t ∈ Icc 0 T, ‖L i t‖ ≤ C := fun i =>
          exists_norm_le_of_continuous (hp _ _ _) T
        choose C hC using hL
        obtain ⟨A2, hA2⟩ := exists_norm_le_of_continuous
          (hp (directCoarseEndpoint J s h (⟨J - 1, by omega⟩ : Fin J).castSucc)
            (directCoarseEndpoint J s h (⟨J - 1, by omega⟩ : Fin J).succ) (values ⟨J - 1, by omega⟩)) T
        refine ⟨max A2 (∑ i, C i), fun t ht => ?_⟩
        unfold coarseSelectedCorrection
        split_ifs with hq1
        · exact (hA2 t ht).trans (le_max_left _ _)
        · refine le_trans ?_ (le_max_right _ _)
          unfold correctorPanelSum
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact (norm_ite_le _ _).trans (hC i t ht)
      obtain ⟨B, hB⟩ := hc
      refine ⟨A0 + B, fun t ht => ?_⟩
      simp only [correctorStoredDerivative, coarseStoredDerivative, Sum.elim_inr]
      exact (norm_add_le _ _).trans (add_le_add (hA0 t ht) (hB t ht))

/-- For fixed data the guiding mean `retardedMean` is bounded on `[0, h]`. -/
theorem exists_norm_retardedMean_le (m : EuclideanSpace ℝ ι) (stored : CorrectorStored J ι) :
    ∃ A, 0 ≤ A ∧ ∀ τ ∈ Icc 0 h, ‖retardedMean hJ s h eta m stored τ‖ ≤ A := by
  obtain ⟨A, hA⟩ := exists_norm_correctorStoredDerivative_comp_le hJ s h m stored
    (q := fun t => s + (1 - eta) * t) (by fun_prop) h
  obtain ⟨E, hE⟩ := exists_norm_le_of_continuous
    (g := fun t => Real.exp (eta * t)) (by fun_prop) h
  refine ⟨|E| * |A|, by positivity, fun τ hτ => ?_⟩
  rw [retardedMean, norm_smul]
  have h2 := hA τ hτ
  exact mul_le_mul (by simpa [Real.norm_eq_abs] using (hE τ hτ).trans (le_abs_self _))
    (h2.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)

/-- For fixed data the unlagged guiding mean is bounded on the elapsed-time interval `[0, h]`. -/
theorem exists_norm_guidingMean_le (z m : EuclideanSpace ℝ ι)
    (stored : CorrectorStored J ι) :
    ∃ A, 0 ≤ A ∧ ∀ τ ∈ Icc 0 h,
      ‖correctorGuidingMean hJ s h eta z m stored (s + τ)‖ ≤ A := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_correctorGuidingMean_le hJ s h eta z m stored
  exact ⟨A, hA0, fun τ hτ => hA (s + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩


section PathBound

variable {H : Type v} [MeasurableSpace H]
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hm' : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (R : ℝ) (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)

/-- The constants of the linear growth bound of the clipped physical drift. -/
def growthC0 (eta AM rho : ℝ) : ℝ := (1 + eta) * (2 * AM + 6 * (rho + 1))

def growthC1 (eta : ℝ) : ℝ := 6 * (1 + eta) + eta

/-- The pathwise bound of the physical state through the Grönwall inequality. -/
def growthBound (h eta AM rho x : ℝ) : ℝ :=
  x + h * (growthC0 eta AM rho + growthC1 eta * x) * Real.exp (growthC1 eta * h)

/-- The radius at which clipping of the exact remaining drift becomes inactive along bounded paths. -/
def clipThreshold (h eta AM rho x : ℝ) : ℝ :=
  (1 + eta) * (6 * (growthBound h eta AM rho x + rho + 1) + AM)

omit [Fintype ι] in
theorem growthC1_pos (heta : 0 < eta) : 0 < growthC1 eta := by
  unfold growthC1; positivity

omit [MeasurableSpace H] in
theorem physicalStateReal_eq_of_mem (ω : H × VectorPath 0 (correctorClock eta h) ι)
    {u : ℝ} (hu : u ∈ Icc 0 h) :
    physicalStateReal hJ s h eta z m stored heta hh ω u =
      physicalState hJ s h eta z m stored heta hh ω ⟨u, hu⟩ := by
  unfold physicalStateReal physicalState
  rfl

omit [MeasurableSpace H] in
include hD hm' heta in
/-- The remaining drift evaluated along a point `x` at physical time `s + u`. -/
theorem norm_remaining_exact_le (M : EuclideanSpace ℝ ι) {u : ℝ} (hu : u ≤ h)
    (x : EuclideanSpace ℝ ι) :
    ‖(1 + eta) • (Channel.posteriorMean prior (s + u) x - M)‖ ≤
      (1 + eta) * (6 * (‖x‖ + signalGrowthRadius (s + h) D + 1) + ‖M‖) := by
  rw [norm_smul_of_nonneg (by linarith : 0 ≤ 1 + eta)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by linarith)
  have := posteriorMean_linear_growth prior hD hm' (s + h) (u := s + u) (by linarith) x
  linarith

omit [MeasurableSpace H] in
include hD hm' heta hR in
theorem norm_physicalDrift_exact_le (ω : H × VectorPath 0 (correctorClock eta h) ι) (AM : ℝ)
    (hAM : ∀ τ ∈ Icc 0 h,
      ‖correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + τ)‖ ≤ AM)
    {u : ℝ} (hu : u ∈ Icc 0 h) :
    ‖physicalDrift hJ s h eta R z m stored (exactVarianceScore prior) heta hh ω u‖ ≤
      growthC0 eta AM (signalGrowthRadius (s + h) D) +
        growthC1 eta * ‖physicalState hJ s h eta z m stored heta hh ω ⟨u, hu⟩‖ := by
  have hM := hAM u hu
  set X := physicalState hJ s h eta z m stored heta hh ω ⟨u, hu⟩ with hX
  set M := correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u) with hMdef
  set ρ := signalGrowthRadius (s + h) D with hρ
  have hclip := norm_correctorClip_le_self hR
    ((1 + eta) • (Oracle.normalizedField (exactVarianceScore prior) (s + u) X - M))
  rw [normalizedField_exactVarianceScore] at hclip
  have hrem := norm_remaining_exact_le s h eta prior hD hm' heta M hu.2 X
  have hdrift : physicalDrift hJ s h eta R z m stored (exactVarianceScore prior) heta hh ω u =
      (1 + eta) • M - eta • X +
        correctorClip R ((1 + eta) • (Channel.posteriorMean prior (s + u) X - M)) := by
    unfold physicalDrift
    rw [physicalStateReal_eq_of_mem hJ s h eta z m stored heta hh ω hu, normalizedField_exactVarianceScore]
  rw [hdrift]
  have hρ0 : 0 ≤ ρ := (signalGrowthRadius_pos (s + h) hD).le
  have h1 : ‖(1 + eta) • M - eta • X‖ ≤ (1 + eta) * ‖M‖ + eta * ‖X‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul_of_nonneg (by linarith : 0 ≤ 1 + eta), norm_smul_of_nonneg heta.le]
  calc _ ≤ ‖(1 + eta) • M - eta • X‖ + ‖correctorClip R ((1 + eta) • (Channel.posteriorMean prior (s + u) X - M))‖ :=
        norm_add_le _ _
    _ ≤ ((1 + eta) * ‖M‖ + eta * ‖X‖) + (1 + eta) * (6 * (‖X‖ + ρ + 1) + ‖M‖) :=
        add_le_add h1 (hclip.trans hrem)
    _ ≤ _ := by
        unfold growthC0 growthC1
        have := norm_nonneg X
        have := norm_nonneg M
        nlinarith [mul_nonneg heta.le (norm_nonneg X), mul_nonneg heta.le (norm_nonneg M)]


variable (hscore : Measurable (Function.uncurry (exactVarianceScore prior)))

include hD hm' hscore hz hm hp in
/-- **Non-explosion of the clipped corrector states.**  For every clipping radius `R ≥ 0` and every
raw path `ω`, the physical state stays below `N(‖z‖ + √(2η) ‖B‖)`, where `B` is the physical noise. -/
theorem norm_physicalState_le (ω : H × VectorPath 0 (correctorClock eta h) ι) (AM : ℝ)
    (hAM : ∀ τ ∈ Icc 0 h,
      ‖correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + τ)‖ ≤ AM)
    (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R) (t : Icc 0 h) :
    ‖physicalState hJ s h eta z m stored heta hh ω t‖ ≤
      growthBound h eta AM (signalGrowthRadius (s + h) D)
        (‖z ω.1‖ + Real.sqrt (2 * eta) *
          ‖physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp hscore ω‖) := by
  set Zp := physicalState hJ s h eta z m stored heta hh ω with hZp
  set B := physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp hscore ω
    with hB
  set ρ := signalGrowthRadius (s + h) D with hρ
  set x := ‖z ω.1‖ + Real.sqrt (2 * eta) * ‖B‖ with hx
  set c0 := growthC0 eta AM ρ with hc0
  set c1 := growthC1 eta with hc1
  have hAM0 : 0 ≤ AM := (norm_nonneg _).trans (hAM 0 ⟨le_rfl, hh⟩)
  have hρ0 : 0 ≤ ρ := (signalGrowthRadius_pos (s + h) hD).le
  have hc1p : 0 < c1 := growthC1_pos eta heta
  have hc0p : 0 ≤ c0 := by rw [hc0]; unfold growthC0; positivity
  have hx0 : 0 ≤ x := by positivity
  have hsq : 0 ≤ Real.sqrt (2 * eta) := Real.sqrt_nonneg _
  have hEq := physicalState_integralEquation hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR
    hz hm hp hscore ω
  have hBn : ∀ u : Icc 0 h, ‖B u‖ ≤ ‖B‖ := fun u => B.norm_coe_le_norm u
  let V : ℝ → EuclideanSpace ℝ ι := fun u =>
    Zp (projIcc 0 h hh u) - z ω.1 - Real.sqrt (2 * eta) • B (projIcc 0 h hh u)
  have hVc : Continuous V := by
    have hZc : Continuous Zp := continuous_physicalState hJ s h eta z m stored heta hh ω
    have hp' : Continuous (projIcc (0 : ℝ) h hh) := continuous_projIcc
    exact ((hZc.comp hp').sub continuous_const).sub ((B.continuous.comp hp').const_smul (Real.sqrt (2 * eta)))
  have hVeq : ∀ u ∈ Icc 0 h, V u = ∫ r in (0 : ℝ)..u,
      physicalDrift hJ s h eta R z m stored (exactVarianceScore prior) heta hh ω r := by
    intro u hu
    have := hEq ⟨u, hu⟩
    change Zp ⟨u, hu⟩ = z ω.1 + Real.sqrt (2 * eta) • B ⟨u, hu⟩ + _ at this
    simp only [V, projIcc_of_mem hh hu]
    rw [this]
    abel
  have hbd : ∀ u (hu : u ∈ Icc 0 h), ‖physicalDrift hJ s h eta R z m stored (exactVarianceScore prior) heta hh ω u‖ ≤
      c0 + c1 * ‖Zp ⟨u, hu⟩‖ := fun u hu =>
    norm_physicalDrift_exact_le hJ s h eta z m stored prior hD hm' R heta hh hR ω AM hAM hu
  have hZV : ∀ u (hu : u ∈ Icc 0 h), ‖Zp ⟨u, hu⟩‖ ≤ ‖V u‖ + x := by
    intro u hu
    have e1 : Zp ⟨u, hu⟩ = V u + z ω.1 + Real.sqrt (2 * eta) • B ⟨u, hu⟩ := by
      simp only [V, projIcc_of_mem hh hu]; abel
    rw [e1]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul_of_nonneg hsq]
    have := hBn ⟨u, hu⟩
    nlinarith [mul_le_mul_of_nonneg_left this hsq]
  have hineq : ∀ t ∈ Icc 0 h, ‖V t‖ ≤ h * (c0 + c1 * x) + c1 * ∫ u in (0 : ℝ)..t, ‖V u‖ := by
    intro t ht
    rw [hVeq t ht]
    have hint : IntervalIntegrable (physicalDrift hJ s h eta R z m stored (exactVarianceScore prior) heta hh ω)
        volume 0 t :=
      intervalIntegrable_physicalDrift hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp
        hscore ω ⟨t, ht⟩
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have hVi : IntervalIntegrable (fun u => ‖V u‖) volume 0 t :=
      (hVc.norm).intervalIntegrable 0 t
    have hmono : (∫ u in (0 : ℝ)..t, ‖physicalDrift hJ s h eta R z m stored (exactVarianceScore prior)
        heta hh ω u‖) ≤ ∫ u in (0 : ℝ)..t, ((c0 + c1 * x) + c1 * ‖V u‖) := by
      apply intervalIntegral.integral_mono_on ht.1 hint.norm
      · exact (continuous_const.add (continuous_const.mul hVc.norm)).intervalIntegrable 0 t
      · intro u hu
        have huh : u ∈ Icc 0 h := ⟨hu.1, hu.2.trans ht.2⟩
        have := hbd u huh
        have h2 := hZV u huh
        nlinarith [mul_le_mul_of_nonneg_left h2 hc1p.le]
    refine hmono.trans ?_
    rw [intervalIntegral.integral_add (f := fun _ => c0 + c1 * x) (g := fun u => c1 * ‖V u‖)
      (continuous_const.intervalIntegrable 0 t)
      ((continuous_const.mul hVc.norm).intervalIntegrable 0 t), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    simp only [sub_zero, smul_eq_mul]
    have : t * (c0 + c1 * x) ≤ h * (c0 + c1 * x) :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    linarith
  have hG := norm_le_mul_exp_of_integral_le (T := h) hc1p (a := h * (c0 + c1 * x))
    (by positivity) V hVc hineq t t.2
  have hVt : V t = Zp t - z ω.1 - Real.sqrt (2 * eta) • B t := by
    simp only [V, projIcc_of_mem hh t.2]
  have e1 : Zp t = V t + z ω.1 + Real.sqrt (2 * eta) • B t := by rw [hVt]; abel
  rw [e1]
  refine (norm_add₃_le).trans ?_
  rw [norm_smul_of_nonneg hsq]
  have := mul_le_mul_of_nonneg_left (hBn t) hsq
  unfold growthBound
  nlinarith [hG]

end PathBound

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
