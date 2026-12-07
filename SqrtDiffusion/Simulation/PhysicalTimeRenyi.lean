import SqrtDiffusion.Simulation.PhysicalTimeOutputError
import SqrtDiffusion.Simulation.NestedOneCoinRenyi

/-! Order-two target-to-implemented Renyi control for the physical sampler.
The target is independently identified by a physical forward equation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

local instance (d m : ℕ) : StandardBorelSpace (Seed d m) := by
  let : StandardBorelSpace (Fin m → StepSeed d) :=
    @StandardBorelSpace.pi_countable (Fin m) inferInstance (fun _ => StepSeed d)
      (fun _ => inferInstance) (fun _ => inferInstance)
  let : StandardBorelSpace (GaussianCoinSeed × E d) := StandardBorelSpace.prod
  let : StandardBorelSpace (E d × GaussianCoinSeed × E d) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

/-- The real density represents the actual positive-horizon output law. -/
theorem outputLaw_real_density (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    outputLaw d m f eta alpha t gamma =
      (referenceLaw d eta alpha gamma 0 t (gamma 0)).withDensity
        (fun y => ENNReal.ofReal (realOutputDensity d m f eta alpha t gamma y)) := by
  let A := seedAcceptWeight d m f eta alpha t gamma
  have hmU := measurable_seedStatistic d m f hf eta alpha t gamma hg
  have hmA : Measurable A := measurable_const.min (measurable_const.max (hmU.sub_const (1/2)))
  have hAnon : ∀ w, 0 ≤ A w := fun w => (acceptance_mem _).1
  have hAle : ∀ w, A w ≤ 1 := fun w => (acceptance_mem _).2
  have hIA : Integrable A (seedLaw d m) := by
    apply Integrable.of_bound hmA.aestronglyMeasurable 1
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hAnon w)]; exact hAle w
  have hLA : (∫⁻ w, ENNReal.ofReal (A w) ∂seedLaw d m) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : Seed d m, (1:ℝ≥0∞) ∂seedLaw d m :=
        lintegral_mono fun w => ENNReal.ofReal_le_one.mpr (hAle w)
      _ = 1 := by simp
  have hAint : ENNReal.ofReal (∫ w, A w ∂seedLaw d m) =
      ∫⁻ w, ENNReal.ofReal (A w) ∂seedLaw d m :=
    ofReal_integral_eq_lintegral_ofReal hIA (Eventually.of_forall hAnon)
  have hAmean : (∫ w, A w ∂seedLaw d m) ≤ 1 := ENNReal.ofReal_le_one.mp (by rw [hAint]; exact hLA)
  have hrej : (∫⁻ w, 1 - ENNReal.ofReal (seedAcceptWeight d m f eta alpha t gamma w) ∂seedLaw d m) =
      1 - ∫⁻ w, ENNReal.ofReal (seedAcceptWeight d m f eta alpha t gamma w) ∂seedLaw d m :=
    seed_rejectionMass_eq d m f hf eta alpha t gamma hg
  rw [outputLaw_conditional_density d m f hf eta alpha t heta halpha ht gamma hg,hrej]
  congr 1
  funext y
  have hC : conditionalSeedAcceptance d m f eta alpha t gamma y ≤ 1 := by
    unfold conditionalSeedAcceptance
    calc
      _ ≤ ∫⁻ _ : Seed d m, (1:ℝ≥0∞) ∂condDistrib id (proposalEndpoint d m f eta alpha t gamma) (seedLaw d m) y :=
        lintegral_mono fun w => ENNReal.ofReal_le_one.mpr (hAle w)
      _ = 1 := by simp
  have hCfin := ne_top_of_le_ne_top ENNReal.one_ne_top hC
  change conditionalSeedAcceptance d m f eta alpha t gamma y +
    (1-∫⁻ w, ENNReal.ofReal (A w) ∂seedLaw d m) = _
  rw [← hAint]
  unfold realOutputDensity
  rw [show (conditionalSeedAcceptance d m f eta alpha t gamma y).toReal + 1 -
      ∫ w, A w ∂seedLaw d m = (conditionalSeedAcceptance d m f eta alpha t gamma y).toReal +
      (1-∫ w, A w ∂seedLaw d m) by ring]
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr hAmean),
    ENNReal.ofReal_toReal hCfin]
  congr 1
  simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_sub (p := (1:ℝ)) (q := ∫ w, A w ∂seedLaw d m)
    (integral_nonneg hAnon)).symm

/-- The implemented density denominator is pointwise at least one quarter. -/
theorem realOutputDensity_ge_quarter (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hb : 0 ≤ beta) (hp : 2 ≤ p) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) (gamma : ℝ → E d) (hg : Measurable gamma)
    (hsmall : momentFactor eta H beta p ≤ 1/5) (y : E d) :
    1/4 ≤ realOutputDensity d m f eta alpha t gamma y := by
  let A := seedAcceptWeight d m f eta alpha t gamma
  have hmU := measurable_seedStatistic d m f hf eta alpha t gamma hg
  have hmA : Measurable A := measurable_const.min (measurable_const.max (hmU.sub_const (1/2)))
  have hAnon : ∀ w, 0 ≤ A w := fun w => (acceptance_mem _).1
  have hAle : ∀ w, A w ≤ 1 := fun w => (acceptance_mem _).2
  have hIA : Integrable A (seedLaw d m) := by
    apply Integrable.of_bound hmA.aestronglyMeasurable 1
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hAnon w)]; exact hAle w
  have hLA : (∫⁻ w, ENNReal.ofReal (A w) ∂seedLaw d m) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : Seed d m, (1:ℝ≥0∞) ∂seedLaw d m :=
        lintegral_mono fun w => ENNReal.ofReal_le_one.mpr (hAle w)
      _ = 1 := by simp
  have hAint : ENNReal.ofReal (∫ w, A w ∂seedLaw d m) =
      ∫⁻ w, ENNReal.ofReal (A w) ∂seedLaw d m :=
    ofReal_integral_eq_lintegral_ofReal hIA (Eventually.of_forall hAnon)
  have hAmean : (∫ w, A w ∂seedLaw d m) ≤ 1 := ENNReal.ofReal_le_one.mp (by rw [hAint]; exact hLA)
  have hR := seedStatistic_rejectionMass_ge d m f hf beta p hb hp hfb heta halpha t ht gamma hg hsmall
  rw [seed_rejectionMass_eq d m f hf eta alpha t gamma hg] at hR
  change ENNReal.ofReal (1/4:ℝ) ≤ 1-∫⁻ w, ENNReal.ofReal (A w) ∂seedLaw d m at hR
  rw [← hAint,← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (integral_nonneg hAnon)] at hR
  have hreal : (1/4:ℝ) ≤ 1-∫ w, A w ∂seedLaw d m :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hAmean)).mp hR
  unfold realOutputDensity
  have hC := ENNReal.toReal_nonneg (a := conditionalSeedAcceptance d m f eta alpha t gamma y)
  dsimp [A] at hreal
  linarith

private theorem integral_centered_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → ℝ)
    (he : Integrable e μ) (he2 : Integrable (fun y => (e y)^2) μ) :
    Integrable (fun y => (e y-∫ z, e z ∂μ)^2) μ ∧
    (∫ y, (e y-∫ z, e z ∂μ)^2 ∂μ) ≤ ∫ y, (e y)^2 ∂μ := by
  let c := ∫ z, e z ∂μ
  have hi : Integrable (fun y => (e y)^2 - 2*c*e y + c^2) μ :=
    (he2.sub (he.const_mul (2*c))).add (integrable_const _)
  have heq : (fun y => (e y-c)^2) = (fun y => (e y)^2 - 2*c*e y + c^2) := by
    funext y; ring
  refine ⟨by rw [heq]; exact hi,?_⟩
  change (∫ y, (e y-c)^2 ∂μ) ≤ _
  rw [heq]
  have hadd := integral_add (he2.sub (he.const_mul (2*c))) (integrable_const (c^2))
  simp only [Pi.sub_apply] at hadd
  rw [hadd,integral_sub he2 (he.const_mul (2*c)),integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  change (∫ y, (e y)^2 ∂μ) - 2*c*c+c^2 ≤ _
  nlinarith [sq_nonneg c]

/-- Centering does not increase the actual conditional clipping-square budget. -/
theorem conditionalSeedClippingError_centered_sq_le (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hb : 0 ≤ beta) (hp : 2 ≤ p) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) (gamma : ℝ → E d) (hg : Measurable gamma)
    (hsmall : momentFactor eta H beta p ≤ 1/5) :
    let G := referenceLaw d eta alpha gamma 0 t (gamma 0)
    let C := conditionalSeedClippingError d m f eta alpha t gamma
    Integrable (fun y => (C y - ∫ z, C z ∂G)^2) G ∧
      (∫ y, (C y - ∫ z, C z ∂G)^2 ∂G) ≤ (2:ℝ)^(-p-2) := by
  dsimp only
  have hm := seedStatistic_integral_eq_one d m f hf beta hb hfb heta halpha t ht.1 gamma hg
  have hi := (realOutputDensity_centered d m f hf eta alpha t heta halpha ht.1 gamma hg hm.1 hm.2).1
  have hs := conditionalSeedClippingError_sq_integral_le d m f hf beta p hb hp hfb
    heta halpha t ht gamma hg hsmall
  have hc := integral_centered_sq_le (referenceLaw d eta alpha gamma 0 t (gamma 0)) _ hi hs.1
  exact ⟨hc.1,hc.2.trans hs.2⟩


private theorem rn_square_log_le_weighted_error {Ω : Type*} [MeasurableSpace Ω]
    (G P Q : Measure Ω) [IsProbabilityMeasure G] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F K : Ω → ℝ) (hFm : Measurable F) (hKm : Measurable K)
    (hFn : ∀ᵐ y ∂G, 0 ≤ F y) (hKp : ∀ y, 0 < K y)
    (hFi : Integrable F G) (hKi : Integrable K G)
    (hFmass : (∫ y, F y ∂G) = 1) (hKmass : (∫ y, K y ∂G) = 1)
    (hP : P = G.withDensity (fun y => ENNReal.ofReal (F y)))
    (hQ : Q = G.withDensity (fun y => ENNReal.ofReal (K y)))
    (herror : Integrable (fun y => (F y-K y)^2/K y) G) :
    P ≪ Q ∧ Integrable (fun y => ((P.rnDeriv Q y).toReal)^2) Q ∧
    Real.log (∫ y, ((P.rnDeriv Q y).toReal)^2 ∂Q) ≤ ∫ y, (F y-K y)^2/K y ∂G := by
  have hPG : P ≪ G := by rw [hP]; exact withDensity_absolutelyContinuous _ _
  have hGQ : G ≪ Q := by
    rw [hQ]
    exact withDensity_absolutelyContinuous' hKm.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (hKp y)).ne')
  have hQG : Q ≪ G := by rw [hQ]; exact withDensity_absolutelyContinuous _ _
  have hRN := Measure.rnDeriv_withDensity_right_of_absolutelyContinuous hPG
    hKm.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (hKp y)).ne')
    (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  rw [← hQ] at hRN
  have hRNG : P.rnDeriv G =ᵐ[G] fun y => ENNReal.ofReal (F y) := by
    rw [hP]; exact Measure.rnDeriv_withDensity G hFm.ennreal_ofReal
  have hratio : (fun y => (P.rnDeriv Q y).toReal) =ᵐ[G] fun y => F y/K y := by
    filter_upwards [hRN,hRNG,hFn] with y hy hgy hfy
    rw [hy,hgy,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (hKp y).le,
      ENNReal.toReal_ofReal hfy]
    ring
  have hratioQ := hQG.ae_eq hratio
  have halg (y : Ω) : (F y)^2/K y = (F y-K y)^2/K y + 2*F y-K y := by
    field_simp [(hKp y).ne']; ring
  have hF2 : Integrable (fun y => (F y)^2/K y) G := by
    have hh := (herror.add (hFi.const_mul 2)).sub hKi
    exact hh.congr (Eventually.of_forall fun y => (halg y).symm)
  have hiRatio : Integrable (fun y => (F y/K y)^2) Q := by
    rw [hQ,integrable_withDensity_iff hKm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply hF2.congr
    exact Eventually.of_forall fun y => by
      change (F y)^2/K y = (F y/K y)^2*(ENNReal.ofReal (K y)).toReal
      rw [ENNReal.toReal_ofReal (hKp y).le]
      field_simp [(hKp y).ne']
  have heRN : (fun y => ((P.rnDeriv Q y).toReal)^2) =ᵐ[Q] fun y => (F y/K y)^2 :=
    hratioQ.fun_comp (fun z => z^2)
  have hiRN := hiRatio.congr heRN.symm
  have heq : (∫ y, ((P.rnDeriv Q y).toReal)^2 ∂Q) =
      1 + ∫ y, (F y-K y)^2/K y ∂G := by
    rw [integral_congr_ae heRN,hQ,
      integral_withDensity_eq_integral_toReal_smul hKm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hh : (fun y => (ENNReal.ofReal (K y)).toReal • (F y/K y)^2) =
        (fun y => (F y-K y)^2/K y + 2*F y-K y) := by
      funext y
      rw [ENNReal.toReal_ofReal (hKp y).le,smul_eq_mul]
      rw [← halg y]
      field_simp [(hKp y).ne']
    rw [hh]
    have hsub := integral_sub (herror.add (hFi.const_mul 2)) hKi
    simp only [Pi.add_apply] at hsub
    rw [hsub,integral_add herror (hFi.const_mul 2),integral_const_mul,hFmass,hKmass]
    ring
  refine ⟨hPG.trans hGQ,hiRN,?_⟩
  rw [heq]
  have hn : 0 ≤ ∫ y, (F y-K y)^2/K y ∂G :=
    integral_nonneg fun y => div_nonneg (sq_nonneg _) (hKp y).le
  have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+∫ y, (F y-K y)^2/K y ∂G)
  linarith

section Target
variable (d m : ℕ) (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hb : 0 ≤ beta) (hp : 2 ≤ p) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha) (hH : 0 < H)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (hsmall : momentFactor eta H beta p ≤ 1/5) (hs : 2*beta^2*H/eta ≤ 1/128)
    (r : ℝ → E d → ℝ) (hr : Measurable (Function.uncurry r))
    (hri : ∀ t ∈ Ioc (0:ℝ) H, Integrable (r t) volume)
    (hrb : ∀ t ∈ Ioc (0:ℝ) H, (∫ z, |r t z|) ≤ 1)
    (heq : ∀ t ∈ Ioc (0:ℝ) H, ∀ᵐ y ∂volume,
      r t y = referenceDensity d eta alpha gamma 0 t (gamma 0) y +
        physicalForwardOperator d eta alpha gamma f r 0 t y)

include hf hb hp hfb heta halpha hH hg hsmall hs hr hri hrb heq in
/-- The actual output density error combines the identified physical target tail
and centered clipping, using the same reference measure throughout. -/
theorem realOutputDensity_error_sq :
    let G := referenceLaw d eta alpha gamma 0 H (gamma 0)
    let F := fun y => r H y / referenceDensity d eta alpha gamma 0 H (gamma 0) y
    let K := realOutputDensity d m f eta alpha H gamma
    Integrable (fun y => (F y-K y)^2) G ∧
      (∫ y, (F y-K y)^2 ∂G) ≤ 2*(1/4:ℝ)^m + 2*(2:ℝ)^(-p-2) := by
  dsimp only
  let G := referenceLaw d eta alpha gamma 0 H (gamma 0)
  let q := referenceDensity d eta alpha gamma 0 H (gamma 0)
  let D := r H
  let P := physicalForwardPartial d eta alpha gamma f m H
  let T := fun y => (D y-P y)/q y
  let C := conditionalSeedClippingError d m f eta alpha H gamma
  let E := fun y => C y-∫ z, C z ∂G
  let K := realOutputDensity d m f eta alpha H gamma
  have ht : H ∈ Ioc (0:ℝ) H := ⟨hH,le_rfl⟩
  have htail := physicalForwardTarget_relative_error d heta halpha hb gamma f hg hf hfb
    r hr hri hrb heq hs ht m
  have hm := seedStatistic_integral_eq_one d m f hf beta hb hfb heta halpha H hH.le gamma hg
  have hcenter := realOutputDensity_centered d m f hf eta alpha H heta halpha hH.le gamma hg hm.1 hm.2
  have hclip := conditionalSeedClippingError_centered_sq_le d m f hf beta p hb hp hfb
    heta halpha H ⟨hH.le,le_rfl⟩ gamma hg hsmall
  have hT : MemLp T 2 G := htail.1.trans_lt ENNReal.ofReal_lt_top
  have hTsq := htail.2
  have hEi : Integrable E G := hcenter.1.sub (integrable_const _)
  have hE : MemLp E 2 G := (memLp_two_iff_integrable_sq hEi.aestronglyMeasurable).mpr hclip.1
  have hpartial := conditionalSeedStatistic_eq_partial_ratio d m f hf beta hb hfb
    heta halpha H ht gamma hg
  have he : (fun y => D y/q y-K y) =ᵐ[G] (fun y => T y-E y) := by
    filter_upwards [hcenter.2,hpartial] with y hcy hpy
    change K y = conditionalSeedStatistic d m f eta alpha H gamma y + C y - ∫ z, C z ∂G at hcy
    change conditionalSeedStatistic d m f eta alpha H gamma y = P y/q y at hpy
    rw [hcy,hpy]
    dsimp [T,E]
    rw [sub_div]
    ring
  have herror := (hT.sub hE).integrable_sq
  have he2 : (fun y => (D y/q y-K y)^2) =ᵐ[G] (fun y => (T y-E y)^2) :=
    he.fun_comp (fun z => z^2)
  refine ⟨herror.congr he2.symm,?_⟩
  change (∫ y, (D y/q y-K y)^2 ∂G) ≤ _
  rw [integral_congr_ae he2]
  calc
    _ ≤ ∫ y, 2*(T y)^2+2*(E y)^2 ∂G :=
      integral_mono herror ((hTsq.1.const_mul 2).add (hclip.1.const_mul 2))
        (fun y => by change (T y-E y)^2 ≤ _; nlinarith [sq_nonneg (T y+E y)])
    _ = 2*(∫ y, (T y)^2 ∂G)+2*(∫ y, (E y)^2 ∂G) := by
      rw [integral_add (hTsq.1.const_mul 2) (hclip.1.const_mul 2),integral_const_mul,integral_const_mul]
    _ ≤ _ := by linarith [hTsq.2,hclip.2]

include hf hb hp hfb heta halpha hH hg hsmall hs hr hri hrb heq in
/-- The chi-square error uses the actual positive implemented-density denominator. -/
theorem realOutputDensity_target_chi_integral :
    let G := referenceLaw d eta alpha gamma 0 H (gamma 0)
    let F := fun y => r H y / referenceDensity d eta alpha gamma 0 H (gamma 0) y
    let K := realOutputDensity d m f eta alpha H gamma
    Integrable (fun y => (F y-K y)^2/K y) G ∧
      (∫ y, (F y-K y)^2/K y ∂G) ≤ 8*(1/4:ℝ)^m + 8*(2:ℝ)^(-p-2) := by
  dsimp only
  have he := realOutputDensity_error_sq d m f hf beta p hb hp hfb heta halpha hH gamma hg
    hsmall hs r hr hri hrb heq
  let G := referenceLaw d eta alpha gamma 0 H (gamma 0)
  let F := fun y => r H y / referenceDensity d eta alpha gamma 0 H (gamma 0) y
  let K := realOutputDensity d m f eta alpha H gamma
  have hi : Integrable (fun y => (F y-K y)^2) G := he.1
  have hK : ∀ y, 1/4 ≤ K y := realOutputDensity_ge_quarter d m f hf beta p hb hp hfb
    heta halpha H ⟨hH.le,le_rfl⟩ gamma hg hsmall
  have hmK : Measurable K :=
    ((measurable_conditionalSeedAcceptance d m f hf eta alpha H gamma hg).ennreal_toReal.add_const 1).sub_const _
  have hbound (y : E d) : (F y-K y)^2/K y ≤ 4*(F y-K y)^2 := by
    apply (div_le_iff₀ (by linarith [hK y] : 0 < K y)).mpr
    nlinarith [sq_nonneg (F y-K y),mul_nonneg (sq_nonneg (F y-K y)) (sub_nonneg.mpr (hK y))]
  have hint : Integrable (fun y => (F y-K y)^2/K y) G := by
    apply (hi.const_mul 4).mono' (by
      have hh := hi.aestronglyMeasurable.mul hmK.inv.aestronglyMeasurable
      change AEStronglyMeasurable (fun y => (F y-K y)^2*(K y)⁻¹) G at hh
      simpa only [div_eq_mul_inv] using hh)
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [hK y]))]
      exact hbound y
  refine ⟨hint,?_⟩
  calc
    _ ≤ ∫ y, 4*(F y-K y)^2 ∂G := integral_mono hint (hi.const_mul 4) hbound
    _ = 4*(∫ y, (F y-K y)^2 ∂G) := integral_const_mul _ _
    _ ≤ _ := by linarith [he.2]


include hf hb hp hfb heta halpha hH hg hsmall hs hr hri hrb heq in
/-- One physical block: genuine target-to-executed-law order-two Renyi bound.
The target density is supplied by its independent law construction and physical
forward equation; no target-equals-series or local-accuracy premise is used. -/
theorem physicalTarget_to_output_renyi_bound
    (P : Measure (E d)) [IsProbabilityMeasure P]
    (hpositive : ∀ᵐ y ∂(volume : Measure (E d)), 0 ≤ r H y)
    (hmass : (∫ y, r H y) = 1)
    (hTarget : P = (volume : Measure (E d)).withDensity (fun y => ENNReal.ofReal (r H y))) :
    P ≪ outputLaw d m f eta alpha H gamma ∧
    Integrable (fun y => ((P.rnDeriv (outputLaw d m f eta alpha H gamma) y).toReal)^2)
      (outputLaw d m f eta alpha H gamma) ∧
    Real.log (∫ y, ((P.rnDeriv (outputLaw d m f eta alpha H gamma) y).toReal)^2
      ∂outputLaw d m f eta alpha H gamma) ≤ 8*(1/4:ℝ)^m + 8*(2:ℝ)^(-p-2) := by
  let ρ := r H
  let q := referenceDensity d eta alpha gamma 0 H (gamma 0)
  let F := fun y => ρ y/q y
  let G := referenceLaw d eta alpha gamma 0 H (gamma 0)
  let K := realOutputDensity d m f eta alpha H gamma
  let Q := outputLaw d m f eta alpha H gamma
  let : IsProbabilityMeasure Q := isProbabilityMeasure_outputLaw d m f hf eta alpha H gamma hg
  have hρm : Measurable ρ := hr.comp (measurable_const.prodMk measurable_id)
  have hρi : Integrable ρ volume := hri H ⟨hH,le_rfl⟩
  have hqm : Measurable q :=
    (continuous_referenceDensity_terminal d eta alpha gamma 0 H (gamma 0)).measurable
  have hqp (y : E d) : 0 < q y := referenceDensity_pos d heta halpha hH gamma (gamma 0) y
  have hFm : Measurable F := hρm.div hqm
  have hKm : Measurable K :=
    ((measurable_conditionalSeedAcceptance d m f hf eta alpha H gamma hg).ennreal_toReal.add_const 1).sub_const _
  have hKlow : ∀ y, 1/4 ≤ K y := realOutputDensity_ge_quarter d m f hf beta p hb hp hfb
    heta halpha H ⟨hH.le,le_rfl⟩ gamma hg hsmall
  have hKp (y : E d) : 0 < K y := by linarith [hKlow y]
  have hGdensity := referenceLaw_eq_withDensity d heta halpha hH gamma (gamma 0)
  have hac : G ≪ volume := by
    rw [show G = referenceLaw d eta alpha gamma 0 H (gamma 0) from rfl,hGdensity]
    exact withDensity_absolutelyContinuous _ _
  have hFn : ∀ᵐ y ∂G, 0 ≤ F y := by
    filter_upwards [hac.ae_le hpositive] with y hy
    exact div_nonneg hy (hqp y).le
  have hcancel (y : E d) : F y*q y = ρ y := div_mul_cancel₀ _ (hqp y).ne'
  have hFi : Integrable F G := by
    rw [show G = referenceLaw d eta alpha gamma 0 H (gamma 0) from rfl,
      referenceLaw_integrable_iff d heta halpha hH gamma (gamma 0) F]
    exact hρi.congr (Eventually.of_forall fun y => (hcancel y).symm)
  have hFmass : (∫ y, F y ∂G) = 1 := by
    rw [show G = referenceLaw d eta alpha gamma 0 H (gamma 0) from rfl,
      referenceLaw_integral d heta halpha hH gamma (gamma 0) F]
    exact (integral_congr_ae (Eventually.of_forall hcancel)).trans hmass
  have hPG : P = G.withDensity (fun y => ENNReal.ofReal (F y)) := by
    rw [hTarget,show G = referenceLaw d eta alpha gamma 0 H (gamma 0) from rfl,hGdensity,
      ← withDensity_mul volume hqm.ennreal_ofReal hFm.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [hpositive] with y hy
    change ENNReal.ofReal (ρ y) = ENNReal.ofReal (q y)*ENNReal.ofReal (F y)
    rw [← ENNReal.ofReal_mul (hqp y).le]
    congr 1
    exact (mul_comm (q y) (F y)).trans (hcancel y) |>.symm
  have hQG : Q = G.withDensity (fun y => ENNReal.ofReal (K y)) :=
    outputLaw_real_density d m f hf eta alpha H heta halpha hH gamma hg
  have hKi : Integrable K G := by
    apply Integrable.of_bound hKm.aestronglyMeasurable 2
    exact Eventually.of_forall fun y => by
      have hC : conditionalSeedAcceptance d m f eta alpha H gamma y ≤ 1 := by
        unfold conditionalSeedAcceptance
        calc
          _ ≤ ∫⁻ _ : Seed d m, (1:ℝ≥0∞) ∂condDistrib id
              (proposalEndpoint d m f eta alpha H gamma) (seedLaw d m) y :=
            lintegral_mono fun w => ENNReal.ofReal_le_one.mpr (OneCoin.acceptance_mem _).2
          _ = 1 := by simp
      have hCreal : (conditionalSeedAcceptance d m f eta alpha H gamma y).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top hC).trans_eq (by simp)
      have hA : 0 ≤ (∫ w, seedAcceptWeight d m f eta alpha H gamma w ∂seedLaw d m) :=
        integral_nonneg (fun w => (OneCoin.acceptance_mem _).1)
      rw [Real.norm_eq_abs,abs_of_pos (hKp y)]
      dsimp [K,realOutputDensity]
      linarith
  have hKmass : (∫ y, K y ∂G) = 1 := by
    have hh : (∫ _ : E d, (1:ℝ) ∂Q) = 1 := by simp
    rw [hQG,integral_withDensity_eq_integral_toReal_smul hKm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh
    simpa only [ENNReal.toReal_ofReal (hKp _).le,smul_eq_mul,mul_one] using hh
  have herror := realOutputDensity_target_chi_integral d m f hf beta p hb hp hfb
    heta halpha hH gamma hg hsmall hs r hr hri hrb heq
  have hrn := rn_square_log_le_weighted_error G P Q F K hFm hKm hFn hKp hFi hKi
    hFmass hKmass hPG hQG herror.1
  exact ⟨hrn.1,hrn.2.1,hrn.2.2.trans herror.2⟩

end Target

end SqrtDiffusion.Simulation.PhysicalTime
