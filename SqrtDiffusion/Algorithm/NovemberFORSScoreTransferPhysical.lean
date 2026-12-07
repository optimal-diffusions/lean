import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferBounds
import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSMarks
import SqrtDiffusion.Algorithm.NovemberFORSGaussianPathScore

/-! The Appendix F.3 potential is literally the expected clipped weight on
the existing executable factor tape. No regularity of the returned score
besides measurability is needed to move the auxiliary anchor. -/
noncomputable section
set_option maxHeartbeats 750000
open MeasureTheory ProbabilityTheory SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Simulation InformationTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def physicalFORSHotMean (uHot uCool : ℝ) (score : ℝ → V → V) (y : V) : V :=
  y+(Oracle.noiseVariance uHot-Oracle.noiseVariance uCool) • score (Oracle.noiseVariance uHot) y

def physicalFORSHotDenoiser (uHot : ℝ) (score : ℝ → V → V) (y : V) : V :=
  y+Oracle.noiseVariance uHot • score (Oracle.noiseVariance uHot) y

def physicalFORSPathWeight (u : ℝ) (score : ℝ → V → V)
    (D : V) (w : V × V) : ℝ :=
  (Oracle.noiseVariance u)⁻¹*⟪w.2, (w.1+Oracle.noiseVariance u • score (Oracle.noiseVariance u) w.1)-D⟫

/-- The two normal coordinates are physical noise and a physical anchor.
The bounded mark does not otherwise read their generating center. -/
def physicalFORSClip (B u : ℝ) (score : ℝ → V → V) (D x : V) (w : FactorTape d) : ℝ :=
  max (-B) (min B (physicalFORSPathWeight u score D
    (factorPathPair w.1 (x,w.2.1,w.2.2))))

def physicalFORSFactorLaw (g : V) (τ : ℝ) : Measure (FactorTape d) :=
  uniformCoin.prod ((CCDR.forsGaussian (0:V) (τ/2)).prod (CCDR.forsGaussian g (τ/2)))

instance physicalFORSFactorLaw_isProbability (g : V) (τ : ℝ) :
    IsProbabilityMeasure (physicalFORSFactorLaw g τ) := by unfold physicalFORSFactorLaw; infer_instance

def physicalFORSFactorDraw (g : V) (τ : ℝ) (w : FactorTape d) : FactorTape d :=
  (w.1,Real.sqrt (τ/2) • w.2.1,g+Real.sqrt (τ/2) • w.2.2)

theorem physicalFORSFactorDraw_preserving (g : V) (τ : ℝ) :
    MeasurePreserving (physicalFORSFactorDraw g τ) (factorLaw d) (physicalFORSFactorLaw g τ) := by
  have h (m : V) (s : ℝ) : MeasurePreserving (fun z : V => m+Real.sqrt s • z)
      (stdGaussian V) (CCDR.forsGaussian m s) := ⟨by fun_prop,rfl⟩
  have hz : MeasurePreserving (fun z : V => Real.sqrt (τ/2) • z)
      (stdGaussian V) (CCDR.forsGaussian 0 (τ/2)) := by
    simpa only [zero_add] using h 0 (τ/2)
  exact (MeasurePreserving.id uniformCoin).prod (hz.prod (h g (τ/2)))

/-- Potential in the acceptance density for the actual physicalFORSWeight. -/
def physicalFORSPotential (B u τ : ℝ) (score : ℝ → V → V) (g D : V) (x : V) : ℝ :=
  ∫ w, (2*B*physicalFORSWeight B u τ score g D x w-B) ∂factorLaw d

theorem physicalFORSMark_eq_clip (B u τ : ℝ) (hB : 0 < B)
    (score : ℝ → V → V) (g D x : V) (w : FactorTape d) :
    2*B*physicalFORSWeight B u τ score g D x w-B =
      physicalFORSClip B u score D x (physicalFORSFactorDraw g τ w) := by
  simp only [physicalFORSWeight,physicalFORSClip,physicalFORSFactorDraw,
    factorPathPair,physicalFORSPathWeight]
  field_simp
  ring

theorem physicalFORSClip_measurable (B u : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) :
    Measurable (fun p : (V × V) × FactorTape d => physicalFORSClip B u score p.1.1 p.1.2 p.2) := by
  unfold physicalFORSClip physicalFORSPathWeight factorPathPair a b adot bdot
  have h : Measurable (score (Oracle.noiseVariance u)) :=
    hs.comp (measurable_const.prodMk measurable_id)
  fun_prop

theorem physicalFORSClip_abs_le (B u : ℝ) (hB : 0 ≤ B) (score : ℝ → V → V)
    (D x : V) (w : FactorTape d) : |physicalFORSClip B u score D x w|≤B := by
  apply abs_le.mpr
  unfold physicalFORSClip
  exact ⟨le_max_left _ _,max_le (by linarith only [hB]) (min_le_left _ _)⟩

theorem physicalFORSPotential_eq_integral_clip (B u τ : ℝ) (hB : 0<B)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (g D x : V) :
    physicalFORSPotential B u τ score g D x =
      ∫ w, physicalFORSClip B u score D x w ∂physicalFORSFactorLaw g τ := by
  unfold physicalFORSPotential
  simp_rw [physicalFORSMark_eq_clip B u τ hB]
  have hsec : Measurable (fun w : FactorTape d => ((D,x),w)) :=
    measurable_const.prodMk measurable_id
  have hm : Measurable (physicalFORSClip B u score D x) := by
    have hh := (physicalFORSClip_measurable B u score hs).comp hsec
    simpa only [Function.comp_def] using hh
  exact (physicalFORSFactorDraw_preserving g τ).hasLaw.integral_comp hm.aestronglyMeasurable

theorem physicalFORSPotential_joint_measurable (B u τ : ℝ) (_hB : 0<B)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun p : V × V × V => physicalFORSPotential B u τ score p.1 p.2.1 p.2.2) := by
  let f := fun p : (V × V × V) × FactorTape d =>
    physicalFORSWeight B u τ score p.1.1 p.1.2.1 p.1.2.2 p.2
  have hf : Measurable f := by
    dsimp only [f]
    simp_rw [←factorProgram_readout]
    exact measurable_factor_run B u τ score hs
      (fun p : (V × V × V) × FactorTape d => p.1.1)
      (fun p => p.1.2.2) (fun p => p.1.2.1) Prod.snd
      (measurable_fst.comp measurable_fst)
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
      (measurable_fst.comp (measurable_snd.comp measurable_fst)) measurable_snd
  have hh : Measurable (fun p => 2*B*f p-B) := (measurable_const.mul hf).sub measurable_const
  change Measurable (fun p : V × V × V => ∫ w, (2*B*f (p,w)-B) ∂factorLaw d)
  exact (hh.stronglyMeasurable.integral_prod_right' (ν:=factorLaw d)).measurable

theorem physicalFORSPotential_measurable (B u τ : ℝ) (hB : 0<B)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (g D : V) :
    Measurable (physicalFORSPotential B u τ score g D) := by
  have hp : Measurable (fun x : V => (g,D,x)) := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hh := (physicalFORSPotential_joint_measurable B u τ hB score hs).comp hp
  simpa only [Function.comp_def] using hh

theorem physicalFORSPotential_abs_le (B u τ : ℝ) (hB : 0<B)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (g D x : V) :
    |physicalFORSPotential B u τ score g D x|≤B := by
  rw [physicalFORSPotential_eq_integral_clip B u τ hB score hs]
  have h : ∀ w, ‖physicalFORSClip B u score D x w‖≤B := physicalFORSClip_abs_le B u hB.le score D x
  exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall h)).trans_eq
    (by simp : B*(physicalFORSFactorLaw g τ).real Set.univ=B)

set_option maxHeartbeats 1600000 in
/-- Changing just the Gaussian anchor in the factor law. Both other
coordinates are independent and unchanged. -/
theorem physicalFORSFactorLaw_kl_shift (g₀ g₁ : V) {τ : ℝ} (hτ : 0<τ) :
    klDiv (physicalFORSFactorLaw g₀ τ) (physicalFORSFactorLaw g₁ τ) ≠ ∞ ∧
    (klDiv (physicalFORSFactorLaw g₀ τ) (physicalFORSFactorLaw g₁ τ)).toReal ≤ ‖g₀-g₁‖^2/(τ/2) := by
  let N := CCDR.forsGaussian (0:V) (τ/2)
  let A₀ := CCDR.forsGaussian g₀ (τ/2)
  let A₁ := CCDR.forsGaussian g₁ (τ/2)
  let L := uniformCoin.prod N
  have shift := CCDR.fors_kl_gaussian_shift_le g₀ g₁ (by positivity : 0<τ/2)
  have hconst : klDiv (A₀.prod L) (A₁.prod L) = klDiv A₀ A₁ := by
    rw [←Measure.compProd_const,←Measure.compProd_const,klDiv_compProd_left]
  let f : V × (ℝ × V) → FactorTape d := fun p => (p.2.1,p.2.2,p.1)
  have hf (A : Measure V) [IsProbabilityMeasure A] :
      MeasurePreserving f (A.prod L) (uniformCoin.prod (N.prod A)) :=
    (measurePreserving_prodAssoc uniformCoin N A).comp (Measure.measurePreserving_swap (μ := A) (ν := L))
  have hk := klDiv_map_le (A₀.prod L) (A₁.prod L) (hf A₀).measurable
  rw [(hf A₀).map_eq, (hf A₁).map_eq, hconst] at hk
  change klDiv (physicalFORSFactorLaw g₀ τ) (physicalFORSFactorLaw g₁ τ) ≤ klDiv A₀ A₁ at hk
  exact ⟨ne_top_of_le_ne_top shift.1 hk, (ENNReal.toReal_mono shift.1 hk).trans shift.2⟩

/-- Only the Gaussian anchor changes. The score can be unbounded or
discontinuous; the actual evaluated mark is bounded. -/
theorem physicalFORSPotential_anchor_shift_sq (B u : ℝ) (hB : 0<B) {τ : ℝ} (hτ : 0<τ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (g₀ g₁ D x : V) :
    (physicalFORSPotential B u τ score g₀ D x - physicalFORSPotential B u τ score g₁ D x)^2 ≤
      4*B^2*(‖g₀-g₁‖^2/(τ/2)) := by
  rw [physicalFORSPotential_eq_integral_clip B u τ hB score hs,
    physicalFORSPotential_eq_integral_clip B u τ hB score hs]
  obtain ⟨hf,hkl⟩ := physicalFORSFactorLaw_kl_shift g₀ g₁ hτ
  have hsec : Measurable (fun w : FactorTape d => ((D,x),w)) :=
    measurable_const.prodMk measurable_id
  have hm : Measurable (physicalFORSClip B u score D x) := by
    have hh := (physicalFORSClip_measurable B u score hs).comp hsec
    simpa only [Function.comp_def] using hh
  exact (CCDR.fors_bounded_mean_difference_sq_le_kl _ _ hf _ hm
    (physicalFORSClip_abs_le B u hB.le score D x)).trans
      (mul_le_mul_of_nonneg_left hkl (by positivity))

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
