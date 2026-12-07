import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferPhysical
import SqrtDiffusion.Algorithm.NovemberFORSGaussianPathTape

/-! Only the bounded, literal score-error cost is moved from the Gaussian
proposal to the true conditional law. In particular, no unproved
integrability of a raw score under a Gaussian proposal is needed. -/
noncomputable section
set_option maxHeartbeats 2900000
open MeasureTheory ProbabilityTheory InformationTheory SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Simulation
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private def clip (B x : ℝ) : ℝ := max (-B) (min B x)
private theorem abs_clip (x : ℝ) {B : ℝ} (hB : 0≤B) : |clip B x| = min B |x| := by
  unfold clip
  by_cases hl : x ≤ -B
  · have hx : x≤0 := hl.trans (neg_nonpos.mpr hB)
    rw [min_eq_right (hl.trans (by linarith only [hB])), max_eq_left hl,
      abs_neg,abs_of_nonneg hB,abs_of_nonpos hx,min_eq_left (by linarith only [hl])]
  by_cases hu : x ≤ B
  · rw [min_eq_right hu,max_eq_right (le_of_not_ge hl), min_eq_right]
    exact abs_le.mpr ⟨le_of_not_ge hl,hu⟩
  have hx : 0≤x := hB.trans (le_of_not_ge hu)
  rw [min_eq_left (le_of_not_ge hu),max_eq_right (by linarith only [hB]),
    abs_of_nonneg hB,abs_of_nonneg hx,min_eq_left (le_of_not_ge hu)]

private theorem clip_diff_sq_le (x y : ℝ) {B : ℝ} (hB : 0≤B) :
    (clip B x-clip B y)^2 ≤ (clip (2*B) (x-y))^2 := by
  have hLip : LipschitzWith 1 (clip B) := (LipschitzWith.id.const_min B).const_max (-B)
  have hl : |clip B x-clip B y|≤|x-y| := by
    simpa only [Real.dist_eq, NNReal.coe_one,one_mul] using hLip.dist_le_mul x y
  have h₂ (z : ℝ) : |clip B z|≤B := (abs_clip z hB).le.trans (min_le_left _ _)
  have hb : |clip B x-clip B y|≤2*B := by
    exact (abs_sub _ _).trans ((add_le_add (h₂ x) (h₂ y)).trans_eq (two_mul B).symm)
  have h := pow_le_pow_left₀ (abs_nonneg _) (le_min hb hl) 2
  rw [←abs_clip _ (by positivity : 0≤2*B),sq_abs,sq_abs] at h
  exact h

private theorem mean_sq_le_mean_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x|≤B) :
    (∫ x, f x ∂P)^2 ≤ ∫ x, (f x)^2 ∂P := by
  have hi : MemLp f 2 P := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    (CCDR.fors_integrable_of_bound P (hf.pow_const 2) (b:=B^2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2)
  simpa only [mul_one,one_pow,integral_const,probReal_univ,one_smul] using
    Probability.integral_mul_sq_le_integral_sq_mul_integral_sq P f (fun _ => (1:ℝ)) hi (memLp_const 1)

def physicalFORSDeltaField (u : ℝ) (score₀ score₁ : ℝ → V → V) (D₀ D₁ : V) (x : V) : V :=
  let t := Oracle.noiseVariance u
  (score₁ t x-score₀ t x)-t⁻¹ • (D₁-D₀)

def physicalFORSClippedScoreCost (B τ : ℝ) (F : V → V) (p : V) : ℝ :=
  min (8*Real.pi^2/27*τ*‖F p‖^2) ((2*B)^2)

theorem physicalFORSDeltaField_measurable (u : ℝ) (score₀ score₁ : ℝ → V → V)
    (hs₀ : Measurable (Function.uncurry score₀)) (hs₁ : Measurable (Function.uncurry score₁))
    (D₀ D₁ : V) : Measurable (physicalFORSDeltaField u score₀ score₁ D₀ D₁) := by
  have hp : Measurable (fun x : V => (Oracle.noiseVariance u,x)) := measurable_const.prodMk measurable_id
  exact ((hs₁.comp hp).sub (hs₀.comp hp)).sub measurable_const

theorem physicalFORSClippedScoreCost_measurable (B τ : ℝ) {F : V → V}
    (hF : Measurable F) : Measurable (physicalFORSClippedScoreCost B τ F) := by
  unfold physicalFORSClippedScoreCost
  fun_prop

theorem physicalFORSClippedScoreCost_nonneg (B : ℝ) {τ : ℝ} (hτ : 0≤τ)
    (F : V → V) (p : V) : 0≤physicalFORSClippedScoreCost B τ F p := by
  unfold physicalFORSClippedScoreCost
  exact le_min (by positivity) (sq_nonneg _)

theorem physicalFORSClippedScoreCost_le (B τ : ℝ) (F : V → V) (p : V) :
    physicalFORSClippedScoreCost B τ F p ≤ (2*B)^2 := min_le_right _ _

private theorem pathWeight_diff (u : ℝ) (score₀ score₁ : ℝ → V → V)
    (D₀ D₁ : V) (w : V × V) :
    physicalFORSPathWeight u score₁ D₁ w-physicalFORSPathWeight u score₀ D₀ w =
      ⟪w.2,physicalFORSDeltaField u score₀ score₁ D₀ D₁ w.1⟫ := by
  set t := Oracle.noiseVariance u
  have ht : t ≠ 0 := (Real.exp_pos _).ne'
  change t⁻¹*⟪w.2,w.1+t • score₁ t w.1-D₁⟫-t⁻¹*⟪w.2,w.1+t • score₀ t w.1-D₀⟫ =
    ⟪w.2,(score₁ t w.1-score₀ t w.1)-t⁻¹ • (D₁-D₀)⟫
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right]
  field_simp
  ring

private theorem candidateTapePathPair_measurable (g : V) (τ : ℝ) :
    Measurable (candidateTapePathPair g τ) := by
  unfold candidateTapePathPair factorPathPair a b adot bdot
  fun_prop

private theorem raw_path_clips_bounded (B u τ : ℝ) (hB : 0≤B)
    (score : ℝ → V → V) (g D : V) (p : V × FactorTape d) :
    |clip B (physicalFORSPathWeight u score D (candidateTapePathPair g τ p))|≤B :=
  (abs_clip _ hB).le.trans (min_le_left _ _)

private theorem raw_path_clips_measurable (B u τ : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (g D : V) :
    Measurable (fun p : V × FactorTape d =>
      clip B (physicalFORSPathWeight u score D (candidateTapePathPair g τ p))) := by
  have hw : Measurable (physicalFORSPathWeight u score D) := by
    unfold physicalFORSPathWeight
    have h : Measurable (score (Oracle.noiseVariance u)) :=
      hs.comp (measurable_const.prodMk measurable_id)
    fun_prop
  exact measurable_const.max (measurable_const.min (hw.comp (candidateTapePathPair_measurable g τ)))

set_option maxHeartbeats 4000000 in
/-- Fixed common auxiliary anchor. Its potential perturbation is bounded by a
truncated norm of the directionally tested, actual difference of scores. -/
theorem physicalFORSPotential_same_anchor_sq (B u : ℝ) (hB : 0<B) {τ : ℝ} (hτ : 0≤τ)
    (score₀ score₁ : ℝ → V → V)
    (hs₀ : Measurable (Function.uncurry score₀)) (hs₁ : Measurable (Function.uncurry score₁))
    (g D₀ D₁ : V) :
    let G := CCDR.forsGaussian g τ
    let h₀ := physicalFORSPotential B u τ score₀ g D₀
    let h₁ := physicalFORSPotential B u τ score₁ g D₁
    (∫ x,(h₁ x-h₀ x)^2 ∂G) ≤
      ∫ x, physicalFORSClippedScoreCost B τ (physicalFORSDeltaField u score₀ score₁ D₀ D₁) x ∂G := by
  intro G h₀ h₁
  let F := physicalFORSDeltaField u score₀ score₁ D₀ D₁
  have hF : Measurable F := physicalFORSDeltaField_measurable u score₀ score₁ hs₀ hs₁ D₀ D₁
  let R := factorLaw d
  let k₀ := fun p => clip B (physicalFORSPathWeight u score₀ D₀ (candidateTapePathPair g τ p))
  let k₁ := fun p => clip B (physicalFORSPathWeight u score₁ D₁ (candidateTapePathPair g τ p))
  let k := fun p => (clip (2*B) ⟪(candidateTapePathPair g τ p).2,F (candidateTapePathPair g τ p).1⟫)^2
  have hm₀ : Measurable k₀ := raw_path_clips_measurable B u τ score₀ hs₀ g D₀
  have hm₁ : Measurable k₁ := raw_path_clips_measurable B u τ score₁ hs₁ g D₁
  have hmk : Measurable k := by
    let f : V × V → ℝ := fun w => (clip (2*B) ⟪w.2,F w.1⟫)^2
    have hfm : Measurable f := by dsimp only [f,clip]; fun_prop
    exact hfm.comp (candidateTapePathPair_measurable g τ)
  have hkb (w : V × FactorTape d) : |k w|≤(2*B)^2 := by
    let e := clip (2*B) ⟪(candidateTapePathPair g τ w).2,F (candidateTapePathPair g τ w).1⟫
    change |e^2|≤_
    rw [abs_of_nonneg (sq_nonneg e),←sq_abs e]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (abs_clip _ (by positivity : 0≤2*B)).le.trans (min_le_left _ _)
  have hkI : Integrable k (G.prod R) :=
    CCDR.fors_integrable_of_bound _ hmk hkb
  have hb₀ (p) : |k₀ p|≤B := raw_path_clips_bounded B u τ hB.le score₀ g D₀ p
  have hb₁ (p) : |k₁ p|≤B := raw_path_clips_bounded B u τ hB.le score₁ g D₁ p
  have hpt (p : V × FactorTape d) : (k₁ p-k₀ p)^2 ≤ k p := by
    dsimp only [k₀,k₁,k]
    rw [←pathWeight_diff u score₀ score₁ D₀ D₁ (candidateTapePathPair g τ p)]
    exact clip_diff_sq_le _ _ hB.le
  have sec (x : V) : Measurable (fun w : FactorTape d => (x,w)) := measurable_const.prodMk measurable_id
  have cond (x : V) : (h₁ x-h₀ x)^2 ≤ ∫ w, k (x,w) ∂R := by
    have h₀eq : h₀ x = ∫ w, k₀ (x,w) ∂R := by
      dsimp only [h₀,physicalFORSPotential]
      simp_rw [physicalFORSMark_eq_clip B u τ hB]
      rfl
    have h₁eq : h₁ x = ∫ w, k₁ (x,w) ∂R := by
      dsimp only [h₁,physicalFORSPotential]
      simp_rw [physicalFORSMark_eq_clip B u τ hB]
      rfl
    have hi₀ : Integrable (fun w => k₀ (x,w)) R :=
      CCDR.fors_integrable_of_bound R (hm₀.comp (sec x)) (fun w => hb₀ (x,w))
    have hi₁ : Integrable (fun w => k₁ (x,w)) R :=
      CCDR.fors_integrable_of_bound R (hm₁.comp (sec x)) (fun w => hb₁ (x,w))
    have hdf (w : FactorTape d) : |k₁ (x,w)-k₀ (x,w)|≤2*B :=
      (abs_sub _ _).trans ((add_le_add (hb₁ (x,w)) (hb₀ (x,w))).trans_eq (two_mul B).symm)
    rw [h₀eq,h₁eq,←integral_sub hi₁ hi₀]
    refine (mean_sq_le_mean_sq R ((hm₁.comp (sec x)).sub (hm₀.comp (sec x))) hdf).trans ?_
    have hsq : Integrable (fun w => (k₁ (x,w)-k₀ (x,w))^2) R :=
      CCDR.fors_integrable_of_bound R (((hm₁.comp (sec x)).sub (hm₀.comp (sec x))).pow_const 2)
        (b:=(2*B)^2) (fun w => by
          rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdf w) 2)
    have hki : Integrable (fun w => k (x,w)) R :=
      CCDR.fors_integrable_of_bound R (hmk.comp (sec x)) (fun w => hkb (x,w))
    exact integral_mono hsq hki (fun w => hpt (x,w))
  have hmi (x : V) : |h₁ x-h₀ x|≤2*B :=
    (abs_sub _ _).trans ((add_le_add (physicalFORSPotential_abs_le B u τ hB score₁ hs₁ g D₁ x)
      (physicalFORSPotential_abs_le B u τ hB score₀ hs₀ g D₀ x)).trans_eq (two_mul B).symm)
  have hmh := ((physicalFORSPotential_measurable B u τ hB score₁ hs₁ g D₁).sub
    (physicalFORSPotential_measurable B u τ hB score₀ hs₀ g D₀)).pow_const 2
  have hi := CCDR.fors_integrable_of_bound G hmh (b:=(2*B)^2) fun x => by
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmi x) 2
  calc
    _ ≤ ∫ x, (∫ w, k (x,w) ∂R) ∂G := integral_mono hi hkI.integral_prod_left cond
    _ = ∫ w, k w ∂G.prod R := (integral_prod k hkI).symm
    _ ≤ _ := candidateTapePathPair_clipped_score_sq_le g hτ (by positivity : 0≤2*B) F hF

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
