import SqrtDiffusion.Probability.EntropyDistance
import SqrtDiffusion.Probability.HellingerDistance
import SqrtDiffusion.Probability.HellingerMap
import SqrtDiffusion.Probability.HellingerContraction
import SqrtDiffusion.Probability.TotalVariationDensity

/-!
# Claim A: the four-law assembly of `prop:corrector`

The proof of `prop:corrector` compares four laws started at the same point: the exact reverse diffusion
`P*`, the exact clipped diffusion `P*_clip`, the approximate clipped diffusion `P_clip`, and the law `K`
of the sampler's output.  After passing to endpoint laws, the triangle inequality for the Hellinger distance
`H` and the comparisons `H² ≤ KL`, `H² ≤ 2 TV` give (unhalved Hellinger, as in `Probability.Hellinger`)

`H²(P*, K) ≤ 3 [ H²(P*, P*_clip) + H²(P*_clip, P_clip) + H²(P_clip, K) ]`.

This module proves exactly that assembly, with the three facts of the proof as hypotheses: the
clipping comparison `KL(P*_clip ‖ P*) ≤ δ₁` (conclusion of the "clipping is harmless" step), the score error
comparison `KL(P*_clip ‖ P_clip) ≤ c ∫F dP*_clip` for a bounded functional `F` of the path (the score error
integral), and the simulation bound `TV(P_clip, K) ≤ ε₃` (`thm:bounded-drift`).  The score error
integral is transferred from `P*_clip` to `P*` by the total variation distance (`F ≤ M`):

`∫F dP*_clip ≤ ∫F dP* + M · TV(P*_clip, P*) ≤ ∫F dP* + M √δ₁`  (Pinsker).
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal

namespace SqrtDiffusion

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For `0 ≤ F ≤ M`: `∫F dP ≤ ∫F dQ + M · TV(P,Q)` (TV normalized as a supremum over events). -/
theorem integral_le_add_mul_totalVariationDistance (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (F : Ω → ℝ) (hF : Measurable F) (M : ℝ) (hF0 : ∀ ω, 0 ≤ F ω)
    (hFM : ∀ ω, F ω ≤ M) :
    ∫ ω, F ω ∂P ≤ ∫ ω, F ω ∂Q + M * totalVariationDistance P Q := by
  set ρ := P + Q with hρ
  have hPρ : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQρ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  set p : Ω → ℝ := fun x => (P.rnDeriv ρ x).toReal with hp
  set q : Ω → ℝ := fun x => (Q.rnDeriv ρ x).toReal with hq
  have hpi : Integrable p ρ := Measure.integrable_toReal_rnDeriv
  have hqi : Integrable q ρ := Measure.integrable_toReal_rnDeriv
  have hFb : ∀ μ : Measure Ω, IsProbabilityMeasure μ → Integrable F μ := by
    intro μ hμ
    refine Integrable.of_bound hF.aestronglyMeasurable |M| (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]
    exact (hFM ω).trans (le_abs_self M)
  have hPF : ∫ ω, F ω ∂P = ∫ x, p x * F x ∂ρ := (integral_toReal_rnDeriv_mul hPρ).symm
  have hQF : ∫ ω, F ω ∂Q = ∫ x, q x * F x ∂ρ := (integral_toReal_rnDeriv_mul hQρ).symm
  have hpF : Integrable (fun x => p x * F x) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hPρ).mpr (hFb P inferInstance)
  have hqF : Integrable (fun x => q x * F x) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hQρ).mpr (hFb Q inferInstance)
  have hd : Integrable (fun x => p x - q x) ρ := hpi.sub hqi
  have hdz : ∫ x, (p x - q x) ∂ρ = 0 := by
    rw [integral_sub hpi hqi]
    have h1 : ∫ x, p x ∂ρ = 1 := by
      have := integral_toReal_rnDeriv_mul (ν := ρ) (f := fun _ => (1 : ℝ)) hPρ
      simpa [hp] using this
    have h2 : ∫ x, q x ∂ρ = 1 := by
      have := integral_toReal_rnDeriv_mul (ν := ρ) (f := fun _ => (1 : ℝ)) hQρ
      simpa [hq] using this
    rw [h1, h2]; ring
  have htv := totalVariationDistance_eq_integral_abs P Q ρ hPρ hQρ
  have hpt : ∀ x, F x * (p x - q x) ≤ M * ((|p x - q x| + (p x - q x)) / 2) := by
    intro x
    by_cases hx : 0 ≤ p x - q x
    · rw [abs_of_nonneg hx]
      nlinarith [hF0 x, hFM x, mul_nonneg (sub_nonneg.mpr (hFM x)) hx]
    · push Not at hx
      rw [abs_of_neg hx]
      nlinarith [hF0 x]
  have hlhs : ∫ ω, F ω ∂P - ∫ ω, F ω ∂Q = ∫ x, F x * (p x - q x) ∂ρ := by
    rw [hPF, hQF, ← integral_sub hpF hqF]
    congr 1; funext x; ring
  have hi1 : Integrable (fun x => F x * (p x - q x)) ρ := by
    have := hpF.sub hqF
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hi2 : Integrable (fun x => M * ((|p x - q x| + (p x - q x)) / 2)) ρ :=
    (((hd.abs).add hd).div_const 2).const_mul M
  have hmono := integral_mono hi1 hi2 hpt
  have hr : ∫ x, M * ((|p x - q x| + (p x - q x)) / 2) ∂ρ =
      M * ((∫ x, |p x - q x| ∂ρ) / 2) := by
    rw [integral_const_mul, integral_div, integral_add hd.abs hd, hdz]; ring
  have hTV : totalVariationDistance P Q = (∫ x, |p x - q x| ∂ρ) / 2 := htv
  rw [hr, ← hTV] at hmono
  linarith

/-- `H² ≤ x` from the extended comparison `H² ≤ KL ≤ ofReal x`. -/
theorem squaredHellinger_le_of_klDiv_le {Y : Type*} [MeasurableSpace Y] (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {x : ℝ} (hx : 0 ≤ x)
    (h : klDiv P Q ≤ ENNReal.ofReal x) : squaredHellinger P Q ≤ x := by
  have := (ofReal_squaredHellinger_le_klDiv P Q).trans h
  exact (ENNReal.ofReal_le_ofReal_iff hx).mp this

/-- **Claim A, assembly of `prop:corrector` from its three facts.**

Let `Q₁ = P*_clip`, `Q₂ = P_clip`, `P₀ = P*` be probability laws of the path (with the label), `e` the
measurable endpoint map, `F` a path functional with `0 ≤ F ≤ M`, and `S` the law of the sampler's output.
Assume (the three facts)

* `KL(Q₁ ‖ P₀) ≤ δ₁` (clipping is harmless),
* `KL(Q₁ ‖ Q₂) ≤ c ∫F dQ₁` (score error comparison; `F` is the score error integral),
* `TV(e#Q₂, S) ≤ ε₃` (simulation, `thm:bounded-drift`).

Then `H²(e#P₀, S) ≤ 3 [δ₁ + c(∫F dP₀ + M√δ₁) + 2ε₃]`. -/
theorem claimA_assembly {Y : Type*} [MeasurableSpace Y] (Q₁ Q₂ P₀ : Measure Ω) (S : Measure Y)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure S] (e : Ω → Y) (he : Measurable e) (F : Ω → ℝ) (hF : Measurable F)
    (M c δ₁ ε₃ : ℝ) (hF0 : ∀ ω, 0 ≤ F ω) (hFM : ∀ ω, F ω ≤ M) (hc : 0 ≤ c) (hδ₁ : 0 ≤ δ₁)
    (hKL1 : klDiv Q₁ P₀ ≤ ENNReal.ofReal δ₁)
    (hKL2 : klDiv Q₁ Q₂ ≤ ENNReal.ofReal (c * ∫ ω, F ω ∂Q₁))
    (hTV : totalVariationDistance (Q₂.map e) S ≤ ε₃) :
    squaredHellinger (P₀.map e) S ≤
      3 * (δ₁ + c * (∫ ω, F ω ∂P₀ + M * Real.sqrt δ₁) + 2 * ε₃) := by
  have hQ₁e : IsProbabilityMeasure (Q₁.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have hQ₂e : IsProbabilityMeasure (Q₂.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have hP₀e : IsProbabilityMeasure (P₀.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  -- the transfer of the score error integral from `Q₁` to `P₀`
  have hTV01 : totalVariationDistance Q₁ P₀ ≤ Real.sqrt δ₁ :=
    totalVariationDistance_le_sqrt_of_klDiv_le Q₁ P₀ δ₁ hδ₁ hKL1
  have hM0 : 0 ≤ M := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure Q₁
    exact (hF0 ω).trans (hFM ω)
  have hint : ∫ ω, F ω ∂Q₁ ≤ ∫ ω, F ω ∂P₀ + M * Real.sqrt δ₁ :=
    (integral_le_add_mul_totalVariationDistance Q₁ P₀ F hF M hF0 hFM).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTV01 hM0))
  have hb0 : 0 ≤ c * ∫ ω, F ω ∂Q₁ :=
    mul_nonneg hc (integral_nonneg hF0)
  -- three Hellinger comparisons
  have h1 : squaredHellinger (Q₁.map e) (P₀.map e) ≤ δ₁ :=
    squaredHellinger_le_of_klDiv_le _ _ hδ₁ ((klDiv_map_le _ _ he).trans hKL1)
  have h2 : squaredHellinger (Q₁.map e) (Q₂.map e) ≤ c * (∫ ω, F ω ∂P₀ + M * Real.sqrt δ₁) := by
    have hle : c * ∫ ω, F ω ∂Q₁ ≤ c * (∫ ω, F ω ∂P₀ + M * Real.sqrt δ₁) :=
      mul_le_mul_of_nonneg_left hint hc
    exact squaredHellinger_le_of_klDiv_le _ _ (hb0.trans hle)
      (((klDiv_map_le _ _ he).trans hKL2).trans (ENNReal.ofReal_le_ofReal hle))
  have h3 : squaredHellinger (Q₂.map e) S ≤ 2 * ε₃ :=
    (squaredHellinger_le_two_mul_totalVariationDistance _ _).trans (by linarith)
  -- Hellinger triangle
  set a := Real.sqrt (squaredHellinger (P₀.map e) (Q₁.map e))
  set b := Real.sqrt (squaredHellinger (Q₁.map e) (Q₂.map e))
  set d := Real.sqrt (squaredHellinger (Q₂.map e) S)
  have t1 := sqrt_squaredHellinger_triangle (P₀.map e) (Q₁.map e) S
  have t2 := sqrt_squaredHellinger_triangle (Q₁.map e) (Q₂.map e) S
  have ha : a ^ 2 = squaredHellinger (P₀.map e) (Q₁.map e) := Real.sq_sqrt (squaredHellinger_nonneg _ _)
  have hb : b ^ 2 = squaredHellinger (Q₁.map e) (Q₂.map e) := Real.sq_sqrt (squaredHellinger_nonneg _ _)
  have hd : d ^ 2 = squaredHellinger (Q₂.map e) S := Real.sq_sqrt (squaredHellinger_nonneg _ _)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hsq : squaredHellinger (P₀.map e) S ≤ (a + b + d) ^ 2 := by
    have h0 := Real.sqrt_nonneg (squaredHellinger (P₀.map e) S)
    have h5 : Real.sqrt (squaredHellinger (P₀.map e) S) ≤ a + b + d := by linarith
    calc squaredHellinger (P₀.map e) S = (Real.sqrt (squaredHellinger (P₀.map e) S)) ^ 2 :=
          (Real.sq_sqrt (squaredHellinger_nonneg _ _)).symm
      _ ≤ (a + b + d) ^ 2 := pow_le_pow_left₀ h0 h5 2
  rw [squaredHellinger_comm (P₀.map e) (Q₁.map e)] at ha
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - d), sq_nonneg (a - d)]

/-- **Claim A assembly, Hellinger form of the clipping comparison.**  Same as `claimA_assembly`, with the
clipping fact stated as `H²(Q₁, P₀) ≤ δ₁` between the path laws (which follows from the KL form by
`H² ≤ KL`, and is what the total variation limit of the clipped diffusions gives). -/
theorem claimA_assembly_hellinger {Y : Type*} [MeasurableSpace Y] (Q₁ Q₂ P₀ : Measure Ω) (S : Measure Y)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure S] (e : Ω → Y) (he : Measurable e) (F : Ω → ℝ) (hF : Measurable F)
    (M c δ₁ ε₃ : ℝ) (hF0 : ∀ ω, 0 ≤ F ω) (hFM : ∀ ω, F ω ≤ M) (hc : 0 ≤ c)
    (hH1 : squaredHellinger Q₁ P₀ ≤ δ₁)
    (hKL2 : klDiv Q₁ Q₂ ≤ ENNReal.ofReal (c * ∫ ω, F ω ∂Q₁))
    (hTV : totalVariationDistance (Q₂.map e) S ≤ ε₃) :
    squaredHellinger (P₀.map e) S ≤
      3 * (δ₁ + c * (∫ ω, F ω ∂P₀ + M * Real.sqrt δ₁) + 2 * ε₃) := by
  have hQ₁e : IsProbabilityMeasure (Q₁.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have hQ₂e : IsProbabilityMeasure (Q₂.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have hP₀e : IsProbabilityMeasure (P₀.map e) := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  have hTV01 : totalVariationDistance Q₁ P₀ ≤ Real.sqrt δ₁ :=
    (totalVariationDistance_le_sqrt_squaredHellinger Q₁ P₀).trans (Real.sqrt_le_sqrt hH1)
  have hM0 : 0 ≤ M := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure Q₁
    exact (hF0 ω).trans (hFM ω)
  have hint : ∫ ω, F ω ∂Q₁ ≤ ∫ ω, F ω ∂P₀ + M * Real.sqrt δ₁ :=
    (integral_le_add_mul_totalVariationDistance Q₁ P₀ F hF M hF0 hFM).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTV01 hM0))
  have hb0 : 0 ≤ c * ∫ ω, F ω ∂Q₁ := mul_nonneg hc (integral_nonneg hF0)
  have h1 : squaredHellinger (Q₁.map e) (P₀.map e) ≤ δ₁ :=
    (squaredHellinger_map_le Q₁ P₀ e he).trans hH1
  have h2 : squaredHellinger (Q₁.map e) (Q₂.map e) ≤ c * (∫ ω, F ω ∂P₀ + M * Real.sqrt δ₁) := by
    have hle : c * ∫ ω, F ω ∂Q₁ ≤ c * (∫ ω, F ω ∂P₀ + M * Real.sqrt δ₁) :=
      mul_le_mul_of_nonneg_left hint hc
    exact squaredHellinger_le_of_klDiv_le _ _ (hb0.trans hle)
      (((klDiv_map_le _ _ he).trans hKL2).trans (ENNReal.ofReal_le_ofReal hle))
  have h3 : squaredHellinger (Q₂.map e) S ≤ 2 * ε₃ :=
    (squaredHellinger_le_two_mul_totalVariationDistance _ _).trans (by linarith)
  set a := Real.sqrt (squaredHellinger (P₀.map e) (Q₁.map e))
  set b := Real.sqrt (squaredHellinger (Q₁.map e) (Q₂.map e))
  set d := Real.sqrt (squaredHellinger (Q₂.map e) S)
  have t1 := sqrt_squaredHellinger_triangle (P₀.map e) (Q₁.map e) S
  have t2 := sqrt_squaredHellinger_triangle (Q₁.map e) (Q₂.map e) S
  have ha : a ^ 2 = squaredHellinger (P₀.map e) (Q₁.map e) := Real.sq_sqrt (squaredHellinger_nonneg _ _)
  have hb : b ^ 2 = squaredHellinger (Q₁.map e) (Q₂.map e) := Real.sq_sqrt (squaredHellinger_nonneg _ _)
  have hd : d ^ 2 = squaredHellinger (Q₂.map e) S := Real.sq_sqrt (squaredHellinger_nonneg _ _)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0' : 0 ≤ b := Real.sqrt_nonneg _
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hsq : squaredHellinger (P₀.map e) S ≤ (a + b + d) ^ 2 := by
    have h0 := Real.sqrt_nonneg (squaredHellinger (P₀.map e) S)
    have h5 : Real.sqrt (squaredHellinger (P₀.map e) S) ≤ a + b + d := by linarith
    calc squaredHellinger (P₀.map e) S = (Real.sqrt (squaredHellinger (P₀.map e) S)) ^ 2 :=
          (Real.sq_sqrt (squaredHellinger_nonneg _ _)).symm
      _ ≤ (a + b + d) ^ 2 := pow_le_pow_left₀ h0 h5 2
  rw [squaredHellinger_comm (P₀.map e) (Q₁.map e)] at ha
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - d), sq_nonneg (a - d)]

/-- **Limit step.**  If `Q_n → P₀` in total variation and `H²(Q, Q_n) ≤ δ` for all large `n`, then
`H²(Q, P₀) ≤ δ`: the Hellinger distance `√H²` satisfies the triangle inequality and `H² ≤ 2 TV`. -/
theorem squaredHellinger_le_of_tendsto_tv {ι' : Type*} (Q P₀ : Measure Ω) (Qn : ι' → Measure Ω)
    {l : Filter ι'} [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀]
    [∀ n, IsProbabilityMeasure (Qn n)]
    (hlim : Filter.Tendsto (fun n => totalVariationDistance (Qn n) P₀) l (nhds 0)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hn : ∀ᶠ n in l, squaredHellinger Q (Qn n) ≤ δ) (hl : l.NeBot) :
    squaredHellinger Q P₀ ≤ δ := by
  have key : ∀ ε' > 0, Real.sqrt (squaredHellinger Q P₀) ≤ Real.sqrt δ + Real.sqrt (2 * ε') := by
    intro ε' hε'
    have h1 : ∀ᶠ n in l, totalVariationDistance (Qn n) P₀ < ε' :=
      (hlim.eventually (gt_mem_nhds hε'))
    obtain ⟨n, hn1, hn2⟩ := (hn.and h1).exists
    have t := sqrt_squaredHellinger_triangle Q (Qn n) P₀
    have h3 : squaredHellinger (Qn n) P₀ ≤ 2 * ε' :=
      (squaredHellinger_le_two_mul_totalVariationDistance _ _).trans (by linarith)
    exact t.trans (add_le_add (Real.sqrt_le_sqrt hn1) (Real.sqrt_le_sqrt h3))
  have hle : Real.sqrt (squaredHellinger Q P₀) ≤ Real.sqrt δ := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hc : Filter.Tendsto (fun ε' : ℝ => Real.sqrt (2 * ε')) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have : Filter.Tendsto (fun ε' : ℝ => Real.sqrt (2 * ε')) (nhds 0) (nhds (Real.sqrt (2 * 0))) :=
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have hev := (hc.eventually (gt_mem_nhds hη))
    obtain ⟨ε', hε'1, hε'2⟩ := (hev.and self_mem_nhdsWithin).exists
    linarith [key ε' hε'2, hε'1]
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rwa [Real.sq_sqrt (squaredHellinger_nonneg _ _), Real.sq_sqrt hδ] at this

end SqrtDiffusion

