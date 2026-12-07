import SqrtDiffusion.Simulation.PhysicalTimeWeightBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Actual physical-time coin Jacobian

The time-change lemmas below reuse, with attribution, the reference-independent
proofs of OneCoin.nestedTime_integral and actualCoin_time_integral in
NestedOneCoinSignedTruncation. They are placed additively here to avoid importing
the old concrete heat-simulator accuracy dependency graph.
Frozen source SHA256 491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
eq:bounded-nested-times (2647) and the time density preceding eq:parametrix-estimator (2681).
No SDE or accuracy claim.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- The literal nested-time clock, with its exact Jacobian. -/
theorem nestedTime_integral (t : ℝ) (ht : 0 < t) (g : ℝ → ℝ) :
    (∫ v in Icc (0:ℝ) 1, (2*t*v) * g (t*(1-v^2))) = ∫ u in Icc (0:ℝ) t, g u := by
  let F : ℝ → ℝ := fun v => t*(1-v^2)
  have hd (v : ℝ) : HasDerivAt F (-2*t*v) v := by
    convert ((hasDerivAt_const v 1).sub ((hasDerivAt_id v).pow 2)).const_mul t using 1 <;> simp [F]
    ring
  have h := integral_Icc_deriv_smul_of_deriv_nonpos
    (f := F) (f' := fun v => -2*t*v) (g := g)
    (by fun_prop) (fun v _ => hd v) (fun v hv => mul_nonpos_of_nonpos_of_nonneg (by linarith) hv.1.le) (by norm_num : (0:ℝ) ≤ 1)
  have he : (fun v => (-2*t*v) • g (F v)) = fun v => -((2*t*v) * g (t*(1-v^2))) := by
    funext v; simp only [smul_eq_mul,F]; ring
  rw [he,integral_neg] at h
  simpa [F] using neg_injective h

theorem nestedTime_integrable_iff (t : ℝ) (ht : 0 < t) (g : ℝ → ℝ) :
    IntegrableOn g (Icc (0:ℝ) t) ↔
      IntegrableOn (fun v => (2*t*v) * g (t*(1-v^2))) (Icc (0:ℝ) 1) := by
  let F : ℝ → ℝ := fun v => t*(1-v^2)
  have hd (v : ℝ) : HasDerivAt F (-2*t*v) v := by
    convert ((hasDerivAt_const v 1).sub ((hasDerivAt_id v).pow 2)).const_mul t using 1 <;> simp [F]
    ring
  have hanti : AntitoneOn F (Icc (0:ℝ) 1) := by
    intro a ha b hb hab
    dsimp [F]
    have hs : a^2 ≤ b^2 := by nlinarith [ha.1,hb.1]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  have himage : F '' Icc (0:ℝ) 1 = Icc (0:ℝ) t := by
    have hC : ContinuousOn F (Icc (0:ℝ) 1) := by fun_prop
    simpa [F] using hC.image_Icc_of_antitoneOn (by norm_num) hanti
  have hinj : InjOn F (Icc (0:ℝ) 1) := by
    intro a ha b hb he
    dsimp [F] at he
    have hs : a^2=b^2 := by nlinarith
    nlinarith [ha.1,hb.1]
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
    (fun v _ => (hd v).hasDerivWithinAt) hinj g
  rw [himage] at h
  convert h using 1
  apply integrableOn_congr_fun _ measurableSet_Icc
  intro v hv
  simp only [smul_eq_mul,F]
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith : -2*t ≤ 0) hv.1)]
  ring

/-- Change of variables under the actual chi-square-ratio coin, not a replacement random variable. -/
theorem actualCoin_time_integral (t : ℝ) (ht : 0 < t) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ c, (2*t*gaussianCoin c) * g (t*(1-(gaussianCoin c)^2)) ∂gaussianCoinLaw) =
      ∫ u in Icc (0:ℝ) t, g u := by
  have hm : Measurable (fun v : ℝ => (2*t*v) * g (t*(1-v^2))) := by fun_prop
  have H := integral_map (μ := gaussianCoinLaw) measurable_gaussianCoin.aemeasurable hm.aestronglyMeasurable
  rw [gaussianCoin_law] at H
  exact H.symm.trans (nestedTime_integral t ht g)

theorem actualCoin_time_integrable_iff (t : ℝ) (ht : 0 < t) (g : ℝ → ℝ) (hg : Measurable g) :
    IntegrableOn g (Icc (0:ℝ) t) ↔ Integrable
      (fun c => (2*t*gaussianCoin c) * g (t*(1-(gaussianCoin c)^2))) gaussianCoinLaw := by
  have hm : Measurable (fun v : ℝ => (2*t*v) * g (t*(1-v^2))) := by fun_prop
  rw [nestedTime_integrable_iff t ht g]
  have H := integrable_map_measure (μ := gaussianCoinLaw) hm.aestronglyMeasurable measurable_gaussianCoin.aemeasurable
  rw [gaussianCoin_law] at H
  exact H

/-- Literal physical scale after substitution by the actual Gaussian-derived coin. -/
lemma weightScale_nestedTime (eta alpha t : ℝ) (ht : 0 ≤ t) (c : GaussianCoinSeed) :
    weightScale eta alpha t (t*(1-(gaussianCoin c)^2)) =
      (2*t*gaussianCoin c) * damping alpha (t-t*(1-(gaussianCoin c)^2)) /
        Real.sqrt (variance eta alpha (t-t*(1-(gaussianCoin c)^2))) := by
  have hc := gaussianCoin_nonneg c
  have he : t*(t-t*(1-(gaussianCoin c)^2)) = (t*gaussianCoin c)^2 := by ring
  unfold weightScale
  rw [he, Real.sqrt_sq (mul_nonneg ht hc)]
  ring


/-- Exact physical time-Jacobian identity with integrability explicit.
The function F may later be instantiated by a tested Gaussian transition. -/
theorem weightScale_actualCoin_integral (eta alpha t : ℝ) (ht : 0 < t)
    (F : ℝ → ℝ) (hF : Measurable F)
    (hI : IntegrableOn (fun u => damping alpha (t-u) /
      Real.sqrt (variance eta alpha (t-u)) * F u) (Icc (0:ℝ) t)) :
    Integrable (fun c => weightScale eta alpha t (t*(1-(gaussianCoin c)^2)) *
      F (t*(1-(gaussianCoin c)^2))) gaussianCoinLaw ∧
    (∫ c, weightScale eta alpha t (t*(1-(gaussianCoin c)^2)) *
      F (t*(1-(gaussianCoin c)^2)) ∂gaussianCoinLaw) =
      ∫ u in Icc (0:ℝ) t, damping alpha (t-u) /
        Real.sqrt (variance eta alpha (t-u)) * F u := by
  let g : ℝ → ℝ := fun u => damping alpha (t-u) /
    Real.sqrt (variance eta alpha (t-u)) * F u
  have hV : Measurable (variance eta alpha) := by
    unfold variance
    split_ifs <;> fun_prop
  have hg : Measurable g := by
    exact (((by unfold damping; fun_prop : Measurable (fun u => damping alpha (t-u))).div
      ((hV.comp (measurable_const.sub measurable_id)).sqrt)).mul hF)
  have he : (fun c => weightScale eta alpha t (t*(1-(gaussianCoin c)^2)) *
      F (t*(1-(gaussianCoin c)^2))) =
      (fun c => (2*t*gaussianCoin c) * g (t*(1-(gaussianCoin c)^2))) := by
    funext c
    rw [weightScale_nestedTime eta alpha t ht.le c]
    dsimp [g]
    ring
  rw [he]
  exact ⟨(actualCoin_time_integrable_iff t ht g hg).mp hI,
    actualCoin_time_integral t ht g hg⟩


/-- Bounded tested factors suffice for finite physical time integration.
Integrability is derived on the actual probability coin law before using the
Jacobian equivalence; no undefined-integral cancellation is used. -/
theorem weightScale_actualCoin_integral_bounded
    {eta alpha t : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t)
    (F : ℝ → ℝ) (hF : Measurable F) (L : ℝ) (_hL : 0 ≤ L)
    (hb : ∀ u, |F u| ≤ L) :
    IntegrableOn (fun u => damping alpha (t-u) /
      Real.sqrt (variance eta alpha (t-u)) * F u) (Icc (0:ℝ) t) ∧
    Integrable (fun c => weightScale eta alpha t (t*(1-(gaussianCoin c)^2)) *
      F (t*(1-(gaussianCoin c)^2))) gaussianCoinLaw ∧
    (∫ c, weightScale eta alpha t (t*(1-(gaussianCoin c)^2)) *
      F (t*(1-(gaussianCoin c)^2)) ∂gaussianCoinLaw) =
      ∫ u in Icc (0:ℝ) t, damping alpha (t-u) /
        Real.sqrt (variance eta alpha (t-u)) * F u := by
  let u : GaussianCoinSeed → ℝ := fun c => t*(1-(gaussianCoin c)^2)
  let g : ℝ → ℝ := fun u => damping alpha (t-u) /
    Real.sqrt (variance eta alpha (t-u)) * F u
  have hV : Measurable (variance eta alpha) := by
    unfold variance
    split_ifs <;> fun_prop
  have hg : Measurable g := by
    exact (((by unfold damping; fun_prop : Measurable (fun u => damping alpha (t-u))).div
      ((hV.comp (measurable_const.sub measurable_id)).sqrt)).mul hF)
  have he : (fun c => weightScale eta alpha t (u c) * F (u c)) =
      (fun c => (2*t*gaussianCoin c) * g (u c)) := by
    funext c
    rw [weightScale_nestedTime eta alpha t ht.le c]
    dsimp [g, u]
    ring
  have hm : Measurable (fun c => weightScale eta alpha t (u c) * F (u c)) := by
    rw [he]
    have hu : Measurable u := measurable_const.mul
      (measurable_const.sub (measurable_gaussianCoin.pow_const 2))
    exact (measurable_const.mul measurable_gaussianCoin).mul (hg.comp hu)
  have hbound (c : GaussianCoinSeed) : weightScale eta alpha t (u c) ≤
      Real.sqrt (2*t/eta) := by
    have hu : u c ≤ t := by
      dsimp [u]
      nlinarith [mul_nonneg ht.le (sq_nonneg (gaussianCoin c))]
    rcases eq_or_lt_of_le hu with heq | hlt
    · rw [heq]
      simp [weightScale]
    · exact weightScale_le_sqrt heta halpha ht.le hlt
  have hi : Integrable (fun c => weightScale eta alpha t (u c) * F (u c))
      gaussianCoinLaw := by
    apply (integrable_const (Real.sqrt (2*t/eta)*L)).mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weightScale_nonneg _ _ _ _)]
      exact mul_le_mul (hbound c) (hb _) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hI : IntegrableOn g (Icc (0:ℝ) t) := by
    apply (actualCoin_time_integrable_iff t ht g hg).mpr
    rw [← he]
    exact hi
  exact ⟨hI, weightScale_actualCoin_integral eta alpha t ht F hF hI⟩

end SqrtDiffusion.Simulation.PhysicalTime
