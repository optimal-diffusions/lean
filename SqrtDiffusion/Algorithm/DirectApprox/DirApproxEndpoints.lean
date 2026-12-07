import SqrtDiffusion.Algorithm.DirectApprox.DirApproxStability

/-!
# One-sided derivative stability of the computed coarse candidate at the panel joins

The computed candidate `Ẑ^{[K+1]} = directCoarseUpdate (F' K) Ẑ^{[K]}` is continuous but has two
different one-sided derivatives at the shared endpoints of the dyadic panels and at the end of the
startup interval.  This file compares them with the one-sided derivatives of the exact-score candidate
`Z^{[K+1]}`, with the hypotheses of `lem:picard-error-stability` (cache error, estimate errors at the
nodes of the rounds `k ≤ K`, Lipschitz bound between corresponding iterates `k ≤ K`):

* shared panel endpoints: both one-sided derivatives equal the field value along the previous iterate,
  and differ from the exact ones by at most `ε + L D*`;
* the startup join: the left derivative is the Euler derivative `v_t m̂` (differing by at most `e^h ε`
  from `v_t m`), the right derivative is the field value (difference at most `ε + L D*`);
* on the startup interval the candidates are the Euler curves, with derivative difference `≤ e^h ε`;
* a covering statement: every `u ∈ [s, s+h]` lies in the startup interval or a closed panel on which
  both candidates have within-piece derivatives differing by at most
  `e^h ε + ΛI ((1 + e^h) ε + L D*)`.

`D* = ((e^h - 1) ε + Λ h (1 + e^h) ε) / (1 - Λ h L)`.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Algorithm.DirectApprox

open SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℕ}

/-- **Both one-sided derivatives at a shared endpoint of two consecutive panels** (computed vs exact
candidate).  The one-sided derivatives of `Ẑ^{[K+1]}` at `t` both equal `F'_K(t, Ẑ^{[K]}(t))`, those of
`Z^{[K+1]}` both equal `F(t, Z^{[K]}(t))`, and these differ by at most `ε + L D*`. -/
theorem dirApproxCoarsePicard_join_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * h)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin J,
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) (i j : Fin J) (hij : (j : ℕ) = (i : ℕ) + 1) :
    let t := directCoarseEndpoint J s h i.succ
    HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1))
      (F' K t (dirApproxCoarsePicard hJ s h z m' F' K t)) (Iic t) t ∧
    HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1))
      (F' K t (dirApproxCoarsePicard hJ s h z m' F' K t)) (Ici t) t ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1))
      (F t (directCoarsePicard hJ s h z m F K t)) (Iic t) t ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1))
      (F t (directCoarsePicard hJ s h z m F K t)) (Ici t) t ∧
    ‖F' K t (dirApproxCoarsePicard hJ s h z m' F' K t) - F t (directCoarsePicard hJ s h z m F K t)‖ ≤
      ε + L * (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L)) := by
  have hst := dirApproxCoarsePicard_stability_upTo hJ s hh hΛ0 hΛ z m m' F F' hL hε hm K
    (fun k hk => hest k (by omega)) (fun k hk => hLip k (by omega)) hκ
  exact directCoarseUpdate_join_stability hJ s hh z m m' F (F' K)
    (dirApproxCoarsePicard hJ s h z m' F' K) (directCoarsePicard hJ s h z m F K) (hest K le_rfl)
    (hLip K le_rfl) (hst K le_rfl) hL i j hij

/-- **The startup join** of the computed candidate (start of the first panel): left derivative the
Euler derivative `v_t m̂`, right derivative `F'_K(t, Ẑ^{[K]}(t))`; the exact candidate has `v_t m` and
`F(t, Z^{[K]}(t))`.  The differences are at most `e^h ε` and `ε + L D*`. -/
theorem dirApproxCoarsePicard_startup_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * h)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin J,
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) :
    let t := s + directCoarseStartup J h
    HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) (Real.exp (t - s) • m') (Iic t) t ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) (Real.exp (t - s) • m) (Iic t) t ∧
    ‖Real.exp (t - s) • m' - Real.exp (t - s) • m‖ ≤ Real.exp h * ε ∧
    HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1))
      (F' K t (dirApproxCoarsePicard hJ s h z m' F' K t)) (Ici t) t ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1))
      (F t (directCoarsePicard hJ s h z m F K t)) (Ici t) t ∧
    ‖F' K t (dirApproxCoarsePicard hJ s h z m' F' K t) - F t (directCoarsePicard hJ s h z m F K t)‖ ≤
      ε + L * (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L)) := by
  have hst := dirApproxCoarsePicard_stability_upTo hJ s hh hΛ0 hΛ z m m' F F' hL hε hm K
    (fun k hk => hest k (by omega)) (fun k hk => hLip k (by omega)) hκ
  exact directCoarseUpdate_startup_stability hJ s hh z m m' F (F' K)
    (dirApproxCoarsePicard hJ s h z m' F' K) (directCoarsePicard hJ s h z m F K) hL hm (hest K le_rfl)
    (hLip K le_rfl) (hst K le_rfl)

/-- On the startup interval `[s, s + τ₀]` both candidates are the Euler curves: their within-interval
derivatives are `v_u m̂` and `v_u m`, and differ by at most `e^h ε`. -/
theorem dirApproxCoarsePicard_startup_interval_derivative (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {ε : ℝ}
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ) {u : ℝ} (hu : u ∈ directCoarseStartupInterval J s h) :
    HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) (Real.exp (u - s) • m')
      (directCoarseStartupInterval J s h) u ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) (Real.exp (u - s) • m)
      (directCoarseStartupInterval J s h) u ∧
    ‖Real.exp (u - s) • m' - Real.exp (u - s) • m‖ ≤ Real.exp h * ε := by
  have hstart := directCoarseStartup_le_half hJ hh
  refine ⟨?_, ?_, ?_⟩
  · refine (hasDerivAt_directEulerCurve s z m' u).hasDerivWithinAt.congr (fun y hy => ?_)
      (directCoarseUpdate_on_startup hJ s hh z m' (F' K) _ hu)
    exact directCoarseUpdate_on_startup hJ s hh z m' (F' K) _ hy
  · refine (hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt.congr (fun y hy => ?_)
      (directCoarseUpdate_on_startup hJ s hh z m F _ hu)
    exact directCoarseUpdate_on_startup hJ s hh z m F _ hy
  · rw [← smul_sub]
    refine (norm_exp_smul_sub_le s u m m' hm |> fun h1 => ?_)
    have hexp : Real.exp (u - s) ≤ Real.exp h :=
      Real.exp_le_exp.mpr (by have := hu.2; simp only [directCoarseStartup] at *; linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right hexp ((norm_nonneg _).trans hm))

/-- **Covering statement for the final candidate's derivative** (coarse): every `u ∈ [s, s+h]` lies in
the startup interval or in a closed panel `S`, and both candidates have within-`S` derivatives at `u`
differing by at most `e^h ε + ΛI ((1 + e^h) ε + L D*)`. -/
theorem dirApproxCoarsePicard_derivative_stability_cover (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) {Λ ΛI : ℝ} (hΛ0 : 0 ≤ Λ) (hΛI : 0 ≤ ΛI)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * h)
    (hI : ∀ (i : Fin J) (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ directCoarsePanel J s h i, ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) w x‖ ≤ ΛI * B)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin J,
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) :
    ∀ u ∈ Icc s (s + h), ∃ S : Set ℝ, u ∈ S ∧
      (S = directCoarseStartupInterval J s h ∨ ∃ i : Fin J, S = directCoarsePanel J s h i) ∧
      ∃ d' d : E,
        HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) d' S u ∧
        HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d S u ∧
        ‖d' - d‖ ≤ Real.exp h * ε + ΛI * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L))) := by
  have hst := dirApproxCoarsePicard_stability_upTo hJ s hh hΛ0 hΛ z m m' F F' hL hε hm K
    (fun k hk => hest k (by omega)) (fun k hk => hLip k (by omega)) hκ
  have hDK := hst K le_rfl
  have hB0 : 0 ≤ (1 + Real.exp h) * ε + L * (((Real.exp h - 1) * ε +
      Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L)) := by
    have hD0 := (norm_nonneg _).trans (hDK s ⟨le_rfl, by linarith⟩)
    have := Real.exp_pos h
    positivity
  intro u hu
  have hcov := directCoarseStartupInterval_union_panels hJ s hh
  rw [← hcov] at hu
  rcases hu with hu | hu
  · refine ⟨_, hu, Or.inl rfl, Real.exp (u - s) • m', Real.exp (u - s) • m, ?_⟩
    obtain ⟨a, b, c⟩ := dirApproxCoarsePicard_startup_interval_derivative hJ s hh z m m' F F' hm K hu
    refine ⟨a, b, c.trans ?_⟩
    have : 0 ≤ ΛI * ((1 + Real.exp h) * ε + L * (((Real.exp h - 1) * ε +
        Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L))) := mul_nonneg hΛI hB0
    linarith
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    obtain ⟨d', d, h1, h2, h3⟩ := dirApproxCoarsePicard_derivative_stability hJ s hh z m m' F F' hL hm
      K (hest K le_rfl) (hLip K le_rfl) (hDK) hI i hi
    exact ⟨_, hi, Or.inr ⟨i, rfl⟩, d', d, h1, h2, h3⟩

end SqrtDiffusion.Algorithm.DirectApprox
