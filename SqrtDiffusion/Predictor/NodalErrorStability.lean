import SqrtDiffusion.Predictor.DirectPicardContraction

/-!
# Stability of the stored direct Picard iterates under nodal errors

Deterministic layer of `lem:picard-error-stability`: two stored recursions with the same nodes and
nodal operator, one with the field `F` and cache `m` (the exact one), the other with the field `F'`
and cache `m'` (the computed one). The hypotheses are exactly those of the manuscript:

* the cache error `‖m' - m‖ ≤ ε`;
* the estimate error `‖F'_{u_p}(Ẑ^{[k]}(u_p)) - F_{u_p}(Ẑ^{[k]}(u_p))‖ ≤ ε` at every node and every `k`;
* the `L`-Lipschitz bound of the exact field `F` between corresponding iterates (the consequence of
  `|Dm_u|_op ≤ L` on the real segments between them, `norm_sub_le_of_hasFDerivAt_segment`);
* `κ = Λ h L < 1` (`κ ≤ 1/4` for the simplified form), where `Λ` is the real nodal operator bound.

Conclusions: `sup_k ‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ (e^h - 1 + Λ h (1 + e^h)) ε / (1 - κ)`, the same
for the candidate mean, and for both (one-sided) derivatives of the final candidates. The Euler-initial
error `(v_u - 1) ε`, `v_u ε` is recorded explicitly. No `≲_log`: constants are explicit.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Euler-initial error and nodal data -/

/-- Euler-initial error (value): `‖Z^E_{m'} - Z^E_m‖ ≤ (v_u - 1) ‖m' - m‖`, `v_u = e^{u-s}`, `u ≥ s`. -/
theorem norm_directEulerCurve_sub_le (s : ℝ) (z m m' : E) {u : ℝ} (hu : s ≤ u) :
    ‖directEulerCurve s z m' u - directEulerCurve s z m u‖ ≤
      (Real.exp (u - s) - 1) * ‖m' - m‖ := by
  have h0 : 0 ≤ Real.exp (u - s) - 1 := by
    linarith [Real.add_one_le_exp (u - s), show 0 ≤ u - s by linarith]
  have : directEulerCurve s z m' u - directEulerCurve s z m u =
      (Real.exp (u - s) - 1) • (m' - m) := by
    simp only [directEulerCurve, smul_sub]; abel
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]

/-- Euler-initial error (derivative): the derivatives differ by `v_u (m' - m)`, so by at most
`v_u ε`. -/
theorem hasDerivAt_directEulerCurve_sub (s : ℝ) (z m m' : E) (u : ℝ) :
    HasDerivAt (fun u => directEulerCurve s z m' u - directEulerCurve s z m u)
      (Real.exp (u - s) • (m' - m)) u := by
  have := (hasDerivAt_directEulerCurve s z m' u).fun_sub (hasDerivAt_directEulerCurve s z m u)
  simpa [smul_sub] using this

/-- Euler-initial error (derivative bound): `‖v_u (m' - m)‖ ≤ v_u ε`. -/
theorem norm_exp_smul_sub_le (s u : ℝ) (m m' : E) {ε : ℝ} (hm : ‖m' - m‖ ≤ ε) :
    ‖Real.exp (u - s) • (m' - m)‖ ≤ Real.exp (u - s) * ε := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le

/-- Nodal data difference: estimate error `ε`, cache error `ε`, and the change of the exact field
between the two curves at the node (`≤ L D`) give `(1 + v_u) ε + L D`. -/
theorem norm_directCenteredField_sub_le (s : ℝ) (m m' : E) (F F' : ℝ → E → E)
    (Y' Y : ℝ → E) {u ε L D : ℝ} (_hu : s ≤ u) (hm : ‖m' - m‖ ≤ ε)
    (hest : ‖F' u (Y' u) - F u (Y' u)‖ ≤ ε)
    (hLip : ‖F u (Y' u) - F u (Y u)‖ ≤ L * ‖Y' u - Y u‖) (hL : 0 ≤ L)
    (hD : ‖Y' u - Y u‖ ≤ D) :
    ‖directCenteredField F' s m' Y' u - directCenteredField F s m Y u‖ ≤
      (1 + Real.exp (u - s)) * ε + L * D := by
  have h : directCenteredField F' s m' Y' u - directCenteredField F s m Y u =
      (F' u (Y' u) - F u (Y' u)) + (F u (Y' u) - F u (Y u)) -
        Real.exp (u - s) • (m' - m) := by
    simp only [directCenteredField, smul_sub]; abel
  rw [h]
  have hexp : 0 < Real.exp (u - s) := Real.exp_pos _
  have h1 : ‖Real.exp (u - s) • (m' - m)‖ ≤ Real.exp (u - s) * ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hexp]
    exact mul_le_mul_of_nonneg_left hm hexp.le
  calc _ ≤ ‖(F' u (Y' u) - F u (Y' u)) + (F u (Y' u) - F u (Y u))‖ +
          ‖Real.exp (u - s) • (m' - m)‖ := norm_sub_le _ _
    _ ≤ (‖F' u (Y' u) - F u (Y' u)‖ + ‖F u (Y' u) - F u (Y u)‖) + ‖Real.exp (u - s) • (m' - m)‖ :=
        by gcongr; exact norm_add_le _ _
    _ ≤ (ε + L * D) + Real.exp (u - s) * ε := by
        gcongr
        exact hLip.trans (mul_le_mul_of_nonneg_left hD hL)
    _ = (1 + Real.exp (u - s)) * ε + L * D := by ring

/-! ### Generic stability -/

namespace NodalOperator

variable {ι : Type*} {s h Λ : ℝ} (N : NodalOperator ι E s h Λ)

/-- **Stability under nodal errors** (`eq:picard-error-recurrence`) for a generic nodal scheme. -/
theorem picard_stability (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hh : 0 ≤ h) (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k p, ‖F' (N.node p) (N.picard z m' F' k (N.node p)) -
      F (N.node p) (N.picard z m' F' k (N.node p))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (N.picard z m' F' k u) - F u (N.picard z m F k u)‖ ≤
        L * ‖N.picard z m' F' k u - N.picard z m F k u‖)
    (hκ : Λ * h * L < 1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h), ‖N.picard z m' F' k u - N.picard z m F k u‖ ≤
      ((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L) := by
  set κ := Λ * h * L with hκdef
  set c := (Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε with hc
  have hκ0 : 0 ≤ κ := mul_nonneg (mul_nonneg N.lam_nonneg hh) hL
  have hpos : 0 < 1 - κ := by linarith
  have hexp1 : 0 ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
  have hc0 : 0 ≤ c := by
    have := Real.exp_pos h
    have : 0 ≤ Λ * h * (1 + Real.exp h) * ε := by
      have := N.lam_nonneg
      positivity
    have : 0 ≤ (Real.exp h - 1) * ε := mul_nonneg hexp1 hε
    linarith
  set D := c / (1 - κ) with hD
  have hD0 : 0 ≤ D := div_nonneg hc0 hpos.le
  have hcD : c ≤ D := by
    rw [hD, le_div_iff₀ hpos]; nlinarith [mul_nonneg hc0 hκ0]
  induction k with
  | zero =>
    intro u hu
    have hus : s ≤ u := hu.1
    refine (norm_directEulerCurve_sub_le s z m m' hus).trans ?_
    have h1 : Real.exp (u - s) - 1 ≤ Real.exp h - 1 := by
      have := Real.exp_le_exp.mpr (show u - s ≤ h by linarith [hu.2])
      linarith
    calc (Real.exp (u - s) - 1) * ‖m' - m‖ ≤ (Real.exp h - 1) * ε :=
          mul_le_mul h1 hm (norm_nonneg _) hexp1
      _ ≤ c := by
          have : 0 ≤ Λ * h * (1 + Real.exp h) * ε := by
            have := N.lam_nonneg
            have := Real.exp_pos h
            positivity
          linarith
      _ ≤ D := hcD
  | succ k ih =>
    intro u hu
    have hdiff : N.picard z m' F' (k + 1) u - N.picard z m F (k + 1) u =
        (directEulerCurve s z m' u - directEulerCurve s z m u) +
        N.op (fun p => directCenteredField F' s m' (N.picard z m' F' k) (N.node p) -
          directCenteredField F s m (N.picard z m F k) (N.node p)) u := by
      have h' : N.op (fun p => directCenteredField F' s m' (N.picard z m' F' k) (N.node p) -
          directCenteredField F s m (N.picard z m F k) (N.node p)) u =
          N.op (fun p => directCenteredField F' s m' (N.picard z m' F' k) (N.node p)) u -
          N.op (fun p => directCenteredField F s m (N.picard z m F k) (N.node p)) u :=
        N.op_sub _ _ u
      rw [N.picard_succ, N.picard_succ, h']
      abel
    rw [hdiff]
    have hnodeB : ∀ p, ‖directCenteredField F' s m' (N.picard z m' F' k) (N.node p) -
        directCenteredField F s m (N.picard z m F k) (N.node p)‖ ≤
        (1 + Real.exp h) * ε + L * D := by
      intro p
      have hp := N.node_mem p
      refine (norm_directCenteredField_sub_le s m m' F F' _ _ hp.1 hm (hest k p)
        (hLip k _ hp) hL (ih _ hp)).trans ?_
      have : Real.exp (N.node p - s) ≤ Real.exp h :=
        Real.exp_le_exp.mpr (by linarith [hp.2])
      have : (1 + Real.exp (N.node p - s)) * ε ≤ (1 + Real.exp h) * ε := by gcongr
      linarith
    have hB0 : 0 ≤ (1 + Real.exp h) * ε + L * D := by
      have := Real.exp_pos h
      positivity
    have hop := N.op_bound _ _ hB0 hnodeB u hu
    have hE := norm_directEulerCurve_sub_le s z m m' hu.1
    have hE' : ‖directEulerCurve s z m' u - directEulerCurve s z m u‖ ≤ (Real.exp h - 1) * ε := by
      refine hE.trans ?_
      have h1 : Real.exp (u - s) - 1 ≤ Real.exp h - 1 := by
        have := Real.exp_le_exp.mpr (show u - s ≤ h by linarith [hu.2])
        linarith
      exact mul_le_mul h1 hm (norm_nonneg _) hexp1
    have hus : u - s ≤ h := by linarith [hu.2]
    have hB : 0 ≤ Λ * ((1 + Real.exp h) * ε + L * D) := mul_nonneg N.lam_nonneg hB0
    have h2 : Λ * ((1 + Real.exp h) * ε + L * D) * (u - s) ≤
        Λ * ((1 + Real.exp h) * ε + L * D) * h := mul_le_mul_of_nonneg_left hus hB
    have h3 : (Real.exp h - 1) * ε + Λ * ((1 + Real.exp h) * ε + L * D) * h = c + κ * D := by
      simp only [hc, hκdef]; ring
    have h4 : c + κ * D = D := by rw [hD]; field_simp; ring
    refine (norm_add_le _ _).trans ((add_le_add hE' hop).trans ?_)
    linarith

/-- The simplified `≲ hε` form of the stability bound: for `h ≤ 1/2` and `κ = Λ h L ≤ 1/4`,
`sup_k ‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ (4/3)(2 + 3Λ) h ε`. -/
theorem picard_stability_simple (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hh : 0 ≤ h) (hh2 : h ≤ 1 / 2) (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k p, ‖F' (N.node p) (N.picard z m' F' k (N.node p)) -
      F (N.node p) (N.picard z m' F' k (N.node p))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (N.picard z m' F' k u) - F u (N.picard z m F k u)‖ ≤
        L * ‖N.picard z m' F' k u - N.picard z m F k u‖)
    (hκ : Λ * h * L ≤ 1 / 4) (k : ℕ) :
    ∀ u ∈ Icc s (s + h), ‖N.picard z m' F' k u - N.picard z m F k u‖ ≤
      4 / 3 * (2 + 3 * Λ) * h * ε := by
  intro u hu
  have h1 := N.picard_stability z m m' F F' hL hε hh hm hest hLip (by linarith) k u hu
  refine h1.trans ?_
  have hκ0 : 0 ≤ Λ * h * L := mul_nonneg (mul_nonneg N.lam_nonneg hh) hL
  have hpos : 0 < 1 - Λ * h * L := by linarith
  rw [div_le_iff₀ hpos]
  have he := exp_le_one_add_two_mul hh hh2
  have hΛ := N.lam_nonneg
  have hc : (Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε ≤ (2 + 3 * Λ) * h * ε := by
    have : (Real.exp h - 1) * ε ≤ 2 * h * ε := by gcongr; linarith
    have : Λ * h * (1 + Real.exp h) * ε ≤ Λ * h * 3 * ε := by gcongr; linarith
    nlinarith
  have hA : 0 ≤ (2 + 3 * Λ) * h * ε := by positivity
  nlinarith

end NodalOperator

section Direct

variable {J : ℕ}

/-- **Stability under nodal errors, stored coarse recursion** (`eq:picard-error-recurrence`),
including the Euler-initial error. `κ = Λ h L < 1`. -/
theorem directCoarsePicard_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i j : Fin J), ‖F' (directCoarseNode hJ s h (i, j))
        (directCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
      F (directCoarseNode hJ s h (i, j))
        (directCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖directCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖directCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖ ≤
        ((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L) := by
  have e := fun m F => directCoarseNodalOperator_picard hJ s hh hΛ0 hΛ z m F
  have := (directCoarseNodalOperator E hJ s hh Λ hΛ0 hΛ).picard_stability z m m' F F' hL hε hh.le
    hm (fun k p => by rw [e]; exact hest k p.1 p.2) (by simpa only [e] using hLip) hκ k
  simpa only [e] using this

/-- The simplified form `‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ (4/3)(2 + 3Λ) h ε` for the stored coarse
recursion (`h ≤ 1/2`, `Λ h L ≤ 1/4`), uniformly in `k`. -/
theorem directCoarsePicard_stability_simple (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (hh2 : h ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i j : Fin J), ‖F' (directCoarseNode hJ s h (i, j))
        (directCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
      F (directCoarseNode hJ s h (i, j))
        (directCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖directCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L ≤ 1 / 4) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖directCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖ ≤
        4 / 3 * (2 + 3 * Λ) * h * ε := by
  have e := fun m F => directCoarseNodalOperator_picard hJ s hh hΛ0 hΛ z m F
  have := (directCoarseNodalOperator E hJ s hh Λ hΛ0 hΛ).picard_stability_simple z m m' F F' hL hε
    hh.le hh2 hm (fun k p => by rw [e]; exact hest k p.1 p.2) (by simpa only [e] using hLip) hκ k
  simpa only [e] using this

/-- Stability under nodal errors for the stored fine recursion. -/
theorem directFinePicard_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (j : Fin J), ‖F' (directFineNode hJ s h j)
        (directFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
      F (directFineNode hJ s h j)
        (directFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖directFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖directFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖ ≤
        ((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L) := by
  have e := fun m F => directFineNodalOperator_picard hJ s hh hΛ0 hΛ z m F
  have := (directFineNodalOperator E hJ s hh Λ hΛ0 hΛ).picard_stability z m m' F F' hL hε hh.le
    hm (fun k p => by rw [e]; exact hest k p) (by simpa only [e] using hLip) hκ k
  simpa only [e] using this

/-- Every point of a coarse panel lies in `[s, s + h]`. -/
theorem directCoarsePanel_subset_Icc (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (i : Fin J) :
    directCoarsePanel J s h i ⊆ Icc s (s + h) := by
  intro u hu
  have hU : u ∈ ⋃ i : Fin J, directCoarsePanel J s h i := mem_iUnion.mpr ⟨i, hu⟩
  rw [iUnion_directCoarsePanel hJ s hh] at hU
  have := directCoarseStartup_pos J hh
  exact ⟨by linarith [hU.1], hU.2⟩

/-- **Derivative stability of one coarse update** on a closed panel (the within-panel derivative, so
both one-sided derivatives at shared endpoints are covered by applying this to the adjacent panels).
`ΛI` is the Lebesgue-type interpolant bound (`6 + 2 log N` by `norm_lobattoInterpolate_le_log`). -/
theorem directCoarseUpdate_derivative_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m m' : E) (F F' : ℝ → E → E) (Y' Y : ℝ → E) {L ε D ΛI : ℝ} (hL : 0 ≤ L)
    (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ i j : Fin J, ‖F' (directCoarseNode hJ s h (i, j)) (Y' (directCoarseNode hJ s h (i, j))) -
      F (directCoarseNode hJ s h (i, j)) (Y' (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h), ‖F u (Y' u) - F u (Y u)‖ ≤ L * ‖Y' u - Y u‖)
    (hD : ∀ u ∈ Icc s (s + h), ‖Y' u - Y u‖ ≤ D)
    (hI : ∀ (i : Fin J) (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ directCoarsePanel J s h i, ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) w x‖ ≤ ΛI * B)
    (i : Fin J) {u : ℝ} (hu : u ∈ directCoarsePanel J s h i) :
    ∃ d' d : E,
      HasDerivWithinAt (directCoarseUpdate hJ s h z m' F' Y') d' (directCoarsePanel J s h i) u ∧
      HasDerivWithinAt (directCoarseUpdate hJ s h z m F Y) d (directCoarsePanel J s h i) u ∧
      ‖d' - d‖ ≤ Real.exp h * ε + ΛI * ((1 + Real.exp h) * ε + L * D) := by
  refine ⟨_, _, hasDerivWithinAt_directCoarseUpdate hJ s hh z m' F' Y' i hu,
    hasDerivWithinAt_directCoarseUpdate hJ s hh z m F Y i hu, ?_⟩
  have hus := directCoarsePanel_subset_Icc hJ s hh i hu
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, by linarith⟩)
  have hnodeB : ∀ j : Fin J, ‖directCoarseSamples hJ s h m' F' Y' i j -
      directCoarseSamples hJ s h m F Y i j‖ ≤ (1 + Real.exp h) * ε + L * D := by
    intro j
    have hp := directCoarseNode_mem hJ s hh (i, j)
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hm
    refine (norm_directCenteredField_sub_le s m m' F F' Y' Y hp.1 hm (hest i j)
      (hLip _ hp) hL (hD _ hp)).trans ?_
    have : Real.exp (directCoarseNode hJ s h (i, j) - s) ≤ Real.exp h :=
      Real.exp_le_exp.mpr (by linarith [hp.2])
    have : (1 + Real.exp (directCoarseNode hJ s h (i, j) - s)) * ε ≤ (1 + Real.exp h) * ε := by
      gcongr
    linarith
  have hB0 : 0 ≤ (1 + Real.exp h) * ε + L * D := by
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hm
    have := Real.exp_pos h
    positivity
  have hI' := hI i (directCoarseSamples hJ s h m' F' Y' i - directCoarseSamples hJ s h m F Y i) _ hB0
    (fun j => by simpa using hnodeB j) u hu
  have hdiff : Real.exp (u - s) • m' + lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) (directCoarseSamples hJ s h m' F' Y' i) u -
      (Real.exp (u - s) • m + lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) (directCoarseSamples hJ s h m F Y i) u) =
      Real.exp (u - s) • (m' - m) + lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ)
        (directCoarseSamples hJ s h m' F' Y' i - directCoarseSamples hJ s h m F Y i) u := by
    rw [lobattoInterpolate_sub, smul_sub]; abel
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add ?_ hI')
  have hexp : 0 < Real.exp (u - s) := Real.exp_pos _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hexp]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hus.2])) hm (norm_nonneg _)
    (Real.exp_pos h).le

/-- **Both one-sided derivatives at a shared endpoint of two consecutive coarse panels.** Both
one-sided derivatives of the update at `t` equal the field value at `t` along the previous curve, so the
two updates' derivatives differ by at most `ε + L D`. -/
theorem directCoarseUpdate_join_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m m' : E) (F F' : ℝ → E → E) (Y' Y : ℝ → E) {L ε D : ℝ}
    (hest : ∀ i j : Fin J, ‖F' (directCoarseNode hJ s h (i, j)) (Y' (directCoarseNode hJ s h (i, j))) -
      F (directCoarseNode hJ s h (i, j)) (Y' (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h), ‖F u (Y' u) - F u (Y u)‖ ≤ L * ‖Y' u - Y u‖)
    (hD : ∀ u ∈ Icc s (s + h), ‖Y' u - Y u‖ ≤ D) (hL : 0 ≤ L)
    (i j : Fin J) (hij : (j : ℕ) = (i : ℕ) + 1) :
    let t := directCoarseEndpoint J s h i.succ
    HasDerivWithinAt (directCoarseUpdate hJ s h z m' F' Y') (F' t (Y' t)) (Iic t) t ∧
    HasDerivWithinAt (directCoarseUpdate hJ s h z m' F' Y') (F' t (Y' t)) (Ici t) t ∧
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F Y) (F t (Y t)) (Iic t) t ∧
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F Y) (F t (Y t)) (Ici t) t ∧
    ‖F' t (Y' t) - F t (Y t)‖ ≤ ε + L * D := by
  intro t
  obtain ⟨a1, a2⟩ := directCoarseUpdate_oneSided_join hJ s hh z m' F' Y' i j hij
  obtain ⟨b1, b2⟩ := directCoarseUpdate_oneSided_join hJ s hh z m F Y i j hij
  refine ⟨a1, a2, b1, b2, ?_⟩
  have hnode : directCoarseNode hJ s h (i, ⟨J - 1, by omega⟩) = t := by
    simp [directCoarseNode, t]
  have ht : t ∈ Icc s (s + h) := hnode ▸ directCoarseNode_mem hJ s hh (i, ⟨J - 1, by omega⟩)
  have h1 := hest i ⟨J - 1, by omega⟩
  rw [hnode] at h1
  calc ‖F' t (Y' t) - F t (Y t)‖ ≤ ‖F' t (Y' t) - F t (Y' t)‖ + ‖F t (Y' t) - F t (Y t)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + L * D := add_le_add h1 ((hLip t ht).trans (mul_le_mul_of_nonneg_left (hD t ht) hL))

/-- **Startup join** of the coarse update: the left derivative is the Euler derivative `v_t m`
(`m` the cache), the right derivative is the field value; the differences are `≤ v_t ε` and
`≤ ε + L D`. -/
theorem directCoarseUpdate_startup_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m m' : E) (F F' : ℝ → E → E) (Y' Y : ℝ → E) {L ε D : ℝ} (hL : 0 ≤ L)
    (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ i j : Fin J, ‖F' (directCoarseNode hJ s h (i, j)) (Y' (directCoarseNode hJ s h (i, j))) -
      F (directCoarseNode hJ s h (i, j)) (Y' (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h), ‖F u (Y' u) - F u (Y u)‖ ≤ L * ‖Y' u - Y u‖)
    (hD : ∀ u ∈ Icc s (s + h), ‖Y' u - Y u‖ ≤ D) :
    let t := s + directCoarseStartup J h
    HasDerivWithinAt (directCoarseUpdate hJ s h z m' F' Y') (Real.exp (t - s) • m') (Iic t) t ∧
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F Y) (Real.exp (t - s) • m) (Iic t) t ∧
    ‖Real.exp (t - s) • m' - Real.exp (t - s) • m‖ ≤ Real.exp h * ε ∧
    HasDerivWithinAt (directCoarseUpdate hJ s h z m' F' Y') (F' t (Y' t)) (Ici t) t ∧
    HasDerivWithinAt (directCoarseUpdate hJ s h z m F Y) (F t (Y t)) (Ici t) t ∧
    ‖F' t (Y' t) - F t (Y t)‖ ≤ ε + L * D := by
  intro t
  obtain ⟨a1, a2⟩ := directCoarseUpdate_oneSided_startup hJ s hh z m' F' Y'
  obtain ⟨b1, b2⟩ := directCoarseUpdate_oneSided_startup hJ s hh z m F Y
  have hstart := directCoarseStartup_le_half hJ hh
  have hexp : Real.exp (t - s) ≤ Real.exp h := Real.exp_le_exp.mpr (by simp only [t]; linarith)
  refine ⟨a1, b1, ?_, a2, b2, ?_⟩
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hexp ((norm_nonneg _).trans hm))
  · have hnode : directCoarseNode hJ s h (⟨0, by omega⟩, ⟨0, by omega⟩) = t := by
      simp [directCoarseNode, directCoarseEndpoint, t]
    have ht : t ∈ Icc s (s + h) := hnode ▸ directCoarseNode_mem hJ s hh (⟨0, by omega⟩, ⟨0, by omega⟩)
    have h1 := hest ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [hnode] at h1
    calc ‖F' t (Y' t) - F t (Y t)‖ ≤ ‖F' t (Y' t) - F t (Y' t)‖ + ‖F t (Y' t) - F t (Y t)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε + L * D := add_le_add h1 ((hLip t ht).trans (mul_le_mul_of_nonneg_left (hD t ht) hL))

/-- **Final-candidate stability, coarse** (`eq:picard-error-stability`). For the candidate after
`K + 1` updates, under the hypotheses of `directCoarsePicard_stability` (cache error `ε`, estimate error
`ε` at every node and every iterate, `L`-Lipschitz exact field between corresponding iterates,
`κ = Λ h L < 1`) and the interpolant bound `hI` with constant `ΛI`:

* the candidate means differ by at most `L · D*`, where
  `D* = ((e^h - 1) ε + Λ h (1 + e^h) ε)/(1 - Λ h L)` bounds `‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]}`;
* on every closed panel the within-panel derivatives of the two candidates differ by at most
  `e^h ε + ΛI ((1 + e^h) ε + L D*)` (this includes both one-sided derivatives at shared endpoints). -/
theorem directCoarsePicard_final_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ ΛI : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (hI : ∀ (i : Fin J) (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ directCoarsePanel J s h i, ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) w x‖ ≤ ΛI * B)
    (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i j : Fin J), ‖F' (directCoarseNode hJ s h (i, j))
        (directCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
      F (directCoarseNode hJ s h (i, j))
        (directCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖directCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) (K : ℕ) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard hJ s h z m' F' (K + 1) u) -
        F u (directCoarsePicard hJ s h z m F (K + 1) u)‖ ≤
        L * (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L))) ∧
    (∀ (i : Fin J) {u : ℝ}, u ∈ directCoarsePanel J s h i →
      ∃ d' d : E,
        HasDerivWithinAt (directCoarsePicard hJ s h z m' F' (K + 1)) d' (directCoarsePanel J s h i) u ∧
        HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d (directCoarsePanel J s h i) u ∧
        ‖d' - d‖ ≤ Real.exp h * ε + ΛI * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L)))) := by
  have hst := fun k => directCoarsePicard_stability hJ s hh hΛ0 hΛ z m m' F F' hL hε hm hest hLip hκ k
  refine ⟨fun u hu => ?_, fun i u hu => ?_⟩
  · exact (hLip (K + 1) u hu).trans (mul_le_mul_of_nonneg_left (hst (K + 1) u hu) hL)
  · exact directCoarseUpdate_derivative_stability hJ s hh z m m' F F'
      (directCoarsePicard hJ s h z m' F' K) (directCoarsePicard hJ s h z m F K) hL hm
      (fun i j => hest K i j) (hLip K) (hst K) hI i hu

/-- Simplified final-candidate stability (`≲ ε`): for `h ≤ 1/2`, `1 ≤ Λ`, `Λ h L ≤ 1/4`,
the means differ by at most `(4/3)(2 + 3Λ) h L ε ≤ (5/3) ε`-type bounds; precisely the derivatives
differ by at most `(2 + 5 ΛI) ε`. -/
theorem directCoarsePicard_final_stability_simple (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (hh2 : h ≤ 1 / 2) {Λ ΛI : ℝ} (hΛ1 : 1 ≤ Λ) (hΛI : 0 ≤ ΛI)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (hI : ∀ (i : Fin J) (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ directCoarsePanel J s h i, ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) w x‖ ≤ ΛI * B)
    (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i j : Fin J), ‖F' (directCoarseNode hJ s h (i, j))
        (directCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
      F (directCoarseNode hJ s h (i, j))
        (directCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖directCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L ≤ 1 / 4) (K : ℕ) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard hJ s h z m' F' (K + 1) u) -
        F u (directCoarsePicard hJ s h z m F (K + 1) u)‖ ≤ 5 / 3 * ε) ∧
    (∀ (i : Fin J) {u : ℝ}, u ∈ directCoarsePanel J s h i →
      ∃ d' d : E,
        HasDerivWithinAt (directCoarsePicard hJ s h z m' F' (K + 1)) d' (directCoarsePanel J s h i) u ∧
        HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d (directCoarsePanel J s h i) u ∧
        ‖d' - d‖ ≤ (2 + 5 * ΛI) * ε) := by
  have hst := fun k => directCoarsePicard_stability_simple hJ s hh hh2 (by linarith) hΛ z m m' F F'
    hL hε hm hest hLip hκ k
  have hLD : L * (4 / 3 * (2 + 3 * Λ) * h * ε) ≤ 5 / 3 * ε := by
    have h1 : h * L ≤ 1 / (4 * Λ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h2 : (2 + 3 * Λ) * (h * L) ≤ 5 / 4 := by
      have : (2 + 3 * Λ) * (h * L) ≤ (2 + 3 * Λ) * (1 / (4 * Λ)) := by gcongr
      refine this.trans ?_
      rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ ε from hε) (show (0:ℝ) ≤ 5/4 - (2 + 3 * Λ) * (h * L) by linarith)]
  refine ⟨fun u hu => ?_, fun i u hu => ?_⟩
  · exact ((hLip (K + 1) u hu).trans (mul_le_mul_of_nonneg_left (hst (K + 1) u hu) hL)).trans hLD
  · obtain ⟨d', d, h1, h2, h3⟩ := directCoarseUpdate_derivative_stability hJ s hh z m m' F F'
      (directCoarsePicard hJ s h z m' F' K) (directCoarsePicard hJ s h z m F K) hL hm
      (fun i j => hest K i j) (hLip K) (hst K) hI i hu
    refine ⟨d', d, h1, h2, h3.trans ?_⟩
    have he := exp_le_one_add_two_mul hh.le hh2
    have hB : (1 + Real.exp h) * ε + L * (4 / 3 * (2 + 3 * Λ) * h * ε) ≤ 5 * ε := by
      nlinarith
    have : ΛI * ((1 + Real.exp h) * ε + L * (4 / 3 * (2 + 3 * Λ) * h * ε)) ≤ ΛI * (5 * ε) :=
      mul_le_mul_of_nonneg_left hB hΛI
    nlinarith

/-- **Derivative stability of one fine update** (a single panel; two-sided derivatives). -/
theorem directFineUpdate_derivative_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m m' : E) (F F' : ℝ → E → E) (Y' Y : ℝ → E) {L ε D ΛI : ℝ} (hL : 0 ≤ L)
    (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ j : Fin J, ‖F' (directFineNode hJ s h j) (Y' (directFineNode hJ s h j)) -
      F (directFineNode hJ s h j) (Y' (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h), ‖F u (Y' u) - F u (Y u)‖ ≤ L * ‖Y' u - Y u‖)
    (hD : ∀ u ∈ Icc s (s + h), ‖Y' u - Y u‖ ≤ D)
    (hI : ∀ (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ Icc s (s + h), ‖lobattoInterpolate hJ s (s + h) w x‖ ≤ ΛI * B)
    {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    ∃ d' d : E, HasDerivAt (directFineUpdate hJ s h z m' F' Y') d' u ∧
      HasDerivAt (directFineUpdate hJ s h z m F Y) d u ∧
      ‖d' - d‖ ≤ Real.exp h * ε + ΛI * ((1 + Real.exp h) * ε + L * D) := by
  refine ⟨_, _, hasDerivAt_directFineUpdate hJ s h z m' F' Y' u,
    hasDerivAt_directFineUpdate hJ s h z m F Y u, ?_⟩
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, by linarith⟩)
  have hnodeB : ∀ j : Fin J, ‖directFineSamples hJ s h m' F' Y' j -
      directFineSamples hJ s h m F Y j‖ ≤ (1 + Real.exp h) * ε + L * D := by
    intro j
    have hp := directFineNode_mem hJ s hh j
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hm
    refine (norm_directCenteredField_sub_le s m m' F F' Y' Y hp.1 hm (hest j)
      (hLip _ hp) hL (hD _ hp)).trans ?_
    have : Real.exp (directFineNode hJ s h j - s) ≤ Real.exp h :=
      Real.exp_le_exp.mpr (by linarith [hp.2])
    have : (1 + Real.exp (directFineNode hJ s h j - s)) * ε ≤ (1 + Real.exp h) * ε := by
      gcongr
    linarith
  have hB0 : 0 ≤ (1 + Real.exp h) * ε + L * D := by
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hm
    have := Real.exp_pos h
    positivity
  have hI' := hI (directFineSamples hJ s h m' F' Y' - directFineSamples hJ s h m F Y) _ hB0
    (fun j => by simpa using hnodeB j) u hu
  have hdiff : Real.exp (u - s) • m' + lobattoInterpolate hJ s (s + h)
      (directFineSamples hJ s h m' F' Y') u -
      (Real.exp (u - s) • m + lobattoInterpolate hJ s (s + h) (directFineSamples hJ s h m F Y) u) =
      Real.exp (u - s) • (m' - m) + lobattoInterpolate hJ s (s + h)
        (directFineSamples hJ s h m' F' Y' - directFineSamples hJ s h m F Y) u := by
    rw [lobattoInterpolate_sub, smul_sub]; abel
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add ?_ hI')
  have hexp : 0 < Real.exp (u - s) := Real.exp_pos _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hexp]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hu.2])) hm (norm_nonneg _)
    (Real.exp_pos h).le

/-- **Final-candidate stability, fine** (a single panel, two-sided derivatives). -/
theorem directFinePicard_final_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ ΛI : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (hI : ∀ (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ Icc s (s + h), ‖lobattoInterpolate hJ s (s + h) w x‖ ≤ ΛI * B)
    (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (j : Fin J), ‖F' (directFineNode hJ s h j)
        (directFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
      F (directFineNode hJ s h j)
        (directFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖directFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) (K : ℕ) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (directFinePicard hJ s h z m' F' (K + 1) u) -
        F u (directFinePicard hJ s h z m F (K + 1) u)‖ ≤
        L * (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L))) ∧
    (∀ u ∈ Icc s (s + h),
      ∃ d' d : E, HasDerivAt (directFinePicard hJ s h z m' F' (K + 1)) d' u ∧
        HasDerivAt (directFinePicard hJ s h z m F (K + 1)) d u ∧
        ‖d' - d‖ ≤ Real.exp h * ε + ΛI * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L)))) := by
  have hst := fun k => directFinePicard_stability hJ s hh hΛ0 hΛ z m m' F F' hL hε hm hest hLip hκ k
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · exact (hLip (K + 1) u hu).trans (mul_le_mul_of_nonneg_left (hst (K + 1) u hu) hL)
  · exact directFineUpdate_derivative_stability hJ s hh z m m' F F'
      (directFinePicard hJ s h z m' F' K) (directFinePicard hJ s h z m F K) hL hm
      (fun j => hest K j) (hLip K) (hst K) hI hu

end Direct

end SqrtDiffusion.Predictor
