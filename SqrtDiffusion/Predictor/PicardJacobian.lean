import SqrtDiffusion.Predictor.DirectPicardContraction

/-!
# The Jacobian recurrence of the stored direct Picard iterates

Differentiating the stored exact-score update with respect to the starting point `z`
(`eq:picard-jacobian-update`):
`D_z Z^{[k+1]}_u - I = (v_u - 1) C_s(z) + 𝒰[C_u(Z_u^{[k]}) D_z Z_u^{[k]} - v_u C_s(z)]`,
`v_u = e^{u-s}`. The scalar coefficients of `𝒰` do not depend on `z`, which is made explicit by the
coefficient form `linOp` of the coarse and fine direct operators. The covariance `C_u = D m_u` is the
supplied Fréchet derivative of the field; nothing else about posteriors is used.

All norms of the Jacobian are operator norms `‖·‖_{E →L E}` (not Hilbert–Schmidt).
-/

noncomputable section
open Set

namespace SqrtDiffusion.Predictor

/-! ### Coefficient form of the direct operators -/

section Coefficients

variable {J : ℕ} {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An operator with scalar coefficients `coeff p u`. -/
def linOp [Fintype ι] (coeff : ι → ℝ → ℝ) (v : ι → W) (u : ℝ) : W :=
  ∑ p, coeff p u • v p

/-- Scalar coefficient of the coarse correction: the weight of the datum at node `(i, j)`. -/
def directCoarseCoeff (hJ : 2 ≤ J) (s h : ℝ) (p : Fin J × Fin J) (u : ℝ) : ℝ :=
  (basedPolynomialPrimitive (directCoarseEndpoint J s h p.1.castSucc)
    (Lagrange.basis Finset.univ (lobattoNode J hJ (directCoarseEndpoint J s h p.1.castSucc)
      (directCoarseEndpoint J s h p.1.succ)) p.2)).eval
      (panelClamp (directCoarseEndpoint J s h p.1.castSucc) (directCoarseEndpoint J s h p.1.succ) u) -
  (basedPolynomialPrimitive (directCoarseEndpoint J s h p.1.castSucc)
    (Lagrange.basis Finset.univ (lobattoNode J hJ (directCoarseEndpoint J s h p.1.castSucc)
      (directCoarseEndpoint J s h p.1.succ)) p.2)).eval (directCoarseEndpoint J s h p.1.castSucc)

/-- Scalar coefficient of the fine correction. -/
def directFineCoeff (hJ : 2 ≤ J) (s h : ℝ) (j : Fin J) (u : ℝ) : ℝ :=
  (basedPolynomialPrimitive s (Lagrange.basis Finset.univ (lobattoNode J hJ s (s + h)) j)).eval u

/-- The coarse correction has scalar coefficients independent of the data. -/
theorem directCoarseOp_eq_linOp (hJ : 2 ≤ J) (s h : ℝ) (v : Fin J × Fin J → W) (u : ℝ) :
    directCoarseOp hJ s h v u = linOp (directCoarseCoeff hJ s h) v u := by
  unfold directCoarseOp directCoarseNodalIntegral piecewisePrimitive directCoarsePanelPrimitive
    integratedLobatto linOp directCoarseCoeff
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_smul, Finset.sum_sub_distrib]

/-- The fine correction has scalar coefficients independent of the data. -/
theorem directFineOp_eq_linOp (hJ : 2 ≤ J) (s h : ℝ) (v : Fin J → W) (u : ℝ) :
    directFineOp hJ s h v u = linOp (directFineCoeff hJ s h) v u := rfl

end Coefficients

/-! ### The Jacobian recurrence -/

section Jacobian

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Jacobian of the nodal Picard iterates in the starting point, defined by the recurrence
`eq:picard-jacobian-update` (Euler Jacobian `1 + (v_u - 1) C_s(z)` for `k = 0`). -/
def picardJacobian (node : ι → ℝ) (coeff : ι → ℝ → ℝ) (s : ℝ) (z : E) (F : ℝ → E → E)
    (C : ℝ → E → E →L[ℝ] E) : ℕ → ℝ → (E →L[ℝ] E)
  | 0 => fun u => 1 + (Real.exp (u - s) - 1) • C s z
  | k + 1 => fun u => 1 + (Real.exp (u - s) - 1) • C s z +
      linOp coeff (fun p => (C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))).comp
        (picardJacobian node coeff s z F C k (node p)) -
          Real.exp (node p - s) • C s z) u

/-- **The Jacobian recurrence**: `z ↦ Z^{[k]}_u(z)` (with cache `m = F_s(z)`) has Fréchet derivative
`picardJacobian`, provided `F_s` has derivative `C_s(z)` at `z` and `F_{u_p}` has derivative
`C_{u_p}(Z^{[k]}_{u_p})` at each iterate at each node. -/
theorem hasFDerivAt_nodalPicard_linOp (node : ι → ℝ) (coeff : ι → ℝ → ℝ) (s : ℝ) (z : E)
    (F : ℝ → E → E) (C : ℝ → E → E →L[ℝ] E) (hFs : HasFDerivAt (F s) (C s z) z)
    (hF : ∀ k p, HasFDerivAt (F (node p))
      (C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p)))
      (nodalPicard node (linOp coeff) s z (F s z) F k (node p))) (k : ℕ) (u : ℝ) :
    HasFDerivAt (fun z' => nodalPicard node (linOp coeff) s z' (F s z') F k u)
      (picardJacobian node coeff s z F C k u) z := by
  have hEuler : ∀ u : ℝ, HasFDerivAt (fun z' => directEulerCurve s z' (F s z') u)
      (1 + (Real.exp (u - s) - 1) • C s z) z := by
    intro u
    have := (hasFDerivAt_id z).add (hFs.const_smul (Real.exp (u - s) - 1))
    convert this using 1
    funext z'
    simp [directEulerCurve]
  induction k generalizing u with
  | zero => simpa [nodalPicard, picardJacobian] using hEuler u
  | succ k ih =>
    have hterm : ∀ p ∈ (Finset.univ : Finset ι), HasFDerivAt (fun z' =>
        coeff p u • directCenteredField F s (F s z')
          (nodalPicard node (linOp coeff) s z' (F s z') F k) (node p))
        (coeff p u • ((C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))).comp
          (picardJacobian node coeff s z F C k (node p)) -
            Real.exp (node p - s) • C s z)) z := by
      intro p _
      refine HasFDerivAt.const_smul ?_ _
      have h1 := HasFDerivAt.comp (g := F (node p)) (f := fun z' =>
        nodalPicard node (linOp coeff) s z' (F s z') F k (node p)) z (hF k p) (ih (node p))
      have h2 := hFs.const_smul (Real.exp (node p - s))
      exact h1.sub h2
    have hsum2 := HasFDerivAt.fun_sum hterm
    have := (hEuler u).fun_add hsum2
    simpa [nodalPicard, nodalUpdate, picardJacobian, linOp] using this

/-- Sup bound of the Jacobian deviation `A_k = sup_u ‖D_z Z^{[k]}_u - I‖` (operator norm), uniform in
`k`: the manuscript's `𝒜_k ≲ hL + κ` with explicit constants. Here `κ = Λ h L < 1`, `Λ` is the nodal
operator bound for **operator-valued data** (`hΛ`), `L` bounds the covariance `‖C‖_op` at the nodes
along the iterates and at `(s, z)`. -/
theorem norm_picardJacobian_sub_one_le (node : ι → ℝ) (coeff : ι → ℝ → ℝ) (s h : ℝ) (z : E)
    (F : ℝ → E → E) (C : ℝ → E → E →L[ℝ] E) {Λ L : ℝ} (hh : 0 ≤ h) (hΛ0 : 0 ≤ Λ) (hL : 0 ≤ L)
    (hnode : ∀ p, node p ∈ Icc s (s + h))
    (hΛ : ∀ (v : ι → (E →L[ℝ] E)) (B : ℝ), 0 ≤ B → (∀ p, ‖v p‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖linOp coeff v u‖ ≤ Λ * B * (u - s))
    (hCs : ‖C s z‖ ≤ L)
    (hC : ∀ k p, ‖C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))‖ ≤ L)
    (hκ : Λ * h * L < 1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h), ‖picardJacobian node coeff s z F C k u - 1‖ ≤
      ((Real.exp h - 1) * L + Λ * h * L * (1 + Real.exp h)) / (1 - Λ * h * L) := by
  set κ := Λ * h * L with hκdef
  set c := (Real.exp h - 1) * L + Λ * h * L * (1 + Real.exp h) with hc
  have hκ0 : 0 ≤ κ := mul_nonneg (mul_nonneg hΛ0 hh) hL
  have hpos : 0 < 1 - κ := by linarith
  have hexp1 : 0 ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
  have hexp_u : ∀ u ∈ Icc s (s + h), Real.exp (u - s) ≤ Real.exp h := fun u hu =>
    Real.exp_le_exp.mpr (by linarith [hu.2])
  have hexp_u1 : ∀ u ∈ Icc s (s + h), 0 ≤ Real.exp (u - s) - 1 := fun u hu => by
    have : 0 ≤ u - s := by linarith [hu.1]
    linarith [Real.add_one_le_exp (u - s)]
  have hc0 : 0 ≤ c := by
    have : 0 ≤ Λ * h * L * (1 + Real.exp h) := by
      have := Real.exp_pos h
      positivity
    have : 0 ≤ (Real.exp h - 1) * L := mul_nonneg hexp1 hL
    linarith
  -- the Euler part
  have hEul : ∀ u ∈ Icc s (s + h),
      ‖(Real.exp (u - s) - 1) • C s z‖ ≤ (Real.exp h - 1) * L := fun u hu => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hexp_u1 u hu)]
    exact mul_le_mul (by linarith [hexp_u u hu]) hCs (norm_nonneg _) hexp1
  induction k with
  | zero =>
    intro u hu
    have : picardJacobian node coeff s z F C 0 u - 1 = (Real.exp (u - s) - 1) • C s z := by
      simp [picardJacobian]
    rw [this]
    refine (hEul u hu).trans ?_
    rw [le_div_iff₀ hpos]
    have : 0 ≤ (Real.exp h - 1) * L * κ := mul_nonneg (mul_nonneg hexp1 hL) hκ0
    nlinarith [mul_nonneg (mul_nonneg hΛ0 hh) hL, mul_nonneg (mul_nonneg (mul_nonneg hΛ0 hh) hL)
      (Real.exp_pos h).le]
  | succ k ih =>
    intro u hu
    set D := c / (1 - κ) with hD
    have hnodeB : ∀ p, ‖(C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))).comp
        (picardJacobian node coeff s z F C k (node p)) - Real.exp (node p - s) • C s z‖ ≤
        L * (1 + D) + Real.exp h * L := by
      intro p
      have hj : ‖picardJacobian node coeff s z F C k (node p)‖ ≤ 1 + D := by
        have h1 := ih (node p) (hnode p)
        calc ‖picardJacobian node coeff s z F C k (node p)‖
            = ‖(picardJacobian node coeff s z F C k (node p) - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖picardJacobian node coeff s z F C k (node p) - 1‖ + ‖(1 : E →L[ℝ] E)‖ :=
              norm_add_le _ _
          _ ≤ D + 1 := add_le_add h1 ContinuousLinearMap.norm_id_le
          _ = 1 + D := by ring
      have hD0 : 0 ≤ D := div_nonneg hc0 hpos.le
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hC k p) hj (norm_nonneg _) hL)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hexp_u _ (hnode p)) hCs (norm_nonneg _) (Real.exp_pos h).le
    have hB0 : 0 ≤ L * (1 + D) + Real.exp h * L := by
      have hD0 : 0 ≤ D := div_nonneg hc0 hpos.le
      have := Real.exp_pos h
      positivity
    have hop := hΛ _ _ hB0 hnodeB u hu
    have hid : picardJacobian node coeff s z F C (k + 1) u - 1 = (Real.exp (u - s) - 1) • C s z +
        linOp coeff (fun p => (C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))).comp
          (picardJacobian node coeff s z F C k (node p)) - Real.exp (node p - s) • C s z) u := by
      simp only [picardJacobian]; abel
    rw [hid]
    have hus : u - s ≤ h := by linarith [hu.2]
    have hus0 : 0 ≤ u - s := by linarith [hu.1]
    have hD0 : 0 ≤ D := div_nonneg hc0 hpos.le
    refine (norm_add_le _ _).trans ((add_le_add (hEul u hu) hop).trans ?_)
    have hBnn : 0 ≤ Λ * (L * (1 + D) + Real.exp h * L) :=
      mul_nonneg hΛ0 hB0
    have h1 : Λ * (L * (1 + D) + Real.exp h * L) * (u - s) ≤
        Λ * (L * (1 + D) + Real.exp h * L) * h := mul_le_mul_of_nonneg_left hus hBnn
    have h2 : (Real.exp h - 1) * L + Λ * (L * (1 + D) + Real.exp h * L) * h = c + κ * D := by
      simp only [hc, hκdef]; ring
    have h3 : c + κ * D = D := by
      rw [hD]; field_simp; ring
    linarith

end Jacobian

/-! ### Instances: the stored direct coarse and fine recursions -/

section Direct

variable {J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directCoarsePicard_eq_nodalPicard_linOp (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (k : ℕ) :
    directCoarsePicard hJ s h z m F k =
      nodalPicard (directCoarseNode hJ s h) (linOp (directCoarseCoeff hJ s h)) s z m F k := by
  rw [directCoarsePicard_eq_nodalPicard]
  congr 1
  funext v u
  exact directCoarseOp_eq_linOp hJ s h v u

theorem directFinePicard_eq_nodalPicard_linOp (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F : ℝ → E → E) (k : ℕ) :
    directFinePicard hJ s h z m F k =
      nodalPicard (directFineNode hJ s h) (linOp (directFineCoeff hJ s h)) s z m F k := by
  rw [directFinePicard_eq_nodalPicard]
  congr 1

/-- **Jacobian recurrence for the stored coarse recursion** (`eq:picard-jacobian-update`): the map
`z ↦ Z^{[k]}_u(z)` of `directCoarsePicard` with the cache `F_s(z)` has Jacobian `picardJacobian`,
which satisfies `D_z Z^{[k+1]}_u - I = (v_u - 1) C_s(z) + 𝒰[C_u(Z_u^{[k]}) D_z Z_u^{[k]} - v_u C_s(z)]`
with `𝒰 = directCoarseNodalIntegral`. -/
theorem hasFDerivAt_directCoarsePicard (hJ : 2 ≤ J) (s h : ℝ) (z : E) (F : ℝ → E → E)
    (C : ℝ → E → E →L[ℝ] E) (hFs : HasFDerivAt (F s) (C s z) z)
    (hF : ∀ k (p : Fin J × Fin J), HasFDerivAt (F (directCoarseNode hJ s h p))
      (C (directCoarseNode hJ s h p)
        (directCoarsePicard hJ s h z (F s z) F k (directCoarseNode hJ s h p)))
      (directCoarsePicard hJ s h z (F s z) F k (directCoarseNode hJ s h p))) (k : ℕ) (u : ℝ) :
    HasFDerivAt (fun z' => directCoarsePicard hJ s h z' (F s z') F k u)
      (picardJacobian (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s z F C k u) z := by
  simp only [directCoarsePicard_eq_nodalPicard_linOp]
  exact hasFDerivAt_nodalPicard_linOp _ _ s z F C hFs (fun k p => by
    simpa only [directCoarsePicard_eq_nodalPicard_linOp] using hF k p) k u

/-- The recurrence in the manuscript's form, with the actual operator `𝒰 = directCoarseNodalIntegral`
acting on operator-valued nodal data. -/
theorem picardJacobian_coarse_succ (hJ : 2 ≤ J) (s h : ℝ) (z : E) (F : ℝ → E → E)
    (C : ℝ → E → E →L[ℝ] E) (k : ℕ) (u : ℝ) :
    picardJacobian (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s z F C (k + 1) u - 1 =
      (Real.exp (u - s) - 1) • C s z + directCoarseNodalIntegral hJ s h
        (fun i j => (C (directCoarseNode hJ s h (i, j))
          (directCoarsePicard hJ s h z (F s z) F k (directCoarseNode hJ s h (i, j)))).comp
            (picardJacobian (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s z F C k
              (directCoarseNode hJ s h (i, j))) -
          Real.exp (directCoarseNode hJ s h (i, j) - s) • C s z) u := by
  have h1 : picardJacobian (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s z F C (k + 1) u - 1 =
      (Real.exp (u - s) - 1) • C s z + linOp (directCoarseCoeff hJ s h)
        (fun p => (C (directCoarseNode hJ s h p)
          (nodalPicard (directCoarseNode hJ s h) (linOp (directCoarseCoeff hJ s h)) s z (F s z) F k
            (directCoarseNode hJ s h p))).comp
            (picardJacobian (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s z F C k
              (directCoarseNode hJ s h p)) -
          Real.exp (directCoarseNode hJ s h p - s) • C s z) u := by
    simp only [picardJacobian]; abel
  rw [h1, ← directCoarseOp_eq_linOp]
  simp only [directCoarsePicard_eq_nodalPicard_linOp]
  rfl

/-- **Jacobian deviation for the stored coarse recursion**, `𝒜_k ≲ hL + κ_Pic` uniformly in `k`
with explicit constants. Here `hΛ` is the nodal operator bound for matrix-valued (operator-valued)
data, `L` bounds the covariance in operator norm along the iterates at the nodes and at `(s, z)`.
The supremum is over the real interval `[s, s+h]`. -/
theorem norm_picardJacobian_coarse_sub_one_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Λ L : ℝ} (hΛ0 : 0 ≤ Λ) (hL : 0 ≤ L)
    (hΛ : ∀ (v : Fin J → Fin J → (E →L[ℝ] E)) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z : E) (F : ℝ → E → E) (C : ℝ → E → E →L[ℝ] E) (hCs : ‖C s z‖ ≤ L)
    (hC : ∀ k (p : Fin J × Fin J), ‖C (directCoarseNode hJ s h p)
      (directCoarsePicard hJ s h z (F s z) F k (directCoarseNode hJ s h p))‖ ≤ L)
    (hκ : Λ * h * L < 1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖picardJacobian (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s z F C k u - 1‖ ≤
        ((Real.exp h - 1) * L + Λ * h * L * (1 + Real.exp h)) / (1 - Λ * h * L) :=
  norm_picardJacobian_sub_one_le _ _ s h z F C hh.le hΛ0 hL (directCoarseNode_mem hJ s hh)
    (fun v B hB hv u hu => by
      rw [← directCoarseOp_eq_linOp]; exact hΛ _ B hB (fun i j => hv (i, j)) u hu)
    hCs (fun k p => by simpa only [directCoarsePicard_eq_nodalPicard_linOp] using hC k p) hκ k

/-- The same bound in the simplified `≲ hL + κ` form: for `h ≤ 1/2` and `κ = Λ h L ≤ 1/4`,
`‖D_z Z^{[k]} - I‖ ≤ (8/3) h L + 4 κ`. -/
theorem norm_picardJacobian_coarse_sub_one_le_simple (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (hh2 : h ≤ 1 / 2) {Λ L : ℝ} (hΛ0 : 0 ≤ Λ) (hL : 0 ≤ L)
    (hΛ : ∀ (v : Fin J → Fin J → (E →L[ℝ] E)) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z : E) (F : ℝ → E → E) (C : ℝ → E → E →L[ℝ] E) (hCs : ‖C s z‖ ≤ L)
    (hC : ∀ k (p : Fin J × Fin J), ‖C (directCoarseNode hJ s h p)
      (directCoarsePicard hJ s h z (F s z) F k (directCoarseNode hJ s h p))‖ ≤ L)
    (hκ : Λ * h * L ≤ 1 / 4) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖picardJacobian (directCoarseNode hJ s h) (directCoarseCoeff hJ s h) s z F C k u - 1‖ ≤
        8 / 3 * h * L + 4 * (Λ * h * L) := by
  intro u hu
  have h1 := norm_picardJacobian_coarse_sub_one_le hJ s hh hΛ0 hL hΛ z F C hCs hC
    (by linarith) k u hu
  refine h1.trans ?_
  have hκ0 : 0 ≤ Λ * h * L := mul_nonneg (mul_nonneg hΛ0 hh.le) hL
  have hpos : 0 < 1 - Λ * h * L := by linarith
  have he := exp_le_one_add_two_mul hh.le hh2
  rw [div_le_iff₀ hpos]
  have hc : (Real.exp h - 1) * L + Λ * h * L * (1 + Real.exp h) ≤ 2 * h * L + 3 * (Λ * h * L) := by
    have : (Real.exp h - 1) * L ≤ 2 * h * L := by gcongr; linarith
    have : Λ * h * L * (1 + Real.exp h) ≤ Λ * h * L * 3 := by gcongr; linarith
    linarith
  have hhL : 0 ≤ h * L := mul_nonneg hh.le hL
  nlinarith

/-- Jacobian deviation for the stored fine recursion (single panel). -/
theorem norm_picardJacobian_fine_sub_one_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Λ L : ℝ} (hΛ0 : 0 ≤ Λ) (hL : 0 ≤ L)
    (hΛ : ∀ (v : Fin J → (E →L[ℝ] E)) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z : E) (F : ℝ → E → E) (C : ℝ → E → E →L[ℝ] E) (hCs : ‖C s z‖ ≤ L)
    (hC : ∀ k (j : Fin J), ‖C (directFineNode hJ s h j)
      (directFinePicard hJ s h z (F s z) F k (directFineNode hJ s h j))‖ ≤ L)
    (hκ : Λ * h * L < 1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖picardJacobian (directFineNode hJ s h) (directFineCoeff hJ s h) s z F C k u - 1‖ ≤
        ((Real.exp h - 1) * L + Λ * h * L * (1 + Real.exp h)) / (1 - Λ * h * L) :=
  norm_picardJacobian_sub_one_le _ _ s h z F C hh.le hΛ0 hL (directFineNode_mem hJ s hh)
    (fun v B hB hv u hu => by
      rw [← directFineOp_eq_linOp]; exact hΛ _ B hB hv u hu)
    hCs (fun k p => by simpa only [directFinePicard_eq_nodalPicard_linOp] using hC k p) hκ k

/-- Jacobian recurrence for the stored fine recursion. -/
theorem hasFDerivAt_directFinePicard (hJ : 2 ≤ J) (s h : ℝ) (z : E) (F : ℝ → E → E)
    (C : ℝ → E → E →L[ℝ] E) (hFs : HasFDerivAt (F s) (C s z) z)
    (hF : ∀ k (j : Fin J), HasFDerivAt (F (directFineNode hJ s h j))
      (C (directFineNode hJ s h j)
        (directFinePicard hJ s h z (F s z) F k (directFineNode hJ s h j)))
      (directFinePicard hJ s h z (F s z) F k (directFineNode hJ s h j))) (k : ℕ) (u : ℝ) :
    HasFDerivAt (fun z' => directFinePicard hJ s h z' (F s z') F k u)
      (picardJacobian (directFineNode hJ s h) (directFineCoeff hJ s h) s z F C k u) z := by
  simp only [directFinePicard_eq_nodalPicard_linOp]
  exact hasFDerivAt_nodalPicard_linOp _ _ s z F C hFs (fun k p => by
    simpa only [directFinePicard_eq_nodalPicard_linOp] using hF k p) k u

end Direct

end SqrtDiffusion.Predictor
