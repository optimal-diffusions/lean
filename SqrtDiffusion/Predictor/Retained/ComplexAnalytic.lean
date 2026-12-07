import SqrtDiffusion.Predictor.Retained.ComplexNodal

/-!
# Analytic-data bounds for the retained operator (`eq:picard-coefficient-operator`)

For a family `f_j`, `j ≤ ι`, of functions analytic near the ellipses `E_ρ(I_j)` and bounded by `M`
on their boundary curves (`AnalyticOnBernsteinEllipse`), and the nodal data
`v j k = f_j(u_{j,k})` (`retainedCNodalData`), the manuscript proves, for `ρ ∈ {ρ_J, ρ_*}`,
`‖g‖_ρ ≲ J ‖f‖_ρ` (`eq:picard-analytic-operator`), and for `u ∈ E_ρ(I_ι)`

`|(𝒰f)(u)| ≲ J² |u - s| ‖f‖_ρ`,  `|𝒱 f| ≲ J² ‖f‖_ρ`  (`eq:picard-coefficient-operator`),

with the norms restricted to the ellipses over `I_0, …, I_ι`.  This file proves these with explicit
constants.  The two interpolation inputs are the `Q`- and `Q_c`-gains of the existing analytic
Chebyshev bounds (`eq:interpolation-coefficient-bounds`): `RetainedInterpGain` and
`RetainedCoeffGain`; they are instantiated for `ρ ≥ 1.04` (in particular `ρ_* = 26/25`) with
`Q = 54 J`, `Q_c = 54`, and for `ρ_J = 1 + c_ρ/J` with `Q = 4(1 + 1/c_ρ) J`, `Q_c = 4(1 + 1/c_ρ)`.

The proof follows the manuscript: the interpolants `ℐ_{J,I_j} f_j` are bounded by `D = Q M` on the
ellipses; the inner integral `G_ι` is bounded by `3 D τ_ι` on `E_ρ(I_ι)` (real prefix of length
`≤ τ_ι` plus the primitive over a ball of radius `ρ|I_ι| ≤ 2τ_ι`); division by
`|ω| ≥ (5/8) τ_ι` (`ComplexGeometry`, this is the geometric fact that the ellipse avoids the zero of
`sinh(u - s)`) gives `‖g̃‖ ≤ (24/5) D`; then the analytic interpolation gain applies to `g̃`, whose real
nodal values are those of the normalized integral (`retainedC_normalizedNodes_eq`).

*Deviation.* The manuscript's norm `‖f‖_ρ` is a maximum over `ι` of suprema of the analytic extension
of `f|_{I_ι}`; here the extension is a family `f_j : ℂ → V`, one per subinterval, which is more general
(a single analytic function gives `f_j = f`) and avoids a choice of continuation across overlapping
ellipses.  The hypotheses use the boundary bound of `AnalyticOnBernsteinEllipse`.
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {N M : ℕ}

/-! ### Interpolation gains -/

/-- *Interpolant gain* `Q` on `E_ρ`: for every function analytic near `E_ρ([a,b])` and bounded by
`M` on its boundary curve, the Chebyshev–Lobatto interpolant of its nodal values is bounded by
`Q M` on `E_ρ([a,b])` (`eq:interpolation-coefficient-bounds`, second part). -/
def RetainedInterpGain (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] {N : ℕ} (hN : 0 < N)
    (ρ Q : ℝ) : Prop :=
  ∀ (a b M : ℝ) (g : ℂ → V), a < b → AnalyticOnBernsteinEllipse a b ρ M g →
    ∀ w ∈ panelEllipse a b ρ, ‖lobattoInterpolateC N a b (lobattoNodalData hN a b g) w‖ ≤ Q * M

/-- *Coefficient gain* `Q_c` on `E_ρ`: `ρ^r ‖c_r‖ ≤ Q_c M` for the DCT-I coefficients of the nodal
values (`eq:interpolation-coefficient-bounds`, first part). -/
def RetainedCoeffGain (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] {N : ℕ} (hN : 0 < N)
    (ρ Qc : ℝ) : Prop :=
  ∀ (a b M : ℝ) (g : ℂ → V), a < b → AnalyticOnBernsteinEllipse a b ρ M g →
    ∀ r : Fin (N + 1), ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b g) r‖ ≤
      Qc * M

section Gains

variable [CompleteSpace V] (hN : 0 < N)

/-- Wide ellipses `ρ ≥ 1.04` (in particular `ρ_* = 26/25`): `Q = 54 J`. -/
theorem retainedCInterpGain_wide {ρ : ℝ} (hρ : 1.04 ≤ ρ) :
    RetainedInterpGain V hN ρ (((N : ℝ) + 1) * 54) := by
  intro a b M g hab hg w hw
  have := norm_lobattoInterpolateC_le_of_analytic_ge hN hab hρ hg (z := w)
    (by rw [joukowskiFilledEllipse_eq_panelEllipse]; exact hw)
  calc _ ≤ ((N : ℝ) + 1) * (54 * M) := this
    _ = _ := by ring

theorem retainedCCoeffGain_wide {ρ : ℝ} (hρ : 1.04 ≤ ρ) : RetainedCoeffGain V hN ρ 54 := by
  intro a b M g hab hg r
  exact rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge hN hab hρ hg r

/-- Narrow ellipses `ρ_J = 1 + c_ρ/J`, `c_ρ > 0`: `Q = 4 (1 + 1/c_ρ) J`. -/
theorem retainedCInterpGain_narrow {cρ : ℝ} (hc : 0 < cρ) :
    RetainedInterpGain V hN (rhoJ cρ (N + 1)) (((N : ℝ) + 1) * (4 * (1 + 1 / cρ))) := by
  intro a b M g hab hg w hw
  have := norm_lobattoInterpolateC_rhoJ_le_of_analytic hN hab hc hg (z := w)
    (by rw [joukowskiFilledEllipse_eq_panelEllipse]; exact hw)
  calc _ ≤ ((N : ℝ) + 1) * (4 * (1 + 1 / cρ) * M) := this
    _ = _ := by ring

theorem retainedCCoeffGain_narrow {cρ : ℝ} (hc : 0 < cρ) :
    RetainedCoeffGain V hN (rhoJ cρ (N + 1)) (4 * (1 + 1 / cρ)) := by
  intro a b M g hab hg r
  exact rhoJ_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic hN hab hc hg r

end Gains

/-! ### The inner integral on the ellipse -/

section Inner

variable (hN : 0 < N) {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (v : Fin M → Fin (N + 1) → V)

include hm

/-- The real inner integral is bounded by `D (u - x_0)` when the interpolants of the subintervals
`k ≤ ι` are bounded by `D` (a version of `norm_retainedInnerIntegral_le` with a prescribed bound on
the interpolants). -/
theorem norm_retainedInnerIntegral_le_of_bound (i : Fin M) {D : ℝ}
    (hD : ∀ k : Fin M, k ≤ i → ∀ y ∈ Icc (x k.castSucc) (x k.succ),
      ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k) y‖ ≤ D)
    {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖retainedInnerIntegral hN x v u‖ ≤ D * (u - x 0) := by
  rw [retainedInnerIntegral_on_panel hm v i hu]
  have hterm : ∀ k : Fin M, ‖(if k < i then
      integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k) (x k.succ) -
        integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)
          (x k.castSucc) else 0)‖ ≤
      if k < i then D * (x k.succ - x k.castSucc) else 0 := by
    intro k
    by_cases hk : k < i
    · simp only [hk, ↓reduceIte, integratedLobatto_self, sub_zero]
      have hab := retainedMesh_lt hm k
      exact retained_norm_integratedLobatto_le _ hab (v k) (hD k hk.le) ⟨hab.le, le_rfl⟩
    · simp [hk]
  have hpre : ‖primitivePrefix x
      (fun k => integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)) i‖ ≤
      D * (x i.castSucc - x 0) := by
    unfold primitivePrefix
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans ?_)
    have hs := retained_sum_ite_lt_succ_sub (E := ℝ) x i
    refine le_of_eq ?_
    calc (∑ k : Fin M, if k < i then D * (x k.succ - x k.castSucc) else 0)
        = D * ∑ k : Fin M, (if k < i then x k.succ - x k.castSucc else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      _ = D * (x i.castSucc - x 0) := by rw [hs]
  have hlast : ‖integratedLobatto (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ) (v i) u‖ ≤
      D * (u - x i.castSucc) :=
    retained_norm_integratedLobatto_le _ (retainedMesh_lt hm i) (v i) (hD i le_rfl) hu
  calc _ ≤ ‖primitivePrefix x
        (fun k => integratedLobatto (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k)) i‖ +
        ‖integratedLobatto (by omega : 2 ≤ N + 1) (x i.castSucc) (x i.succ) (v i) u‖ :=
        norm_add_le _ _
    _ ≤ D * (x i.castSucc - x 0) + D * (u - x i.castSucc) := add_le_add hpre hlast
    _ = _ := by ring

/-- **The inner integral on the ellipse** is bounded by `3 D τ_ι`: if the real interpolants over
`I_k`, `k ≤ ι`, and the complex interpolant over `E_ρ(I_ι)` are bounded by `D`, `1 ≤ ρ ≤ 2`, then
`‖G_ι(z)‖ ≤ 3 D τ_ι` for `z ∈ E_ρ(I_ι)`. -/
theorem norm_retainedCInnerIntegral_le (i : Fin M) {ρ D : ℝ} (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2)
    (hDreal : ∀ k : Fin M, k ≤ i → ∀ y ∈ Icc (x k.castSucc) (x k.succ),
      ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k) y‖ ≤ D)
    (hDc : ∀ w ∈ panelEllipse (x i.castSucc) (x i.succ) ρ,
      ‖lobattoInterpolateC N (x i.castSucc) (x i.succ) (v i) w‖ ≤ D) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖retainedCInnerIntegral hN x v i z‖ ≤ 3 * D * (x i.castSucc - s) := by
  have hab := retainedMesh_lt hm i
  have hleft : ((x i.castSucc : ℝ) : ℂ) ∈ panelEllipse (x i.castSucc) (x i.succ) ρ :=
    ofReal_mem_panelEllipse hab hρ1 ⟨le_rfl, hab.le⟩
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hDc _ hleft)
  have hmv := (convex_panelEllipse hab hρ1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := retainedCInnerIntegral hN x v i)
    (f' := fun w => lobattoInterpolateC N (x i.castSucc) (x i.succ) (v i) w) (C := D)
    (x := ((x i.castSucc : ℝ) : ℂ)) (y := z)
    (fun w _ => (hasDerivAt_retainedCInnerIntegral hN x v i w).hasDerivWithinAt)
    hDc hleft hz
  have hfa : retainedCInnerIntegral hN x v i ((x i.castSucc : ℝ) : ℂ) =
      retainedInnerIntegral hN x v (x i.castSucc) := by
    unfold retainedCInnerIntegral
    rw [integratedChebyshevC_left, add_zero]
  rw [hfa] at hmv
  have hd := norm_sub_left_le_of_mem_panelEllipse hab hρ1 hz
  have hpre := norm_retainedInnerIntegral_le_of_bound hN hm v i hDreal
    (u := x i.castSucc) ⟨le_rfl, hab.le⟩
  have hx0 : x 0 ≤ x i.castSucc := hm.strictMono.monotone (Fin.zero_le _)
  have hs0 : s ≤ x 0 := hm.start_lt.le
  have hw := retainedC_width_le hm i
  have hGi : retainedCInnerIntegral hN x v i z =
      retainedInnerIntegral hN x v (x i.castSucc) +
        (retainedCInnerIntegral hN x v i z -
          retainedInnerIntegral hN x v (x i.castSucc)) := by abel
  rw [hGi]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖retainedCInnerIntegral hN x v i z - retainedInnerIntegral hN x v (x i.castSucc)‖ ≤
      D * (ρ * (x i.succ - x i.castSucc)) :=
    hmv.trans (mul_le_mul_of_nonneg_left hd hD0)
  have h2 : D * (x i.castSucc - x 0) ≤ D * (x i.castSucc - s) :=
    mul_le_mul_of_nonneg_left (by linarith) hD0
  have h3 : D * (ρ * (x i.succ - x i.castSucc)) ≤ D * (2 * (x i.castSucc - s)) := by
    refine mul_le_mul_of_nonneg_left ?_ hD0
    nlinarith [sub_pos.mpr hab]
  nlinarith

/-- **The normalized integral on the ellipse** (`eq:picard-analytic-operator`, first line):
`‖g̃_ι(z)‖ ≤ (24/5) D` for `z ∈ E_ρ(I_ι)`, `1 ≤ ρ ≤ 2`, `3h ≤ 1` (the geometric widths keep the
ellipse away from the zero of `ω`). -/
theorem norm_retainedCNormalized_le (h3 : 3 * h ≤ 1) (i : Fin M) {ρ D : ℝ} (hρ1 : 1 ≤ ρ)
    (hρ2 : ρ ≤ 2)
    (hDreal : ∀ k : Fin M, k ≤ i → ∀ y ∈ Icc (x k.castSucc) (x k.succ),
      ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k) y‖ ≤ D)
    (hDc : ∀ w ∈ panelEllipse (x i.castSucc) (x i.succ) ρ,
      ‖lobattoInterpolateC N (x i.castSucc) (x i.succ) (v i) w‖ ≤ D) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖retainedCNormalized hN s x v i z‖ ≤ (24 / 5) * D := by
  have hG := norm_retainedCInnerIntegral_le hN hm v i hρ1 hρ2 hDreal hDc hz
  have hs := retainedC_ellipse_norm_sinh_ge hm hρ1 hρ2 h3 i hz
  have hτ := retainedC_tau_pos hm i
  have hspos : 0 < ‖Complex.sinh (z - (s : ℂ))‖ := by linarith
  unfold retainedCNormalized
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ hspos]
  have hD0 : 0 ≤ D := by
    have hab := retainedMesh_lt hm i
    exact (norm_nonneg _).trans (hDc _ (ofReal_mem_panelEllipse hab hρ1 ⟨le_rfl, hab.le⟩))
  calc ‖retainedCInnerIntegral hN x v i z‖ ≤ 3 * D * (x i.castSucc - s) := hG
    _ ≤ ‖Complex.sinh (z - (s : ℂ))‖ * ((24 / 5) * D) := by nlinarith

/-- **`g̃_ι` is analytic on the ellipse.** Under the hypotheses of `norm_retainedCNormalized_le`, the
normalized integral `g̃_ι` is complex differentiable near `E_ρ(I_ι)` and bounded by `(24/5) D` there:
`AnalyticOnBernsteinEllipse`. -/
theorem retainedCNormalized_analytic (h3 : 3 * h ≤ 1) (i : Fin M) {ρ D : ℝ} (hρ1 : 1 ≤ ρ)
    (hρ2 : ρ ≤ 2)
    (hDreal : ∀ k : Fin M, k ≤ i → ∀ y ∈ Icc (x k.castSucc) (x k.succ),
      ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k) y‖ ≤ D)
    (hDc : ∀ w ∈ panelEllipse (x i.castSucc) (x i.succ) ρ,
      ‖lobattoInterpolateC N (x i.castSucc) (x i.succ) (v i) w‖ ≤ D) :
    AnalyticOnBernsteinEllipse (x i.castSucc) (x i.succ) ρ ((24 / 5) * D)
      (retainedCNormalized hN s x v i) := by
  refine AnalyticOnBernsteinEllipse.of_filled_bound hρ1
    (U := {w : ℂ | Complex.sinh (w - (s : ℂ)) ≠ 0}) ?_ ?_ ?_ ?_
  · exact isOpen_ne_fun (Complex.continuous_sinh.comp (continuous_id.sub continuous_const))
      continuous_const
  · intro w hw
    exact (differentiableAt_retainedCNormalized hN s x v i hw).differentiableWithinAt
  · intro w hw
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hw
    exact retainedC_ellipse_sinh_ne_zero hm hρ1 hρ2 h3 i hw
  · intro w hw
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hw
    exact norm_retainedCNormalized_le hN hm v h3 i hρ1 hρ2 hDreal hDc hw

end Inner

/-! ### The analytic-data operator bounds -/

section AnalyticBounds

variable (hN : 0 < N) {s h : ℝ} {x : Fin (M + 1) → ℝ}
  (hm : RetainedMeshHyp s h x)

include hm

/-- The common data bound: if `f_j` is analytic near `E_ρ(I_j)` and bounded by `M` on its boundary,
the interpolants over `I_j` are bounded by `Q M` on `E_ρ(I_j)` and, in particular, on the real
subinterval. -/
theorem retainedC_interp_bound_of_analytic {ρ Q M' : ℝ} (hρ1 : 1 ≤ ρ)
    (hQ : RetainedInterpGain V hN ρ Q) (f : Fin M → ℂ → V) (j : Fin M)
    (hf : AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) ρ M' (f j)) :
    (∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) ρ,
      ‖lobattoInterpolateC N (x j.castSucc) (x j.succ) (retainedCNodalData hN x f j) w‖ ≤ Q * M') ∧
    (∀ y ∈ Icc (x j.castSucc) (x j.succ),
      ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (x j.castSucc) (x j.succ)
        (retainedCNodalData hN x f j) y‖ ≤ Q * M') := by
  have hab := retainedMesh_lt hm j
  have hc : ∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) ρ,
      ‖lobattoInterpolateC N (x j.castSucc) (x j.succ) (retainedCNodalData hN x f j) w‖ ≤ Q * M' :=
    fun w hw => hQ _ _ _ _ hab hf w hw
  refine ⟨hc, fun y hy => ?_⟩
  have := hc (y : ℂ) (ofReal_mem_panelEllipse hab hρ1 hy)
  rwa [lobattoInterpolateC_ofReal hN hab] at this

/-- **`‖𝒰f(z)‖ ≲ J² |z - s| ‖f‖_ρ`** (`eq:picard-coefficient-operator`, first bound), generic in the
interpolation gain `Q`: `‖𝒰f(z)‖ ≤ e Q ((24/5) Q M) ‖z - s‖` for `z ∈ E_ρ(I_ι)`. -/
theorem norm_retainedCPiece_le_of_analytic (h3 : 3 * h ≤ 1) {ρ Q M' : ℝ} (hρ1 : 1 ≤ ρ)
    (hρ2 : ρ ≤ 2) (hQ : RetainedInterpGain V hN ρ Q) (f : Fin M → ℂ → V)
    (i : Fin M)
    (hf : ∀ j : Fin M, j ≤ i →
      AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) ρ M' (f j)) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖retainedCPiece hN s x (retainedCNodalData hN x f) i z‖ ≤
      Real.exp 1 * Q * ((24 / 5) * Q * M') * ‖z - (s : ℂ)‖ := by
  set v := retainedCNodalData hN x f with hv
  have hab := retainedMesh_lt hm i
  have hDreal : ∀ k : Fin M, k ≤ i → ∀ y ∈ Icc (x k.castSucc) (x k.succ),
      ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (x k.castSucc) (x k.succ) (v k) y‖ ≤ Q * M' :=
    fun k hk => (retainedC_interp_bound_of_analytic hN hm hρ1 hQ f k (hf k hk)).2
  have hDc := (retainedC_interp_bound_of_analytic hN hm hρ1 hQ f i (hf i le_rfl)).1
  have han := retainedCNormalized_analytic hN hm v h3 i hρ1 hρ2 hDreal hDc
  have hg := hQ _ _ _ _ hab han z hz
  rw [← retainedC_normalizedNodes_eq hm v i] at hg
  have hs := retainedC_ellipse_norm_sinh_le hm hρ1 hρ2 h3 i hz
  unfold retainedCPiece
  rw [norm_smul]
  calc _ ≤ (Real.exp 1 * ‖z - (s : ℂ)‖) * (Q * ((24 / 5) * (Q * M'))) :=
        mul_le_mul hs hg (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `g̃_ι` is analytic on `E_ρ(I_ι)` for the nodal data of an analytic family, with bound
`(24/5) Q M`: `‖g‖_ρ ≲ J ‖f‖_ρ` (`eq:picard-analytic-operator`, first line). -/
theorem retainedCNormalized_analytic_of_family (h3 : 3 * h ≤ 1) {ρ Q M' : ℝ} (hρ1 : 1 ≤ ρ)
    (hρ2 : ρ ≤ 2) (hQ : RetainedInterpGain V hN ρ Q) (f : Fin M → ℂ → V) (i : Fin M)
    (hf : ∀ j : Fin M, j ≤ i →
      AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) ρ M' (f j)) :
    AnalyticOnBernsteinEllipse (x i.castSucc) (x i.succ) ρ ((24 / 5) * (Q * M'))
      (retainedCNormalized hN s x (retainedCNodalData hN x f) i) :=
  retainedCNormalized_analytic hN hm _ h3 i hρ1 hρ2
    (fun k hk => (retainedC_interp_bound_of_analytic hN hm hρ1 hQ f k (hf k hk)).2)
    (retainedC_interp_bound_of_analytic hN hm hρ1 hQ f i (hf i le_rfl)).1

/-- **`|𝒱 f| ≲ J² ‖f‖_ρ`** (`eq:picard-coefficient-operator`, second bound), generic in the gains:
`‖𝒱_{ι,r}^{(ρ)} f‖ ≤ C_* J · Q_c ((24/5) Q M)`. -/
theorem norm_retainedScaledCoefficient_le_of_analytic (h3 : 3 * h ≤ 1) {ρ Q Qc M' Cstar : ℝ}
    (hρ1 : 1 ≤ ρ) (hρ2 : ρ ≤ 2) (hQ : RetainedInterpGain V hN ρ Q)
    (hQc : RetainedCoeffGain V hN ρ Qc) (hC : 0 ≤ Cstar) (f : Fin M → ℂ → V) (i : Fin M)
    (hf : ∀ j : Fin M, j ≤ i →
      AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) ρ M' (f j)) (r : Fin (N + 1)) :
    ‖retainedScaledCoefficient hN s x (retainedCNodalData hN x f) Cstar ρ i r‖ ≤
      Cstar * ((N + 1 : ℕ) : ℝ) * (Qc * ((24 / 5) * (Q * M'))) := by
  have hab := retainedMesh_lt hm i
  have han := retainedCNormalized_analytic_of_family hN hm h3 hρ1 hρ2 hQ f i hf
  have hcoef := hQc _ _ _ _ hab han r
  have hρ0 : 0 ≤ ρ := by linarith
  unfold retainedScaledCoefficient retainedCoefficient
  rw [retainedC_normalizedNodes_eq hm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ))]
  calc Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N
        (lobattoNodalData hN (x i.castSucc) (x i.succ)
          (retainedCNormalized hN s x (retainedCNodalData hN x f) i)) r‖
      = Cstar * ((N + 1 : ℕ) : ℝ) * (ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N
        (lobattoNodalData hN (x i.castSucc) (x i.succ)
          (retainedCNormalized hN s x (retainedCNodalData hN x f) i)) r‖) := by ring
    _ ≤ Cstar * ((N + 1 : ℕ) : ℝ) * (Qc * ((24 / 5) * (Q * M'))) :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)

end AnalyticBounds

/-! ### The two ellipse parameters `ρ_*` and `ρ_J` -/

section Instances

variable [CompleteSpace V] (hN : 0 < N) {s h : ℝ} {x : Fin (M + 1) → ℝ}
  (hm : RetainedMeshHyp s h x) (h3 : 3 * h ≤ 1)

include hm h3

/-- **Wide ellipses** (`ρ ≥ 1.04`, `ρ ≤ 2`; in particular `ρ_* = 26/25`):
`‖(𝒰f)(z)‖ ≤ e (54J) ((24/5)(54J) M) ‖z - s‖ ≤ 14000 e J² M ‖z - s‖` for `z ∈ E_ρ(I_ι)`
(`eq:picard-coefficient-operator`, first bound; `J = N + 1`). -/
theorem norm_retainedCPiece_le_wide {ρ M' : ℝ} (hρ : 1.04 ≤ ρ) (hρ2 : ρ ≤ 2) (hM0 : 0 ≤ M')
    (f : Fin M → ℂ → V) (i : Fin M)
    (hf : ∀ j : Fin M, j ≤ i →
      AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) ρ M' (f j)) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖retainedCPiece hN s x (retainedCNodalData hN x f) i z‖ ≤
      14000 * Real.exp 1 * ((N : ℝ) + 1) ^ 2 * M' * ‖z - (s : ℂ)‖ := by
  have h1 := norm_retainedCPiece_le_of_analytic hN hm h3 (by linarith : (1 : ℝ) ≤ ρ) hρ2
    (retainedCInterpGain_wide hN hρ) f i hf hz
  refine h1.trans ?_
  have : 0 ≤ Real.exp 1 * ((N : ℝ) + 1) ^ 2 * M' * ‖z - (s : ℂ)‖ := by positivity
  nlinarith

/-- **Wide ellipses, coefficient map**: `‖𝒱_{ι,r}^{(ρ)} f‖ ≤ 14000 C_* J² M`. -/
theorem norm_retainedScaledCoefficient_le_wide {ρ M' Cstar : ℝ} (hρ : 1.04 ≤ ρ) (hρ2 : ρ ≤ 2)
    (hM0 : 0 ≤ M') (hC : 0 ≤ Cstar) (f : Fin M → ℂ → V) (i : Fin M)
    (hf : ∀ j : Fin M, j ≤ i →
      AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) ρ M' (f j)) (r : Fin (N + 1)) :
    ‖retainedScaledCoefficient hN s x (retainedCNodalData hN x f) Cstar ρ i r‖ ≤
      14000 * Cstar * ((N : ℝ) + 1) ^ 2 * M' := by
  have h1 := norm_retainedScaledCoefficient_le_of_analytic hN hm h3 (by linarith : (1 : ℝ) ≤ ρ) hρ2
    (retainedCInterpGain_wide hN hρ) (retainedCCoeffGain_wide hN hρ) hC f i hf r
  refine h1.trans ?_
  push_cast
  have : 0 ≤ Cstar * ((N : ℝ) + 1) ^ 2 * M' := by positivity
  nlinarith

/-- **Narrow ellipses** `ρ_J = 1 + c_ρ/J`, `0 < c_ρ ≤ 2`:
`‖(𝒰f)(z)‖ ≤ 77 e (1 + 1/c_ρ)² J² M ‖z - s‖` for `z ∈ E_{ρ_J}(I_ι)`. -/
theorem norm_retainedCPiece_le_narrow {cρ M' : ℝ} (hc : 0 < cρ) (hc2 : cρ ≤ 2) (hM0 : 0 ≤ M')
    (f : Fin M → ℂ → V) (i : Fin M)
    (hf : ∀ j : Fin M, j ≤ i →
      AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) (rhoJ cρ (N + 1)) M' (f j)) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) (rhoJ cρ (N + 1))) :
    ‖retainedCPiece hN s x (retainedCNodalData hN x f) i z‖ ≤
      77 * Real.exp 1 * (1 + 1 / cρ) ^ 2 * ((N : ℝ) + 1) ^ 2 * M' * ‖z - (s : ℂ)‖ := by
  have h1 := norm_retainedCPiece_le_of_analytic hN hm h3 (one_le_rhoJ hc.le (N + 1))
    (retainedC_rhoJ_le_two hN hc2) (retainedCInterpGain_narrow hN hc) f i hf hz
  refine h1.trans ?_
  have : 0 ≤ Real.exp 1 * (1 + 1 / cρ) ^ 2 * ((N : ℝ) + 1) ^ 2 * M' * ‖z - (s : ℂ)‖ := by
    positivity
  nlinarith

/-- **Narrow ellipses, coefficient map**: `‖𝒱_{ι,r}^{(ρ_J)} f‖ ≤ 77 C_* (1 + 1/c_ρ)² J² M`. -/
theorem norm_retainedScaledCoefficient_le_narrow {cρ M' Cstar : ℝ} (hc : 0 < cρ) (hc2 : cρ ≤ 2)
    (hM0 : 0 ≤ M') (hC : 0 ≤ Cstar) (f : Fin M → ℂ → V) (i : Fin M)
    (hf : ∀ j : Fin M, j ≤ i →
      AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) (rhoJ cρ (N + 1)) M' (f j))
    (r : Fin (N + 1)) :
    ‖retainedScaledCoefficient hN s x (retainedCNodalData hN x f) Cstar (rhoJ cρ (N + 1)) i r‖ ≤
      77 * Cstar * (1 + 1 / cρ) ^ 2 * ((N : ℝ) + 1) ^ 2 * M' := by
  have h1 := norm_retainedScaledCoefficient_le_of_analytic hN hm h3 (one_le_rhoJ hc.le (N + 1))
    (retainedC_rhoJ_le_two hN hc2) (retainedCInterpGain_narrow hN hc)
    (retainedCCoeffGain_narrow hN hc) hC f i hf r
  refine h1.trans ?_
  push_cast
  have : 0 ≤ Cstar * (1 + 1 / cρ) ^ 2 * ((N : ℝ) + 1) ^ 2 * M' := by positivity
  nlinarith

/-- The `h`-form of the wide bound: `‖𝒰f‖_ρ ≤ 42000 e J² M h` on every `E_ρ(I_ι)`
(`eq:picard-analytic-operator`, second line). -/
theorem norm_retainedCPiece_le_wide_h {ρ M' : ℝ} (hρ : 1.04 ≤ ρ) (hρ2 : ρ ≤ 2) (hM0 : 0 ≤ M')
    (f : Fin M → ℂ → V) (i : Fin M)
    (hf : ∀ j : Fin M, j ≤ i →
      AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) ρ M' (f j)) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖retainedCPiece hN s x (retainedCNodalData hN x f) i z‖ ≤
      42000 * Real.exp 1 * ((N : ℝ) + 1) ^ 2 * M' * h := by
  have h1 := norm_retainedCPiece_le_wide hN hm h3 hρ hρ2 hM0 f i hf hz
  have h2 := retainedC_ellipse_norm_sub_le_h hm (by linarith : (1 : ℝ) ≤ ρ) hρ2 i hz
  refine h1.trans ?_
  have : 0 ≤ 14000 * Real.exp 1 * ((N : ℝ) + 1) ^ 2 * M' := by positivity
  nlinarith

/-- The `h`-form of the narrow bound: `‖𝒰f‖_{ρ_J} ≤ 231 e (1 + 1/c_ρ)² J² M h`. -/
theorem norm_retainedCPiece_le_narrow_h {cρ M' : ℝ} (hc : 0 < cρ) (hc2 : cρ ≤ 2) (hM0 : 0 ≤ M')
    (f : Fin M → ℂ → V) (i : Fin M)
    (hf : ∀ j : Fin M, j ≤ i →
      AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) (rhoJ cρ (N + 1)) M' (f j)) {z : ℂ}
    (hz : z ∈ panelEllipse (x i.castSucc) (x i.succ) (rhoJ cρ (N + 1))) :
    ‖retainedCPiece hN s x (retainedCNodalData hN x f) i z‖ ≤
      231 * Real.exp 1 * (1 + 1 / cρ) ^ 2 * ((N : ℝ) + 1) ^ 2 * M' * h := by
  have h1 := norm_retainedCPiece_le_narrow hN hm h3 hc hc2 hM0 f i hf hz
  have h2 := retainedC_ellipse_norm_sub_le_h hm (one_le_rhoJ hc.le (N + 1))
    (retainedC_rhoJ_le_two hN hc2) i hz
  refine h1.trans ?_
  have : 0 ≤ 77 * Real.exp 1 * (1 + 1 / cρ) ^ 2 * ((N : ℝ) + 1) ^ 2 * M' := by positivity
  nlinarith

end Instances

end SqrtDiffusion.Predictor
