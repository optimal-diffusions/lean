import SqrtDiffusion.Predictor.FineComplexIterates

/-!
# Complex fine Picard iterates and their agreement with the stored real iterates (T4 / F1)

The complex iterates of the direct single-panel exact-score fine construction
(`eq:single-panel-fine-update`) on the ellipse `E_ρ([s, s + h])`:

```
f^{[k]}(u) = F^C_u(Z^{[k]}_u) - e^{u-s} m ,
Z^{[0]}_u  = Z^E(u) = z + (e^{u-s} - 1) m ,
Z^{[k+1]}_u = Z^E(u) + 𝒰^C[ f^{[k]} sampled at the REAL Lobatto nodes ](u) .
```

The analytic extension `F^C : ℂ → V → V` of the field `F` enters the *definition* only through
its values at real times and at the (real) values of the iterate at the real nodes; its complex
values enter only through the centered function `f^{[k]}` on the ellipse, to which the analytic
operator bounds of `FineComplexIterates` are applied.  The nodal match of `f^{[k]}` with the data
of the update holds by definition (`fineSamplesC`).

Agreement with the stored real recursion `directFinePicard` (all real `u`, since the stored fine
operator is polynomial) is proved by induction for a real structure `emb : E →ₗ[ℝ] V` with
`F^C_t(emb x) = emb(F_t x)` at real times `t`.  The closed form
`Z^{[k+1]} = Z^E + 𝒰^C[emb ∘ (stored real samples)]` (valid on all of `ℂ`) is independent of `F^C`.
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {J : ℕ}

/-! ### Euler curve and centered field -/

/-- The Euler curve extended to complex times: `Z^E(u) = z + (e^{u-s} - 1) m`. -/
def complexEulerCurve (s : ℝ) (z m : V) (u : ℂ) : V :=
  z + (Complex.exp (u - (s : ℂ)) - 1) • m

@[simp]
theorem complexEulerCurve_self (s : ℝ) (z m : V) : complexEulerCurve s z m (s : ℂ) = z := by
  simp [complexEulerCurve]

theorem hasDerivAt_complexEulerCurve (s : ℝ) (z m : V) (u : ℂ) :
    HasDerivAt (complexEulerCurve s z m) (Complex.exp (u - (s : ℂ)) • m) u := by
  unfold complexEulerCurve
  simpa only [mul_one, id_eq] using
    ((((hasDerivAt_id u).sub_const (s : ℂ)).cexp.sub_const 1).smul_const m).const_add z

theorem differentiable_complexEulerCurve (s : ℝ) (z m : V) :
    Differentiable ℂ (complexEulerCurve s z m) :=
  fun u => (hasDerivAt_complexEulerCurve s z m u).differentiableAt

/-- The complex Euler curve agrees with `directEulerCurve` at real times, through any real
linear map `emb` of the data. -/
theorem complexEulerCurve_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (emb : E →ₗ[ℝ] V) (s : ℝ) (z m : E) (t : ℝ) :
    complexEulerCurve s (emb z) (emb m) (t : ℂ) = emb (directEulerCurve s z m t) := by
  unfold complexEulerCurve directEulerCurve
  rw [map_add, map_smul, ← Complex.ofReal_sub, ← Complex.ofReal_exp, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.coe_smul]

/-- The centered field `f(u) = F^C_u(Y_u) - e^{u-s} m` along a previous complex curve. -/
def fineCenteredFieldC (FC : ℂ → V → V) (s : ℝ) (m : V) (previous : ℂ → V) (u : ℂ) : V :=
  FC u (previous u) - Complex.exp (u - (s : ℂ)) • m

/-- The actual nodal data: the centered field at the real Lobatto nodes of `[s, s + h]`. -/
def fineSamplesC (hJ : 2 ≤ J) (s h : ℝ) (m : V) (FC : ℂ → V → V) (previous : ℂ → V)
    (j : Fin J) : V :=
  fineCenteredFieldC FC s m previous ((lobattoNode J hJ s (s + h) j : ℝ) : ℂ)

/-- The nodal data of the update are the values of the centered function at the real nodes. -/
theorem fineSamplesC_nodal_match (hJ : 2 ≤ J) (s h : ℝ) (m : V) (FC : ℂ → V → V)
    (previous : ℂ → V) (r : Fin J) :
    fineCenteredFieldC FC s m previous ((lobattoNode J hJ s (s + h) r : ℝ) : ℂ) =
      fineSamplesC hJ s h m FC previous r := rfl

/-- The centered function vanishes at the starting time when the cache is correct
(`f^{[k]}(s) = 0`, the datum at the first node). -/
theorem fineCenteredFieldC_left_eq_zero (FC : ℂ → V → V) (s : ℝ) (z m : V) (previous : ℂ → V)
    (hcache : FC (s : ℂ) z = m) (hprev : previous (s : ℂ) = z) :
    fineCenteredFieldC FC s m previous (s : ℂ) = 0 := by
  simp [fineCenteredFieldC, hprev, hcache]

/-! ### The complex iterates -/

/-- One complex fine Picard update: Euler curve plus the complex single-panel integral of the
actual nodal data. -/
def fineUpdateC (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (FC : ℂ → V → V) (previous : ℂ → V)
    (u : ℂ) : V :=
  complexEulerCurve s z m u +
    fineNodalIntegralC hJ s h (fineSamplesC hJ s h m FC previous) u

/-- The complex fine Picard iterates `Z^{[k]}`, `Z^{[0]} = Z^E`. -/
def finePicardC (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (FC : ℂ → V → V) : ℕ → ℂ → V
  | 0 => complexEulerCurve s z m
  | k + 1 => fineUpdateC hJ s h z m FC (finePicardC hJ s h z m FC k)

/-- The complex fine predictor: exactly `J` updates, as `directFinePredictor`. -/
def finePredictorC (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (FC : ℂ → V → V) : ℂ → V :=
  finePicardC hJ s h z m FC J

@[simp]
theorem finePicardC_self (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (FC : ℂ → V → V) (k : ℕ) :
    finePicardC hJ s h z m FC k (s : ℂ) = z := by
  cases k with
  | zero => exact complexEulerCurve_self s z m
  | succ k => simp [finePicardC, fineUpdateC]

theorem differentiable_finePicardC (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (FC : ℂ → V → V) (k : ℕ) :
    Differentiable ℂ (finePicardC hJ s h z m FC k) := by
  cases k with
  | zero => exact differentiable_complexEulerCurve s z m
  | succ k =>
    exact (differentiable_complexEulerCurve s z m).add (differentiable_fineNodalIntegralC hJ s h _)

/-- Complex derivative of an update: `e^{u-s} m + ℐ f^{[k]}(u)`. -/
theorem hasDerivAt_fineUpdateC (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (FC : ℂ → V → V)
    (previous : ℂ → V) (u : ℂ) :
    HasDerivAt (fineUpdateC hJ s h z m FC previous)
      (Complex.exp (u - (s : ℂ)) • m +
        fineInterpolantC hJ s h (fineSamplesC hJ s h m FC previous) u) u :=
  (hasDerivAt_complexEulerCurve s z m u).add (hasDerivAt_fineNodalIntegralC hJ s h _ u)

/-- The centered function of the previous iterate: the cached-start vanishing `f^{[k]}(s) = 0`. -/
theorem fineCenteredFieldC_picard_left_eq_zero (hJ : 2 ≤ J) (FC : ℂ → V → V) (s h : ℝ)
    (z m : V) (hcache : FC (s : ℂ) z = m) (k : ℕ) :
    fineCenteredFieldC FC s m (finePicardC hJ s h z m FC k) (s : ℂ) = 0 :=
  fineCenteredFieldC_left_eq_zero FC s z m _ hcache (finePicardC_self hJ s h z m FC k)

/-- **Difference of consecutive updates**: `Z^{[k+2]} - Z^{[k+1]}` is the complex single-panel
integral of the difference of the nodal data. -/
theorem finePicardC_succ_succ_sub (hJ : 2 ≤ J) (s h : ℝ) (z m : V) (FC : ℂ → V → V) (k : ℕ)
    (u : ℂ) :
    finePicardC hJ s h z m FC (k + 2) u - finePicardC hJ s h z m FC (k + 1) u =
      fineNodalIntegralC hJ s h
        (fineSamplesC hJ s h m FC (finePicardC hJ s h z m FC (k + 1)) -
          fineSamplesC hJ s h m FC (finePicardC hJ s h z m FC k)) u := by
  rw [fineNodalIntegralC_sub]
  change complexEulerCurve s z m u + _ - (complexEulerCurve s z m u + _) = _
  abel

/-- The difference of nodal data is the difference of the field along the two iterates. -/
theorem fineSamplesC_sub_apply (hJ : 2 ≤ J) (s h : ℝ) (m : V) (FC : ℂ → V → V)
    (previous previous' : ℂ → V) (j : Fin J) :
    (fineSamplesC hJ s h m FC previous - fineSamplesC hJ s h m FC previous') j =
      FC ((lobattoNode J hJ s (s + h) j : ℝ) : ℂ)
          (previous ((lobattoNode J hJ s (s + h) j : ℝ) : ℂ)) -
        FC ((lobattoNode J hJ s (s + h) j : ℝ) : ℂ)
          (previous' ((lobattoNode J hJ s (s + h) j : ℝ) : ℂ)) := by
  simp only [Pi.sub_apply, fineSamplesC, fineCenteredFieldC]
  abel

/-! ### Agreement with the stored real iterates -/

section Agreement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The centered complex function along a complex curve that is the image of a real curve at real
times is the image of the stored centered field at real times. -/
theorem fineCenteredFieldC_real (emb : E →ₗ[ℝ] V) (m : E) (s : ℝ) (F : ℝ → E → E)
    (FC : ℂ → V → V) (hFC : ∀ (t : ℝ) (x : E), FC (t : ℂ) (emb x) = emb (F t x))
    (previous : ℂ → V) (previous' : ℝ → E) (hprev : ∀ t : ℝ, previous (t : ℂ) = emb (previous' t))
    (t : ℝ) :
    fineCenteredFieldC FC s (emb m) previous (t : ℂ) =
      emb (directCenteredField F s m previous' t) := by
  simp only [fineCenteredFieldC, directCenteredField, hprev, hFC, map_sub, map_smul]
  rw [← Complex.ofReal_sub, ← Complex.ofReal_exp, Complex.coe_smul]

/-- The complex nodal data of an update are the image of the stored real nodal data. -/
theorem fineSamplesC_real (emb : E →ₗ[ℝ] V) (hJ : 2 ≤ J) (s h : ℝ) (m : E) (F : ℝ → E → E)
    (FC : ℂ → V → V) (hFC : ∀ (t : ℝ) (x : E), FC (t : ℂ) (emb x) = emb (F t x))
    (previous : ℂ → V) (previous' : ℝ → E) (hprev : ∀ t : ℝ, previous (t : ℂ) = emb (previous' t)) :
    fineSamplesC hJ s h (emb m) FC previous =
      fun j => emb (directFineSamples hJ s h m F previous' j) :=
  funext fun _ => fineCenteredFieldC_real emb m s F FC hFC previous previous' hprev _

/-- **Agreement of the complex update with the stored real update** (all real `t`): if the
previous complex curve is the image of the previous real curve at real times, then the complex
update is the image of `directFineUpdate`. -/
theorem fineUpdateC_real (emb : E →ₗ[ℝ] V) (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (z m : E)
    (F : ℝ → E → E) (FC : ℂ → V → V) (hFC : ∀ (t : ℝ) (x : E), FC (t : ℂ) (emb x) = emb (F t x))
    (previous : ℂ → V) (previous' : ℝ → E) (hprev : ∀ t : ℝ, previous (t : ℂ) = emb (previous' t))
    (t : ℝ) :
    fineUpdateC hJ s h (emb z) (emb m) FC previous (t : ℂ) =
      emb (directFineUpdate hJ s h z m F previous' t) := by
  rw [fineUpdateC, fineSamplesC_real emb hJ s h m F FC hFC previous previous' hprev,
    fineNodalIntegralC_map_real emb hJ s hh, complexEulerCurve_ofReal,
    directFineUpdate, map_add]

/-- **Agreement of every complex iterate with the stored real iterate**, at every real time
(induction on `k`). -/
theorem finePicardC_real (emb : E →ₗ[ℝ] V) (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (z m : E)
    (F : ℝ → E → E) (FC : ℂ → V → V) (hFC : ∀ (t : ℝ) (x : E), FC (t : ℂ) (emb x) = emb (F t x))
    (k : ℕ) (t : ℝ) :
    finePicardC hJ s h (emb z) (emb m) FC k (t : ℂ) = emb (directFinePicard hJ s h z m F k t) := by
  induction k generalizing t with
  | zero => exact complexEulerCurve_ofReal emb s z m t
  | succ k ih => exact fineUpdateC_real emb hJ s hh z m F FC hFC _ _ ih t

/-- The centered function of the `k`-th complex iterate restricts, at real times, to the image of
the stored centered field of the `k`-th real iterate (this is the matching hypothesis `hg` of the
real residual theorems, for the analytic extension `fineCenteredFieldC FC s (emb m) (Z^{[k]})`). -/
theorem fineCenteredFieldC_picard_real (emb : E →ₗ[ℝ] V) (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m : E) (F : ℝ → E → E) (FC : ℂ → V → V)
    (hFC : ∀ (t : ℝ) (x : E), FC (t : ℂ) (emb x) = emb (F t x)) (k : ℕ) (t : ℝ) :
    fineCenteredFieldC FC s (emb m) (finePicardC hJ s h (emb z) (emb m) FC k) (t : ℂ) =
      emb (directCenteredField F s m (directFinePicard hJ s h z m F k) t) :=
  fineCenteredFieldC_real emb m s F FC hFC _ _ (finePicardC_real emb hJ s hh z m F FC hFC k) t

/-- The complex fine predictor agrees with `directFinePredictor` at real times. -/
theorem finePredictorC_real (emb : E →ₗ[ℝ] V) (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : E) (F : ℝ → E → E) (FC : ℂ → V → V)
    (hFC : ∀ (t : ℝ) (x : E), FC (t : ℂ) (emb x) = emb (F t x)) (t : ℝ) :
    finePredictorC hJ s h (emb z) (emb m) FC (t : ℂ) = emb (directFinePredictor hJ s h z m F t) :=
  finePicardC_real emb hJ s hh z m F FC hFC J t

/-- **Closed form on all of `ℂ`, independent of `F^C`**: the complex iterate is the complex Euler
curve plus the complex single-panel integral of the image of the stored real samples. -/
theorem finePicardC_succ_eq (emb : E →ₗ[ℝ] V) (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : E) (F : ℝ → E → E) (FC : ℂ → V → V)
    (hFC : ∀ (t : ℝ) (x : E), FC (t : ℂ) (emb x) = emb (F t x)) (k : ℕ) (u : ℂ) :
    finePicardC hJ s h (emb z) (emb m) FC (k + 1) u =
      complexEulerCurve s (emb z) (emb m) u +
        fineNodalIntegralC hJ s h
          (fun j => emb (directFineSamples hJ s h m F (directFinePicard hJ s h z m F k) j)) u := by
  rw [finePicardC, fineUpdateC, fineSamplesC_real emb hJ s h m F FC hFC _ _
    (finePicardC_real emb hJ s hh z m F FC hFC k)]

end Agreement

/-! ### Analytic operator bounds for the iterates (inputs for the induction of F2--F5) -/

section IterateBounds

variable [CompleteSpace V]

/-- **Displacement operator bound**: if the centered function `f^{[k]}` of the `k`-th iterate is
analytic on `E_ρ([s, s + h])`, `ρ ≥ 1.04`, with boundary bound `M`, then on that ellipse
`‖Z^{[k+1]}_u - Z^E(u)‖ ≤ 54 J M ‖u - s‖`. -/
theorem norm_finePicardC_succ_sub_euler_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (z m : V)
    (FC : ℂ → V → V) (k : ℕ) {ρ M : ℝ} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M
      (fineCenteredFieldC FC s m (finePicardC hJ s h z m FC k)))
    {u : ℂ} (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖finePicardC hJ s h z m FC (k + 1) u - complexEulerCurve s z m u‖ ≤
      54 * (J : ℝ) * M * ‖u - (s : ℂ)‖ := by
  have e : finePicardC hJ s h z m FC (k + 1) u - complexEulerCurve s z m u =
      fineNodalIntegralC hJ s h
        (fineSamplesC hJ s h m FC (finePicardC hJ s h z m FC k)) u := by
    change complexEulerCurve s z m u + _ - _ = _
    abel
  rw [e]
  exact norm_fineNodalIntegralC_le_of_analytic_ge hJ s hh _ hρ hf
    (fun r => fineSamplesC_nodal_match hJ s h m FC _ r) hu

/-- **Displacement bound with the extra factor `|u - s|`**: if moreover the cache is correct,
`F^C_s(z) = m`, then `f^{[k]}(s) = 0` and
`‖Z^{[k+1]}_u - Z^E(u)‖ ≤ 108 J³ M ‖u - s‖² / h` (`eq:single-panel-fine-displacement` up to the
posterior bound `M ≲ h d_1^{3/2}`). -/
theorem norm_finePicardC_succ_sub_euler_le_of_cache (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : V) (FC : ℂ → V → V) (hcache : FC (s : ℂ) z = m) (k : ℕ) {ρ M : ℝ} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M
      (fineCenteredFieldC FC s m (finePicardC hJ s h z m FC k)))
    {u : ℂ} (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖finePicardC hJ s h z m FC (k + 1) u - complexEulerCurve s z m u‖ ≤
      ((J : ℝ) ^ 3 * (108 * M) / h) * ‖u - (s : ℂ)‖ ^ 2 := by
  have e : finePicardC hJ s h z m FC (k + 1) u - complexEulerCurve s z m u =
      fineNodalIntegralC hJ s h
        (fineSamplesC hJ s h m FC (finePicardC hJ s h z m FC k)) u := by
    change complexEulerCurve s z m u + _ - _ = _
    abel
  rw [e]
  exact norm_fineNodalIntegralC_le_of_analytic_ge_of_left_eq_zero hJ s hh _ hρ hf
    (fineCenteredFieldC_picard_left_eq_zero hJ FC s h z m hcache k)
    (fun r => fineSamplesC_nodal_match hJ s h m FC _ r) hu

/-- **Operator bound for consecutive differences** (the analytic step of Picard contraction):
if `u ↦ F^C_u(Z^{[k+1]}_u) - F^C_u(Z^{[k]}_u)` is analytic on `E_ρ([s, s + h])`, `ρ ≥ 1.04`, with
boundary bound `M`, then `‖Z^{[k+2]}_u - Z^{[k+1]}_u‖ ≤ 54 J M ‖u - s‖` there. -/
theorem norm_finePicardC_succ_succ_sub_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (z m : V)
    (FC : ℂ → V → V) (k : ℕ) {ρ M : ℝ} (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse s (s + h) ρ M
      (fun u => FC u (finePicardC hJ s h z m FC (k + 1) u) -
        FC u (finePicardC hJ s h z m FC k u)))
    {u : ℂ} (hu : u ∈ panelEllipse s (s + h) ρ) :
    ‖finePicardC hJ s h z m FC (k + 2) u - finePicardC hJ s h z m FC (k + 1) u‖ ≤
      54 * (J : ℝ) * M * ‖u - (s : ℂ)‖ := by
  rw [finePicardC_succ_succ_sub]
  refine norm_fineNodalIntegralC_le_of_analytic_ge hJ s hh _ hρ hf (fun r => ?_) hu
  rw [fineSamplesC_sub_apply]

end IterateBounds

end SqrtDiffusion.Predictor
