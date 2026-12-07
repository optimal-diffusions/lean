import SqrtDiffusion.Predictor.Retained.ComplexAnalytic
import SqrtDiffusion.Predictor.Retained.Picard
import SqrtDiffusion.Predictor.PicardContractionAbstract

/-!
# Contraction of the retained iterates on the ellipses (`lem:picard-contraction`(b))

The complex extension of the stored retained iteration.  The stored recursion uses the iterates only
at the *real* nodes, so the analytic continuation of the iterate `Z^{[k+1]}` on the ellipse over `I_ι` is

`Z^{[k+1]}_ι(w) = Z^E(w) + (retainedCPiece f^{[k]})_ι(w)`,  `w ∈ ℂ`,

with `Z^E(w) = z + (e^{w-s} - 1) m` and `f^{[k]}` the centered nodal data of the *real* stored iterate
(`retainedCPicard`).  It agrees with the stored iterate on `I_ι` (`retainedCPicard_ofReal`).

Subtracting consecutive iterates cancels the Euler term and the cached mean
(`retainedCPicard_succ_succ_sub`).  The manuscript's contraction

`‖Z^{[k+1]} - Z^{[k]}‖_ρ ≤ κ_Pic ‖Z^{[k]} - Z^{[k-1]}‖_ρ`,  `‖·‖_ρ = max_ι sup_{E_ρ(I_ι)} |·|`,

is proved here (as bounds on every `E_ρ(I_ι)`, i.e. for every upper bound `D` of the norm on the
right) with the explicit factors

* `ρ = ρ_J`: `κ_Pic = 3e e^{c_ρ} Λ² h L` (`Λ = 4 + 2H_N`, the Lebesgue constant; the manuscript has
  `C 𝔏_1^C h L_h log(J+1)`),
* `ρ ≥ 1.04` (in particular `ρ_* = 26/25`): `κ_Pic = 42000 e J² h L` (manuscript:
  `C 𝔏_1^C h L_h J²`).

*Hypotheses* (nothing about posteriors is derived).  For `ρ_J` only the Lipschitz bound of the field
`F` between consecutive iterates **at the real nodes** is needed: nodal data are real, the analytic
data bound of the narrow case is the nodal bound for arbitrary data.  For the wide ellipses the
centered difference `w ↦ F_w(Z^{[k+1]}_j(w)) - F_w(Z^{[k]}_j(w))` must be the restriction of a function
analytic near `E_ρ(I_j)` (the analytic extension of the field along the iterates) and satisfy the
complex Lipschitz bound `≤ L ‖Z^{[k+1]}_j(w) - Z^{[k]}_j(w)‖` on `E_ρ(I_j)`; this is what the
covariance bound `|C_u(x)| ≤ L` on the segments between consecutive iterates supplies
(`Dm_u = C_u`, mean value inequality on segments), and it is a hypothesis here.  The inequality
`κ_Pic ≤ 1/4` is the parameter relation `hL_h ≪_log 𝔏_2^{-1}` of the parameters appendix and is
also a hypothesis (`hκ`) where it is needed.
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {N M : ℕ}

/-! ### The complex iterates -/

/-- The complex Euler trajectory `Z^E(w) = z + (e^{w-s} - 1) m` (with `m` the cached estimate). -/
def retainedCEuler (s : ℝ) (z m : V) (w : ℂ) : V :=
  z + (Complex.exp (w - (s : ℂ)) - 1) • m

theorem retainedCEuler_ofReal (s : ℝ) (z m : V) (u : ℝ) :
    retainedCEuler s z m (u : ℂ) = directEulerCurve s z m u := by
  unfold retainedCEuler directEulerCurve
  rw [← Complex.ofReal_sub, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.coe_smul]

/-- The analytic continuation, on the ellipse over the subinterval `I_ι`, of the `k`-th retained
iterate for the field `F` (real nodal evaluations) and cache `m`: `Z^{[0]}_ι = Z^E`,
`Z^{[k+1]}_ι(w) = Z^E(w) + (𝒰 f^{[k]})_ι(w)`, with `f^{[k]}` the centered nodal data of the stored
real iterate `Z^{[k]}` (`retainedPicard`). -/
def retainedCPicard (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z m : V) (F : ℝ → V → V) :
    ℕ → Fin M → ℂ → V
  | 0 => fun _ w => retainedCEuler s z m w
  | k + 1 => fun i w => retainedCEuler s z m w +
      retainedCPiece hN s x (retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i w

section Iterates

variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (z m : V) (F : ℝ → V → V)

include hm

/-- **Agreement with the stored iteration**: on `I_ι` the complex iterate is the stored real
iterate `retainedPicard`. -/
theorem retainedCPicard_ofReal (k : ℕ) (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedCPicard hN s x z m F k i (u : ℂ) = retainedPicard hN s x z m F k u := by
  cases k with
  | zero => exact retainedCEuler_ofReal s z m u
  | succ k =>
    rw [retainedPicard_succ]
    show retainedCEuler s z m (u : ℂ) + retainedCPiece hN s x _ i (u : ℂ) = _
    rw [retainedCEuler_ofReal, retainedCPiece_eq_retainedCorrection hm _ i hu]

/-- At a real node of the subinterval `I_j` the iterate of `I_j` is the stored iterate. -/
theorem retainedCPicard_node (k : ℕ) (j : Fin M) (p : Fin (N + 1)) :
    retainedCPicard hN s x z m F k j ((retainedNode hN x j p : ℝ) : ℂ) =
      retainedPicard hN s x z m F k (retainedNode hN x j p) :=
  retainedCPicard_ofReal hm z m F k j (retainedNode_mem hm j p)

omit hm in
/-- **Consecutive differences**: the Euler term and the cached mean cancel, so
`Z^{[k+2]}_ι - Z^{[k+1]}_ι = 𝒰 (f^{[k+1]} - f^{[k]})` on the whole ellipse. -/
theorem retainedCPicard_succ_succ_sub (k : ℕ) (i : Fin M) (w : ℂ) :
    retainedCPicard hN s x z m F (k + 2) i w - retainedCPicard hN s x z m F (k + 1) i w =
      retainedCPiece hN s x (fun j p =>
        F (retainedNode hN x j p) (retainedPicard hN s x z m F (k + 1) (retainedNode hN x j p)) -
          F (retainedNode hN x j p) (retainedPicard hN s x z m F k (retainedNode hN x j p))) i w := by
  show retainedCEuler s z m w + retainedCPiece hN s x _ i w -
    (retainedCEuler s z m w + retainedCPiece hN s x _ i w) = _
  rw [add_sub_add_left_eq_sub, ← retainedCPiece_sub]
  congr 1
  funext j p
  simp only [retainedNodalData, Pi.sub_apply]
  abel

omit hm in
/-- The first difference is the operator applied to the centered data of the Euler iterate. -/
theorem retainedCPicard_one_sub_zero (i : Fin M) (w : ℂ) :
    retainedCPicard hN s x z m F 1 i w - retainedCPicard hN s x z m F 0 i w =
      retainedCPiece hN s x (retainedNodalData hN s x m F (directEulerCurve s z m)) i w := by
  show retainedCEuler s z m w + _ - retainedCEuler s z m w = _
  rw [add_sub_cancel_left]
  rfl

end Iterates

/-! ### One step of the contraction, narrow ellipse `ρ_J` -/

/-- The contraction factor on the narrow ellipses: `κ_Pic = 3e e^{c_ρ} Λ² h L`. -/
def retainedCKappaNarrow (N : ℕ) (cρ h L : ℝ) : ℝ :=
  3 * Real.exp 1 * Real.exp cρ * retainedLebesgue N ^ 2 * h * L

/-- The contraction factor on the wide ellipses: `κ_Pic = 42000 e J² h L`. -/
def retainedCKappaWide (N : ℕ) (h L : ℝ) : ℝ :=
  42000 * Real.exp 1 * ((N : ℝ) + 1) ^ 2 * h * L

theorem retainedCKappaNarrow_nonneg (N : ℕ) {cρ h L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) :
    0 ≤ retainedCKappaNarrow N cρ h L := by
  unfold retainedCKappaNarrow
  have := retainedLebesgue_pos N
  positivity

theorem retainedCKappaWide_nonneg (N : ℕ) {h L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) :
    0 ≤ retainedCKappaWide N h L := by
  unfold retainedCKappaWide
  positivity

section Narrow

variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (h3 : 3 * h ≤ 1) (z m : V) (F : ℝ → V → V)

include hm h3

/-- **Contraction, narrow ellipse** (`lem:picard-contraction`(b) for `ρ = ρ_J`).  Suppose the field
`F` is `L`-Lipschitz between the real iterates `Z^{[k+1]}`, `Z^{[k]}` at every real node, and the
analytic iterates differ by at most `D` on the ellipses `E_{ρ_J}(I_j)`, `j ≤ ι`.  Then they differ by at
most `κ_Pic D` on `E_{ρ_J}(I_ι)`, `κ_Pic = 3e e^{c_ρ} Λ² h L`. -/
theorem retainedC_contraction_step_narrow {cρ L D : ℝ} (hc0 : 0 ≤ cρ) (hc2 : cρ ≤ 2) (hL : 0 ≤ L)
    (k : ℕ)
    (hLip : ∀ (j : Fin M) (p : Fin (N + 1)),
      ‖F (retainedNode hN x j p) (retainedPicard hN s x z m F (k + 1) (retainedNode hN x j p)) -
          F (retainedNode hN x j p) (retainedPicard hN s x z m F k (retainedNode hN x j p))‖ ≤
        L * ‖retainedPicard hN s x z m F (k + 1) (retainedNode hN x j p) -
          retainedPicard hN s x z m F k (retainedNode hN x j p)‖)
    (i : Fin M)
    (hD : ∀ j : Fin M, j ≤ i → ∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) (rhoJ cρ (N + 1)),
      ‖retainedCPicard hN s x z m F (k + 1) j w - retainedCPicard hN s x z m F k j w‖ ≤ D)
    {w : ℂ} (hw : w ∈ panelEllipse (x i.castSucc) (x i.succ) (rhoJ cρ (N + 1))) :
    ‖retainedCPicard hN s x z m F (k + 2) i w - retainedCPicard hN s x z m F (k + 1) i w‖ ≤
      retainedCKappaNarrow N cρ h L * D := by
  rw [retainedCPicard_succ_succ_sub z m F k i w]
  have hρ1 := one_le_rhoJ hc0 (N + 1)
  have hD0 : 0 ≤ D := by
    have hab := retainedMesh_lt hm i
    exact (norm_nonneg _).trans (hD i le_rfl _ (ofReal_mem_panelEllipse hab hρ1 ⟨le_rfl, hab.le⟩))
  have hB0 : 0 ≤ L * D := mul_nonneg hL hD0
  have hnode : ∀ j : Fin M, j ≤ i → ∀ p : Fin (N + 1),
      ‖F (retainedNode hN x j p) (retainedPicard hN s x z m F (k + 1) (retainedNode hN x j p)) -
        F (retainedNode hN x j p) (retainedPicard hN s x z m F k (retainedNode hN x j p))‖ ≤
      L * D := by
    intro j hj p
    refine (hLip j p).trans (mul_le_mul_of_nonneg_left ?_ hL)
    have hmem : ((retainedNode hN x j p : ℝ) : ℂ) ∈
        panelEllipse (x j.castSucc) (x j.succ) (rhoJ cρ (N + 1)) :=
      ofReal_mem_panelEllipse (retainedMesh_lt hm j) hρ1 (retainedNode_mem hm j p)
    have := hD j hj _ hmem
    rwa [retainedCPicard_node hm z m F, retainedCPicard_node hm z m F] at this
  have hB : ∀ j : Fin M, j ≤ i → ‖(fun j p =>
      F (retainedNode hN x j p) (retainedPicard hN s x z m F (k + 1) (retainedNode hN x j p)) -
        F (retainedNode hN x j p) (retainedPicard hN s x z m F k (retainedNode hN x j p)) :
        Fin M → Fin (N + 1) → V) j‖ ≤ L * D :=
    fun j hj => (pi_norm_le_iff_of_nonneg hB0).mpr (hnode j hj)
  have := norm_retainedCPiece_rhoJ_le_h (hN := hN) hm _ h3 hc0 hc2 i hB hw
  refine this.trans (le_of_eq ?_)
  unfold retainedCKappaNarrow
  ring

/-- **Geometric decay, narrow ellipse.** If the Lipschitz hypothesis holds at every real node for every
`k` and the first difference is at most `D₀` on all ellipses `E_{ρ_J}(I_j)`, then
`‖Z^{[k+1]}_ι - Z^{[k]}_ι‖ ≤ κ_Pic^k D₀` on `E_{ρ_J}(I_ι)` for every `k`. -/
theorem retainedC_contraction_geometric_narrow {cρ L D₀ : ℝ} (hc0 : 0 ≤ cρ) (hc2 : cρ ≤ 2)
    (hL : 0 ≤ L)
    (hLip : ∀ (k : ℕ) (j : Fin M) (p : Fin (N + 1)),
      ‖F (retainedNode hN x j p) (retainedPicard hN s x z m F (k + 1) (retainedNode hN x j p)) -
          F (retainedNode hN x j p) (retainedPicard hN s x z m F k (retainedNode hN x j p))‖ ≤
        L * ‖retainedPicard hN s x z m F (k + 1) (retainedNode hN x j p) -
          retainedPicard hN s x z m F k (retainedNode hN x j p)‖)
    (h0 : ∀ j : Fin M, ∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) (rhoJ cρ (N + 1)),
      ‖retainedCPicard hN s x z m F 1 j w - retainedCPicard hN s x z m F 0 j w‖ ≤ D₀)
    (k : ℕ) (i : Fin M) {w : ℂ}
    (hw : w ∈ panelEllipse (x i.castSucc) (x i.succ) (rhoJ cρ (N + 1))) :
    ‖retainedCPicard hN s x z m F (k + 1) i w - retainedCPicard hN s x z m F k i w‖ ≤
      retainedCKappaNarrow N cρ h L ^ k * D₀ := by
  induction k generalizing i w with
  | zero => simpa using h0 i w hw
  | succ k ih =>
    rw [pow_succ, mul_comm (retainedCKappaNarrow N cρ h L ^ k), mul_assoc]
    exact retainedC_contraction_step_narrow hm h3 z m F hc0 hc2 hL k (hLip k) i
      (fun j _ w' hw' => ih j hw') hw

/-- **First difference, narrow ellipse**: if the centered nodal data of the Euler iterate are bounded
by `B₀` on the subintervals `j ≤ ι`, then `‖Z^{[1]}_ι - Z^{[0]}_ι‖ ≤ 3e e^{c_ρ} Λ² B₀ h` on
`E_{ρ_J}(I_ι)`. -/
theorem retainedC_first_diff_narrow {cρ B₀ : ℝ} (hc0 : 0 ≤ cρ) (hc2 : cρ ≤ 2) (i : Fin M)
    (hB : ∀ j : Fin M, j ≤ i →
      ‖retainedNodalData hN s x m F (directEulerCurve s z m) j‖ ≤ B₀) {w : ℂ}
    (hw : w ∈ panelEllipse (x i.castSucc) (x i.succ) (rhoJ cρ (N + 1))) :
    ‖retainedCPicard hN s x z m F 1 i w - retainedCPicard hN s x z m F 0 i w‖ ≤
      3 * Real.exp 1 * Real.exp cρ * retainedLebesgue N ^ 2 * B₀ * h := by
  rw [retainedCPicard_one_sub_zero z m F i w]
  exact norm_retainedCPiece_rhoJ_le_h hm _ h3 hc0 hc2 i hB hw

/-- **Uniform bound on the iterates, narrow ellipse**: if the differences decay as `κ^k D₀` and
`κ ≤ 1/4`, then `‖Z^{[n]}_ι(w) - Z^{[0]}_ι(w)‖ ≤ (4/3) D₀` for all `n` on `E_{ρ_J}(I_ι)`. -/
theorem retainedC_sub_euler_le_narrow {cρ L D₀ : ℝ} (hc0 : 0 ≤ cρ) (hc2 : cρ ≤ 2) (hL : 0 ≤ L)
    (hh0 : 0 ≤ h)
    (hLip : ∀ (k : ℕ) (j : Fin M) (p : Fin (N + 1)),
      ‖F (retainedNode hN x j p) (retainedPicard hN s x z m F (k + 1) (retainedNode hN x j p)) -
          F (retainedNode hN x j p) (retainedPicard hN s x z m F k (retainedNode hN x j p))‖ ≤
        L * ‖retainedPicard hN s x z m F (k + 1) (retainedNode hN x j p) -
          retainedPicard hN s x z m F k (retainedNode hN x j p)‖)
    (h0 : ∀ j : Fin M, ∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) (rhoJ cρ (N + 1)),
      ‖retainedCPicard hN s x z m F 1 j w - retainedCPicard hN s x z m F 0 j w‖ ≤ D₀)
    (hκ : retainedCKappaNarrow N cρ h L ≤ 1 / 4) (n : ℕ) (i : Fin M) {w : ℂ}
    (hw : w ∈ panelEllipse (x i.castSucc) (x i.succ) (rhoJ cρ (N + 1))) :
    ‖retainedCPicard hN s x z m F n i w - retainedCPicard hN s x z m F 0 i w‖ ≤ 4 / 3 * D₀ := by
  have hD0 : 0 ≤ D₀ := (norm_nonneg _).trans (h0 i w hw)
  exact norm_sub_le_four_thirds_of_geometric_differences
    (z := fun n => retainedCPicard hN s x z m F n i w)
    (retainedCKappaNarrow_nonneg N hh0 hL) hκ hD0
    (fun k => retainedC_contraction_geometric_narrow hm h3 z m F hc0 hc2 hL hLip h0 k i hw) n

end Narrow

/-! ### The wide ellipses `ρ ≥ 1.04` (in particular `ρ_* = 26/25`) -/

section Wide

variable [CompleteSpace V] {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (h3 : 3 * h ≤ 1) (z m : V) (F : ℝ → V → V) (Fc : ℂ → V → V)
  (hFc : ∀ (u : ℝ) (y : V), Fc (u : ℂ) y = F u y)

include hm h3 hFc

/-- **Contraction, wide ellipse** (`lem:picard-contraction`(b) for `ρ_*`).  Hypotheses: the centered
difference `w ↦ F_w(Z^{[k+1]}_j(w)) - F_w(Z^{[k]}_j(w))` (with `F_w` the analytic extension `Fc` of the
field) is complex differentiable near `E_ρ(I_j)` and is bounded by `L ‖Z^{[k+1]}_j(w) - Z^{[k]}_j(w)‖`
there (the covariance bound on the segments between consecutive iterates), `j ≤ ι`; the iterates
differ by at most `D` on these ellipses.  Then they differ by at most `κ_Pic D` on `E_ρ(I_ι)`,
`κ_Pic = 42000 e J² h L`. -/
theorem retainedC_contraction_step_wide {ρ L D : ℝ} (hρ : 1.04 ≤ ρ) (hρ2 : ρ ≤ 2) (hL : 0 ≤ L)
    (k : ℕ) (i : Fin M)
    (hAn : ∀ j : Fin M, j ≤ i → ∃ U : Set ℂ, IsOpen U ∧ DifferentiableOn ℂ (fun w =>
        Fc w (retainedCPicard hN s x z m F (k + 1) j w) - Fc w (retainedCPicard hN s x z m F k j w)) U ∧
        joukowskiFilledEllipse (x j.castSucc) (x j.succ) ρ ⊆ U)
    (hLipC : ∀ j : Fin M, j ≤ i → ∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) ρ,
      ‖Fc w (retainedCPicard hN s x z m F (k + 1) j w) - Fc w (retainedCPicard hN s x z m F k j w)‖ ≤
        L * ‖retainedCPicard hN s x z m F (k + 1) j w - retainedCPicard hN s x z m F k j w‖)
    (hD : ∀ j : Fin M, j ≤ i → ∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) ρ,
      ‖retainedCPicard hN s x z m F (k + 1) j w - retainedCPicard hN s x z m F k j w‖ ≤ D)
    {w : ℂ} (hw : w ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖retainedCPicard hN s x z m F (k + 2) i w - retainedCPicard hN s x z m F (k + 1) i w‖ ≤
      retainedCKappaWide N h L * D := by
  rw [retainedCPicard_succ_succ_sub z m F k i w]
  set fam : Fin M → ℂ → V := fun j w =>
    Fc w (retainedCPicard hN s x z m F (k + 1) j w) - Fc w (retainedCPicard hN s x z m F k j w)
    with hfam
  have hρ1 : (1 : ℝ) ≤ ρ := by linarith
  have hnodal : (fun j p =>
      F (retainedNode hN x j p) (retainedPicard hN s x z m F (k + 1) (retainedNode hN x j p)) -
        F (retainedNode hN x j p) (retainedPicard hN s x z m F k (retainedNode hN x j p)) :
        Fin M → Fin (N + 1) → V) = retainedCNodalData hN x fam := by
    funext j p
    show _ = fam j ((retainedNode hN x j p : ℝ) : ℂ)
    simp only [hfam, hFc, retainedCPicard_node hm z m F]
  have hf : ∀ j : Fin M, j ≤ i →
      AnalyticOnBernsteinEllipse (x j.castSucc) (x j.succ) ρ (L * D) (fam j) := by
    intro j hj
    obtain ⟨U, hU, hdiff, hsub⟩ := hAn j hj
    refine AnalyticOnBernsteinEllipse.of_filled_bound hρ1 hU hdiff hsub (fun w' hw' => ?_)
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hw'
    exact (hLipC j hj w' hw').trans (mul_le_mul_of_nonneg_left (hD j hj w' hw') hL)
  have hD0 : 0 ≤ D := by
    have hab := retainedMesh_lt hm i
    exact (norm_nonneg _).trans (hD i le_rfl _ (ofReal_mem_panelEllipse hab hρ1 ⟨le_rfl, hab.le⟩))
  rw [hnodal]
  have := norm_retainedCPiece_le_wide_h hN hm h3 hρ hρ2 (mul_nonneg hL hD0) fam i hf hw
  refine this.trans (le_of_eq ?_)
  unfold retainedCKappaWide
  ring

/-- **Geometric decay, wide ellipse**: under the hypotheses of `retainedC_contraction_step_wide` for
every `k` and every subinterval, with first difference at most `D₀`, the differences decay as
`κ_Pic^k D₀` on every `E_ρ(I_ι)`. -/
theorem retainedC_contraction_geometric_wide {ρ L D₀ : ℝ} (hρ : 1.04 ≤ ρ) (hρ2 : ρ ≤ 2)
    (hL : 0 ≤ L)
    (hAn : ∀ (k : ℕ) (j : Fin M), ∃ U : Set ℂ, IsOpen U ∧ DifferentiableOn ℂ (fun w =>
        Fc w (retainedCPicard hN s x z m F (k + 1) j w) - Fc w (retainedCPicard hN s x z m F k j w)) U ∧
        joukowskiFilledEllipse (x j.castSucc) (x j.succ) ρ ⊆ U)
    (hLipC : ∀ (k : ℕ) (j : Fin M), ∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) ρ,
      ‖Fc w (retainedCPicard hN s x z m F (k + 1) j w) - Fc w (retainedCPicard hN s x z m F k j w)‖ ≤
        L * ‖retainedCPicard hN s x z m F (k + 1) j w - retainedCPicard hN s x z m F k j w‖)
    (h0 : ∀ j : Fin M, ∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) ρ,
      ‖retainedCPicard hN s x z m F 1 j w - retainedCPicard hN s x z m F 0 j w‖ ≤ D₀)
    (k : ℕ) (i : Fin M) {w : ℂ} (hw : w ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖retainedCPicard hN s x z m F (k + 1) i w - retainedCPicard hN s x z m F k i w‖ ≤
      retainedCKappaWide N h L ^ k * D₀ := by
  induction k generalizing i w with
  | zero => simpa using h0 i w hw
  | succ k ih =>
    rw [pow_succ, mul_comm (retainedCKappaWide N h L ^ k), mul_assoc]
    exact retainedC_contraction_step_wide hm h3 z m F Fc hFc hρ hρ2 hL k i
      (fun j _ => hAn k j) (fun j _ => hLipC k j) (fun j _ w' hw' => ih j hw') hw

/-- Uniform bound on the iterates, wide ellipses, when `κ_Pic ≤ 1/4`. -/
theorem retainedC_sub_euler_le_wide {ρ L D₀ : ℝ} (hρ : 1.04 ≤ ρ) (hρ2 : ρ ≤ 2) (hL : 0 ≤ L)
    (hh0 : 0 ≤ h)
    (hAn : ∀ (k : ℕ) (j : Fin M), ∃ U : Set ℂ, IsOpen U ∧ DifferentiableOn ℂ (fun w =>
        Fc w (retainedCPicard hN s x z m F (k + 1) j w) - Fc w (retainedCPicard hN s x z m F k j w)) U ∧
        joukowskiFilledEllipse (x j.castSucc) (x j.succ) ρ ⊆ U)
    (hLipC : ∀ (k : ℕ) (j : Fin M), ∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) ρ,
      ‖Fc w (retainedCPicard hN s x z m F (k + 1) j w) - Fc w (retainedCPicard hN s x z m F k j w)‖ ≤
        L * ‖retainedCPicard hN s x z m F (k + 1) j w - retainedCPicard hN s x z m F k j w‖)
    (h0 : ∀ j : Fin M, ∀ w ∈ panelEllipse (x j.castSucc) (x j.succ) ρ,
      ‖retainedCPicard hN s x z m F 1 j w - retainedCPicard hN s x z m F 0 j w‖ ≤ D₀)
    (hκ : retainedCKappaWide N h L ≤ 1 / 4) (n : ℕ) (i : Fin M) {w : ℂ}
    (hw : w ∈ panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖retainedCPicard hN s x z m F n i w - retainedCPicard hN s x z m F 0 i w‖ ≤ 4 / 3 * D₀ := by
  have hD0 : 0 ≤ D₀ := (norm_nonneg _).trans (h0 i w hw)
  exact norm_sub_le_four_thirds_of_geometric_differences
    (z := fun n => retainedCPicard hN s x z m F n i w)
    (retainedCKappaWide_nonneg N hh0 hL) hκ hD0
    (fun k => retainedC_contraction_geometric_wide hm h3 z m F Fc hFc hρ hρ2 hL hAn hLipC h0 k i hw) n

end Wide

end SqrtDiffusion.Predictor
