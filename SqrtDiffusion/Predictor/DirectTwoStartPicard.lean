import SqrtDiffusion.Predictor.DirectPicardContraction
import SqrtDiffusion.Posterior.EulerDensity

/-!
# Finite two-start stability for the actual direct Picard recurrence

Each start `z` uses its own cache `F s z`. The hypotheses compare only the two
executed rows at the same physical nodes, through row `K - 1`; there is no
hypothesis about Picard trajectories started at interpolated initial states.
The final perturbation estimate retains `u - s` rather than replacing it by `h`.

Actual posterior consumers use the proved expansion of the Gaussian-channel
Euler map. The start and paired-node secant hypotheses remain explicit: this
module does not claim to supply endpoint covariance or Hellinger certificates.
-/

noncomputable section
open Set MeasureTheory

namespace SqrtDiffusion.Predictor

/-- The finite two-start amplification factor, including the varying-cache term. -/
def twoStartFactor (Λ h C : ℝ) : ℝ :=
  (1 + (Real.exp h - 1) * C + Λ * h * C * Real.exp h) / (1 - Λ * h * C)

lemma twoStartFactor_nonneg {Λ h C : ℝ} (hΛ : 0 ≤ Λ) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hκ : Λ * h * C < 1) : 0 ≤ twoStartFactor Λ h C := by
  have he : 0 ≤ Real.exp h - 1 := sub_nonneg.mpr (Real.one_le_exp hh)
  unfold twoStartFactor
  exact div_nonneg (by positivity) (by linarith)

lemma eulerFactor_le_twoStartFactor {Λ h C : ℝ} (hΛ : 0 ≤ Λ) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hκ : Λ * h * C < 1) :
    1 + (Real.exp h - 1) * C ≤ twoStartFactor Λ h C := by
  have he : 0 ≤ Real.exp h - 1 := sub_nonneg.mpr (Real.one_le_exp hh)
  have hκ0 : 0 ≤ Λ * h * C := by positivity
  have hA0 : 0 ≤ 1 + (Real.exp h - 1) * C := by positivity
  unfold twoStartFactor
  rw [le_div_iff₀ (by linarith : 0 < 1 - Λ * h * C)]
  nlinarith [mul_nonneg hA0 hκ0, mul_nonneg hκ0 (Real.exp_pos h).le]

lemma twoStartFactor_fixed_point {Λ h C : ℝ} (hκ : Λ * h * C < 1) :
    1 + (Real.exp h - 1) * C + Λ * h * C * (twoStartFactor Λ h C + Real.exp h) =
      twoStartFactor Λ h C := by
  unfold twoStartFactor
  have hd : 1 - Λ * h * C ≠ 0 := ne_of_gt (by linarith)
  have heq := div_mul_cancel₀
    (1 + (Real.exp h - 1) * C + Λ * h * C * Real.exp h) hd
  nlinarith [heq]

/-- The whole-step perturbation margin in expanded form. -/
lemma twoStartFactor_margin_eq {Λ h C : ℝ} (hκ : Λ * h * C < 1) :
    Λ * h * C * (twoStartFactor Λ h C + Real.exp h) =
      Λ * h * C * (1 + Real.exp h + (Real.exp h - 1) * C) / (1 - Λ * h * C) := by
  unfold twoStartFactor
  have hd : 1 - Λ * h * C ≠ 0 := ne_of_gt (by linarith)
  field_simp [hd]
  ring


@[simp] lemma twoStartFactor_zero (Λ h : ℝ) : twoStartFactor Λ h 0 = 1 := by
  simp [twoStartFactor]

/-- The audited conservative scalar margin: `Q ≤ 12/7` and `q_h ≤ 13/28`.
It includes `C = 0` and has no dimension-dependent factor. -/
theorem twoStartFactor_small_margin {Λ h C : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h)
    (hhlog : h ≤ Real.log 2) (hC : 0 ≤ C) (hκ : Λ * h * C ≤ 1 / 8) :
    twoStartFactor Λ h C ≤ 12 / 7 ∧
      Λ * h * C * (twoStartFactor Λ h C + Real.exp h) ≤ 13 / 28 := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hκ0 : 0 ≤ Λ * h * C := by positivity
  have hκlt : Λ * h * C < 1 := by linarith
  have he : Real.exp h ≤ 2 := by
    calc Real.exp h ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hhlog
      _ = 2 := Real.exp_log (by norm_num)
  have hh1 : h ≤ 1 := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have he1 := Posterior.exp_sub_one_le_two_mul hh hh1
  have hhc : h * C ≤ Λ * h * C := by nlinarith [mul_nonneg hh hC]
  have hec : (Real.exp h - 1) * C ≤ 2 * (Λ * h * C) :=
    (mul_le_mul_of_nonneg_right he1 hC).trans (by nlinarith)
  have heκ : Λ * h * C * Real.exp h ≤ 2 * (Λ * h * C) :=
    (mul_le_mul_of_nonneg_left he hκ0).trans_eq (by ring)
  have hQ : twoStartFactor Λ h C ≤ 12 / 7 := by
    unfold twoStartFactor
    rw [div_le_iff₀ (by linarith : 0 < 1 - Λ * h * C)]
    nlinarith
  refine ⟨hQ, ?_⟩
  have hqe : twoStartFactor Λ h C + Real.exp h ≤ 26 / 7 := by linarith
  calc
    _ ≤ (Λ * h * C) * (26 / 7) := mul_le_mul_of_nonneg_left hqe hκ0
    _ ≤ (1 / 8) * (26 / 7) := mul_le_mul_of_nonneg_right hκ (by norm_num)
    _ = 13 / 28 := by norm_num

/-- The same explicit margin holds at every target time in the step. -/
theorem twoStartFactor_target_margin {Λ s h C u : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h)
    (hhlog : h ≤ Real.log 2) (hC : 0 ≤ C) (hκ : Λ * h * C ≤ 1 / 8)
    (hu : u ∈ Icc s (s + h)) :
    Λ * (u - s) * C * (twoStartFactor Λ h C + Real.exp h) ≤ 13 / 28 := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hQ := twoStartFactor_nonneg hΛ0 hh hC (by linarith : Λ * h * C < 1)
  calc
    _ ≤ Λ * h * C * (twoStartFactor Λ h C + Real.exp h) := by
      gcongr
      linarith [hu.2]
    _ ≤ 13 / 28 := (twoStartFactor_small_margin hΛ hh hhlog hC hκ).2

section Normed
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euler secant bound with both starting means recomputed. -/
theorem norm_directEulerCurve_sub_le_of_start_secant
    {s h C : ℝ} (hC : 0 ≤ C) (F : ℝ → E → E) (x y : E)
    (hstart : ‖F s y - F s x‖ ≤ C * ‖y - x‖)
    {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    ‖directEulerCurve s y (F s y) u - directEulerCurve s x (F s x) u‖ ≤
      (1 + (Real.exp h - 1) * C) * ‖y - x‖ := by
  have heu : 0 ≤ Real.exp (u - s) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by linarith [hu.1]))
  have heh : Real.exp (u - s) - 1 ≤ Real.exp h - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (by linarith [hu.2])) 1
  have heq : directEulerCurve s y (F s y) u - directEulerCurve s x (F s x) u =
      (y - x) + (Real.exp (u - s) - 1) • (F s y - F s x) := by
    simp only [directEulerCurve, smul_sub]
    abel
  rw [heq]
  calc
    _ ≤ ‖y - x‖ + ‖(Real.exp (u - s) - 1) • (F s y - F s x)‖ := norm_add_le _ _
    _ = ‖y - x‖ + (Real.exp (u - s) - 1) * ‖F s y - F s x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg heu]
    _ ≤ ‖y - x‖ + (Real.exp h - 1) * (C * ‖y - x‖) := by
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hstart heu).trans
        (mul_le_mul_of_nonneg_right heh (mul_nonneg hC (norm_nonneg _))))
    _ = _ := by ring

namespace NodalOperator
variable {s h Λ : ℝ} (N : NodalOperator ι E s h Λ)

/-- Exact subtraction of the two centered fields. The last term is the difference
of the recomputed caches, and does not cancel. -/
theorem centered_pair_sub (F : ℝ → E → E) (x y : E) (k : ℕ) (p : ι) :
    directCenteredField F s (F s y) (N.picard y (F s y) F k) (N.node p) -
      directCenteredField F s (F s x) (N.picard x (F s x) F k) (N.node p) =
    (F (N.node p) (N.picard y (F s y) F k (N.node p)) -
      F (N.node p) (N.picard x (F s x) F k (N.node p))) -
      Real.exp (N.node p - s) • (F s y - F s x) := by
  simp only [directCenteredField, smul_sub]
  abel

/-- Actual centered paired-node data, with the same row and same physical node. -/
theorem norm_centered_pair_sub_le (F : ℝ → E → E) (x y : E)
    {C Q : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hstart : ‖F s y - F s x‖ ≤ C * ‖y - x‖)
    (hnode : ∀ p,
      ‖F (N.node p) (N.picard y (F s y) F k (N.node p)) -
        F (N.node p) (N.picard x (F s x) F k (N.node p))‖ ≤
      C * ‖N.picard y (F s y) F k (N.node p) -
        N.picard x (F s x) F k (N.node p)‖)
    (hrow : ∀ p, ‖N.picard y (F s y) F k (N.node p) -
      N.picard x (F s x) F k (N.node p)‖ ≤ Q * ‖y - x‖) (p : ι) :
    ‖directCenteredField F s (F s y) (N.picard y (F s y) F k) (N.node p) -
      directCenteredField F s (F s x) (N.picard x (F s x) F k) (N.node p)‖ ≤
      C * (Q + Real.exp h) * ‖y - x‖ := by
  rw [N.centered_pair_sub]
  have he : Real.exp (N.node p - s) ≤ Real.exp h :=
    Real.exp_le_exp.mpr (by linarith [(N.node_mem p).2])
  calc
    _ ≤ ‖F (N.node p) (N.picard y (F s y) F k (N.node p)) -
        F (N.node p) (N.picard x (F s x) F k (N.node p))‖ +
        ‖Real.exp (N.node p - s) • (F s y - F s x)‖ := norm_sub_le _ _
    _ ≤ C * (Q * ‖y - x‖) + Real.exp h * (C * ‖y - x‖) := by
      refine add_le_add ((hnode p).trans (mul_le_mul_of_nonneg_left (hrow p) hC)) ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul he hstart (norm_nonneg _) (Real.exp_pos h).le
    _ = _ := by ring

/-- The perturbation difference is the actual nodal operator applied to the
paired centered data, retaining both distinct starting caches. -/
theorem perturbation_pair_succ_sub (F : ℝ → E → E) (x y : E) (k : ℕ) (u : ℝ) :
    (N.picard y (F s y) F (k + 1) u - directEulerCurve s y (F s y) u) -
      (N.picard x (F s x) F (k + 1) u - directEulerCurve s x (F s x) u) =
    N.op (fun p =>
      directCenteredField F s (F s y) (N.picard y (F s y) F k) (N.node p) -
      directCenteredField F s (F s x) (N.picard x (F s x) F k) (N.node p)) u := by
  rw [N.picard_succ, N.picard_succ]
  have ho := N.op_sub
    (fun p => directCenteredField F s (F s y) (N.picard y (F s y) F k) (N.node p))
    (fun p => directCenteredField F s (F s x) (N.picard x (F s x) F k) (N.node p)) u
  simpa only [add_sub_cancel_left, Pi.sub_def] using ho.symm

/-- Finite two-start stability. Only paired-node mean secants at rows `j < K`
are assumed; the conclusion holds for every time of every row through `K`. -/
theorem norm_picard_pair_sub_le_finite (F : ℝ → E → E) (x y : E)
    {C : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) (K : ℕ)
    (hstart : ‖F s y - F s x‖ ≤ C * ‖y - x‖)
    (hnode : ∀ j < K, ∀ p,
      ‖F (N.node p) (N.picard y (F s y) F j (N.node p)) -
        F (N.node p) (N.picard x (F s x) F j (N.node p))‖ ≤
      C * ‖N.picard y (F s y) F j (N.node p) -
        N.picard x (F s x) F j (N.node p)‖)
    (hκ : Λ * h * C < 1) (k : ℕ) (hk : k ≤ K) :
    ∀ u ∈ Icc s (s + h),
      ‖N.picard y (F s y) F k u - N.picard x (F s x) F k u‖ ≤
        twoStartFactor Λ h C * ‖y - x‖ := by
  have hQ : 0 ≤ twoStartFactor Λ h C := twoStartFactor_nonneg N.lam_nonneg hh hC hκ
  have hE := eulerFactor_le_twoStartFactor N.lam_nonneg hh hC hκ
  induction k with
  | zero =>
    intro u hu
    exact (norm_directEulerCurve_sub_le_of_start_secant hC F x y hstart hu).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  | succ k ih =>
    intro u hu
    have hdata := N.norm_centered_pair_sub_le F x y hC k hstart (hnode k (by omega))
      (fun p => ih (by omega) (N.node p) (N.node_mem p))
    have hB0 : 0 ≤ C * (twoStartFactor Λ h C + Real.exp h) * ‖y - x‖ := by positivity
    have hop := N.op_bound _ _ hB0 hdata u hu
    have heq : N.picard y (F s y) F (k + 1) u - N.picard x (F s x) F (k + 1) u =
        (directEulerCurve s y (F s y) u - directEulerCurve s x (F s x) u) +
        N.op (fun p =>
          directCenteredField F s (F s y) (N.picard y (F s y) F k) (N.node p) -
          directCenteredField F s (F s x) (N.picard x (F s x) F k) (N.node p)) u := by
      rw [N.picard_succ, N.picard_succ, add_sub_add_comm, ← N.op_sub]
      rfl
    rw [heq]
    calc
      _ ≤ ‖directEulerCurve s y (F s y) u - directEulerCurve s x (F s x) u‖ +
          ‖N.op (fun p =>
          directCenteredField F s (F s y) (N.picard y (F s y) F k) (N.node p) -
          directCenteredField F s (F s x) (N.picard x (F s x) F k) (N.node p)) u‖ := norm_add_le _ _
      _ ≤ (1 + (Real.exp h - 1) * C) * ‖y - x‖ +
          Λ * (C * (twoStartFactor Λ h C + Real.exp h) * ‖y - x‖) * (u - s) :=
        add_le_add (norm_directEulerCurve_sub_le_of_start_secant hC F x y hstart hu) hop
      _ ≤ (1 + (Real.exp h - 1) * C) * ‖y - x‖ +
          Λ * (C * (twoStartFactor Λ h C + Real.exp h) * ‖y - x‖) * h := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [hu.2])
          (mul_nonneg N.lam_nonneg hB0))
      _ = (1 + (Real.exp h - 1) * C +
          Λ * h * C * (twoStartFactor Λ h C + Real.exp h)) * ‖y - x‖ := by ring
      _ = _ := by rw [twoStartFactor_fixed_point hκ]

/-- Finite causal two-start perturbation estimate, including the zero row.
No row-`K` certificate is needed, and the bound keeps the final target time. -/
theorem norm_picard_perturbation_pair_sub_le_finite (F : ℝ → E → E) (x y : E)
    {C : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) (K : ℕ)
    (hstart : ‖F s y - F s x‖ ≤ C * ‖y - x‖)
    (hnode : ∀ j < K, ∀ p,
      ‖F (N.node p) (N.picard y (F s y) F j (N.node p)) -
        F (N.node p) (N.picard x (F s x) F j (N.node p))‖ ≤
      C * ‖N.picard y (F s y) F j (N.node p) -
        N.picard x (F s x) F j (N.node p)‖)
    (hκ : Λ * h * C < 1) (k : ℕ) (hk : k ≤ K)
    {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    ‖(N.picard y (F s y) F k u - directEulerCurve s y (F s y) u) -
      (N.picard x (F s x) F k u - directEulerCurve s x (F s x) u)‖ ≤
      Λ * (u - s) * C * (twoStartFactor Λ h C + Real.exp h) * ‖y - x‖ := by
  have hQ : 0 ≤ twoStartFactor Λ h C := twoStartFactor_nonneg N.lam_nonneg hh hC hκ
  have hus : 0 ≤ u - s := by linarith [hu.1]
  have hΛ := N.lam_nonneg
  cases k with
  | zero =>
    simp only [N.picard_zero, sub_self, norm_zero]
    positivity
  | succ k =>
    rw [N.perturbation_pair_succ_sub]
    have hrow := N.norm_picard_pair_sub_le_finite F x y hh hC K hstart hnode hκ k (by omega)
    have hdata := N.norm_centered_pair_sub_le F x y hC k hstart (hnode k (by omega))
      (fun p => hrow (N.node p) (N.node_mem p))
    have hB0 : 0 ≤ C * (twoStartFactor Λ h C + Real.exp h) * ‖y - x‖ := by positivity
    exact (N.op_bound _ _ hB0 hdata u hu).trans_eq (by ring)


omit [NormedSpace ℝ E] in
/-- Finite nodal data are bounded, so the causal operator vanishes at its start. -/
theorem op_start_eq_zero [Fintype ι] (hh : 0 ≤ h) (v : ι → E) : N.op v s = 0 := by
  classical
  have hb := N.op_bound v ‖v‖ (norm_nonneg _) (fun p => norm_le_pi_norm v p)
    s ⟨le_rfl, by linarith⟩
  simp only [sub_self, mul_zero] at hb
  exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))

/-- Every finite nodal Picard row is the identity at target time `s`. -/
theorem picard_start_eq [Fintype ι] (hh : 0 ≤ h) (z m : E) (F : ℝ → E → E) (k : ℕ) :
    N.picard z m F k s = z := by
  cases k with
  | zero => exact directEulerCurve_self s z m
  | succ k => rw [N.picard_succ, N.op_start_eq_zero hh, add_zero, directEulerCurve_self]

end NodalOperator
end Normed

section Posterior
variable {ι d : Type*} [Fintype d]
variable {s h Λ : ℝ} (N : NodalOperator ι (EuclideanSpace ℝ d) s h Λ)
variable (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]

/-- A collision of the actual recomputed-cache posterior Picard maps is impossible
when the finite paired-node secants imply a perturbation factor below one.
The mean field is the actual normalized unit-noise posterior mean. -/
theorem eq_of_posteriorPicard_eq_of_pair_secants
    (hprior : MemLp id 2 prior) (x y : EuclideanSpace ℝ d)
    {C : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) (K : ℕ)
    (hstart : ‖Channel.posteriorMean prior s y - Channel.posteriorMean prior s x‖ ≤ C * ‖y - x‖)
    (hnode : ∀ j < K, ∀ p,
      ‖Channel.posteriorMean prior (N.node p)
          (N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j (N.node p)) -
        Channel.posteriorMean prior (N.node p)
          (N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j (N.node p))‖ ≤
      C * ‖N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j (N.node p) -
        N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j (N.node p)‖)
    (hκ : Λ * h * C < 1) (k : ℕ) (hk : k ≤ K)
    {u : ℝ} (hu : u ∈ Icc s (s + h))
    (hq : Λ * (u - s) * C * (twoStartFactor Λ h C + Real.exp h) < 1)
    (hcollision : N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) k u =
      N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) k u) : x = y := by
  have hp := N.norm_picard_perturbation_pair_sub_le_finite (Channel.posteriorMean prior)
    x y hh hC K hstart hnode hκ k hk hu
  have he : ‖y - x‖ ≤
      ‖directEulerCurve s y (Channel.posteriorMean prior s y) u -
        directEulerCurve s x (Channel.posteriorMean prior s x) u‖ := by
    exact Posterior.norm_sub_le_norm_eulerMap_sub prior hprior s (u - s)
      (by linarith [hu.1]) y x
  have hid :
      (N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) k u -
        directEulerCurve s y (Channel.posteriorMean prior s y) u) -
      (N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) k u -
        directEulerCurve s x (Channel.posteriorMean prior s x) u) =
      -(directEulerCurve s y (Channel.posteriorMean prior s y) u -
        directEulerCurve s x (Channel.posteriorMean prior s x) u) := by
    rw [hcollision]
    abel
  rw [hid, norm_neg] at hp
  have hd : ‖y - x‖ = 0 := by
    have hnon := norm_nonneg (y - x)
    have hle := he.trans hp
    nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hd)).symm

/-- Injectivity on a retained set from certificates supplied only for a
hypothetically colliding endpoint pair. No secant condition is imposed at a
trajectory started from an interpolated initial state. -/
theorem injOn_posteriorPicard_of_collision_pair_secants
    (hprior : MemLp id 2 prior) {S : Set (EuclideanSpace ℝ d)}
    {C : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) (K k : ℕ) (hk : k ≤ K)
    (hκ : Λ * h * C < 1) {u : ℝ} (hu : u ∈ Icc s (s + h))
    (hq : Λ * (u - s) * C * (twoStartFactor Λ h C + Real.exp h) < 1)
    (hsecants : ∀ x ∈ S, ∀ y ∈ S,
      N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) k u =
        N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) k u →
      (‖Channel.posteriorMean prior s y - Channel.posteriorMean prior s x‖ ≤ C * ‖y - x‖) ∧
      (∀ j < K, ∀ p,
        ‖Channel.posteriorMean prior (N.node p)
            (N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j (N.node p)) -
          Channel.posteriorMean prior (N.node p)
            (N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j (N.node p))‖ ≤
        C * ‖N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j (N.node p) -
          N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j (N.node p)‖)) :
    Set.InjOn
      (fun z => N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k u) S := by
  intro x hx y hy hcollision
  obtain ⟨hstart, hnode⟩ := hsecants x hx y hy hcollision
  exact eq_of_posteriorPicard_eq_of_pair_secants N prior hprior x y hh hC K hstart hnode
    hκ k hk hu hq hcollision


/-- The zero Picard row is the expanding Euler map; no endpoint certificate is needed. -/
theorem injective_posteriorPicard_zero (hprior : MemLp id 2 prior) {u : ℝ} (hu : s ≤ u) :
    Function.Injective (fun z =>
      N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) 0 u) := by
  exact (Posterior.antilipschitzWith_eulerMap prior hprior s (u - s) (sub_nonneg.mpr hu)).injective

/-- At zero target increment every row is the identity, without a division by `exp τ - 1`. -/
theorem injective_posteriorPicard_start [Fintype ι] (hh : 0 ≤ h) (k : ℕ) :
    Function.Injective (fun z =>
      N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k s) := by
  intro x y hc
  simpa only [N.picard_start_eq hh] using hc

end Posterior
end SqrtDiffusion.Predictor
