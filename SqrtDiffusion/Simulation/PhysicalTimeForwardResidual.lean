import SqrtDiffusion.Simulation.PhysicalTimeForwardIteration

/-!
# Finite physical forward residuals

The target enters only through an independently established physical forward
integral equation and genuine L1 sections. No target-equals-series premise or
smallness assumption occurs in this finite residual theorem.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- The finite sum of the literal physical correction densities. -/
def physicalForwardPartial (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (f : ℝ → E d → E d) (m : ℕ) (t : ℝ) (y : E d) : ℝ :=
  ∑ n ∈ Finset.range (m+1), physicalForwardCoefficient d eta alpha gamma f n t y

theorem measurable_physicalForwardPartial (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → E d) (f : ℝ → E d → E d)
    (hg : Measurable gamma) (hf : Measurable (Function.uncurry f)) (m : ℕ) :
    Measurable (Function.uncurry (physicalForwardPartial d eta alpha gamma f m)) := by
  unfold physicalForwardPartial Function.uncurry
  exact Finset.measurable_sum _ (fun n _ =>
    measurable_physicalForwardCoefficient d eta alpha gamma f hg hf n)

variable (d : ℕ) {eta alpha H beta : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (gamma : ℝ → E d) (f : ℝ → E d → E d)
    (hg : Measurable gamma) (hf : Measurable (Function.uncurry f))
    (hfb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ beta)

include heta halpha hb hg hf hfb in
/-- Genuine source/time integrability for each coefficient, before integral linearity. -/
theorem physicalForwardCoefficient_kernel_integrable (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) H) :
    ∀ᵐ y ∂volume, Integrable (fun q : ℝ × E d =>
      physicalForwardCoefficient d eta alpha gamma f n q.1 q.2 *
        physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y)
      (volume.prod volume) := by
  have hi := physicalForwardCoefficient_integrable_bound d heta halpha hb gamma f hg hf hfb n
  exact (integrable_physicalForwardOperator_bound d heta halpha ht.1 hb
    (pow_nonneg (physicalForwardRatio_nonneg eta H hb) n) gamma f hg hf
    (fun u hu z => hfb u ⟨hu.1.le,hu.2.le.trans ht.2⟩ z)
    (physicalForwardCoefficient d eta alpha gamma f n)
    (measurable_physicalForwardCoefficient d eta alpha gamma f hg hf n)
    (fun u hu => (hi u ⟨hu.1,hu.2.le.trans ht.2⟩).1)
    (fun u hu => (hi u ⟨hu.1,hu.2.le.trans ht.2⟩).2)).1

include heta halpha hb hg hf hfb in
/-- The finite correction sum obeys its literal Volterra recurrence. -/
theorem physicalForwardPartial_succ (m : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) H) :
    ∀ᵐ y ∂volume,
      physicalForwardPartial d eta alpha gamma f (m+1) t y =
        referenceDensity d eta alpha gamma 0 t (gamma 0) y +
          physicalForwardOperator d eta alpha gamma f
            (physicalForwardPartial d eta alpha gamma f m) 0 t y := by
  have ha := ae_all_iff.mpr (fun n =>
    physicalForwardCoefficient_kernel_integrable d heta halpha hb gamma f hg hf hfb n ht)
  filter_upwards [ha] with y hy
  have hp : Integrable (fun q : ℝ × E d =>
      physicalForwardPartial d eta alpha gamma f m q.1 q.2 *
        physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y)
      (volume.prod volume) := by
    simp only [physicalForwardPartial,Finset.sum_mul]
    exact integrable_finsetSum _ (fun n _ => hy n)
  rw [physicalForwardOperator_eq_product d eta alpha gamma f _ 0 t y hp]
  simp only [physicalForwardPartial,Finset.sum_mul]
  rw [integral_finsetSum _ (fun n _ => hy n),Finset.sum_range_succ',add_comm]
  simp only [physicalForwardCoefficient]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  exact physicalForwardOperator_eq_product d eta alpha gamma f _ 0 t y (hy n)

variable (r : ℝ → E d → ℝ) (hr : Measurable (Function.uncurry r))
    (hri : ∀ t ∈ Ioc (0:ℝ) H, Integrable (r t) volume)
    (hrb : ∀ t ∈ Ioc (0:ℝ) H, (∫ z, |r t z|) ≤ 1)
    (heq : ∀ t ∈ Ioc (0:ℝ) H, ∀ᵐ y ∂volume,
      r t y = referenceDensity d eta alpha gamma 0 t (gamma 0) y +
        physicalForwardOperator d eta alpha gamma f r 0 t y)

include heta halpha hb hg hf hfb hr hri hrb heq in
/-- The literal finite residual is the next forward iterate of the preceding residual. -/
theorem physicalForwardPartial_residual_succ (m : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) H) :
    ∀ᵐ y ∂volume,
      r t y - physicalForwardPartial d eta alpha gamma f (m+1) t y =
        physicalForwardOperator d eta alpha gamma f
          (fun u z => r u z - physicalForwardPartial d eta alpha gamma f m u z) 0 t y := by
  have hir := (integrable_physicalForwardOperator_bound d heta halpha ht.1 hb
    (by norm_num : (0:ℝ) ≤ 1) gamma f hg hf
    (fun u hu z => hfb u ⟨hu.1.le,hu.2.le.trans ht.2⟩ z) r hr
    (fun u hu => hri u ⟨hu.1,hu.2.le.trans ht.2⟩)
    (fun u hu => hrb u ⟨hu.1,hu.2.le.trans ht.2⟩)).1
  have hip := ae_all_iff.mpr (fun n =>
    physicalForwardCoefficient_kernel_integrable d heta halpha hb gamma f hg hf hfb n ht)
  filter_upwards [hir,hip,heq t ht,
    physicalForwardPartial_succ d heta halpha hb gamma f hg hf hfb m ht] with y hyr hyp hye hyprec
  have hp : Integrable (fun q : ℝ × E d =>
      physicalForwardPartial d eta alpha gamma f m q.1 q.2 *
        physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y)
      (volume.prod volume) := by
    simp only [physicalForwardPartial,Finset.sum_mul]
    exact integrable_finsetSum _ (fun n _ => hyp n)
  have hres : Integrable (fun q : ℝ × E d =>
      (r q.1 q.2 - physicalForwardPartial d eta alpha gamma f m q.1 q.2) *
        physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y)
      (volume.prod volume) := by
    apply (hyr.sub hp).congr
    filter_upwards [] with q
    change r q.1 q.2 * _ - physicalForwardPartial d eta alpha gamma f m q.1 q.2 * _ = _
    ring
  have hk : physicalForwardOperator d eta alpha gamma f
      (fun u z => r u z - physicalForwardPartial d eta alpha gamma f m u z) 0 t y =
      physicalForwardOperator d eta alpha gamma f r 0 t y -
        physicalForwardOperator d eta alpha gamma f
          (physicalForwardPartial d eta alpha gamma f m) 0 t y := by
    rw [physicalForwardOperator_eq_product d eta alpha gamma f _ 0 t y hres,
      physicalForwardOperator_eq_product d eta alpha gamma f _ 0 t y hyr,
      physicalForwardOperator_eq_product d eta alpha gamma f _ 0 t y hp]
    simp only [sub_mul]
    exact integral_sub hyr hp
  rw [hk,hye,hyprec]
  ring

include heta halpha hb hg hf hfb hr hri hrb heq in
/-- Genuine finite physical residual bound. No smallness of q is required. -/
theorem physicalForwardPartial_residual_bound (m : ℕ) :
    ∀ t ∈ Ioc (0:ℝ) H,
      Integrable (fun y => r t y - physicalForwardPartial d eta alpha gamma f m t y) volume ∧
      (∫ y, |r t y - physicalForwardPartial d eta alpha gamma f m t y|) ≤
        physicalForwardRatio eta H beta ^ (m+1) := by
  have hq := physicalForwardRatio_nonneg eta H hb
  induction m with
  | zero =>
    intro t ht
    have hi := integrable_physicalForwardOperator_bound d heta halpha ht.1 hb
      (by norm_num : (0:ℝ) ≤ 1) gamma f hg hf
      (fun u hu z => hfb u ⟨hu.1.le,hu.2.le.trans ht.2⟩ z) r hr
      (fun u hu => hri u ⟨hu.1,hu.2.le.trans ht.2⟩)
      (fun u hu => hrb u ⟨hu.1,hu.2.le.trans ht.2⟩)
    have he : (fun y => r t y - physicalForwardPartial d eta alpha gamma f 0 t y) =ᵐ[volume]
        physicalForwardOperator d eta alpha gamma f r 0 t := by
      filter_upwards [heq t ht] with y hy
      simp only [physicalForwardPartial,Nat.zero_add,Finset.sum_range_one,physicalForwardCoefficient]
      linarith
    refine ⟨hi.2.1.congr he.symm,?_⟩
    have heabs := integral_congr_ae (he.fun_comp abs)
    dsimp only [Function.comp_def] at heabs
    rw [heabs]
    simp only [one_mul,sub_zero] at hi
    simpa only [Nat.zero_add,pow_one,physicalForwardRatio] using hi.2.2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (by linarith [ht.2] : 2*t ≤ 2*H) heta.le)) hb)
  | succ m ih =>
    intro t ht
    have hi := integrable_physicalForwardOperator_bound d heta halpha ht.1 hb
      (pow_nonneg hq (m+1)) gamma f hg hf
      (fun u hu z => hfb u ⟨hu.1.le,hu.2.le.trans ht.2⟩ z)
      (fun u z => r u z - physicalForwardPartial d eta alpha gamma f m u z)
      (hr.sub (measurable_physicalForwardPartial d eta alpha gamma f hg hf m))
      (fun u hu => (ih u ⟨hu.1,hu.2.le.trans ht.2⟩).1)
      (fun u hu => (ih u ⟨hu.1,hu.2.le.trans ht.2⟩).2)
    have he : (fun y => r t y - physicalForwardPartial d eta alpha gamma f (m+1) t y) =ᵐ[volume]
        physicalForwardOperator d eta alpha gamma f
          (fun u z => r u z - physicalForwardPartial d eta alpha gamma f m u z) 0 t :=
      physicalForwardPartial_residual_succ d heta halpha hb gamma f hg hf hfb
        r hr hri hrb heq m ht
    refine ⟨hi.2.1.congr he.symm,?_⟩
    have heabs := integral_congr_ae (he.fun_comp abs)
    dsimp only [Function.comp_def] at heabs
    rw [heabs]
    apply hi.2.2.trans
    simp only [sub_zero]
    calc
      _ ≤ physicalForwardRatio eta H beta ^ (m+1) * beta * Real.sqrt (2*H/eta) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right (by linarith [ht.2] : 2*t ≤ 2*H) heta.le))
          (mul_nonneg (pow_nonneg hq (m+1)) hb)
      _ = _ := by rw [pow_succ,physicalForwardRatio]; ring

end SqrtDiffusion.Simulation.PhysicalTime
