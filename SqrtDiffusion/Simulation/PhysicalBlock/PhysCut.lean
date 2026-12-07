import SqrtDiffusion.Simulation.PhysicalTimeNestedRecord

/-!
# Zero extension of a block drift outside its physical window

Frozen source `top_down_proof.tex`, SHA256
491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
Theorem `thm:bounded-drift` (line 387): the perturbation `f` is a Borel field on
`[0,h] × ℝ^d` with `|f| ≤ β`. The physical-time moment estimates are stated for
fields bounded at every real time, so a field bounded only on the window is
extended by zero outside it.

`physCut` performs that extension. The extension is measurable whenever the
field is jointly measurable, is globally bounded by the same `β`, and agrees
with the original field at every time the sampler actually queries inside the
window, so no sampler output changes.
-/

noncomputable section

open MeasureTheory Set

namespace SqrtDiffusion.Simulation.PhysicalTime

open OneCoin (E StepSeed valid)

variable {d : ℕ} {Λ : Type*}

/-- The drift field, cut to zero outside the physical window `[0, h]`. -/
def physCut (d : ℕ) (h : ℝ) (f : Λ → ℝ → E d → E d) (l : Λ) (u : ℝ) (x : E d) : E d :=
  if u ∈ Set.Icc (0 : ℝ) h then f l u x else 0

@[simp] theorem physCut_of_mem {h u : ℝ} (f : Λ → ℝ → E d → E d) (l : Λ) (x : E d)
    (hu : u ∈ Set.Icc (0 : ℝ) h) : physCut d h f l u x = f l u x := by
  simp [physCut, hu]

@[simp] theorem physCut_of_notMem {h u : ℝ} (f : Λ → ℝ → E d → E d) (l : Λ) (x : E d)
    (hu : u ∉ Set.Icc (0 : ℝ) h) : physCut d h f l u x = 0 := by
  simp [physCut, hu]

/-- Joint measurability of the cut field, from joint measurability of the field. -/
theorem measurable_physCut [MeasurableSpace Λ] (d : ℕ) (h : ℝ) {f : Λ → ℝ → E d → E d}
    (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2)) :
    Measurable (fun p : (Λ × ℝ) × E d => physCut d h f p.1.1 p.1.2 p.2) := by
  classical
  have hs : MeasurableSet {p : (Λ × ℝ) × E d | p.1.2 ∈ Set.Icc (0 : ℝ) h} :=
    measurable_fst.snd measurableSet_Icc
  simpa only [physCut] using Measurable.ite hs hf measurable_const

/-- Composite form of the previous lemma along measurable parameter maps. -/
theorem measurable_physCut_comp [MeasurableSpace Λ] {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) (h : ℝ) {f : Λ → ℝ → E d → E d}
    (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
    {l : Ω → Λ} {u : Ω → ℝ} {x : Ω → E d}
    (hl : Measurable l) (hu : Measurable u) (hx : Measurable x) :
    Measurable (fun w => physCut d h f (l w) (u w) (x w)) :=
  (measurable_physCut d h hf).comp ((hl.prodMk hu).prodMk hx)

/-- The window bound becomes a bound at every real time. The window is nonempty,
so no separate nonnegativity hypothesis on `β` is needed. -/
theorem norm_physCut_le {h beta : ℝ} (hh : 0 ≤ h) (f : Λ → ℝ → E d → E d) (l : Λ)
    (hb : ∀ u ∈ Set.Icc (0 : ℝ) h, ∀ x, ‖f l u x‖ ≤ beta) (u : ℝ) (x : E d) :
    ‖physCut d h f l u x‖ ≤ beta := by
  classical
  have hbeta : 0 ≤ beta := le_trans (norm_nonneg _) (hb 0 ⟨le_rfl, hh⟩ 0)
  by_cases hu : u ∈ Set.Icc (0 : ℝ) h
  · simpa only [physCut_of_mem f l x hu] using hb u hu x
  · simpa only [physCut_of_notMem f l x hu, norm_zero] using hbeta

/-- Uniform-in-label version of the global bound. -/
theorem norm_physCut_le_forall {h beta : ℝ} (hh : 0 ≤ h) (f : Λ → ℝ → E d → E d)
    (hb : ∀ l, ∀ u ∈ Set.Icc (0 : ℝ) h, ∀ x, ‖f l u x‖ ≤ beta) :
    ∀ l u x, ‖physCut d h f l u x‖ ≤ beta :=
  fun l => norm_physCut_le hh f l (hb l)

end SqrtDiffusion.Simulation.PhysicalTime

noncomputable section

open MeasureTheory Set

namespace SqrtDiffusion.Simulation.PhysicalTime

open OneCoin (E StepSeed valid)

variable {d : ℕ} {Λ : Type*}

/-- The nested skeleton only reads the drift at times strictly inside the local
horizon, so two drifts agreeing there give the same record. -/
theorem skeleton_congr (d : ℕ) (f g : ℝ → E d → E d) (eta alpha : ℝ)
    (gamma : ℝ → E d) (leaf : E d) (t : ℝ) (qs : List (StepSeed d))
    (hv : valid d t qs) (hfg : ∀ u ∈ Set.Ioo (0 : ℝ) t, ∀ y, f u y = g u y) :
    skeleton d f eta alpha gamma leaf t qs =
      skeleton d g eta alpha gamma leaf t qs := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih =>
      have hlt : t * (1 - (gaussianCoin q.1) ^ 2) < t := hv.2.2.1
      have hinner := ih (t * (1 - (gaussianCoin q.1) ^ 2)) hv.2.2.2
        (fun u hu y => hfg u ⟨hu.1, hu.2.trans hlt⟩ y)
      have hquery := hfg (t * (1 - (gaussianCoin q.1) ^ 2)) ⟨hv.2.1, hlt⟩
      simp only [skeleton, hinner, hquery]

/-- Cutting the field outside the block window does not change the local
skeleton: the block occupies `[a, a + t] ⊆ [0, H]`, and every queried time is
strictly inside it. -/
theorem skeleton_physCut (d : ℕ) (H : ℝ) (f : Λ → ℝ → E d → E d) (l : Λ)
    (eta alpha : ℝ) (gamma : ℝ → E d) (leaf : E d) (a t : ℝ)
    (qs : List (StepSeed d)) (hv : valid d t qs) (ha : 0 ≤ a) (hat : a + t ≤ H) :
    skeleton d (fun u y => physCut d H f l (a + u) y) eta alpha gamma leaf t qs =
      skeleton d (fun u y => f l (a + u) y) eta alpha gamma leaf t qs := by
  refine skeleton_congr d _ _ eta alpha gamma leaf t qs hv ?_
  intro u hu y
  exact physCut_of_mem f l y ⟨by linarith [hu.1], by linarith [hu.2]⟩

end SqrtDiffusion.Simulation.PhysicalTime
