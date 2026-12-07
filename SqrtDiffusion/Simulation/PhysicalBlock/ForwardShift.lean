import SqrtDiffusion.Simulation.PhysicalTimeRenyi
import SqrtDiffusion.Simulation.PhysicalBlock.BlockGuide
import SqrtDiffusion.Simulation.PhysicalBlock.PhysCut

/-! Exact physical time-shift/recentering and sampler locality.
These identities preserve the actual guarded execution, including invalid seeds. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin (E Seed valid)

theorem referenceMean_blockGuide (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d)
    (a : ℝ) (x : E d) (s t : ℝ) (z : E d) :
    referenceMean d alpha (blockGuide d alpha gamma a x) s t z =
      referenceMean d alpha gamma (a+s) (a+t) z := by
  have he : damping alpha (t-s) * Real.exp (-alpha*s) = Real.exp (-alpha*t) := by
    rw [damping,← Real.exp_add]
    congr 1
    ring
  simp only [referenceMean,blockGuide,show a+t-(a+s)=t-s by ring,
    sub_add_eq_sub_sub,smul_sub,smul_smul,he]
  abel

theorem referenceDensity_blockGuide (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (a : ℝ) (x : E d) (s t : ℝ) (z y : E d) :
    referenceDensity d eta alpha (blockGuide d alpha gamma a x) s t z y =
      referenceDensity d eta alpha gamma (a+s) (a+t) z y := by
  simp only [referenceDensity,referenceMean_blockGuide,show a+t-(a+s)=t-s by ring]

theorem referenceForwardFactor_blockGuide (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (a : ℝ) (x : E d) (s t : ℝ) (v z y : E d) :
    referenceForwardFactor d eta alpha (blockGuide d alpha gamma a x) s t v z y =
      referenceForwardFactor d eta alpha gamma (a+s) (a+t) v z y := by
  simp only [referenceForwardFactor,referenceMean_blockGuide,referenceDensity_blockGuide,
    show a+t-(a+s)=t-s by ring]

/-- Translation of the open time integral, valid also for nonintegrable functions
under the same total Bochner integral convention on both sides. -/
theorem integral_Ioo_add (a s t : ℝ) (F : ℝ → ℝ) :
    (∫ u in Ioo s t, F (a+u)) = ∫ u in Ioo (a+s) (a+t), F u := by
  rw [← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioo]
  have he (u : ℝ) : (Ioo s t).indicator (fun v => F (a+v)) u =
      (Ioo (a+s) (a+t)).indicator F (a+u) := by
    have hm : a+u ∈ Ioo (a+s) (a+t) ↔ u ∈ Ioo s t := by
      simp only [mem_Ioo,add_lt_add_iff_left]
    by_cases hu : u ∈ Ioo s t <;> simp [hu,hm]
  simp_rw [he]
  exact integral_add_left_eq_self _ a

theorem physicalForwardOperator_blockGuide (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → E d) (f : ℝ → E d → E d) (r : ℝ → E d → ℝ)
    (a : ℝ) (x : E d) (s t : ℝ) (y : E d) :
    physicalForwardOperator d eta alpha (blockGuide d alpha gamma a x)
      (fun u z => f (a+u) z) (fun u z => r (a+u) z) s t y =
      physicalForwardOperator d eta alpha gamma f r (a+s) (a+t) y := by
  simp only [physicalForwardOperator,referenceForwardFactor_blockGuide]
  exact integral_Ioo_add a s t (fun u => ∫ z, r u z * referenceForwardFactor d eta alpha gamma u (a+t) (f u z) z y)

/-- Open-window equality is enough to preserve the complete guarded record,
not only a formal unguarded proposal. -/
theorem execute_congr (d m : ℕ) (f g : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hfg : ∀ u ∈ Ioo (0:ℝ) t, ∀ y, f u y = g u y)
    (q : Seed d m) : execute d m f eta alpha t gamma q = execute d m g eta alpha t gamma q := by
  classical
  unfold execute localStep
  by_cases hv : valid d t (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1
  · simp only [ite_eq_left hv,skeleton_congr d f g eta alpha gamma q.2.1 t _ hv.1 hfg]
  · simp only [ite_eq_right hv]

theorem outputLaw_congr (d m : ℕ) (f g : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hfg : ∀ u ∈ Ioo (0:ℝ) t, ∀ y, f u y = g u y) :
    outputLaw d m f eta alpha t gamma = outputLaw d m g eta alpha t gamma := by
  unfold outputLaw
  congr 1
  funext q
  rw [execute_congr d m f g eta alpha t gamma hfg]

theorem physicalForwardOperator_congr (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (f g : ℝ → E d → E d) (r : ℝ → E d → ℝ) (s t : ℝ) (y : E d)
    (hfg : ∀ u ∈ Ioo s t, ∀ z, f u z = g u z) :
    physicalForwardOperator d eta alpha gamma f r s t y =
      physicalForwardOperator d eta alpha gamma g r s t y := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by dsimp only; rw [hfg u hu z]

end SqrtDiffusion.Simulation.PhysicalTime
