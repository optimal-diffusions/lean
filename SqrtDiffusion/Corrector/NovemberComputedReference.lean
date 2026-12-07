import SqrtDiffusion.Corrector.NovemberComputedGuide
import SqrtDiffusion.Corrector.NovemberAffineReference

/-! The actual Gaussian reference for the glued and time-warped causal guide. -/

open Set MeasureTheory
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
noncomputable section
namespace SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {r : ℕ} {h η : ℝ}

set_option maxHeartbeats 1600000 in
theorem computedGuide_continuousOn
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E)
    (hzero : m.time 0 = 0) (hstep : ∀ i, m.time i < m.time (i+1))
    (hweight : ∀ j, Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hh : 0 ≤ h) (hhN : h ≤ m.time N) :
    ContinuousOn (computedGuideMean m w z cache oracle N η) (Icc 0 h) := by
  let M := computedGuideMean m w z cache oracle N η
  let d := fun u => computedGuideForce m w z cache oracle N η u - η • M u
  have hI : IntervalIntegrable d volume 0 h :=
    (computedGuide_fundamental m w z cache oracle hzero hstep hweight hN hη hη1
      hh le_rfl hhN).1
  have hc : ContinuousOn (fun x => ∫ u in 0..x, d u) (Icc 0 h) := by
    rw [← uIcc_of_le hh]
    exact intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
  apply (continuousOn_const.add hc).congr
  intro x hx
  change M x = z + ∫ u in 0..x, d u
  rw [(computedGuide_fundamental m w z cache oracle hzero hstep hweight hN hη hη1
    hx.1 hx.2 hhN).2]
  abel

def computedGuidePath
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E)
    (hzero : m.time 0 = 0) (hstep : ∀ i, m.time i < m.time (i+1))
    (hweight : ∀ j, Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hh : 0 ≤ h) (hhN : h ≤ m.time N) : VectorPath 0 h ι :=
  ⟨fun t => computedGuideMean m w z cache oracle N η t.val,
    continuousOn_iff_continuous_domRestrict.mp
      (computedGuide_continuousOn m w z cache oracle hzero hstep hweight hN hη hη1 hh hhN)⟩

set_option maxHeartbeats 1600000 in
theorem computedGuideReference_weak
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E)
    (hzero : m.time 0 = 0) (hstep : ∀ i, m.time i < m.time (i+1))
    (hweight : ∀ j, Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hh : 0 ≤ h) (hhN : h ≤ m.time N) :
    let mean := computedGuidePath m w z cache oracle hzero hstep hweight hN hη hη1 hh hhN
    IsWeakAdditiveSolution hh η z
      (fun u y => computedGuideForce m w z cache oracle N η u-η • y)
      (brownianHistoryFiltration hh) ((Measure.dirac ()).prod (vectorPathLaw hh ι))
      Prod.snd (affineReference hh hη mean) := by
  let mean := computedGuidePath m w z cache oracle hzero hstep hweight hN hη hη1 hh hhN
  let f := computedGuideForce m w z cache oracle N η
  let d := fun u => f u-η • computedGuideMean m w z cache oracle N η u
  let dd := fun u => f u-η • forcingExtension hh mean u
  have hEq (t : Icc 0 h) : EqOn d dd (uIoc 0 t.val) := by
    intro u hu
    rw [uIoc_of_le t.property.1] at hu
    have hu' : u ∈ Icc 0 h := ⟨hu.1.le,hu.2.trans t.property.2⟩
    dsimp [d,dd]
    rw [forcingExtension_of_mem hh mean hu']
    rfl
  have hFund (t : Icc 0 h) := computedGuide_fundamental m w z cache oracle
    hzero hstep hweight hN hη hη1 t.property.1 t.property.2 hhN
  apply affineReference_weak hh hη z mean f
  · exact (intervalIntegrable_congr (hEq ⟨h,hh,le_rfl⟩)).mp (hFund ⟨h,hh,le_rfl⟩).1
  · intro t
    change computedGuideMean m w z cache oracle N η t.val = z + ∫ u in 0..t.val, dd u
    rw [← intervalIntegral.integral_congr_ae (.of_forall (hEq t)),(hFund t).2]
    abel

end SqrtDiffusion.Corrector.November
