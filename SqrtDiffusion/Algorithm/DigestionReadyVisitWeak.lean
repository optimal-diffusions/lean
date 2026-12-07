import SqrtDiffusion.Algorithm.DigestionActualVisitTV
import SqrtDiffusion.Algorithm.V3GeneralPhysicalTargetLaw
import SqrtDiffusion.Corrector.NovemberPhysicalWeakEndpoint

/-! The clipped E.2 target and the physical weak solution use the same
real computed predictor mean on the entire interval, including endpoints. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November

namespace SqrtDiffusion.Algorithm.Digestion
variable {d r : ℕ} {L : Type} [MeasurableSpace L]
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- A null endpoint of the extended force does not change the primitive.
The globally clamped mean used by the executable is already the genuine
global primitive of the compactly supported derivative. -/
theorem clampedGuide_eq_globalPrimitive
    (m : NodalMesh r) (w : CellWeights m) (z cache : V) (oracle : ℕ → V → V)
    (hzero : m.time 0 = 0) (hstep : ∀ i, m.time i < m.time (i+1))
    (hw : ∀ j, Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    {η h : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hh : 0 ≤ h) (hhN : h ≤ m.time N) :
    ∀ t : ℝ,
      computedGuideMean m w z cache oracle N η (projIcc 0 h hh t) =
        extendedGuidePrimitive z
          (extendedGuideDerivative η h (computedGuideMean m w z cache oracle N η)
            (computedGuideForce m w z cache oracle N η)) t := by
  let M := computedGuideMean m w z cache oracle N η
  let F := computedGuideForce m w z cache oracle N η
  let D := extendedGuideDerivative η h M F
  let G := extendedGuidePrimitive z D
  obtain ⟨hDi,_,_,_,hG⟩ := computedGuide_globalPrimitive m w z cache oracle
    hzero hstep hw hN hη hη1 hh hhN
  change ∀ t ∈ Icc (0:ℝ) h, G t = M t ∧ D t = F t-η • G t at hG
  intro t
  change M (projIcc 0 h hh t) = G t
  by_cases ht : t ∈ Icc (0:ℝ) h
  · rw [projIcc_of_mem hh ht]
    exact (hG t ht).1.symm
  · by_cases hleft : t ≤ 0
    · rw [projIcc_of_le_left hh hleft, ← (hG 0 ⟨le_rfl,hh⟩).1]
      have hz : (∫ u in t..0,D u) = 0 := by
        apply intervalIntegral.integral_zero_ae
        have he : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff]
        filter_upwards [he] with u hu
        intro hmem
        rw [uIoc_of_le hleft] at hmem
        exact Set.indicator_of_notMem (s := Icc (0:ℝ) h)
          (fun hp => hu (le_antisymm hmem.2 hp.1)) _
      change z + (∫ u in 0..0,D u) = z + (∫ u in 0..t,D u)
      rw [intervalIntegral.integral_same, intervalIntegral.integral_symm (a := t) (b := 0), hz, neg_zero]
    · have hright : h ≤ t := by
        by_contra! hr
        exact ht ⟨(lt_of_not_ge hleft).le,hr.le⟩
      rw [projIcc_of_right_le hh hright, ← (hG h ⟨hh,le_rfl⟩).1]
      have hz : (∫ u in h..t,D u) = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards with u hmem
        rw [uIoc_of_le hright] at hmem
        exact Set.indicator_of_notMem (s := Icc (0:ℝ) h)
          (fun hp => (not_lt_of_ge hp.2) hmem.1) _
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hDi.intervalIntegrable (a := 0) (b := h)) (hDi.intervalIntegrable (a := h) (b := t))
      rw [hz,add_zero] at ha
      exact congrArg (fun y : V => z+y) ha

/-- The original selected row, with the observed label frozen without
changing any input or any score instruction. -/
def ReadyVisit.freeze (x : ReadyVisit d r L) (l : L) : ReadyVisit d r Unit where
  mesh := x.mesh
  weights := x.weights
  cells := x.cells
  z := fun _ => x.z l
  cache := fun _ => x.cache l
  s := fun _ => x.s l
  precision := fun _ => x.precision l
  noise := fun _ => x.noise l
  mz := measurable_const
  mc := measurable_const
  ms := measurable_const
  ma := measurable_const
  mnoise := fun _ => measurable_const
  mweight := x.mweight

theorem ReadyVisit.paidReadout_freeze (x : ReadyVisit d r L) (l : L) (n : ℕ)
    (score : ℝ → V → V) (η R h : ℝ) (hh : 0 ≤ h)
    (w : SqrtDiffusion.Simulation.OneCoin.Seed d n) :
    (x.freeze l).paidReadout n score η R h hh ((),w) =
    x.paidReadout n score η R h hh (l,w) := rfl

theorem weakAdditiveSolution_congr_window {d₀ : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {h η : ℝ} {hh : 0 ≤ h}
    {x : EuclideanSpace ℝ (Fin d₀)}
    {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
    {μ : Measure Ω} {B state : Ω → VectorPath 0 h (Fin d₀)}
    {f g : ℝ → EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₀)}
    (hw : IsWeakAdditiveSolution hh η x f F μ B state)
    (he : ∀ u ∈ Icc 0 h, ∀ y, f u y = g u y) :
    IsWeakAdditiveSolution hh η x g F μ B state := by
  refine ⟨hw.brownian,hw.measurable,hw.adapted,?_,?_⟩
  · refine hw.drift_integrable.mono (fun ω hω => ?_)
    have hEq : (fun u => f u (forcingExtension hh (state ω) u)) =ᵐ[volume.restrict (uIoc 0 h)]
        (fun u => g u (forcingExtension hh (state ω) u)) := by
      refine ae_restrict_of_forall_mem measurableSet_uIoc (fun u hu => ?_)
      have hmem : u ∈ Ioc (0:ℝ) h := by simpa only [uIoc_of_le hh] using hu
      exact he u ⟨hmem.1.le,hmem.2⟩ _
    exact hω.congr_ae hEq
  · refine hw.equation.mono (fun ω hω => ?_)
    intro t
    rw [hω t]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    exact he u ⟨hu.1,hu.2.trans t.property.2⟩ _


end SqrtDiffusion.Algorithm.Digestion
