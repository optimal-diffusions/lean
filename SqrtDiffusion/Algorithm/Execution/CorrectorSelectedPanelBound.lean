import SqrtDiffusion.Algorithm.Execution.CorrectorStored
import SqrtDiffusion.Legacy.Predictor.Retained.MarkovAE

/-! Actual selected stored corrections and local polynomial derivative control.
The global source norm certificate is AE. No posterior continuity is needed here.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Set MeasureTheory Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2 ≤ J) (s h : ℝ) (m : EuclideanSpace ℝ ι)

/-- The fine stored derivative minus the Euler derivative is literally its interpolant. -/
theorem fineStoredCorrection_eq_interpolant (values : Fin J → EuclideanSpace ℝ ι) :
    (fun u => fineStoredDerivative hJ s h m (some values) u - Real.exp (u-s) • m) =
      lobattoInterpolate hJ s (s+h) values := by
  funext u
  simp [fineStoredDerivative]

/-- On each closed coarse panel the selected correction agrees AE with that
panel's polynomial extension. No equality of the two join values is asserted. -/
theorem coarseStoredCorrection_ae_eq_panel (hh : 0 < h) (values : CoarseArray J ι)
    (i : Fin J) :
    (fun u => coarseStoredDerivative hJ s h m (some values) u - Real.exp (u-s) • m)
      =ᵐ[volume.restrict (directCoarsePanel J s h i)]
    lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) (values i) := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ directCoarseEndpoint J s h i.succ := volume.ae_ne _
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with u hu hnu
  have hi : correctorPanelActive J s h i u := ⟨hu.1, lt_of_le_of_ne hu.2 hnu⟩
  rw [coarseStoredDerivative_active hJ s hh m values hi]
  simp [coarseStoredPanelDerivative]

/-- A node-count form of the AE Markov supplier, stated using the actual derivative. -/
theorem norm_deriv_lobattoInterpolate_le_of_ae_bound {a b M u : ℝ}
    (hab : a < b) (hu : u ∈ Icc a b) (values : Fin J → EuclideanSpace ℝ ι)
    (hpanel : ∀ᵐ x ∂volume.restrict (Icc a b), ‖lobattoInterpolate hJ a b values x‖ ≤ M) :
    ‖deriv (lobattoInterpolate hJ a b values) u‖ ≤
      4 * Real.exp 1 * (J : ℝ) * ((J : ℝ)+1) / (b-a) * M := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  have hN : 0 < N := by omega
  rw [(retained_hasDerivAt_lobattoInterpolate hN a b values u).deriv]
  have hh := norm_retainedLobattoDeriv_le_of_ae_bound hN hab hu values hpanel
  convert hh using 1
  push_cast
  ring

/-- The actual fine correction has the source J²/width bound from the AE certificate. -/
theorem fineStoredCorrection_deriv_bound (hh : 0 < h) {M u : ℝ}
    (hu : u ∈ Icc s (s+h)) (values : Fin J → EuclideanSpace ℝ ι)
    (hOmega : ∀ᵐ x ∂volume.restrict (Icc s (s+h)),
      ‖fineStoredDerivative hJ s h m (some values) x - Real.exp (x-s) • m‖ ≤ M) :
    ‖deriv (fun x => fineStoredDerivative hJ s h m (some values) x - Real.exp (x-s) • m) u‖ ≤
      4 * Real.exp 1 * (J : ℝ) * ((J : ℝ)+1) / h * M := by
  rw [fineStoredCorrection_eq_interpolant hJ s h m values]
  have hpoly : ∀ᵐ x ∂volume.restrict (Icc s (s+h)),
      ‖lobattoInterpolate hJ s (s+h) values x‖ ≤ M := by
    simpa only [fineStoredDerivative, add_sub_cancel_left] using hOmega
  simpa only [add_sub_cancel_left] using
    norm_deriv_lobattoInterpolate_le_of_ae_bound hJ (by linarith : s < s+h) hu values hpoly

/-- The global AE selected-correction bound transfers to every closed panel's
own polynomial extension, including its right endpoint through continuity. -/
theorem coarseStoredPanelCorrection_deriv_bound (hh : 0 < h) {M u : ℝ}
    (values : CoarseArray J ι) (i : Fin J) (hu : u ∈ directCoarsePanel J s h i)
    (hOmega : ∀ᵐ x ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) x - Real.exp (x-s) • m‖ ≤ M) :
    ‖deriv (fun x => coarseStoredPanelDerivative hJ s (h := h) m values i x - Real.exp (x-s) • m) u‖ ≤
      4 * Real.exp 1 * (J : ℝ) * ((J : ℝ)+1) /
        (directCoarseEndpoint J s h i.succ - directCoarseEndpoint J s h i.castSucc) * M := by
  have hlo : s ≤ directCoarseEndpoint J s h i.castSucc := by
    have hb := (directCoarseEndpoint_strictMono J s hh).monotone (Fin.zero_le i.castSucc)
    simp only [directCoarseEndpoint_zero] at hb
    linarith [directCoarseStartup_pos J hh]
  have hhi : directCoarseEndpoint J s h i.succ ≤ s+h := by
    simpa only [directCoarseEndpoint_last] using
      (directCoarseEndpoint_strictMono J s hh).monotone (Fin.le_last i.succ)
  have hsub : directCoarsePanel J s h i ⊆ Icc s (s+h) :=
    fun x hx => ⟨hlo.trans hx.1, hx.2.trans hhi⟩
  have hl := ae_restrict_of_ae_restrict_of_subset hsub hOmega
  have heq := coarseStoredCorrection_ae_eq_panel hJ s h m hh values i
  have hpoly : ∀ᵐ x ∂volume.restrict (directCoarsePanel J s h i),
      ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) (values i) x‖ ≤ M := by
    filter_upwards [hl, heq] with x hx he
    rwa [he] at hx
  have hb := norm_deriv_lobattoInterpolate_le_of_ae_bound hJ
    (sub_pos.mp (directCoarsePanel_width_pos J s hh i)) hu (values i) hpoly
  simpa only [coarseStoredPanelDerivative, add_sub_cancel_left] using hb

end SqrtDiffusion.Algorithm.Execution
