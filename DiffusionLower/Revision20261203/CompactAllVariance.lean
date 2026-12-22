import DiffusionLower.Revision20261203.CompactHeatLaws
import DiffusionLower.Revision20261203.CompactScoreLipschitz
import DiffusionLower.Revision20261203.CompactParameters

/-! The quantitative positive-time hypotheses for the actual heat laws:
a single base score and both spatial Lipschitz constants, at every t ≥ δ. -/

open MeasureTheory Real

namespace DiffusionLower.Revision20261203

theorem compact_all_variance_score_and_lipschitz {d δ k β h : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 512 ≤ k) (hβ0 : 0 < β) (hβLower : exp (-k/8) ≤ β)
    (hβUpper : β ≤ exp (-64)) (hh : 0 ≤ h) :
    let r := 4*sqrt (log (1/β))
    let R := min (exp (k/4)) (sqrt (d/(δ*β)))
    let b := β/log (R/r)
    let P := compactPrior r R b (1-β) 1
    let Q := compactPrior r R b ((1-β)/(1+h*β)) ((1+h)/(1+h*β))
    let ψ := fun μ t x => deriv (fun y => log (compactHeatDensity μ δ t y)) x
    ∀ t ≥ δ,
      (let F := fun x => t*compactHeatDensity Q δ t x*(ψ Q t x-ψ P t x)^2
       Integrable F ∧ (∫ x, F x) ≤ h^2*b) ∧
      LipschitzWith (toNNReal (19*k/t)) (ψ P t) ∧
      LipschitzWith (toNNReal (19*k/t)) (ψ Q t) := by
  let r := 4*sqrt (log (1/β))
  let R := min (exp (k/4)) (sqrt (d/(δ*β)))
  let b := β/log (R/r)
  have hβ1 : β < 1 := hβUpper.trans_lt (exp_lt_one_iff.2 (by norm_num))
  obtain ⟨hr1, hrR, _, _, _, _, hb, _, _⟩ :=
    compact_parameters_calibrated hd hδ hδ1 hβ0 hβLower hβUpper
  have hb0 := (exp_pos _).le.trans hb
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  intro r' R' b' P Q ψ t htδ
  have ht : 0 < t := hδ.trans_le htδ
  let c := sqrt (δ/t)
  obtain ⟨ha, hab, hc, hEq⟩ := compact_interval_rescaled hr0 hrR.le hδ htδ
  have hβLog : log (1/β) ≤ k/8 := by
    rw [one_div, log_inv]
    have hu := log_le_log (exp_pos _) hβLower
    rw [log_exp] at hu
    linarith
  have hβLog0 : 0 ≤ log (1/β) :=
    log_nonneg ((le_div_iff₀ hβ0).2 (by simpa using hβ1.le))
  have hrSq : r^2 ≤ 2*k := by
    unfold r
    rw [mul_pow, sq_sqrt hβLog0]
    linarith
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have haSq : (c*r)^2 ≤ 2*k :=
    ((sq_le_sq₀ (mul_nonneg hc0 hr0.le) hr0.le).2
      (by simpa using mul_le_mul_of_nonneg_right hc hr0.le)).trans hrSq
  have hSpan : log ((c*R)/(c*r)) ≤ k/4 := by
    rw [hEq]
    calc
      _ ≤ log (exp (k/4)) := log_le_log (div_pos (hr0.trans hrR) hr0) (by
        apply (div_le_iff₀ hr0).2
        have hR : R ≤ exp (k/4) := min_le_left _ _
        have hrr : exp (k/4)*1 ≤ exp (k/4)*r :=
          mul_le_mul_of_nonneg_left hr1 (exp_pos (k/4)).le
        rw [mul_one] at hrr
        exact hR.trans hrr)
      _ = _ := log_exp _
  have hdens (x : ℝ) := compact_heat_density_eq hr0 hrR.le hb0 hβ0.le hβ1 hh hδ ht x
  have hP : compactHeatDensity P δ t =
      compactDilateDensity (compactBase (c*r) (c*R) b β) (sqrt t) :=
    funext fun x => (hdens x).1
  have hQ : compactHeatDensity Q δ t =
      compactDilateDensity (compactChanged (c*r) (c*R) b β h) (sqrt t) :=
    funext fun x => (hdens x).2
  simp only [ψ, hP, hQ]
  exact ⟨compact_physical_integrated_score ha hab hb0 hβ0.le hβ1 hh ht,
    compact_pair_physical_score_lipschitz ha hab hβ0.le hβ1 hh ht hk hb haSq hSpan⟩

end DiffusionLower.Revision20261203
