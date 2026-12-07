import SqrtDiffusion.Algorithm.V3GridSchedule
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLParamTableTime

/-! # The time room of the capstones on the v3 grid

`docs/implementation/V3-grid.md`; `docs/implementation/T5-v3-paramtable.md`, Section 2.

Every coarse potential interval `[s, s+h]` of `V3Grid.ofReference S.sched` satisfies the hypotheses of
`KLParamTable.hu_of_manuscript_root`: `h_f ≤ h ≤ h_c`, `s + h ≤ S₀ + h_c` and `S₀ + 4h_c ≤ u_max` for its root
`[S₀, S₀+h_c]` (`V3Grid.root_room`), so the capstones' time room `s + 3h + log b ≤ u_max` holds with
`u_max = -½ log δ`.
-/

noncomputable section
open SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Algorithm.DirectApprox.KLParamTable

namespace SqrtDiffusion.Algorithm
namespace V3GridTime

variable (S : DirApproxSchedData)

theorem uMax_eq : (V3Grid.ofReference S.sched).uMax = -Real.log S.data.delta / 2 := uMax_eq' S

/-- **`hu` for every coarse potential interval of the v3 grid**, with `u_max = -½ log δ`. -/
theorem coarse_hu {q : Σ _ : ℕ, ℕ} (hq : q ∈ (V3Grid.ofReference S.sched).coarse) :
    S.hF < (V3Grid.ofReference S.sched).mesh q.1 ∧ (V3Grid.ofReference S.sched).mesh q.1 ≤ S.hC ∧
      (V3Grid.ofReference S.sched).start q + 3 * (V3Grid.ofReference S.sched).mesh q.1 +
          Real.log (Oracle.queryScale (S.prec ((V3Grid.ofReference S.sched).mesh q.1))) ≤
        -Real.log S.data.delta / 2 := by
  set G := V3Grid.ofReference S.sched with hG
  have hF : S.hF < G.mesh q.1 := G.hF_lt_mesh hq
  have hC : G.mesh q.1 ≤ S.hC := G.mesh_le_hC q.1
  obtain ⟨h1, h2⟩ := G.root_room hq
  refine ⟨hF, hC, ?_⟩
  have := hu_of_manuscript_root S hF.le hC h1 (umax := -Real.log S.data.delta / 2)
    (by rw [← uMax_eq S]; exact h2)
  exact this

/-- The starting time of a coarse potential interval is at most `-½ log δ`
(the hypothesis `s ≤ -½ log δ` of the capstones). -/
theorem coarse_start_le {q : Σ _ : ℕ, ℕ} (hq : q ∈ (V3Grid.ofReference S.sched).coarse) :
    (V3Grid.ofReference S.sched).start q ≤ -Real.log S.data.delta / 2 := by
  rw [← uMax_eq S]; exact ((V3Grid.ofReference S.sched).start_lt_uMax hq).le

end V3GridTime
end SqrtDiffusion.Algorithm
