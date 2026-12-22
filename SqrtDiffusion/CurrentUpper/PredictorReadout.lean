import SqrtDiffusion.CurrentUpper.PredictorPrefixCore

/-! Transfer closed-cell prefix bounds to the literal global right-cell
readout. Interior endpoints retain position/true-velocity bounds without
using an unqueried score; residuals stop strictly before that endpoint. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sourceRightGlue_eq_cell_of_mem (clock : ℕ → ℝ) (hclock : StrictMono clock)
    (cell : ℕ → ℝ → E) (initial : E) {N i : ℕ} (hi : i<N) {t : ℝ}
    (ht : t∈Ico (clock i) (clock (i+1))) :
    sourceRightGlue clock cell initial N t=cell i t := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hiN : i=N
    · subst i
      simp only [sourceRightGlue,not_lt.mpr ht.1,ite_false]
    · have hiN : i<N := by omega
      have htn : t<clock N := ht.2.trans_le (hclock.monotone (by omega))
      simp only [sourceRightGlue,htn,ite_true]
      exact ih hiN

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem exists_cell_Ico (clock : ℕ → ℝ) {N : ℕ} {t : ℝ}
    (ht : t∈Ico (clock 0) (clock N)) : ∃ i<N,t∈Ico (clock i) (clock (i+1)) := by
  induction N with
  | zero => exact (ht.2.not_ge ht.1).elim
  | succ N ih =>
    by_cases htn : t<clock N
    · obtain ⟨i,hi,hmem⟩ := ih ⟨ht.1,htn⟩
      exact ⟨i,by omega,hmem⟩
    · exact ⟨N,by omega,not_lt.1 htn,ht.2⟩

/-- The full source position has every prescribed nodal value, including
the terminal node, independently of the velocity's ownership at seams. -/
theorem source_position_at_node {H : ℝ} (hH : 0<H) {m J r : ℕ}
    (hm : 0<m) (hr : 2*r^2 ≤ m) (z cache : E) (oracle : ℕ → E → E)
    {N k : ℕ} (hk : k≤N) :
    let mesh := squareMesh H m J r hm hr
    sourceRightGlue mesh.time (causalPoint mesh (squareWeights H m J r hm hr) z cache oracle) z N (mesh.time k)=
      position mesh z cache oracle k := by
  intro mesh
  have hclock : StrictMono mesh.time := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hH hm J)
  have hzero : mesh.time 0=0 := elapsedTime_zero H m J
  rcases hk.eq_or_lt with he | hk
  · subst k
    rw [sourceRightGlue_position_eq mesh.time hclock _ z (position mesh z cache oracle) rfl
      (fun i => causalPoint_left mesh _ z cache oracle i hzero)
      (fun i => causalPoint_right mesh _ z cache oracle i (ne_of_gt (elapsedTime_lt_succ hH hm J i)))]
    exact glue_right_endpoint mesh.time _ z (position mesh z cache oracle) rfl
      (elapsedTime_lt_succ hH hm J) (fun i => causalPoint_right mesh _ z cache oracle i
        (ne_of_gt (elapsedTime_lt_succ hH hm J i))) N
  · rw [sourceRightGlue_at_node mesh.time hclock _ z hk]
    exact causalPoint_left mesh _ z cache oracle k hzero

/-- The exact strong-prefix readout, including the global right-cell
velocity and the final-cell value at H. -/
theorem source_prefix_readout {H : ℝ} (hH : 0<H) {m J r : ℕ}
    (hm : 0<m) (hr : 2*r^2 ≤ m) (z cache : E) (oracle : ℕ → E → E)
    (exactPoint exactVelocity : ℝ → E) (posterior : ℝ → E → E)
    {ε lev L : ℝ} (hε : 0≤ε) (hεlev : ε≤Real.sqrt lev) (hL : 0≤L) (hshort : L*H≤1)
    (n : ℕ) (hn : n≤(J+1)*m)
    (hnodes : let mesh := squareMesh H m J r hm hr
      ∀ k≤n,‖position mesh z cache oracle k-exactPoint (mesh.time k)‖≤mesh.time k*ε/2)
    (hcells : let mesh := squareMesh H m J r hm hr
      ∀ i<n,∀ t∈Icc (mesh.time i) (mesh.time (i+1)),
        ‖causalPoint mesh (squareWeights H m J r hm hr) z cache oracle i t-exactPoint t‖≤t*ε/2 ∧
        ‖causalVelocity mesh (squareWeights H m J r hm hr) z cache oracle i t-exactVelocity t‖≤ε/2)
    (hnear : ∀ t∈Icc (0:ℝ) H,∀ x,‖x-exactPoint t‖≤H*ε →
      ‖posterior t x-exactVelocity t‖≤L*‖x-exactPoint t‖)
    (hcenter : ∀ t∈Icc (0:ℝ) H,‖exactVelocity t-Real.exp t • cache‖≤Real.sqrt lev+ε) :
    let mesh := squareMesh H m J r hm hr
    let N := (J+1)*m
    let point := sourceRightGlue mesh.time (causalPoint mesh (squareWeights H m J r hm hr) z cache oracle) z N
    let velocity := sourceRightGlue mesh.time (causalVelocity mesh (squareWeights H m J r hm hr) z cache oracle) 0 N
    (∀ t∈Icc (0:ℝ) (mesh.time n),‖point t-exactPoint t‖≤H*ε/2 ∧
      ‖posterior t (point t)-Real.exp t • cache‖≤3*Real.sqrt lev) ∧
    (∀ t∈Ico (0:ℝ) (mesh.time n),‖posterior t (point t)-velocity t‖≤ε) ∧
    (n=N → ‖posterior H (point H)-velocity H‖≤ε) := by
  intro mesh N point velocity
  have hclock : StrictMono mesh.time := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hH hm J)
  have hzero : mesh.time 0=0 := elapsedTime_zero H m J
  have hterminal : mesh.time N=H := elapsedTime_terminal H J hm
  have htimeN : mesh.time n≤H := (hclock.monotone hn).trans_eq hterminal
  have hpoint (t : ℝ) (ht : t∈Icc (0:ℝ) (mesh.time n)) : ‖point t-exactPoint t‖≤t*ε/2 := by
    rcases ht.2.eq_or_lt with he | hlt
    · have hpnode : point (mesh.time n)=position mesh z cache oracle n :=
        source_position_at_node (J:=J) hH hm hr z cache oracle hn
      rw [he,hpnode]
      exact hnodes n le_rfl
    · obtain ⟨i,hi,hmem⟩ := exists_cell_Ico mesh.time ⟨hzero ▸ ht.1,hlt⟩
      dsimp only [point]
      rw [sourceRightGlue_eq_cell_of_mem mesh.time hclock _ z (hi.trans_le hn) hmem]
      exact (hcells i hi t ⟨hmem.1,hmem.2.le⟩).1
  have hpost (t : ℝ) (ht : t∈Icc (0:ℝ) (mesh.time n)) :
      ‖posterior t (point t)-exactVelocity t‖≤ε/2 := by
    have hp := hpoint t ht
    have hrad : ‖point t-exactPoint t‖≤H*ε := hp.trans
      (by nlinarith only [mul_le_mul_of_nonneg_right (ht.2.trans htimeN) hε,mul_nonneg hH.le hε])
    have hb := (hnear t ⟨ht.1,ht.2.trans htimeN⟩ (point t) hrad).trans (mul_le_mul_of_nonneg_left hp hL)
    have hs := mul_le_mul_of_nonneg_right hshort hε
    have htL := mul_le_mul_of_nonneg_left (ht.2.trans htimeN) hL
    nlinarith only [hb,hs,mul_le_mul_of_nonneg_right htL hε]
  refine ⟨?_,?_,?_⟩
  · intro t ht
    refine ⟨(hpoint t ht).trans (by nlinarith only [mul_le_mul_of_nonneg_right (ht.2.trans htimeN) hε]),?_⟩
    have hb := (norm_add_le _ _).trans (add_le_add (hpost t ht) (hcenter t ⟨ht.1,ht.2.trans htimeN⟩))
    rw [sub_add_sub_cancel] at hb
    nlinarith only [hb,hεlev,Real.sqrt_nonneg lev]
  · intro t ht
    obtain ⟨i,hi,hmem⟩ := exists_cell_Ico mesh.time ⟨hzero ▸ ht.1,ht.2⟩
    have hp := hpost t ⟨ht.1,ht.2.le⟩
    dsimp only [velocity]
    rw [sourceRightGlue_eq_cell_of_mem mesh.time hclock _ (0:E) (hi.trans_le hn) hmem]
    have hv := (hcells i hi t ⟨hmem.1,hmem.2.le⟩).2
    have hb := (norm_add_le _ _).trans (add_le_add hp (by simpa only [norm_sub_rev] using hv))
    simpa only [sub_add_sub_cancel,add_halves] using hb
  · intro hnN
    subst n
    have hNpos : 0<N := Nat.mul_pos (Nat.succ_pos _) hm
    let i := N-1
    have he : N=i+1 := by dsimp only [i]; omega
    have hi : i<N := by omega
    have hmem : H∈Icc (mesh.time i) (mesh.time (i+1)) := by
      rw [← he,hterminal]
      exact ⟨(hclock.monotone hi.le).trans_eq hterminal,le_rfl⟩
    have hp := hpost H (by rw [hterminal]; exact ⟨hH.le,le_rfl⟩)
    have hv := (hcells i hi H hmem).2
    have hread : velocity H=causalVelocity mesh (squareWeights H m J r hm hr) z cache oracle i H := by
      change sourceRightGlue mesh.time _ (0:E) N H=_
      rw [he]
      have ht := sourceRightGlue_terminal mesh.time hclock
        (causalVelocity mesh (squareWeights H m J r hm hr) z cache oracle) (0:E) i
      have hlast : mesh.time (i+1)=H := by rw [← he]; exact hterminal
      simpa only [hlast] using ht
    rw [hread]
    have hb := (norm_add_le _ _).trans (add_le_add hp (by simpa only [norm_sub_rev] using hv))
    simpa only [sub_add_sub_cancel,add_halves] using hb

end SqrtDiffusion.CurrentUpper
