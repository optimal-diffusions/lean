import SqrtDiffusion.Predictor.NovemberCausalPrefixPhysical
import Mathlib.Tactic.Linarith

/-! Compose the square stencil error and physical prefix theorem. The
history, query order, clock and trajectory are actual constructions; the
regularity and nodal residual inequalities remain explicit assumptions. -/

open MeasureTheory Set
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem causal_stability
    {H : ℝ} (hH : 0 < H) {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache trueCache : E) (oracle : ℕ → E → E)
    (exactPoint exactVelocity centered : ℝ → E)
    (N : ℕ) (hN : N ≤ (J+1)*m) {t L A ν ε cacheBudget err : ℝ}
    (ht0 : 0 ≤ t) (htN : t ≤ elapsedTime H m J N)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hν : 0 ≤ ν) (hε : 0 ≤ ε)
    (hCachePos : 0 ≤ cacheBudget) (hshort : 21*L*H ≤ 1/2)
    (hExact : ∀ x ∈ Icc 0 t, IntervalIntegrable exactVelocity volume 0 x ∧
      (∫ u in 0..x, exactVelocity u) = exactPoint x-z)
    (hCenter : ∀ u, exactVelocity u = Real.exp u • trueCache + centered u)
    (hCache : ∀ u ∈ Icc 0 H, ‖Real.exp u • (cache-trueCache)‖ ≤ cacheBudget)
    (hStartup : ∀ u ∈ Ioc 0 (elapsedTime H m J m),
      ‖Real.exp u • cache-exactVelocity u‖ ≤ A)
    (hErr : let M := squareMesh H m J r hm hr
      let W := squareWeights H m J r hm hr
      IsLUB ((fun x => ‖glue M.time (causalPoint M W z cache oracle) z N x-exactPoint x‖)
        '' Icc 0 t) err)
    (hDatum : let M := squareMesh H m J r hm hr
      ∀ i < N, m ≤ i → ∀ j, ‖datum M cache oracle (history M z cache oracle i) (M.stencil i j) -
        centered (M.time (M.stencil i j))‖ ≤ L*err+ν)
    (hFit : ∀ i < N, m ≤ i →
      ∃ c : Fin (r+1) → E, ∀ θ ∈ Icc (-((r : ℝ)^2)) 1,
        ‖centered (elapsedTime H m J i +
          (elapsedTime H m J (i+1)-elapsedTime H m J i)*θ) -
        SqrtDiffusion.Predictor.vectorPolynomialEval c θ‖ ≤ ε) :
    err ≤ 42*(min t (elapsedTime H m J m)*A+t*(ν+ε+cacheBudget)) := by
  let M := squareMesh H m J r hm hr
  let W := squareWeights H m J r hm hr
  have hzero : M.time 0 = 0 := elapsedTime_zero H m J
  have hs (i : ℕ) : M.time i < M.time (i+1) := elapsedTime_lt_succ hH hm J i
  have hmono := (strictMono_nat_of_lt_succ hs).monotone
  have htH : t ≤ H := htN.trans ((hmono hN).trans_eq (elapsedTime_terminal H J hm))
  have hErr0 : 0 ≤ err :=
    (norm_nonneg _).trans (hErr.1 ⟨0, ⟨le_rfl, ht0⟩, rfl⟩)
  have hData0 : 0 ≤ L*err+ν := add_nonneg (mul_nonneg hL hErr0) hν
  have hStart : ∀ i < N, i < m → ∀ u ∈ Ioc (M.time i) (M.time (i+1)),
      ‖causalVelocity M W z cache oracle i u-exactVelocity u‖ ≤ 21*A := by
    intro i _ hi u hu
    have hu0 : 0 < u := (hzero ▸ hmono (Nat.zero_le i)).trans_lt hu.1
    have hinit : i < M.startup := hi
    simp only [causalVelocity, hinit, ite_true]
    have hb := hStartup u ⟨hu0, hu.2.trans (hmono (by omega))⟩
    linarith
  have hLater : ∀ i < N, m ≤ i → ∀ u ∈ Ioc (M.time i) (M.time (i+1)),
      ‖causalVelocity M W z cache oracle i u-exactVelocity u‖ ≤
        21*L*err+21*(ν+ε+cacheBudget) := by
    intro i hi hmi u hu
    obtain ⟨c, hc⟩ := hFit i hi hmi
    have hd : 0 < M.time (i+1)-M.time i := sub_pos.mpr (hs i)
    have hθ0 : 0 ≤ (u-M.time i)/(M.time (i+1)-M.time i) :=
      div_nonneg (sub_nonneg.mpr hu.1.le) hd.le
    have hθ1 : (u-M.time i)/(M.time (i+1)-M.time i) ≤ 1 := by
      apply (div_le_iff₀ hd).mpr
      simpa using sub_le_sub_right hu.2 (M.time i)
    have hl := square_cell_velocity_error H hm hr z cache oracle centered hmi hData0
      (ne_of_gt (hs i)) hθ0 hθ1 c hc (hDatum i hi hmi)
    have hu0 : 0 ≤ u := (hzero ▸ hmono (Nat.zero_le i)).trans hu.1.le
    have huH : u ≤ H := (hu.2.trans (hmono (Nat.succ_le_of_lt hi))).trans
      ((hmono hN).trans_eq (elapsedTime_terminal H J hm))
    have hsplit :
        causalVelocity M W z cache oracle i u-exactVelocity u =
          (cellVelocity M W cache oracle z i u-(Real.exp u • cache+centered u)) +
            Real.exp u • (cache-trueCache) := by
      have hnot : ¬i < M.startup := not_lt.mpr hmi
      rw [hCenter u, causalVelocity, ite_eq_right hnot, smul_sub]
      abel
    rw [hsplit]
    have hb := (norm_add_le
      (cellVelocity M W cache oracle z i u-(Real.exp u • cache+centered u))
      (Real.exp u • (cache-trueCache))).trans (add_le_add hl (hCache u ⟨hu0,huH⟩))
    nlinarith
  simpa only [show (2:ℝ)*21 = 42 by norm_num] using
    physical_prefix_stability_from_cells hH hm hr z cache oracle exactPoint exactVelocity N
      ht0 htN htH hL (by norm_num) hA (by positivity) hshort hExact hErr hStart hLater

end SqrtDiffusion.Predictor.NovemberCausal
