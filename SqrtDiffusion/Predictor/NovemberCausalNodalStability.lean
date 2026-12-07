import SqrtDiffusion.Predictor.NovemberCausalDeterministicStability

/-! Specialize stability to residual bounds at the actual stored query
points. The posterior-localization and score perturbation estimates belong
to the stochastic implementation layer, not to the deterministic theorem. -/

open MeasureTheory Set
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem causal_node_error
    {r : ℕ} (M : NodalMesh r) (W : CellWeights M)
    (z cache : E) (oracle : ℕ → E → E) (N : ℕ) {k : ℕ} (hk : 0 < k)
    (hkN : k ≤ N)
    (hs : ∀ i, M.time i < M.time (i+1)) :
    glue M.time (causalPoint M W z cache oracle) z N (M.time k) =
      position M z cache oracle k := by
  have hmono := (strictMono_nat_of_lt_succ hs).monotone
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hmem : M.time (j+1) ∈ Ioc (M.time j) (M.time (j+1)) := ⟨hs j, le_rfl⟩
  rw [glue_eq_cell_of_mem M.time (causalPoint M W z cache oracle) z hmono (by omega) hmem]
  exact causalPoint_right M W z cache oracle j (ne_of_gt (hs j))

/-- Left-to-right implementation stability for the evaluated prefix, given
the computed-node oracle errors and a posterior Lipschitz estimate on the
actual exact/computed pair. The position bound holds throughout the prefix
and in particular at its next query, not only at its final endpoint. -/
theorem causal_prefix_of_nodal_errors
    {H : ℝ} (hH : 0 < H) {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache trueCache : E) (oracle : ℕ → E → E)
    (exactPoint exactVelocity centered : ℝ → E) (posterior : ℝ → E → E)
    (N : ℕ) (hN : N ≤ (J+1)*m) {L A v ε D : ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (hD : 0 ≤ D) (hshort : 21*L*H ≤ 1/2)
    (hExact : ∀ x ∈ Icc 0 (elapsedTime H m J N),
      IntervalIntegrable exactVelocity volume 0 x ∧
      (∫ u in 0..x, exactVelocity u) = exactPoint x-z)
    (hCenter : ∀ u, exactVelocity u = Real.exp u • trueCache + centered u)
    (hCenter0 : centered 0 = 0)
    (hCache : ∀ u ∈ Icc 0 H, ‖Real.exp u • (cache-trueCache)‖ ≤ D)
    (hStartup : ∀ u ∈ Ioc 0 (elapsedTime H m J m),
      ‖Real.exp u • cache-exactVelocity u‖ ≤ A)
    (hOracle : let M := squareMesh H m J r hm hr
      ∀ k, 0 < k → k < N →
        let x := position M z cache oracle k
        ‖oracle k x-posterior (M.time k) x‖ ≤ v)
    (hPosterior : let M := squareMesh H m J r hm hr
      ∀ k, 0 < k → k < N →
        let x := position M z cache oracle k
        ‖posterior (M.time k) x-exactVelocity (M.time k)‖ ≤
          L*‖x-exactPoint (M.time k)‖)
    (hFit : ∀ i < N, m ≤ i →
      ∃ c : Fin (r+1) → E, ∀ θ ∈ Icc (-((r : ℝ)^2)) 1,
        ‖centered (elapsedTime H m J i +
          (elapsedTime H m J (i+1)-elapsedTime H m J i)*θ) -
        SqrtDiffusion.Predictor.vectorPolynomialEval c θ‖ ≤ ε) :
    let M := squareMesh H m J r hm hr
    let W := squareWeights H m J r hm hr
    ∀ u ∈ Icc 0 (M.time N),
      ‖glue M.time (causalPoint M W z cache oracle) z N u-exactPoint u‖ ≤
        42*(min (M.time N) (M.time m)*A+(M.time N)*(v+D+ε+D)) := by
  let M := squareMesh H m J r hm hr
  let W := squareWeights H m J r hm hr
  let t := M.time N
  let p := glue M.time (causalPoint M W z cache oracle) z N
  let errors := ((fun x => ‖p x-exactPoint x‖) '' Icc 0 t)
  let err := sSup errors
  have h0 : M.time 0 = 0 := elapsedTime_zero H m J
  have hs := elapsedTime_lt_succ hH hm J
  have hmono : Monotone M.time := (strictMono_nat_of_lt_succ hs).monotone
  have ht0 : 0 ≤ t := h0 ▸ hmono (Nat.zero_le N)
  have htH : t ≤ H := (hmono hN).trans_eq (elapsedTime_terminal H J hm)
  have hErr : IsLUB errors err :=
    physical_prefix_error_isLUB hH hm hr z cache oracle exactPoint exactVelocity N ht0 le_rfl hExact
  have hErr0 : 0 ≤ err := (norm_nonneg _).trans (hErr.1 ⟨0, ⟨le_rfl,ht0⟩, rfl⟩)
  have hDatum : ∀ i < N, m ≤ i → ∀ j,
      ‖datum M cache oracle (history M z cache oracle i) (M.stencil i j) -
        centered (M.time (M.stencil i j))‖ ≤ L*err+(v+D) := by
    intro i hi _ j
    let k := M.stencil i j
    have hki : k ≤ i := M.prior i j
    have hkN := hki.trans_lt hi
    change ‖datum M cache oracle (history M z cache oracle i) k-centered (M.time k)‖ ≤ _
    by_cases hk : k = 0
    · rw [hk, datum, ite_eq_left rfl, h0, hCenter0, sub_zero, norm_zero]
      positivity
    · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
      let x := position M z cache oracle k
      let u := M.time k
      have hu : u ∈ Icc 0 t := ⟨h0 ▸ hmono (Nat.zero_le k),hmono hkN.le⟩
      have hx : x = p u := (causal_node_error M W z cache oracle N hk0 hkN.le hs).symm
      have hxe : ‖x-exactPoint u‖ ≤ err := hx ▸ hErr.1 ⟨u,hu,rfl⟩
      have hvO : ‖oracle k x-posterior u x‖ ≤ v := hOracle k hk0 hkN
      have hP : ‖posterior u x-exactVelocity u‖ ≤ L*err :=
        (hPosterior k hk0 hkN).trans (mul_le_mul_of_nonneg_left hxe hL)
      have hK := hCache u ⟨hu.1,hu.2.trans htH⟩
      have he : datum M cache oracle (history M z cache oracle i) k-centered u =
          (oracle k x-posterior u x)+(posterior u x-exactVelocity u) -
            Real.exp u • (cache-trueCache) := by
        rw [datum, ite_eq_right hk, history_eq_position M z cache oracle hki, hCenter, smul_sub]
        dsimp [x,u]
        abel
      have hmul := (norm_add_le (oracle k x-posterior u x)
        (posterior u x-exactVelocity u)).trans (add_le_add hvO hP)
      rw [show M.time k = u from rfl, he]
      have hsum := (norm_sub_le _ (Real.exp u • (cache-trueCache))).trans (add_le_add hmul hK)
      linarith
  change ∀ u ∈ Icc 0 t, ‖p u-exactPoint u‖ ≤ 42*(min t (M.time m)*A+t*(v+D+ε+D))
  intro u hu
  exact (hErr.1 ⟨u,hu,rfl⟩).trans
    (causal_stability hH hm hr z cache trueCache oracle exactPoint exactVelocity centered N hN
      ht0 le_rfl hL hA (add_nonneg hv hD) hε hD hshort hExact hCenter hCache hStartup hErr hDatum hFit)

end SqrtDiffusion.Predictor.NovemberCausal
