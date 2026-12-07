import SqrtDiffusion.Predictor.NovemberCausalTapeEvents

/-! The successful-history tests supply the literal paid nodal error bounds
used by the deterministic predictor bootstrap. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.FixedPredictorData
open SqrtDiffusion.Oracle

variable {X : Type*} {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {r : ℕ}
variable (d : FixedPredictorData X (EuclideanSpace ℝ ι) r)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem nodal_error_le_of_tests_pass {N : ℕ} (i : Fin N)
    (h : X × (Fin N → E)) {e σ : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ d.tilt)
    (hgood : tapeNode i h ∉ d.bad prior e (ENNReal.ofReal (σ^2)) i.val) :
    let oracle := finiteNodalValue d.mesh d.time d.tilt (d.cache h.1) d.learned h.2
    let x := position d.mesh (d.initial h.1) (d.cache h.1) oracle (i.val+1)
    ‖oracle (i.val+1) x - Channel.posteriorMean prior (d.level i.val) x‖ ≤ e+σ := by
  let p := tapeNode i h
  let q := d.queryPoint i.val p
  let u := d.queriedLevel i.val
  let g := d.learned u q - Channel.posteriorMean prior u q
  have he : ‖d.localError prior i.val p‖ ≤ e :=
    le_of_not_gt (fun hb => hgood (Or.inl hb))
  have hsq0 : d.scoreLoss prior i.val q ≤ ENNReal.ofReal (σ^2) :=
    le_of_not_gt (fun hb => hgood (Or.inr hb))
  have hsq : ‖g‖^2 ≤ σ^2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg σ)).mp hsq0
  have hs : ‖g‖ ≤ σ := by
    nlinarith [norm_nonneg g, sq_nonneg (‖g‖-σ)]
  have hp := scaled_oracle_error_le ha g
  have hsum := (norm_add_le (d.localError prior i.val p)
       ((nodeQueryScale d.tilt)⁻¹ • g)).trans (add_le_add he (hp.trans hs))
  have horacle (x : E) :
      finiteNodalValue d.mesh d.time d.tilt (d.cache h.1) d.learned h.2 (i.val+1) x =
        (nodeQueryScale d.tilt)⁻¹ • d.learned (d.queriedLevel i.val)
          (nodeQueryPoint (d.elapsed i.val) d.tilt x (d.cache h.1) (h.2 i)) := by
    simp [finiteNodalValue, i.isLt]
    rfl
  dsimp only
  rw [horacle, ← d.queryPoint_eq_actual i h]
  change ‖(nodeQueryScale d.tilt)⁻¹ • d.learned u q -
    Channel.posteriorMean prior (d.level i.val)
      (position d.mesh (d.initial h.1) (d.cache h.1)
        (finiteNodalValue d.mesh d.time d.tilt (d.cache h.1) d.learned h.2) (i.val+1))‖ ≤ _
  rw [← causalTapePosition_eq_actual d.mesh d.time d.tilt d.initial d.cache d.learned i h]
  change ‖(nodeQueryScale d.tilt)⁻¹ • d.learned u q -
    Channel.posteriorMean prior (d.level i.val) (d.pos i.val p.1)‖ ≤ _
  have hsplit :
      (nodeQueryScale d.tilt)⁻¹ • d.learned u q -
        Channel.posteriorMean prior (d.level i.val) (d.pos i.val p.1) =
      d.localError prior i.val p + (nodeQueryScale d.tilt)⁻¹ • g := by
    change _ = ((nodeQueryScale d.tilt)⁻¹ • Channel.posteriorMean prior u q -
      Channel.posteriorMean prior (d.level i.val) (d.pos i.val p.1)) + _
    rw [show g = d.learned u q - Channel.posteriorMean prior u q from rfl, smul_sub]
    abel
  rwa [hsplit]

/-- At the next query every earlier paid error satisfies the deterministic
bootstrap's bound. The cache is separately accurate and there is no
assumption about the unobserved next noise or oracle output. -/
theorem preceding_gate_nodal_bounds {N : ℕ} (i : Fin N)
    (h : X × (Fin i.val → E)) {c e σ : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ d.tilt)
    (hgood : h ∈ tapePreceding (d.cacheStart prior c)
      (fun j : Fin N => d.bad prior e (ENNReal.ofReal (σ^2)) j.val) i) :
    ‖d.cache h.1 - Channel.posteriorMean prior d.time (d.initial h.1)‖ ≤ c ∧
      ∀ k : ℕ, 0 < k → k < i.val+1 →
        let oracle := finiteNodalValue d.mesh d.time d.tilt (d.cache h.1) d.learned h.2
        let x := position d.mesh (d.initial h.1) (d.cache h.1) oracle k
        ‖oracle k x - Channel.posteriorMean prior (d.time + d.mesh.time k) x‖ ≤ e+σ := by
  refine ⟨hgood.1, ?_⟩
  intro k hk0 hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
  have hj : j < i.val := by omega
  have he := Set.mem_iInter.mp hgood.2 ⟨j,hj⟩
  exact d.nodal_error_le_of_tests_pass prior ⟨j,hj⟩ h hσ ha he

end SqrtDiffusion.Predictor.NovemberCausal.FixedPredictorData
