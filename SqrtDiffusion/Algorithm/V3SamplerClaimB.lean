import SqrtDiffusion.Algorithm.V3SamplerCert
import SqrtDiffusion.Algorithm.V3SamplerRun
import SqrtDiffusion.Algorithm.V3SamplerInv

/-! # Claim B along the recorded run

`docs/implementation/V3-sampler.md`.  On a chain, a corrector record that is not flagged is certified (`CertRec`): the preceding
predictor round executed the interval, accepted, and its exception bit is false, so Claim B (`coarseCert_of_not_ex`,
`boundaryCert_of_not_ex`) applies.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison

variable {S : DirApproxSchedData} (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)

theorem certRec_of_ready {εsc : ℝ} (L : ApproxLayer S prior score (Gr S).uMax εsc) (a : Rec S) (sd' : Seeds S)
    (h2 : (readyG S prior score N (readyKey S a) (a.z, sd')).phase = 2)
    (he : (readyG S prior score N (readyKey S a) (a.z, sd')).exc = false) :
    CertRec prior score (readyG S prior score N (readyKey S a) (a.z, sd')) := by
  have hv : Item.valid S a.cur := by
    by_contra hv
    simp [Rec.mk, Rec.phase, readyG, readyKey, hv] at h2
  have hB : ¬ OutOfBudget S N a.Q := by
    intro hB
    simp [Rec.mk, Rec.phase, readyG, readyKey, hv, hB] at h2
  by_cases h3 : a.cur.1 = 1
  · have hbd : a.cur.2.1 < (Gr S).boundaryCount := by
      rcases hv with h | h
      · exact absurd h.1 (by omega)
      · exact h.2.1
    have e : readyG S prior score N (readyKey S a) (a.z, sd') = Rec.mk 2 a.cur a.z (a.Q + 1) a.halt
        (a.exc || decide (a.z ∈ bndEx S prior score a.cur.2.1)) a.dflt sd' := by
      simp [Rec.mk, readyG, readyKey, hv, hB, h3]
      rfl
    rw [e] at he ⊢
    have hz : a.z ∉ bndEx S prior score a.cur.2.1 := by
      intro hz
      simp [hz] at he
    exact ⟨rfl, hv, fun h0 => absurd h3 (by simpa using h0 ▸ h3 |> fun _ => by omega),
      fun _ => boundaryCert_of_not_ex prior score L hbd a.z hz⟩
  · have h0 : a.cur.1 = 0 := by
      rcases hv with h | h
      · exact h.1
      · exact absurd h.1 h3
    have h4 : accDec S score (Item.toCoarse a.cur) a.z sd' = true := by
      by_contra h4
      by_cases h5 : Item.refinable S a.cur
      · simp [Rec.mk, Rec.phase, readyG, readyKey, hv, hB, h3, h4, h5] at h2
      · simp [Rec.mk, Rec.phase, readyG, readyKey, hv, hB, h3, h4, h5] at h2
    have hp : Item.toCoarse a.cur ∈ (Gr S).coarse := by
      rcases hv with h | h
      · exact h.2
      · exact absurd h.1 (by omega)
    have e : readyG S prior score N (readyKey S a) (a.z, sd') = Rec.mk 2 a.cur a.z (a.Q + 1) a.halt
        (a.exc || decide ((a.z, sd') ∈ coarseEx S prior score (Item.toCoarse a.cur))) a.dflt sd' := by
      simp [Rec.mk, readyG, readyKey, hv, hB, h3, h4]
      rfl
    rw [e] at he ⊢
    have hn : (a.z, sd') ∉ coarseEx S prior score (Item.toCoarse a.cur) := by
      intro hn
      simp [hn] at he
    exact ⟨rfl, hv, fun _ => coarseCert_of_not_ex prior score L hp a.z (seedAt S sd' (Item.toCoarse a.cur)) hn h4,
      fun h => absurd h (by omega)⟩

variable {n : ℕ} {r : ℕ → Rec S}

/-- **Claim B along a chain**: an unflagged corrector record is certified. -/
theorem certRec_of_chain {εsc : ℝ} (L : ApproxLayer S prior score (Gr S).uMax εsc)
    (h : IsChain prior score N n r) {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ n) (hp : (r i).phase = 2)
    (he : (r i).exc = false) : CertRec prior score (r i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hE := (h.corr_prev h2 hi hp).1
  simp only [Nat.add_sub_cancel] at hE
  rcases step_cases (h.step k hk (by omega)) with ⟨-, hb⟩ | ⟨hph, -⟩ | ⟨hph, -⟩ | ⟨hph, -, -, -⟩
  · have h2' : (readyG S prior score N (readyKey S (r k)) ((r k).z, (r (k + 1)).sd)).phase = 2 := by
      rw [← hb]; exact hp
    have he' : (readyG S prior score N (readyKey S (r k)) ((r k).z, (r (k + 1)).sd)).exc = false := by
      rw [← hb]; exact he
    have := certRec_of_ready prior score N L (r k) (r (k + 1)).sd h2' he'
    rwa [← hb] at this
  · exact absurd hph (by have := hE.1; omega)
  · exact absurd hph (by have := hE.1; omega)
  · exact absurd hE.1 hph

/-- A record at the halting phase carries a halting code. -/
theorem halt_ne_of_phase3 (h : IsChain prior score N n r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n)
    (hp : (r i).phase = 3) : (r i).halt ≠ 0 := by
  have hr1 : (r 1).phase = 1 := by rw [h.init]; rfl
  have hi2 : 2 ≤ i := by
    by_contra hc
    have : i = 1 := by omega
    rw [this] at hp; omega
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  rcases step_cases (h.step k hk (by omega)) with ⟨-, hb⟩ | ⟨hph, hb⟩ | ⟨hph, hb⟩ | ⟨hph, h2, h3, hb⟩
  · rcases ready_cases (prior := prior) (score := score) (N := N) (r k) (r (k + 1)).sd hb with
      ⟨-, h4, -⟩ | ⟨-, -, -, -, -, h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨-, -, -, -, h4, -⟩ | ⟨-, -, -, -, -, h4, -⟩
    · omega
    · omega
    · omega
    · omega
    · omega
  · have hv := (h.inv_all hk (by omega)).2.2.1 (by omega)
    have := (corr_fields (r k) (r (k + 1)).z hv).2.1
    rw [← hb] at this
    split_ifs at this <;> omega
  · have := (halt_fields (r k) (r (k + 1)).z).1
    rw [← hb] at this
    omega
  · rw [hb] at hp
    omega

end SqrtDiffusion.Algorithm.V3Sampler
