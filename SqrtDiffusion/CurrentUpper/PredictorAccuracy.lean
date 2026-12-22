import SqrtDiffusion.CurrentUpper.PredictorPath

/-! Exact source `def:accurate`: the anchor and real query nodes strictly
before the prefix endpoint. Startup indices and the current unqueried node
impose no score constraint. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sourceNodeAccurate {r : ℕ} (mesh : NodalMesh r) (s c ε : ℝ)
    (z cache : E) (oracle : ℕ → E → E) (exact : ℝ → E → E) (i : ℕ) : Prop :=
  let raw := sourceOracle mesh cache oracle
  ‖oracle i (position mesh z cache raw i)-exact (s+mesh.time i) (position mesh z cache raw i)‖ ≤ 2*c*ε

def sourceAccurateBefore {r : ℕ} (mesh : NodalMesh r) (s c ε : ℝ)
    (z cache : E) (oracle : ℕ → E → E) (exact : ℝ → E → E) (n : ℕ) : Prop :=
  ‖cache-exact s z‖ ≤ c*ε ∧
    ∀ i,mesh.startup ≤ i → i < n → sourceNodeAccurate mesh s c ε z cache oracle exact i

def sourceAccurateBeforeTime {r : ℕ} (mesh : NodalMesh r) (s c ε : ℝ)
    (z cache : E) (oracle : ℕ → E → E) (exact : ℝ → E → E) (N : ℕ) (t : ℝ) : Prop :=
  ‖cache-exact s z‖ ≤ c*ε ∧
    ∀ i,mesh.startup ≤ i → i < N → 0 < mesh.time i → mesh.time i < t →
      sourceNodeAccurate mesh s c ε z cache oracle exact i

/-- At every real query node, source accuracy is exactly the relative
velocity error in the written definition, with the same cached anchor. -/
theorem sourceNodeAccurate_iff_relative {r : ℕ} (mesh : NodalMesh r) (s c ε : ℝ)
    (z cache : E) (oracle : ℕ → E → E) (exact : ℝ → E → E)
    {i : ℕ} (hi : mesh.startup ≤ i) (hstartup : 0 < mesh.startup) :
    sourceNodeAccurate mesh s c ε z cache oracle exact i ↔
      let raw := sourceOracle mesh cache oracle
      let x := position mesh z cache raw i
      ‖datum mesh cache raw (history mesh z cache raw i) i-
        (exact (s+mesh.time i) x-Real.exp (mesh.time i) • cache)‖ ≤ 2*c*ε := by
  have hi0 : i ≠ 0 := by omega
  unfold sourceNodeAccurate
  simp only [datum,hi0,ite_false,sourceOracle,not_lt.mpr hi,position]
  abel

/-- Strict time-before and strict index-before are equivalent on the actual
clock. In particular no accuracy constraint is imposed at n itself. -/
theorem sourceAccurateBefore_iff_time {r : ℕ} (mesh : NodalMesh r)
    (hclock : StrictMono mesh.time) (hzero : mesh.time 0=0) (hstartup : 0 < mesh.startup)
    (s c ε : ℝ) (z cache : E) (oracle : ℕ → E → E) (exact : ℝ → E → E)
    {n N : ℕ} (hn : n ≤ N) :
    sourceAccurateBefore mesh s c ε z cache oracle exact n ↔
      sourceAccurateBeforeTime mesh s c ε z cache oracle exact N (mesh.time n) := by
  constructor
  · rintro ⟨hcache,hnode⟩
    refine ⟨hcache,fun i hi _ _ ht => hnode i hi ((hclock.lt_iff_lt).1 ht)⟩
  · rintro ⟨hcache,hnode⟩
    refine ⟨hcache,fun i hi hin => hnode i hi (hin.trans_le hn) ?_ (hclock hin)⟩
    rw [← hzero]
    exact hclock (by omega)

/-- Just before the first real query, only the anchor is constrained. -/
theorem sourceAccurateBefore_startup {r : ℕ} (mesh : NodalMesh r) (s c ε : ℝ)
    (z cache : E) (oracle : ℕ → E → E) (exact : ℝ → E → E) :
    sourceAccurateBefore mesh s c ε z cache oracle exact mesh.startup ↔ ‖cache-exact s z‖ ≤ c*ε := by
  simp only [sourceAccurateBefore]
  constructor
  · exact And.left
  · intro h
    exact ⟨h,fun _ hi hin => (Nat.not_lt_of_ge hi hin).elim⟩

/-- The next prefix adds precisely the first real query, not its successor. -/
theorem sourceAccurateBefore_first {r : ℕ} (mesh : NodalMesh r) (s c ε : ℝ)
    (z cache : E) (oracle : ℕ → E → E) (exact : ℝ → E → E) :
    sourceAccurateBefore mesh s c ε z cache oracle exact (mesh.startup+1) ↔
      ‖cache-exact s z‖ ≤ c*ε ∧ sourceNodeAccurate mesh s c ε z cache oracle exact mesh.startup := by
  constructor
  · rintro ⟨hc,hn⟩
    exact ⟨hc,hn _ le_rfl (Nat.lt_succ_self _)⟩
  · rintro ⟨hc,hn⟩
    refine ⟨hc,fun i hi hin => ?_⟩
    have he : i=mesh.startup := by omega
    simpa only [he] using hn

/-- The complete horizon constrains exactly the finite list of actual
score sites, from startup through N-1. -/
theorem sourceAccurateBefore_all {r : ℕ} (mesh : NodalMesh r) (s c ε : ℝ)
    (z cache : E) (oracle : ℕ → E → E) (exact : ℝ → E → E) (N : ℕ) :
    sourceAccurateBefore mesh s c ε z cache oracle exact N ↔
      ‖cache-exact s z‖ ≤ c*ε ∧ ∀ i ∈ sourcePaidIndices mesh.startup N,
        sourceNodeAccurate mesh s c ε z cache oracle exact i := by
  rw [sourcePaidIndices_eq_range]
  simp only [sourceAccurateBefore,List.mem_range']
  constructor
  · rintro ⟨hc,hn⟩
    refine ⟨hc,?_⟩
    rintro i ⟨k,hk,he⟩
    simp only [one_mul] at he
    exact hn i (by omega) (by omega)
  · rintro ⟨hc,hn⟩
    refine ⟨hc,fun i hi hin => hn i ?_⟩
    refine ⟨i-mesh.startup,by omega,?_⟩
    simp only [one_mul]
    omega

end SqrtDiffusion.CurrentUpper
