import SqrtDiffusion.Algorithm.Execution.CoarseInjectivitySuppliers

/-! # Actual coarse real candidate maps are injective on retained starting points

The retained domain is exactly the image of the literal earlier-good history
event. Histories may have repeated starting points and arbitrary correlated seeds.
All endpoint and scalar suppliers are proved. No intervening start must pass a test.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)

/-- Literal earlier-good histories imply injectivity of every real candidate through P_J.
Only endpoint histories are retained; no convex support or all-start chord premise occurs. -/
theorem coarseInjectivity_prefix (hprior : MemLp id 2 prior)
    (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
    (m : ℕ) (hm : m≤J) (k : ℕ) (hk : k≤min (m+1) J)
    (u : ℝ) (hu : u∈Icc s (s+h)) :
    Set.InjOn (canonicalCoarsePicard prior hJ s h k u)
      (z '' {w | CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
        (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w)}) := by
  by_cases hu0 : u=s
  · subst u
    intro x _ y _ hxy
    simpa only [canonicalCoarsePicard_at_start prior hJ s h p.step_pos] using hxy
  obtain ⟨M, rfl⟩ : ∃ M, J=M+1 := ⟨J-1, by omega⟩
  have hM : 0<M := by omega
  have hτ : 0<u-s := by rcases hu with ⟨hlo,_⟩; exact sub_pos.mpr (lt_of_le_of_ne hlo (Ne.symm hu0))
  have hτh : u-s≤h := by linarith [hu.2]
  have htime : s+(u-s)=u := by ring
  obtain ⟨hguard,hκ,hq⟩ := p.injectivity_margins (by linarith : 1≤Cstar) h3 hτ hτh
  have hi := injOn_directCoarsePicard_of_endpoint_certificates prior hprior hM s p.step_pos
    (S := z '' {w | CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
      (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w)})
    (m+1) k (by omega) (L := 7584*L)
    (η := 64*interpolationRemainderConstant 2*coarseTrajectoryQ (M+1) b)
    (Bτ := lebesgueLog M*coarseTrajectoryFieldBound (M+1) b L*(u-s))
    (by have := p.tolerance_pos; positivity) hτ hτh
    (by
      rintro x ⟨w,hg,rfl⟩
      exact coarseInjectivity_start_covariance prior hJ s h Cstar eps L b d1
        z g0 g1 gs w m hg p h3 heps hepsL)
    (by
      rintro x ⟨w,hg,rfl⟩ j hj ij
      exact coarseInjectivity_node_covariance prior hJ s h Cstar eps L b d1
        z g0 g1 gs w m hg p h3 hC heps hepsL hm j (by omega) ij)
    (by
      rintro x ⟨w,hg,rfl⟩ j hj ij
      exact coarseInjectivity_node_hellinger prior hJ s h Cstar eps L b d1
        z g0 g1 gs w m hg p h3 hC heps hepsL hm j (by omega) ij)
    (by
      rintro x ⟨w,hg,rfl⟩
      simpa only [htime, canonicalCoarsePicard, Nat.add_sub_cancel] using
        coarseInjectivity_causal_displacement prior hJ s h Cstar eps L b d1
          z g0 g1 gs w m hg p h3 hC heps hepsL hm k (by omega) hu)
    (by simpa only [Nat.add_sub_cancel] using hguard)
    (by simpa only [Nat.add_sub_cancel] using hκ)
    (by simpa only [Nat.add_sub_cancel] using hq)
  intro x hx y hy hxy
  apply hi hx hy
  simpa only [htime, canonicalCoarsePicard] using hxy

/-- Collision form: two good histories with the same candidate have the same start,
without any claim that the histories or seeds themselves coincide. -/
theorem coarseInjectivity_start_eq_of_collision (hprior : MemLp id 2 prior)
    (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
    (m : ℕ) (hm : m≤J) (k : ℕ) (hk : k≤min (m+1) J)
    (u : ℝ) (hu : u∈Icc s (s+h)) (w₀ w₁ : H)
    (hg₀ : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w₀) m
      (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w₀))
    (hg₁ : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w₁) m
      (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w₁))
    (hcollision : canonicalCoarsePicard prior hJ s h k u (z w₀) =
      canonicalCoarsePicard prior hJ s h k u (z w₁)) : z w₀=z w₁ :=
  coarseInjectivity_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs
    hprior p h3 hC heps hepsL m hm k hk u hu
    ⟨w₀,hg₀,rfl⟩ ⟨w₁,hg₁,rfl⟩ hcollision
end SqrtDiffusion.Algorithm.Execution
