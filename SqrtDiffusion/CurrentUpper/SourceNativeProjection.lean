import SqrtDiffusion.CurrentUpper.SourceNativeNoise
import SqrtDiffusion.CurrentUpper.SourceNativeVisit

/-! The native raw program reads only paid Gaussian entries before the last
causal cell. Its entire tree, including every physical score event, is
unchanged by projection to the finite chronological tape. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November SqrtDiffusion.Simulation.OneCoin
variable {d r n NP : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local instance : Monad (ScoreProgram (Fin d)) where
  pure:=ScoreProgram.done
  bind:=ScoreProgram.bind
  map:=ScoreProgram.map

theorem source_paidTree_prefix_congr (m : NodalMesh r) (z cache : X)
    (O O' : ℕ → X → ScoreProgram (Fin d) X) (N : ℕ)
    (he : ∀ i<N,∀ x,O i x=O' i x) : paidPredictorTree m z cache O N=paidPredictorTree m z cache O' N := by
  change paidRun m z cache O N=paidRun m z cache O' N
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [paidRun]
    rw [ih (fun i hi x => he i (by omega) x)]
    congr 1
    funext rec
    have hd : paidDatum m cache O rec.1 N=paidDatum m cache O' rec.1 N:=by
      unfold paidDatum
      by_cases hn : N=0
      · simp only [hn,ite_true]
      · simp only [hn,ite_false,he N (Nat.lt_succ_self N) rec.1]
    rw [hd]

theorem sourceNativeProjection_tree (m : NodalMesh r) (z cache : X) (s a : ℝ)
    (noise : ℕ → X) (cells : ℕ) (hsize : cells≤m.startup+NP) :
    digestionPredictorTree m z cache (paidGaussianNode m s a cache noise) cells=
      digestionPredictorTree m z cache
        (paidGaussianNode m s a cache (sourcePhysicalNodeNoise m
          (sourceFiniteNoise (sourceNativeNoiseProjection m.startup NP noise)))) cells := by
  apply source_paidTree_prefix_congr
  intro i hi x
  by_cases hs : i<m.startup
  · simp only [zeroStartupOracle,hs,ite_true]
  · have hip : i-m.startup<NP:=by omega
    have hm : m.startup+(i-m.startup)=i:=by omega
    have hn : sourcePhysicalNodeNoise m (sourceFiniteNoise (sourceNativeNoiseProjection m.startup NP noise)) i=noise i:=by
      simp only [sourcePhysicalNodeNoise,sourceFiniteNoise,hip,dite_true,sourceNativeNoiseProjection,hm]
    simp only [zeroStartupOracle,hs,ite_false]
    unfold paidGaussianNode
    rw [hn]

theorem sourceNativeProjection_visit (m : NodalMesh r) (w : CellWeights m) (z cache : X)
    (s a eta R H : ℝ) (hH : 0≤H) (noise : ℕ → X) (cells : ℕ) (hsize : cells≤m.startup+NP)
    (seed : Seed d n) :
    visitAfterCacheRight m w cells s a z cache noise eta R H hH seed=
      visitAfterCacheRight m w cells s a z cache
        (sourcePhysicalNodeNoise m (sourceFiniteNoise (sourceNativeNoiseProjection m.startup NP noise))) eta R H hH seed := by
  unfold visitAfterCacheRight
  rw [sourceNativeProjection_tree m z cache s a noise cells hsize]

end SqrtDiffusion.CurrentUpper
