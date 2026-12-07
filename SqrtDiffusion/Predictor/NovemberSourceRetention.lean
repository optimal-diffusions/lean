import SqrtDiffusion.Predictor.NovemberRetainedProofGates

/-! Source-moment form of the finite retained-start probability. The only
remaining margins are explicit scalar choices in the selected-level schedule. -/
noncomputable section
open Set MeasureTheory SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The finite exclusion bound from the initial source starting moments,
using genuine temporal, spatial, and near-start estimates of the retained
Picard recursion. The parameter inequalities are listed explicitly. -/
theorem measure_picardRetainedStart_exception_of_source_caps
    (initial : Set E) (hInitial : MeasurableSet initial)
    (s H γ τ p ℓ : ℝ) (N : ℕ) (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ) (hprior : MemLp id 2 prior)
    (hH : 0 ≤ H) (hγ : 0 < γ) (hγ₀ : γ ≤ 1/16) (hτ : 0 < τ)
    {A Bv Labs F W k ε c K mesh : ℝ}
    (hA : 0 ≤ A) (hBv : 0 ≤ Bv) (hLabs : 0 ≤ Labs) (hF : 0 ≤ F) (hk : 0 ≤ k)
    (hε₀ : 0 ≤ ε) (hε : ε < 1) (hc : 0 < c) (hK : 0 ≤ K) (hmesh : 0 < mesh)
    (hAr : A ≤ Real.sqrt K)
    (hInitCaps : ∀ z ∈ initial, PicardStartingCaps prior s z c K F W)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    let R := picardRetainedStart prior initial s H γ τ p ℓ
    let H' := H+2*γ*(H+τ)
    let scale := 4*p
    let e := Real.exp 1
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    let J₀ := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Bpair := 2*2*(2*Labs+2*2*k^2)*e^2
    let m := 4*F+4*k^2
    let L := 2*(Bpair*(1+(2*H')*m)+e*m)
    let D := 2*(Bv*(1+(2*H')*F)+e*F)
    let M := (12/c+12)*p*K*(2*e+e^2)
    let J := scale*H'*(4*F+2*e*D)
    let w := (4*scale+16*scale^2)*H'^2
    let B := 4*scale*H'^2*K+scale^2*(2*e*(A*H'))^2+6*J^2+w*K/c
    let C := max (ENNReal.ofReal (Real.exp (M*((1+4*γ)*τ)))) (2*ENNReal.ofReal (Real.exp (B/2)))
    let Jnet := Nat.ceil (4*H'/mesh)+1
    H' ≤ 1/4 →
    2*p*(e+e^2)*H' ≤ c/4 →
    Real.sqrt (e^2*(F*J₀)) ≤ A →
    e^2*((e+J₀)*F+W*Tail) ≤ Bv →
    e*F+W*Tail ≤ Labs →
    Bv*H' ≤ 1/2 → Bpair*H' ≤ 1/2 →
    M*mesh ≤ 1 →
    scale*(2*e)*(L*H') ≤ ε → 4*e*A ≤ ε*k/15 →
    J ≤ 1/5 → w ≤ c →
    (Channel.outputLaw prior s) (initial \ R N) ≤
      (N:ℝ≥0∞)*((Jnet*Jnet:ℕ):ℝ≥0∞)*(C/ENNReal.ofReal (Real.exp (ℓ-3))) := by
  dsimp only
  intro hShort hMom hVel hJac hAbs hDsmall hPairSmall hMargin hNear hFar hJ hW
  let T := centeredPicardTimeDomain H γ τ
  let H' := H+2*γ*(H+τ)
  let R := picardRetainedStart prior initial s H γ τ p ℓ
  let e := Real.exp 1
  let Bpair := 2*2*(2*Labs+2*2*k^2)*e^2
  let m := 4*F+4*k^2
  let L := 2*(Bpair*(1+(2*H')*m)+e*m)
  let D := 2*(Bv*(1+(2*H')*F)+e*F)
  let M := (12/c+12)*p*K*(2*e+e^2)
  have hHp : 0 ≤ H' := by unfold H'; positivity
  have hL0 : 0 ≤ L := by unfold L Bpair m; positivity
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hM0 : 0 ≤ M := by
    have hp0 : 0 ≤ p := by linarith
    unfold M
    positivity
  have hSub (j : ℕ) : R j ⊆ initial :=
    retainedStart_subset_initial initial T (picardStartScore prior s p) (ℓ-2) j
  have hInput (j : ℕ) (z : E) (hz : z ∈ R j) :=
    retainedPicard_geometry_inputs prior initial s z hH hγ hτ hp hℓ hc hK hA hAr
      (hInitCaps z (hSub j hz)) hSmall j hz hShort hMom hVel hJac hAbs
  have hCaps (z : E) (hz : z ∈ initial) (t : ℂ) (ht : t ∈ T) (Δ : CF)
      (hΔ : Δ ∈ centeredPicardSlice prior s z t p ℓ (H'*Real.sqrt K)) :
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧ ‖centeredVelocity prior s z (t,Δ)‖ ≤ A := by
    have hz0 := hInitCaps z hz
    have hNorm : ‖t‖ ≤ 1 := (norm_le_of_mem_centeredPicardTimeDomain hγ.le ht).trans
      (hShort.trans (by norm_num))
    have h0 := centeredPicardSlice_velocity_jacobian_caps prior s z hp hℓ hz0.frob hz0.fourth
      hSmall hNorm (centeredPicardTimeDomain_posDamping hγ.le hShort ht) hΔ
    exact ⟨h0.1,h0.2.1.trans hVel⟩
  apply measure_picardRetainedStart_exception_of_transport_margins prior initial hInitial s H γ τ p ℓ
    N (by linarith) hprior hH hγ hγ₀ hτ (L := L) (D := D) (M := M)
    hA hL0 hD0 hF hk hε₀ hε hK hc hK hM0 hmesh hMargin
    (fun z hz => (hInitCaps z hz).frob) (fun z hz => (hInitCaps z hz).trace)
    (fun z hz => PicardStartingCaps.radius prior s z hc.le (hInitCaps z hz))
    hShort hNear hFar hJ hW
  · intro j _ z hz t ht
    exact (hInput j z hz).1 j le_rfl t ht
  · intro j _ z₀ h₀ z₁ h₁ hm t ht
    have h0 := (hInput j z₀ h₀).2
    have h1 := (hInput j z₁ h₁).2
    exact picardRetained_pair_of_inputs prior s z₀ z₁ hH hγ hτ hF hLabs hk
      (hInitCaps z₀ (hSub j h₀)).frob (hInitCaps z₁ (hSub j h₁)).frob hm j hShort hPairSmall
      (fun i hi v hv => ⟨(h0 i hi v hv).2.1,(h1 i hi v hv).2.1⟩) t ht
  · intro j _ z hz t ht
    have h0 := (hInput j z hz).2
    exact picardRetained_spatial_of_inputs prior s z hH hγ hτ hF hBv hprior
      (hInitCaps z (hSub j hz)).frob j hShort hDsmall
      (fun i hi v hv => ⟨(h0 i hi v hv).2.1.partition_ne_zero,(h0 i hi v hv).2.2⟩) t ht
  · intro j _ z hz t ht u hu
    exact picardRetained_timeMod_of_inputs prior s z hH hγ hτ (by linarith) hc hK hA hAr
      (hInitCaps z (hSub j hz)) j hShort hMom
      (fun i hi v hv => ((hInput j z hz).2 i hi v hv).1)
      (hCaps z (hSub j hz)) t ht u hu

end SqrtDiffusion.Predictor.NovemberCausal
