import SqrtDiffusion.Diffusion.FiniteSwitchGlue

/-! The actual continuous finite-switch reverse path. The recursion keeps one
original global driving path unchanged and centers its true restriction on each
panel. Monotone cuts may repeat. -/
set_option maxHeartbeats 800000
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set MeasureTheory ProbabilityTheory Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)

/-- Deterministic finite concatenation using centered restrictions of the SAME
original global path at every recursion step. -/
def finiteReversePath {A B : ℝ} :
    (n : ℕ) → (cuts : Fin (n+1) → ℝ) → (hc : Monotone cuts) →
    (hd : ∀ i,cuts i∈Icc A B) → (strength : Fin n → ℝ) →
    (he : ∀ i,0≤strength i) →
    (EuclideanSpace ℝ ι × VectorPath A B ι) → VectorPath (cuts 0) (cuts (Fin.last n)) ι
  | 0,_,_,_,_,_,p => ContinuousMap.const _ p.1
  | n+1,cuts,hc,hd,strength,he,p =>
    let prePath := finiteReversePath n (fun i => cuts i.castSucc)
      (by intro i j hij;exact hc hij) (fun i => hd i.castSucc)
      (fun i => strength i.castSucc) (fun i => he i.castSucc) p
    let ci : Fin (n+2) := (Fin.last n).castSucc
    let di : Fin (n+2) := Fin.last (n+1)
    let hac := hc (Fin.zero_le ci)
    let hcd := hc (Fin.le_last ci)
    let right := reverseSolutionPath prior hD hm (he (Fin.last n)) hcd
      (prePath ⟨cuts ci,hac,le_rfl⟩,vectorCenteredRestriction (hd ci).1 (hd di).2 hcd p.2)
    glueForcingPaths hac hcd prePath right

@[simp] theorem finiteReversePath_zero {A B : ℝ} (cuts : Fin 1 → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin 0 → ℝ) (he : ∀ i,0≤strength i)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι) :
    finiteReversePath prior hD hm 0 cuts hc hd strength he p=ContinuousMap.const _ p.1 := rfl

theorem finiteReversePath_initial {A B : ℝ} (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin n → ℝ) (he : ∀ i,0≤strength i)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι) :
    finiteReversePath prior hD hm n cuts hc hd strength he p
      ⟨cuts 0,le_rfl,hc (Fin.zero_le (Fin.last n))⟩=p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let prePath := finiteReversePath prior hD hm n (fun i => cuts i.castSucc)
      (by intro i j hij;exact hc hij) (fun i => hd i.castSucc)
      (fun i => strength i.castSucc) (fun i => he i.castSucc) p
    let ci : Fin (n+2) := (Fin.last n).castSucc
    let di : Fin (n+2) := Fin.last (n+1)
    let hac := hc (Fin.zero_le ci)
    let hcd := hc (Fin.le_last ci)
    let pair := (prePath ⟨cuts ci,hac,le_rfl⟩,vectorCenteredRestriction (hd ci).1 (hd di).2 hcd p.2)
    change glueForcingPaths hac hcd prePath (reverseSolutionPath prior hD hm (he (Fin.last n)) hcd pair)
      ⟨cuts 0,le_rfl,hac.trans hcd⟩=p.1
    calc _=prePath ⟨cuts 0,le_rfl,hac⟩ :=
        glueForcingPaths_left hac hcd prePath _
          (reverseSolutionPath_initial prior hD hm (he (Fin.last n)) hcd pair).symm _
      _=p.1 := ih _ _ _ _ _

theorem continuous_finiteReversePath {A B : ℝ} (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin n → ℝ) (he : ∀ i,0≤strength i) :
    Continuous (finiteReversePath prior hD hm n cuts hc hd strength he) := by
  induction n with
  | zero => exact ContinuousMap.continuous_const'.comp continuous_fst
  | succ n ih =>
    let prePath := finiteReversePath prior hD hm n (fun i => cuts i.castSucc)
      (by intro i j hij;exact hc hij) (fun i => hd i.castSucc)
      (fun i => strength i.castSucc) (fun i => he i.castSucc)
    let ci : Fin (n+2) := (Fin.last n).castSucc
    let di : Fin (n+2) := Fin.last (n+1)
    let hac := hc (Fin.zero_le ci)
    let hcd := hc (Fin.le_last ci)
    have hp : Continuous prePath := ih _ _ _ _ _
    have hinit := (continuous_eval_const (⟨cuts ci,hac,le_rfl⟩ : Icc (cuts 0) (cuts ci))).comp hp
    have hw : Continuous (fun p : EuclideanSpace ℝ ι × VectorPath A B ι =>
        vectorCenteredRestriction (hd ci).1 (hd di).2 hcd p.2) :=
      (continuous_vectorCenteredRestriction (hd ci).1 (hd di).2 hcd).comp continuous_snd
    have hr := (continuous_reverseSolutionPath prior hD hm (he (Fin.last n)) hcd).comp (hinit.prodMk hw)
    exact (continuous_glueForcingPaths hac hcd).comp (hp.prodMk hr)

theorem measurable_finiteReversePath {A B : ℝ} (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin n → ℝ) (he : ∀ i,0≤strength i) :
    Measurable (finiteReversePath prior hD hm n cuts hc hd strength he) :=
  (continuous_finiteReversePath prior hD hm n cuts hc hd strength he).measurable

/-- Every actual local reverse solution is recovered on its entire CLOSED
panel, with its starting state read from the constructed global path. -/
theorem finiteReversePath_panel {A B : ℝ} (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin n → ℝ) (he : ∀ i,0≤strength i)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι) (i : Fin n)
    (u : Icc (cuts i.castSucc) (cuts i.succ)) :
    finiteReversePath prior hD hm n cuts hc hd strength he p
      ⟨u,(hc (Fin.zero_le i.castSucc)).trans u.2.1,u.2.2.trans (hc (Fin.le_last i.succ))⟩=
      reverseSolutionPath prior hD hm (he i) (hc (Fin.castSucc_le_succ i))
        (finiteReversePath prior hD hm n cuts hc hd strength he p
          ⟨cuts i.castSucc,hc (Fin.zero_le i.castSucc),hc (Fin.le_last i.castSucc)⟩,
        vectorCenteredRestriction (hd i.castSucc).1 (hd i.succ).2 (hc (Fin.castSucc_le_succ i)) p.2) u := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let prePath := finiteReversePath prior hD hm n (fun i => cuts i.castSucc)
      (by intro i j hij;exact hc hij) (fun i => hd i.castSucc)
      (fun i => strength i.castSucc) (fun i => he i.castSucc) p
    let ci : Fin (n+2) := (Fin.last n).castSucc
    let di : Fin (n+2) := Fin.last (n+1)
    let hac := hc (Fin.zero_le ci)
    let hcd := hc (Fin.le_last ci)
    let pair := (prePath ⟨cuts ci,hac,le_rfl⟩,vectorCenteredRestriction (hd ci).1 (hd di).2 hcd p.2)
    let right := reverseSolutionPath prior hD hm (he (Fin.last n)) hcd pair
    have hmatch : prePath ⟨cuts ci,hac,le_rfl⟩=right ⟨cuts ci,le_rfl,hcd⟩ :=
      (reverseSolutionPath_initial prior hD hm (he (Fin.last n)) hcd pair).symm
    have hleft (v : Icc (cuts 0) (cuts ci)) :
        finiteReversePath prior hD hm (n+1) cuts hc hd strength he p
          ⟨v,v.2.1,v.2.2.trans hcd⟩=prePath v := by
      change glueForcingPaths hac hcd prePath right ⟨v,v.2.1,v.2.2.trans hcd⟩=prePath v
      exact glueForcingPaths_left hac hcd prePath right hmatch v
    have hright (v : Icc (cuts ci) (cuts di)) :
        finiteReversePath prior hD hm (n+1) cuts hc hd strength he p
          ⟨v,hac.trans v.2.1,v.2.2⟩=right v := by
      change glueForcingPaths hac hcd prePath right ⟨v,hac.trans v.2.1,v.2.2⟩=right v
      exact glueForcingPaths_right hac hcd prePath right v
    revert u
    refine Fin.lastCases ?_ ?_ i
    · intro u
      rw [hright u,hleft ⟨cuts ci,hac,le_rfl⟩]
      rfl
    · intro j u
      have hjend : j.succ.castSucc≤ci := by
        simp only [ci,Fin.le_iff_val_le_val,Fin.val_castSucc,Fin.val_succ,Fin.val_last]
        omega
      have hjstart : j.castSucc.castSucc≤ci := by
        simp only [ci,Fin.le_iff_val_le_val,Fin.val_castSucc,Fin.val_last]
        omega
      rw [hleft ⟨u,(hc (Fin.zero_le j.castSucc.castSucc)).trans u.2.1,u.2.2.trans (hc hjend)⟩,
        hleft ⟨cuts j.castSucc.castSucc,hc (Fin.zero_le _),hc hjstart⟩]
      exact ih (fun k => cuts k.castSucc) (by intro k l hkl;exact hc hkl)
        (fun k => hd k.castSucc) (fun k => strength k.castSucc) (fun k => he k.castSucc) j u

/-- One panel is the actual original reverse solution driven by the genuine
centered restriction of the same original path, with no initial-zero premise. -/
theorem finiteReversePath_one {A B : ℝ} (cuts : Fin 2 → ℝ) (hc : Monotone cuts)
    (hd : ∀ i,cuts i∈Icc A B) (strength : Fin 1 → ℝ) (he : ∀ i,0≤strength i)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι) :
    finiteReversePath prior hD hm 1 cuts hc hd strength he p=
      reverseSolutionPath prior hD hm (he 0) (hc (Fin.zero_le (Fin.last 1)))
        (p.1,vectorCenteredRestriction (hd 0).1 (hd (Fin.last 1)).2
          (hc (Fin.zero_le (Fin.last 1))) p.2) := by
  apply ContinuousMap.ext
  intro u
  have hp := finiteReversePath_panel prior hD hm 1 cuts hc hd strength he p 0 u
  simp only [Fin.castSucc_zero] at hp
  rw [finiteReversePath_initial] at hp
  exact hp

end SqrtDiffusion.Diffusion
