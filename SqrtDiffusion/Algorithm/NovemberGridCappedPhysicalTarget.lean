import SqrtDiffusion.Algorithm.NovemberGridExecutedTarget
import SqrtDiffusion.Probability.HellingerDistance
import SqrtDiffusion.Probability.TotalVariationDensity

/-! The shorter step cap outputs zero whenever the current site is not terminal.
Its loss is paid by an exact-side tail, not a learned-side tail. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem tv_common_source_outside (P : Measure X) [IsProbabilityMeasure P] (f g : X → Y)
    (hf : Measurable f) (hg : Measurable g) (B : Set X) (he : ∀ x,x ∉ B → f x = g x) :
    totalVariationDistance (P.map f) (P.map g) ≤ P.real B := by
  apply totalVariationDistance_le_of_forall
  intro E hE
  have upper {u v : X → Y} (eq : ∀ x,x ∉ B → u x = v x) :
      P.real (u ⁻¹' E) ≤ P.real (v ⁻¹' E)+P.real B := by
    apply (measureReal_mono (μ := P) (s₂ := (v ⁻¹' E) ∪ B) ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inr h
    · apply Or.inl
      change v x ∈ E
      rw [← eq x h]; exact hx
  have ha := upper he
  have hb := upper (fun x hx => (he x hx).symm)
  change |((P.map f) E).toReal-((P.map g) E).toReal| ≤ _
  rw [Measure.map_apply hf hE,Measure.map_apply hg hE]
  exact abs_le.mpr ⟨by simpa only [measureReal_def] using (by linarith only [hb] :
    -(P.real B) ≤ P.real (f ⁻¹' E)-P.real (g ⁻¹' E)), by simpa only [measureReal_def] using (by
    linarith only [ha] : P.real (f ⁻¹' E)-P.real (g ⁻¹' E) ≤ P.real B)⟩

theorem true_target_cap_compare (target : Measure Y) [IsProbabilityMeasure target]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → Y) (hf : Measurable f) {tail : ℝ}
    (htv : totalVariationDistance target (P.map f) ≤ tail) :
    squaredHellinger target (Q.map f) ≤ 2*squaredHellinger P Q + 4*tail := by
  let A := P.map f
  let B := Q.map f
  have ht := sqrt_squaredHellinger_triangle target A B
  have hpos := sq_le_sq₀ (Real.sqrt_nonneg (squaredHellinger target B))
    (add_nonneg (Real.sqrt_nonneg (squaredHellinger target A)) (Real.sqrt_nonneg (squaredHellinger A B)))
  have hs := hpos.mpr ht
  have h0 := Real.sq_sqrt (squaredHellinger_nonneg target B)
  have h1 := Real.sq_sqrt (squaredHellinger_nonneg target A)
  have h2 := Real.sq_sqrt (squaredHellinger_nonneg A B)
  have hp : squaredHellinger A B ≤ squaredHellinger P Q := squaredHellinger_map_le _ _ _ hf
  have hq : squaredHellinger target A ≤ 2*tail :=
    (squaredHellinger_le_two_mul_totalVariationDistance target A).trans (by dsimp only [A]; linarith only [htv])
  change squaredHellinger target B ≤ _
  nlinarith only [hs,h0,h1,h2,hp,hq,sq_nonneg (Real.sqrt (squaredHellinger target A)-Real.sqrt (squaredHellinger A B))]

universe u
variable {N J : ℕ} {A Ξ : Type u} [MeasurableSpace A] [MeasurableSpace Ξ]
variable {ι : Type u} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- Exactly the paper's cap output at round m; no padding cost or extra
randomness is added on the nonterminal branch. -/
def capOutput (m : ℕ) (δ : ℝ) (h : History N J V A m) : V :=
  if (stateAt m h).1 = terminal N then Real.sqrt δ • (stateAt m h).2 else 0

theorem measurable_capOutput (m : ℕ) (δ : ℝ) : Measurable (capOutput (N := N) (J := J) (ι := ι)
    (A := A) m δ) := by
  let h : Measurable (stateAt (N := N) (J := J) (Z := V) (Ω := A) m) := measurable_stateAt _
  refine Measurable.ite ?_ ((measurable_const : Measurable (fun _ : History N J V A m => Real.sqrt δ)).smul h.snd) measurable_const
  exact (measurableSet_singleton (terminal N)).preimage h.fst

/-- This includes the cap at m=0, as well as m below or above the full grid
size. The exact side uses its actual order-m nonterminal event. -/
theorem analyticPanel_cap_transfer [MeasurableSpace.CountablyGenerated A]
    (D : State N V × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (hT : FreshCuts T τ) (S : Kernel (State N V) (Level J)) (R : Kernel (State N V × Level J) A)
    [IsMarkovKernel S] [IsMarkovKernel R]
    (hrow : ∀ x : State N V,x.1.val < N → τ.map (fun w => D (x,w)) = (S ⊗ₖ R) x)
    (prior : Measure V) [IsProbabilityMeasure prior] {C a η δ : ℝ}
    (hC : 0 ≤ C) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hab : a ≤ -Real.log δ/2) (hN : 0 < N)
    (m : ℕ) (Q : Measure (History N J V A m)) [IsProbabilityMeasure Q] :
    let P := analyticPanelGridLaw prior hC hm hη hab N
    let EX := pairRows (analyticPanelGridKernel prior (a := a) (b := -Real.log δ/2) hC hm hη N)
    let H := exactLaw S R pad EX (initialMarginal P) m
    let _ : IsProbabilityMeasure (gaussianVarianceTarget prior δ) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_fst.add (measurable_snd.const_smul (Real.sqrt δ))).aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure (Q.map (capOutput m δ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_capOutput m δ).aemeasurable).mpr inferInstance
    squaredHellinger (gaussianVarianceTarget prior δ) (Q.map (capOutput m δ)) ≤
      2*squaredHellinger H Q + 4*H.real {h | (stateAt m h).1 ≠ terminal N} := by
  let P := analyticPanelGridLaw prior hC hm hη hab N
  let K := analyticPanelGridKernel prior (a := a) (b := -Real.log δ/2) hC hm hη N
  let H := exactLaw S R pad (pairRows K) (initialMarginal P) m
  let X := P.prod T
  let scale := fun x : V => Real.sqrt δ • x
  have hs : Measurable scale := (measurable_const : Measurable (fun _ : V => Real.sqrt δ)).smul measurable_id
  let f := fun v : Sample N V Ξ => scale (v.1 (terminal N))
  let g := fun v : Sample N V Ξ => capOutput m δ (recorded D pad v m)
  let late : Set (History N J V A m) := {h | (stateAt m h).1 ≠ terminal N}
  have hl : MeasurableSet late :=
    ((measurableSet_singleton (terminal N)).preimage (measurable_fst.comp (measurable_stateAt m))).compl
  have hx : X.map (recorded D pad · m) = H := recorded_law_eq_exactLaw D pad hD P T τ hT K
    (analyticPanelGrid_markov prior hC hm hη hab hN) (analyticPanelGrid_diagonal prior hC hm hη hab hN) S R hrow m
  have hf : Measurable f := hs.comp ((measurable_pi_apply _).comp measurable_fst)
  have hcap := measurable_capOutput (N := N) (J := J) (A := A) (ι := ι) m δ
  have hg : Measurable g := hcap.comp (measurable_recorded D pad hD m)
  have hxf : X.map f = gaussianVarianceTarget prior δ := by
    change (P.prod T).map ((scale ∘ (fun x : Path N V => x (terminal N))) ∘ Prod.fst) = _
    rw [← Measure.map_map (hs.comp (measurable_pi_apply (terminal N))) measurable_fst, (show (P.prod T).map Prod.fst = P from Measure.fst_prod),
      ← Measure.map_map hs (measurable_pi_apply (terminal N))]
    have htile : P.map (fun p => p (terminal N)) = Channel.outputLaw prior (-Real.log δ/2) :=
      analyticPanelGrid_terminal_marginal prior hC hm hη hab hN
    rw [htile]
    exact outputLaw_terminalTime_rescale prior hδ
  have hxg : X.map g = H.map (capOutput m δ) := by
    change X.map (capOutput m δ ∘ (recorded D pad · m)) = _
    rw [← Measure.map_map hcap (measurable_recorded D pad hD m),hx]
  have ht : totalVariationDistance (X.map f) (X.map g) ≤ X.real ((recorded D pad · m) ⁻¹' late) := by
    apply tv_common_source_outside X f g hf hg
    intro v hv
    have hterm : siteRun D pad v m = terminal N := by
      simpa [late,stateAt_recorded,current,readState] using hv
    simp [f,g,capOutput,stateAt_recorded,current,readState,hterm,scale]
  have hreal : H.real late = X.real ((recorded D pad · m) ⁻¹' late) := by
    rw [← hx,measureReal_def,Measure.map_apply (measurable_recorded D pad hD m) hl]; rfl
  let _ : IsProbabilityMeasure (gaussianVarianceTarget prior δ) := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.add (measurable_snd.const_smul (Real.sqrt δ))).aemeasurable).mpr inferInstance
  dsimp only
  apply true_target_cap_compare (gaussianVarianceTarget prior δ) H Q _ hcap
  have teq {A B C D : Measure V} [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    [IsProbabilityMeasure C] [IsProbabilityMeasure D] (h : A=C) (h' : B=D) :
    totalVariationDistance A B = totalVariationDistance C D := by subst A; subst B; rfl
  exact (teq hxf hxg).symm.le.trans (ht.trans hreal.symm.le)

end SqrtDiffusion.NovemberGridPadding.SinglePath
