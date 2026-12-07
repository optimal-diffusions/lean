import SqrtDiffusion.November.PersistenceComplexNet
open MeasureTheory Real Set SqrtDiffusion.Channel SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem persistence_geometry_mono (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s p L V A B₁ ε H γ τ₀ : ℝ} {S R : Set E} {J : Finset ℂ} {d : E→ℂ→E×E}
    (g : PersistenceIterateGeometry π₀ s p L V A B₁ ε H γ τ₀ S J d) (sub : R⊆S) :
    PersistenceIterateGeometry π₀ s p L V A B₁ ε H γ τ₀ R J d := by
  refine ⟨g.measurable_node,fun z hz => g.size z (sub hz),fun z hz => g.time_lipschitz z (sub hz),?_⟩
  intro u hu long
  obtain ⟨D,hs⟩ := g.spatial u hu long
  refine ⟨D,?_⟩
  intro σ hσ
  obtain ⟨md,df,am,en,j,hj,cl⟩ := hs σ hσ
  exact ⟨md,fun z hz => (df z (sub hz)).mono sub,fun z hz => am z (sub hz),fun z hz => en z (sub hz),
    j,hj,fun x hx y hy => cl x (sub hx) y (sub hy)⟩

/-- Finite exclusion on the original channel marginal. Measurable
subsets are constructed during the proof; the exact retained sets do
not need an independent measurability assumption. -/
theorem persistence_retained_mass (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K p L V A B₁ ε H γ τ₀ ρ ℓ : ℝ} (cal : PersistenceExitBudget K p L V A B₁ ε H γ τ₀ ρ)
    (hl : 3≤ℓ) (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L)
    (J : Finset ℂ) (inside : ∀ u∈J,u∈startPicardDomain H γ τ₀)
    (net : ∀ t∈startPicardDomain H γ τ₀,∃ u∈J,‖t-u‖≤ρ)
    (n : ℕ) (d : ℕ→E→ℂ→E×E) :
    let U := startPicardDomain H γ τ₀
    let R := picardRetained S U (fun i z t => startPicardPotential π₀ s p z t (d i z t)) ℓ
    (∀ i<n,PersistenceIterateGeometry π₀ s p L V A B₁ ε H γ τ₀ (R i) J (d i)) →
    (outputLaw π₀ s) (S \ R n) ≤ (n:ℝ≥0∞)*(J.card:ℝ≥0∞)*
      ((1+4*(1+ENNReal.ofReal (exp 1)))/ENNReal.ofReal (exp (ℓ-2))) := by
  intro U R geom
  let μ := outputLaw π₀ s
  let C := (J.card:ℝ≥0∞)*((1+4*(1+ENNReal.ofReal (exp 1)))/ENNReal.ofReal (exp (ℓ-2)))
  have cert (i : ℕ) (hi : i≤n) : ∃ E' : Set E,MeasurableSet E' ∧ E'⊆S ∧ E'⊆R i ∧ μ (S \ E') ≤ (i:ℝ≥0∞)*C := by
    induction i with
    | zero => exact ⟨S,hS,Subset.rfl,Subset.rfl,by simp⟩
    | succ i ih =>
      obtain ⟨B,mB,bs,br,old⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨T,mT,tb,ok,step⟩ := persistence_moving_retention π₀ hπ cal (show 1≤ℓ-2 by linarith)
        B mB (bs.trans good) (fun z hz => low z (bs hz)) J inside net (d i)
        (persistence_geometry_mono π₀ (geom i hi) br)
      refine ⟨T,mT,tb.trans bs,fun z hz => ⟨br (tb hz),ok z hz⟩,?_⟩
      have inc : S \ T ⊆ (S \ B) ∪ (B \ T) := by
        intro z hz
        by_cases hh : z∈B
        · exact Or.inr ⟨hh,hz.2⟩
        · exact Or.inl ⟨hz.1,hh⟩
      apply (measure_mono inc).trans ((measure_union_le _ _).trans ((add_le_add old step).trans_eq _))
      change i*C+C=(↑(i+1):ℝ≥0∞)*C
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  obtain ⟨E',_,_,sub,m⟩ := cert n le_rfl
  apply (measure_mono (show S \ R n⊆S \ E' from fun _ h => ⟨h.1,fun he => h.2 (sub he)⟩)).trans
  simpa only [C,←mul_assoc] using m

theorem persistence_retained_mass_of_spacing (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K p L V A B₁ ε H γ τ₀ ρ ℓ : ℝ} (cal : PersistenceExitBudget K p L V A B₁ ε H γ τ₀ ρ) (hρ : 0<ρ)
    (hl : 3≤ℓ) (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L) (n : ℕ) (d : ℕ→E→ℂ→E×E) :
    let U := startPicardDomain H γ τ₀
    let R := picardRetained S U (fun i z t => startPicardPotential π₀ s p z t (d i z t)) ℓ
    (∀ J : Finset ℂ,(∀ u∈J,u∈U) → ∀ i<n,PersistenceIterateGeometry π₀ s p L V A B₁ ε H γ τ₀ (R i) J (d i)) →
    (outputLaw π₀ s) (S \ R n) ≤ (n:ℝ≥0∞)*((⌊8*H/ρ⌋₊+1:ℕ):ℝ≥0∞)^2*
      ((1+4*(1+ENNReal.ofReal (exp 1)))/ENNReal.ofReal (exp (ℓ-2))) := by
  intro U R geom
  have gamma : γ∈Icc 0 (1/100:ℝ) := ⟨cal.cone.1,by linarith only [cal.cone.2]⟩
  obtain ⟨J,inside,net,count⟩ := persistence_complex_net U hρ (fun _ ht => (persistence_cone_bounds cal.horizon gamma cal.shift ht).1)
  apply (persistence_retained_mass π₀ hπ cal hl S hS good low J inside net n d (geom J inside)).trans
  gcongr
  exact_mod_cast count
end SqrtDiffusion.November
