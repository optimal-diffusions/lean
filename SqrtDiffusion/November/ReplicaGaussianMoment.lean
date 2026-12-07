import SqrtDiffusion.November.ReplicaCommonLaw
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem replica_normalize (n : ℕ) (hn₂ : 2≤n) :
    let d := sqrt (2+(2*(n:ℝ)-4))
    let ρ := (sqrt ((n:ℝ)-1))⁻¹
    d⁻¹*sqrt 2=ρ ∧ d⁻¹*sqrt (2*(n:ℝ)-4)=sqrt (1-ρ^2) ∧ d⁻¹*d=1 := by
  intro d ρ
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn₂
  have hn : 0<(n:ℝ)-1 := by linarith
  have hc : 0≤2*(n:ℝ)-4 := by linarith
  have hd : 0<2+(2*(n:ℝ)-4) := by linarith
  have d2 : d^2=2+(2*(n:ℝ)-4) := sq_sqrt hd.le
  have dp : 0<d := sqrt_pos.mpr hd
  have r2 : ρ^2=((n:ℝ)-1)⁻¹ := by dsimp [ρ];rw [inv_pow,sq_sqrt hn.le]
  have r0 : 0≤ρ := by dsimp [ρ];positivity
  have diff : 0≤1-ρ^2 := by rw [r2];apply sub_nonneg.mpr;apply inv_le_one_of_one_le₀;linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨?_,?_,inv_mul_cancel₀ dp.ne'⟩
  · apply (sq_eq_sq₀ (by positivity) r0).mp
    rw [mul_pow,inv_pow,d2,sq_sqrt (by norm_num),r2]
    field_simp [hd.ne',hn.ne']
    ring
  · apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [mul_pow,inv_pow,d2,sq_sqrt hc,sq_sqrt diff,r2]
    field_simp [hd.ne',hn.ne']
    ring

/-- The graph estimate at the integer replica order. The off-diagonal graph gives the integer Nelson correlation. -/
theorem replica_moment (n : ℕ) (hn₂ : 2≤n) (f : E→ℝ≥0∞) (mf : Measurable f) :
    let ρ := (sqrt ((n:ℝ)-1))⁻¹
    let σ := sqrt (1-ρ^2)
    (∫⁻ g,(∫⁻ w,f (ρ • g+σ • w) ∂stdGaussian E)^n ∂stdGaussian E)≤
      ((∫⁻ g,(f g)^2 ∂stdGaussian E)^(1/2:ℝ))^n := by
  intro ρ σ
  let d := sqrt (2+(2*(n:ℝ)-4))
  let F := fun (_ : Fin n) (x : E) => f (d⁻¹ • x)
  have mF i : Measurable (F i) := by dsimp [F];fun_prop
  have sp (j : Fin n×Fin n) : ∃ i k,∀ h,h≠i → h≠k → replicaOffEdge j h=0 :=
    ⟨j.1,j.2,fun h hi hk => by simp [replicaOffEdge,replicaEdge,hi,hk]⟩
  have h := replica_graph_holder (replicaOffEdge (I:=Fin n)) Finset.univ.toList (fun j _ => sp j) F mF
  rw [replica_same_law (by simpa using hn₂),replica_shared_product _ mF] at h
  have row i := replica_shared_row (I:=Fin n) (by simpa using hn₂) (fun x => (F i x)^2) ((mF i).pow_const 2) i
  simp_rw [row] at h
  obtain ⟨c1,c2,c3⟩ := replica_normalize n hn₂
  simpa only [F,Fintype.card_fin,smul_add,smul_smul,show d=sqrt (2+(2*(n:ℝ)-4)) from rfl,
    c1,c2,c3,one_smul,Finset.prod_const,Finset.card_univ,ρ,σ] using h

theorem replica_vector_lp (n : ℕ) (hn₂ : 2≤n) {k : ℝ} (hk : 0<k) (hkn : k≤n)
    (u v : E→E) (mu : Measurable u) (mv : Measurable v) (lv : MemLp v 2 (stdGaussian E))
    (id : ∀ g,u g=∫ w,v ((sqrt ((n:ℝ)-1))⁻¹ • g+sqrt (1-((sqrt ((n:ℝ)-1))⁻¹)^2) • w)
      ∂stdGaussian E) :
    lpNorm u (ENNReal.ofReal k) (stdGaussian E)≤lpNorm v 2 (stdGaussian E) := by
  let G := stdGaussian E
  have np : 0<n := by exact_mod_cast (hk.trans_le hkn)
  have nm : (n:ℝ≥0∞)≠0 := by exact_mod_cast np.ne'
  have hm := replica_moment n hn₂ (fun w => ‖v w‖ₑ) mv.enorm
  have dom : (∫⁻ g,‖u g‖ₑ^n ∂G) ≤ ((∫⁻ g,‖v g‖ₑ^2 ∂G)^(1/2:ℝ))^n := by
    apply le_trans _ hm
    apply lintegral_mono
    intro g
    change ‖u g‖ₑ^n ≤ _
    rw [id g]
    exact pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) n
  have en : eLpNorm u n G≤eLpNorm v 2 G := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal nm (by simp) mu.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) mv.aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast,ENNReal.rpow_natCast,ENNReal.toReal_ofNat,ENNReal.rpow_two]
    rw [one_div (n:ℝ)]
    apply (ENNReal.rpow_le_rpow dom (by positivity : 0≤((n:ℝ))⁻¹)).trans_eq
    rw [←ENNReal.rpow_natCast_mul,mul_inv_cancel₀ (by exact_mod_cast np.ne'),ENNReal.rpow_one]
  rw [←toReal_eLpNorm,←toReal_eLpNorm]
  apply ENNReal.toReal_mono lv.eLpNorm_ne_top
  apply le_trans _ en
  apply eLpNorm_le_eLpNorm_of_exponent_le
  exact_mod_cast (show ENNReal.ofReal k≤ENNReal.ofReal (n:ℝ) from ENNReal.ofReal_le_ofReal hkn)
end SqrtDiffusion.November
