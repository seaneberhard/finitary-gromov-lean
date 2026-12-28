/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontThirdChartEnergy

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Third

/-! Retain the actual purity of the original cut before applying the partial trace. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

theorem weighted_retained {x : A₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ → E}
    (ec : ∑ j, ∑ i, c j i ^ 2 ≤ 1)
    (form : ∀ j, y j = ∑ i, c j i • x i) :
    (∑ j, ‖y j‖^2)^2 ≤ ‖raw x‖*‖raw y‖ := by
  have eq : ∑ j, ‖y j‖^2 = ∑ p : B₀ × A₀, c p.1 p.2 * ⟪x p.2,y p.1⟫ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [form j]
    simp only [sum_inner,real_inner_smul_left]
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun p : B₀ × A₀ => c p.1 p.2)
    (fun p => ⟪x p.2,y p.1⟫)).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) ec).trans ?_
  simp_rw [← raw_energy,← raw_inner]
  exact real_inner_le_norm (raw x) (raw y)

private theorem cubic_bound {p x y : ℝ} (hp : 0 ≤ p) (hx : x^2 ≤ p)
    (h : p^2 ≤ x*y) : p^3 ≤ y^2 := by
  rcases hp.eq_or_lt with e|e
  · rw [← e]
    simpa using sq_nonneg y
  apply le_of_mul_le_mul_left _ e
  calc
    p*p^3 = (p^2)^2 := by ring
    _ ≤ (x*y)^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = x^2*y^2 := mul_pow _ _ _
    _ ≤ p*y^2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)

def groupedRows (x : A₀ × C₀ → E) (i : A₀) : Rows C₀ E := WithLp.toLp 2 fun k => x (i,k)

theorem Mixing.cubic {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (h : Mixing x c y) (balance : ‖raw (groupedRows x)‖^2 ≤ ∑ p, ‖y p‖^2) :
    (∑ p, ‖y p‖^2)^3 ≤ (Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  have e : ∀ j, groupedRows y j = ∑ i, c j i • groupedRows x i := by
    intro j
    ext k
    rw [groupedRows,WithLp.ofLp_sum,Finset.sum_apply]
    exact h.formula j k
  have en : ∑ j, ‖groupedRows y j‖^2 = ∑ p, ‖y p‖^2 := tuple_energy y
  rw [← en] at balance ⊢
  exact (cubic_bound (by positivity) balance (weighted_retained h.weights e)).trans (trace_loss y)

end

/-! In the actual contraction the grouped source has the exact purity charged by its columns. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

theorem TwoIndex.retained (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ‖raw (groupedRows (h.source b₀ u))‖^2 = purity (splitSet o D₀) u := by
  have he (r s : Vacant o → D₀) :
      ⟪groupedRows (h.source b₀ u) r,groupedRows (h.source b₀ u) s⟫ =
        ∑ a, ⟪u ((splitSet o D₀).symm (a,r)),u ((splitSet o D₀).symm (a,s))⟫ := by
    simp only [groupedRows, PiLp.inner_apply, source, pack_inner]
    rw [sum_comm,← (h.coords D₀).symm.sum_comp,Fintype.sum_prod_type]
    rfl
  rw [raw_gram,purity,Fintype.sum_prod_type]
  simp only [he,← real_inner_self_eq_norm_sq,part,sum_inner,inner_sum,pairs,join,
    inner_tmul]
  simp only [sq,sum_mul_sum]
  symm
  exact swap_sums (fun a c z y =>
    ⟪u ((splitSet o D₀).symm (a,y)),u ((splitSet o D₀).symm (a,z))⟫ *
    ⟪u ((splitSet o D₀).symm (c,y)),u ((splitSet o D₀).symm (c,z))⟫)

theorem TwoIndex.cubic (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (en : ∑ l, ‖u l‖^2 ≤ 1) :
    (∑ p, ‖h.combo b₀ u p‖^2)^3 ≤ (finrank ℝ E:ℝ)*‖raw (h.combo b₀ u)‖^2 := by
  rw [Module.finrank_eq_card_basis b₀.toBasis]
  apply (h.mixing b₀ en).cubic
  classical
  have a := twin_norm b₀ o u (rowBasis (Twin o) D₀)
  rw [pack_norm,(h.listed b₀ u).energy] at a
  exact (h.retained b₀ u).le.trans a.ge

end

/-! A large three-slot covariance is impossible when its three individual marginals are small. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

variable {i₀ j₀ : ↥o}

theorem Selected.no_triple_flat (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^61687700) (stop : k+37 ≤ t)
    (h : TwoIndex i₀ j₀)
    (flat : SliceFlat (h.source b₀ x) (3/(finrank ℝ E:ℝ)))
    (across : Across (h.source b₀ x) (3/(finrank ℝ E:ℝ)))
    (support : ∀ j, x j ∈ Pᗮ) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (high : invPower t 7300000 < purity (splitSet o D₀) x)
    (move : Steady (relatives u B) b₀ x (20 * tightTime t k η i)) : False := by
  have mix := h.mixing b₀ en
  have a := twin_norm b₀ o x (rowBasis (Twin o) D₀)
  rw [pack_norm] at a
  have m : ∑ f, ‖twinRows b₀ o x f‖^2 ≤ 1 :=
    a.le.trans ((purity_le _ x).trans (pow_le_one₀ (by positivity) en))
  have l := h.cubic b₀ en
  refine d.no_listed z cap stop (mix.slots (by positivity) flat across) (h.listed b₀ x)
    (twin_support support b₀ o) m (high.trans_eq a.symm) l ((move.twin en o).relax ?_)
  obtain ⟨p₀,_,r₀,_⟩ := d.time_cost z (by omega)
  have tp := (mul_nonneg (by positivity) p₀).trans r₀
  have b := z.test_room.1
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((by linarith : 2*20 ≤ testScale t).trans (le_self_pow₀ (by linarith) (by decide))) tp

end

/-! Match the two-input chart with the standard reframe at each one of its inputs. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

omit [Fintype Ω] [DecidableEq Ω] in
theorem TwoIndex.diff (h : TwoIndex i j) : j.val ≠ i.val :=
  fun e => h.ne (Subtype.ext e.symm)

omit [Fintype Ω] [DecidableEq Ω] in
theorem vacant_ne (r : Vacant o) (i : ↥o) : r.val ≠ i.val :=
  fun e => r.prop (e.symm ▸ i.prop)

def TwoIndex.tail (h : TwoIndex i j) (D₀ : Type) :
    ({l // l ≠ i.val} → D₀) ≃ (Vacant o → D₀) × D₀ where
  toFun g := (fun r => g ⟨r.val,vacant_ne r i⟩,g ⟨j.val,h.diff⟩)
  invFun f k := if e : k.val ∈ o then f.2 else f.1 ⟨k.val,e⟩
  left_inv g := by
    funext k
    by_cases e : k.val ∈ o
    · simp only [dite_eq_left e]
      rcases h.all ⟨k.val,e⟩ with a|a
      · exact (k.prop (congrArg Subtype.val a)).elim
      · exact congrArg g (Subtype.ext (congrArg (fun x : ↥o => x.val) a.symm))
    · exact dite_eq_right e
  right_inv f := by
    apply Prod.ext
    · funext r
      exact dite_eq_right r.prop
    · exact dite_eq_left j.prop

omit [Fintype Ω] [Fintype D₀] in
theorem TwoIndex.combine (h : TwoIndex i j) (a : D₀) (g : {l // l ≠ i.val} → D₀) :
    (h.chart D₀).symm ((a,(h.tail D₀ g).2),(h.tail D₀ g).1) =
      (Sketch.splitAt i.val D₀).symm (a,g) := by
  apply (h.chart D₀).symm_apply_eq.mpr
  have eq (x : Ω → D₀) : h.chart D₀ x =
      (((Sketch.splitAt i.val D₀ x).1,(h.tail D₀ (Sketch.splitAt i.val D₀ x).2).2),
        (h.tail D₀ (Sketch.splitAt i.val D₀ x).2).1) := rfl
  rw [eq,Equiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [Fintype Ω] in
theorem TwoIndex.single (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (g : {l // l ≠ i.val} → D₀) :
    h.source b₀ u (h.tail D₀ g) = reframe (Sketch.splitAt i.val D₀) b₀ u g := by
  simp only [source,reframe,h.combine]

end

/-! The unused input can be bounded by reversing the two-input chart. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

omit [Fintype Ω] [Fintype D₀] in
theorem TwoIndex.flip (h : TwoIndex i j) (a b : D₀) (r : Vacant o → D₀) :
    (h.chart D₀).symm ((a,b),r) = (h.swap.chart D₀).symm ((b,a),r) := by
  have e (x : Ω → D₀) : h.chart D₀ x =
      (((h.swap.chart D₀ x).1.2,(h.swap.chart D₀ x).1.1),(h.swap.chart D₀ x).2) := rfl
  apply (h.chart D₀).symm_apply_eq.mpr
  rw [e,Equiv.apply_symm_apply]

theorem TwoIndex.across (h : TwoIndex i j)
    (flat : SliceFlat (h.swap.source b₀ u) a) : Across (h.source b₀ u) a := by
  intro f
  have r := flat.right (lin b₀ f)
  rw [lin_norm,Fintype.sum_prod_type] at r
  refine le_trans (le_of_eq ?_) r
  refine sum_congr rfl fun y _ => ?_
  rw [pair_norm b₀]
  refine sum_congr rfl fun k _ => ?_
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,source,lin,pack_at,h.flip]

end

end Third
end Front
end BGT.Gap.Power.Rotations
