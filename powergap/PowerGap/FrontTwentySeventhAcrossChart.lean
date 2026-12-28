/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhChartEnergy

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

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

def groupedRows (x : A₀ × C₀ → E) (i : A₀) : Rows C₀ E := WithLp.toLp 2 fun k => x (i,k)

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

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
