/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNoTripleFlat

/-! Match the two-input chart with the standard reframe at each one of its inputs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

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


end Front
end BGT.Gap.Power.Rotations
