/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSliceTest

/-! Masking both inputs amounts to retaining a subset of the already projected slices. -/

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


variable [DecidableEq D₀] {z₀ : Finset D₀}


omit [Fintype Ω] in
theorem TwoIndex.pair (h : TwoIndex i j) : o = {j.val,i.val} := by
  ext l
  rw [mem_insert,mem_singleton]
  constructor
  · intro l₀
    rcases h.all ⟨l,l₀⟩ with e|e
    · exact Or.inr (congrArg Subtype.val e)
    · exact Or.inl (congrArg Subtype.val e)
  rintro (rfl|rfl)
  · exact j.prop
  exact i.prop

omit [Fintype Ω] [Fintype D₀] [FiniteDimensional ℝ E] in
theorem TwoIndex.gate (h : TwoIndex i j) (z₀ : Finset D₀) (v : (Ω → D₀) → E)
    (x : Ω → D₀) :
    screened z₀ o v x = Sketch.gate z₀ (x j) • screened z₀ {i.val} v x := by
  have a : j.val ∉ ({i.val} : Finset Ω) := by simp [h.diff]
  have e : walshMask z₀ o x = Sketch.gate z₀ (x j) * walshMask z₀ {i.val} x := by
    unfold walshMask
    exact (congrArg (fun l : Finset Ω => ∏ k ∈ l, Sketch.gate z₀ (x k)) h.pair).trans
      (prod_insert a)
  rw [screened,e,mul_smul]
  rfl

omit [Fintype Ω] [FiniteDimensional ℝ E] in
theorem TwoIndex.masked (h : TwoIndex i j) (z₀ : Finset D₀) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (g : {l // l ≠ i.val} → D₀) :
    h.source b₀ (screened z₀ o u) (h.tail D₀ g) =
      Sketch.gate z₀ (g ⟨j.val,h.diff⟩) •
        reframe (Sketch.splitAt i.val D₀) b₀ (screened z₀ {i.val} u) g := by
  have a (l : D₀) : (Sketch.splitAt i.val D₀).symm (l,g) j.val = g ⟨j.val,h.diff⟩ :=
    congrArg (fun e => e.2 ⟨j.val,h.diff⟩) ((Sketch.splitAt i.val D₀).apply_symm_apply (l,g))
  rw [h.single]
  simp only [reframe,pack,h.gate z₀ u,a,smul_sum,TensorProduct.smul_tmul,tmul_smul]


end Front
end BGT.Gap.Power.Rotations
