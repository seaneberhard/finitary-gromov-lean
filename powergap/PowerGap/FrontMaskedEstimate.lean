/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLowFit

/-! Apply the existing insertion test to the projection captured by the selected window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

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


variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}


variable [Finite I]

theorem Selected.masked_bound (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000) (j : Ω)
    (c₀ : OrthonormalBasis (Ω → D₀) ℝ F) (X : F) (en : ‖X‖ ≤ 1)
    (move : ∀ V ∈ relatives u B, ‖X - liftRot b₀ c₀ V X‖ ≤ tower t 20 * rankTime t k η i) :
    energy (shadow z₀ (fun x => ⟪X,c₀ x⟫)) ≤
      8*links b₀ J K j (shadow z₀ (fun x => ⟪X,c₀ x⟫))+(tower t 10)⁻¹ := by
  let c := tails j D₀
  have m : InPlace b₀ c u B (focusAt b₀ c₀ j X) (tower t 20 * rankTime t k η i) := by
    intro V hv
    unfold c
    rw [← focus_rotate,← map_sub,LinearIsometryEquiv.norm_map]
    exact move V hv
  have n : ‖focusAt b₀ c₀ j X‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have o := (Fintype.card_subtype_le (fun a : Ω => a ≠ j)).trans ord
  obtain ⟨Y,g,e⟩ := d.low_fit z stop ext fix al o n m
  obtain ⟨sm,a⟩ := z.insertion_cost (o.trans
    (Nat.pow_le_pow_right z.room.1 (by decide : (100000:ℕ) ≤ 13350000)))
  have al' : Aligned b₀ z₀ (forbidden J K C) := by rwa [ext.field]
  have r : 8*(4*(finrank ℝ (forbidden J K C):ℝ) +
      Fintype.card ({l // l ≠ j} × UnitIndex J K)) ≤ (finrank ℝ E:ℝ) := by
    rw [ext.field]
    linarith only [a,z.rank_ratio ext.rank,Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)]
  have v := (masked_estimate z.units al' ((Nat.zero_le _).trans_lt z.high) sm r
    (focusAt b₀ c₀ j X) Y g).trans (add_le_add le_rfl e)
  rwa [show entries b₀ j (focusAt b₀ c₀ j X) = fun l => ⟪X,c₀ l⟫ from
    funext (entries_focus b₀ c₀ j X)] at v


end Front
end BGT.Gap.Power.Rotations
