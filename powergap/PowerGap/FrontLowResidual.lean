/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontJointTensor

/-! Low-order tensors with small insertion defect and a flat first marginal have norm below two thirds. -/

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


theorem Selected.joint_price (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (fee : 4*ε ≤ pairScale t * rankTime t k η i) :
    2*(ε+4*rankTime t k η i) ≤ pairScale t*rankTime t k η i := by
  have p := (d.time_cost z stop).1
  linarith only [fee,p,mul_le_mul_of_nonneg_right (pair_room z.big).1 p]

variable [Finite I]

theorem Selected.low_residual (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C)
    (ord : Fintype.card Ω ≤ t^100000)
    (en : ‖T₀‖ ≤ 1) (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100)
    (defect : ‖(inserts b₀ c₀ J K).starProjection T₀‖ ≤ 1/64)
    (move : InPlace b₀ c₀ u B T₀ ε)
    (fee : 4*ε ≤ pairScale t*rankTime t k η i) :
    ‖T₀‖ ≤ 2/3 := by
  by_contra! h
  have o := ord.trans (Nat.pow_le_pow_right z.room.1 (by decide : (100000:ℕ) ≤ 13350000))
  obtain ⟨x,l,s,f,m,g⟩ := d.joint_tensor z o h.le en flat defect move
  exact d.no_harmonic z stop ext fix al l s f
    (m.relax (d.joint_price z (by omega) fee)) ord g


end Front
end BGT.Gap.Power.Rotations
