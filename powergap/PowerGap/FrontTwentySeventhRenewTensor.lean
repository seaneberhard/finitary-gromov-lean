/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhRenewPrice

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The tensor used in the high-order estimate, with an extra bound. -/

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

variable [FiniteDimensional ℝ F] {T₀ Y₀ X₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}
  {c₀ : OrthonormalBasis (Ω → D₀) ℝ F} {Q : Submodule ℝ E}

omit [Nonempty D₀] in
theorem Selected.flat_tensor (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η)
    (ord : Fintype.card Ω ≤ t^12992000)
    (mass : 2/3 ≤ ‖T₀‖) (en : ‖T₀‖ ≤ 1)
    (flat : (finrank ℝ E:ℝ)*‖marginal T₀‖ ≤ 100)
    (defect : ‖(inserts b₀ c₀ J K).starProjection T₀‖ ≤ 1/64)
    (move : InPlace b₀ c₀ u B T₀ ε) :
    ∃ x : (Ω → D₀) → E, (∑ j, ‖x j‖^2 ≤ 1) ∧
      (∀ j, x j ∈ Pᗮ) ∧
      (∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y)) ∧
      Steady (relatives u B) b₀ x (2*(ε+4*rankTime t k η i)) ∧
      (∀ C : Submodule ℝ E, (finrank ℝ E:ℝ)*(∑ j, ‖(extra P C).starProjection (x j)‖^2) ≤
        400*((finrank ℝ (extra P C):ℝ)+Fintype.card Ω)) ∧
      Spread (t^70405000) (mat (raw x)) := by
  let L := inserts b₀ c₀ J K
  let Y := jointPart L P T₀
  have a := z.insertion_angle ord d.rank b₀ c₀
  have e : ‖T₀-Y‖ ≤ 1/8 := (joint_close a T₀).trans (by
    linarith only [defect,z.projection_cap d.rank flat])
  have f : InPlace b₀ c₀ u B Y (ε+4*rankTime t k η i) := by
    intro V hv
    have g : commError P.starProjection V ≤ rankTime t k η i := d.fixed V hv
    exact (joint_move a (S₀:=liftRot b₀ c₀ V)
      (d.stable_inserts z b₀ c₀ V hv) g T₀ en).trans (add_le_add (move V hv) le_rfl)
  refine ⟨readRows c₀ Y,?_,fun j => joint_right L P T₀ (c₀ j),
    inserts_orth b₀ c₀ (joint_left L P T₀),read_steady f,?_,?_⟩
  · rw [read_energy]
    exact pow_le_one₀ (norm_nonneg _) ((joint_norm _ _ _).trans en)
  · exact joint_flat z.units ((Nat.zero_le _).trans_lt z.high) (z.insertion_cost ord).1 a en flat
  exact spread_after c₀ mass (flat_room z.big z.high (norm_nonneg _) flat) e
end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
