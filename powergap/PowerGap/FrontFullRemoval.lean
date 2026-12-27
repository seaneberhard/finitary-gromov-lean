/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontHighResidual

/-! Removing one slot for the original alphabet, at all required orders using a single basis. -/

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



def ReductionAt (b₀ : OrthonormalBasis D₀ ℝ E)
    (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E)
    (Q : Submodule ℝ E) (t : ℕ) (μ δ : ℝ) : Prop :=
  ∀ {Ω F : Type} [Fintype Ω] [DecidableEq Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], Fintype.card Ω ≤ t^13350000 →
      ∀ c₀ : OrthonormalBasis (Ω → D₀) ℝ F,
        Removal b₀ c₀ s B (inserts b₀ c₀ J K) Q t μ δ

variable [Finite I] {z₁ : Finset D₀}

theorem Selected.full_removal (d : Selected t k (t^58687700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (fix : Fixed (relatives u B) id C.starProjection (tightTime t k η i))
    (al : Aligned b₀ z₀ C) (g : Aligned b₀ z₁ P)
    (cap : Captures (relatives s B) id (t^53935000) (clockAt t η k) δ Q) (dp : 0 ≤ δ) :
    ReductionAt b₀ s B J K Q t (clockAt t η k) δ := by
  intro Ω F _ _ _ _ _ ord c T ε en mo ep cost
  have st := inserts_stable b₀ c z.left z.right
  refine z.one_removal (stay z.ne _) ord st ?_ cap dp le_rfl
    (z.later (by omega : k ≤ t)).2.1 en mo ep cost
  intro Y n f l m
  have price := (rank_range (k:=k) z.big z.room.2.1.le d.step.le).1
  exact d.high_residual z stop ext fix al g ord c Y n f l
    (fun V hv => (m V (rel_sub d.sub.1 hv)).trans price)

theorem FieldData.full_removal (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (cap : Captures (relatives s B) id (t^53935000) (clockAt t η k) δ Q) (dp : 0 ≤ δ) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
      ReductionAt b s B J K Q t (clockAt t η k) δ := by
  have : NeZero (finrank ℝ E) := ⟨(lt_of_le_of_lt (Nat.zero_le _) z.high).ne'⟩
  obtain ⟨i,u,P,d⟩ := z.rank_choice k (t^58687700)
  obtain ⟨C,ext,fix,_⟩ := d.tight z le_rfl (by omega)
  obtain ⟨b,a,e,x,y⟩ := align_two ext.le
  exact ⟨b,d.full_removal z stop ext fix x y cap dp⟩

end Front
end BGT.Gap.Power.Rotations
