/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPeelPrice

/-! One extraction and a contracting remainder. The same lemma will serve at small and large orders. -/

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


def ResidualBound (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (u : Finset I) (B : I → Rot E) (L : Submodule ℝ (E ⊗[ℝ] F)) (μ : ℝ) :=
  ∀ T, ‖T‖ ≤ 1 → (finrank ℝ E:ℝ)*‖marginal T‖ ≤ 100 →
    ‖L.starProjection T‖ ≤ 1/64 → InPlace b₀ c₀ u B T μ → ‖T‖ ≤ 2/3

def Removal (b₀ : OrthonormalBasis D₀ ℝ E) (c₀ : OrthonormalBasis (Ω → D₀) ℝ F)
    (u : Finset I) (B : I → Rot E) (L : Submodule ℝ (E ⊗[ℝ] F)) (C : Submodule ℝ E)
    (t : ℕ) (μ δ : ℝ) :=
  ∀ ⦃T ε⦄, ‖T‖ ≤ 1 → InPlace b₀ c₀ u B T ε → 0 ≤ ε → tower t 5*ε ≤ μ →
    ∃ H W, H ∈ L ∧ ‖H‖ ≤ 1 ∧ InPlace b₀ c₀ u B H ε ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b₀ c₀ u B W (tower t 5*ε/4) ∧
      ‖firstOp Cᗮ.starProjection (T-H-W)‖ ≤ δ

omit [Nonempty D₀] in
theorem FieldData.one_removal {μ ρ : ℝ} (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^81122800)))
    (ord : Fintype.card Ω ≤ t^13350000)
    (st : BlockStable b₀ c₀ u B (inserts b₀ c₀ J K))
    (res : ResidualBound b₀ c₀ u B (inserts b₀ c₀ J K) μ)
    (cap : Captures (relatives u B) id (t^53935000) ρ δ C)
    (dp : 0 ≤ δ) (pay : μ ≤ ρ) (room : ρ ≤ η*tower t 22840000) :
    Removal b₀ c₀ u B (inserts b₀ c₀ J K) C t μ δ := by
  intro T ε en fix ep cost
  let L := inserts b₀ c₀ J K
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans en
  have zf : InPlace b₀ c₀ u B Z ε := (st.orth b₀ c₀).project b₀ c₀ fix
  have sm := mul_le_mul_of_nonneg_right (cut_factor z.big z.dim) ep
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ ρ := by
    refine le_trans ?_ (cost.trans pay)
    linarith only [sm,ep,mul_nonneg (pow_nonneg (Nat.cast_nonneg (finrank ℝ E)) 4) ep]
  have rp := z.room.2.2.1
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b₀ c₀)
    zn (z.rigid _ keep) ((Nat.zero_le _).trans_lt z.high) (by omega) zf (ok.trans room)
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b₀ c₀ u B W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have o : ‖L.starProjection W‖ ≤ 1/64 :=
    slot_defect (fun _ h => z.insertion_cap ord rank.le h) (proj_mem Lᗮ T) zn
  have wn : ‖W‖ ≤ 2/3 := res W ((first_contract _ _).trans zn)
    (cut_flat W flat) o (fun V hV => (w V hV).trans (by
      linarith only [cost,mul_nonneg (tower_pos t 5).le ep]))
  refine ⟨L.starProjection T,W,proj_mem L T,(L.norm_starProjection_apply_le T).trans en,
    st.project b₀ c₀ fix,wn,w,?_⟩
  have eq : T-L.starProjection T = Z := (starProjection_orthogonal_val _).symm
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  exact (first_capture cap rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)


end Front
end BGT.Gap.Power.Rotations
