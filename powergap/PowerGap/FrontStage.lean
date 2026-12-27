/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCap

/-! The full data retained at the dimension-to-length ratio 15/7. The fine count is smaller than the square of every allowed block dimension. -/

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

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

open Submodule
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [DecidableEq (Rot F)]
    {G : Finset (Rot F)} {W : Finset (F →L[ℝ] F)} {s₀ : Finset ↥G} {B₀ : ↥G → Rot E}

structure Stage (t w : ℕ) (G : Finset (Rot F)) (W : Finset (F →L[ℝ] F))
    (s : Finset ↥G) (B : ↥G → Rot E) (L R : E →ₗᵢ[ℝ] F) (δ ρ : ℝ) : Prop where
  big : 120000000 ≤ t
  index : 1500000 ≤ w
  ceiling : w ≤ 1520000
  data : Case G W (2^(t^27187999)) (t^58260000) (t^85448000) (t^100292480)
  labels : s.Nonempty
  large : t^54000000 < finrank ℝ E
  dim : finrank ℝ E ≤ t^58260000
  base : (tower t 27187998)⁻¹ ≤ δ
  ratio : tower t 22851999 * δ ≤ ρ
  top : ρ ≤ ((duration_p t w 18:ℝ)^24)⁻¹
  link : Tracks s (fun i => (i:Rot F)) B L R δ
  test : Force s B (t^54000000) (t^53935000) (t^27187900) (duration_p t w 18) ρ

def Remains (t w : ℕ) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (_ : DecidableEq (Rot F))
    (G : Finset (Rot F)) (W : Finset (F →L[ℝ] F))
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Finset ↥G) (B : ↥G → Rot E)
    (L R : E →ₗᵢ[ℝ] F) (δ ρ : ℝ), Stage t w G W s B L R δ ρ

omit [FiniteDimensional ℝ E] in
theorem Case.stage (old : Earlier H) (prior : Prior Q w z)
    (profile : Profile 58260000 27188000 w z 18 53935000 22852000)
    (range : 1500000 ≤ w ∧ w ≤ 1520000) (b : Base t x)
    (f₁ : H ≤ t) (f₂ : Q ≤ t) (base : t ≤ u)
    (v : Case G W (2^(t^27187999)) (t^58260000) (u^85448000) (u^85448004)) :
    Remains t w := by
  have size : t^85448000 ≤ u^85448000 := Nat.pow_le_pow_left base _
  have num := v.cap old b.big f₁ base
  have data : Case G W (2^(t^27187999)) (t^58260000) (t^85448000) (t^100292480) :=
    ⟨v.dim,(Nat.pow_le_pow_right (by decide) size).trans v.high,
      v.num.trans (Nat.pow_le_pow_right (by decide) num.le),v.packed,v.full⟩
  obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ :=
    v.choose_block_p prior profile b f₂ size
  obtain ⟨d₁,d₂,d₃⟩ := margins_p b profile (by
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi :
      i*t^53935000 < t^58260000)
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,b.big,range.1,range.2,data,ne,lo,
    (Nat.le_add_right _ _).trans hi,d₁,d₂,d₃,tr,strong⟩


end Front
end BGT.Gap.Power.Rotations
