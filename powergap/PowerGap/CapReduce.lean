/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CapSelect
public import PowerGap.CapCeiling
public import PowerGap.CapRowFirst
public import PowerGap.CapRowUpper
public import PowerGap.CapRowThird
public import PowerGap.CapRowFourth
public import PowerGap.CapRowFifth
public import PowerGap.CapRowSixth

/-! Reducing a counterexample with arbitrary product-cover centres to a spectral block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes Budget
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

variable [FiniteDimensional ℝ F] [DecidableEq (Rot F)] {G : Finset (Rot F)}
  {W : Finset (F →L[ℝ] F)}

set_option maxHeartbeats 1200000 in
theorem cover_reduction (old : Earlier H) (prior : Prior Q 1506598 4506600)
    (xp : Budget.Scale t x) (base : t ≤ u) (f₁ : H ≤ t) (f₂ : Q ≤ t)
    (dim₀ : finrank ℝ F ≤ t^63438669) (high₀ : 2^(u^90626670) ≤ G.card)
    (num₀ : W.card ≤ 2^(u^90627182)) (packed : Packed G)
    (cover : ∀ U ∈ (symmetric G)^(2^(t^27187999)), ∃ Z ∈ W,
        ‖op U-Z‖ ≤ (((2^(t^27187999):ℕ):ℝ)^100)⁻¹) :
    CoverRemainder t 1506598 ∨
    Upper.CoverRemainder t 1506598 ∨
    Third.CoverRemainder t 1506598 ∨
    Fourth.CoverRemainder t 1506598 ∨
    Fifth.CoverRemainder t 1506598 ∨
    Sixth.CoverRemainder t 1506598 := by
  let b := xp.toBase
  have big : 120000000 ≤ t := (by decide : 120000000 ≤ 2000000000).trans xp.many
  have cap := cap_centres old big f₁ base dim₀ high₀ num₀ packed cover
  have fine : W.card ≤ 2^(t^106700000) :=
    num₀.trans (Nat.pow_le_pow_right (by decide) cap.le)
  have yt : u ≤ t^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 90627182 ≠ 0)).mp
    rw [← pow_mul]
    exact cap.le.trans (Nat.pow_le_pow_right xp.pos (by decide))
  obtain ⟨_,al⟩ := xp.unit base yt
  rcases select_six prior xp f₂ dim₀ high₀ packed num₀ cover al with hit0|hit1|hit2|hit3|hit4|hit5
  · left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit0
    have dim : i*t^53935000 < t^58260000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (second_shape.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,second_shape.start b (by decide),(second_shape.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit1
    have dim : i*t^58150000 < t^59813600 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (first_shape.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,first_shape.start b (by decide),(first_shape.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit2
    have dim : i*t^59700000 < t^61173000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (third_shape.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,third_shape.start b (by decide),(third_shape.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit3
    have dim : i*t^61101000 < t^62330000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (fourth_shape.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,fourth_shape.start b (by decide),(fourth_shape.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit4
    have dim : i*t^62258000 < t^63022000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (fifth_shape.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,fifth_shape.start b (by decide),(fifth_shape.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    right
    right
    right
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit5
    have dim : i*t^62950000 < t^63438669 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (sixth_shape.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,sixth_shape.start b (by decide),(sixth_shape.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩

end Front
end BGT.Gap.Power.Rotations
