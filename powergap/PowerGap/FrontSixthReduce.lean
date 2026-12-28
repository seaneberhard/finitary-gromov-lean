/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontUpperStage
public import PowerGap.FrontThirdStage
public import PowerGap.FrontStage
public import PowerGap.FrontFourthStage
public import PowerGap.FrontFifthStage
public import PowerGap.FrontSixthStage
public import PowerGap.FrontSixthFine

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/-! A counterexample leaves a block at one of six scales. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

theorem sixth_reduction (old : Earlier H) (prior : Prior Q 1506598 4506600)
    (big : 120000000 ≤ t) (limit : 2^(2^64) ≤ t) (f₁ : H ≤ t) (f₂ : Q ≤ t)
    (bad : ¬ GoalTen t) :
    Remains t 1506598 ∨
    Upper.Remains t 1506598 ∨
    Third.Remains t 1506598 ∨
    Fourth.Remains t 1506598 ∨
    Fifth.Remains t 1506598 ∨
    Sixth.Remains t 1506598 := by
  obtain ⟨x,b⟩ := base_exists big limit
  obtain ⟨_,u,F,f,g,m,e,G,W,_,scale,v⟩ := trouble_ten big bad
  have cost : t^90626669 ≤ u^90626670 :=
    (Nat.pow_le_pow_left scale.lower _).trans (Nat.pow_le_pow_right (lt_of_lt_of_le b.pos scale.lower) (by decide))
  have cap := v.sixth_cap old big f₁ scale.lower
  have fine : W.card ≤ 2^(t^106700000) :=
    v.num.trans (Nat.pow_le_pow_right (by decide) cap.le)
  rcases v.sixth_hit prior b f₂ cost with hit0|hit1|hit2|hit3|hit4|hit5
  · left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit0
    have dim : i*t^53935000 < t^58260000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (second_shape.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,f,g,m,e,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,v.full,ne,lo,
      (Nat.le_add_right _ _).trans hi,second_shape.start b (by decide),(second_shape.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit1
    have dim : i*t^58150000 < t^59813600 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (first_shape.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,f,g,m,e,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,v.full,ne,lo,
      (Nat.le_add_right _ _).trans hi,first_shape.start b (by decide),(first_shape.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit2
    have dim : i*t^59700000 < t^61173000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (third_shape.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,f,g,m,e,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,v.full,ne,lo,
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
    exact ⟨F,f,g,m,e,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,v.full,ne,lo,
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
    exact ⟨F,f,g,m,e,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,v.full,ne,lo,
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
    exact ⟨F,f,g,m,e,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,v.full,ne,lo,
      (Nat.le_add_right _ _).trans hi,sixth_shape.start b (by decide),(sixth_shape.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩

end

end Front
end BGT.Gap.Power.Rotations
