/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingSelect
public import PowerGap.CrossingCeiling
public import PowerGap.FrontTwentySeventhStage
public import PowerGap.FrontTwentyEighthStage
public import PowerGap.FrontTwentyNinthStage
public import PowerGap.FrontThirtiethStage
public import PowerGap.FrontThirtyFirstStage
public import PowerGap.FrontThirtySecondStage

/-! Reducing a counterexample with arbitrary product-cover centres to a spectral block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes DoubleScreen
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
theorem crossing_reduction (old : Earlier H) (prior : Prior Q 1153847 4153870)
    (xp : DoubleScreen.Scale t x) (base : t ≤ u) (f₁ : H ≤ t) (f₂ : Q ≤ t)
    (dim₀ : finrank ℝ F ≤ t^73407600) (high₀ : 2^(u^100595600) ≤ G.card)
    (num₀ : W.card ≤ 2^(u^100596112)) (packed : Packed G)
    (cover : ∀ U ∈ (symmetric G)^(2^(t^27187999)), ∃ Z ∈ W,
        ‖op U-Z‖ ≤ (((2^(t^27187999):ℕ):ℝ)^100)⁻¹) :
    TwentySeventh.Remains t 1506598 ∨
    TwentyEighth.Remains t 1506598 ∨
    TwentyNinth.Remains t 1506598 ∨
    Thirtieth.Remains t 1506598 ∨
    ThirtyFirst.Remains t 1506598 ∨
    ThirtySecond.Remains t 1506598 := by
  let b := xp.toBase
  have big : 120000000 ≤ t := (by decide : 120000000 ≤ 2000000000).trans xp.many
  have cap := crossing_centres old big f₁ base dim₀ high₀ num₀ packed cover
  have fine : W.card ≤ 2^(t^124000000) :=
    num₀.trans (Nat.pow_le_pow_right (by decide) cap.le)
  have yt : u ≤ t^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 100596112 ≠ 0)).mp
    rw [← pow_mul]
    exact cap.le.trans (Nat.pow_le_pow_right xp.pos (by decide))
  obtain ⟨_,al⟩ := xp.unit base yt
  rcases select_crossing prior xp f₂ dim₀ high₀ packed num₀ cover al with hit1|hit2|hit3|hit4|hit5|hit6
  · left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit1
    have cut : t^70480000 ≤ t^70480008 := Nat.pow_le_pow_right xp.pos (by decide)
    have strong' : PairForce S B (t^70480000) (t^70405000) (t^27187900)
        (duration_p t 1506598 18) _ :=
      ⟨strong.1,fun R sh P hp => strong.2 R sh P (hp.trans cut)⟩
    have dim : i*t^70405000 < t^71300000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (DoubleScreen.piece1.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lt_of_le_of_lt cut lo,
      (Nat.le_add_right _ _).trans hi,DoubleScreen.piece1.start b (by decide),(DoubleScreen.piece1.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong'⟩
  · right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit2
    have dim : i*t^71225000 < t^72150000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (DoubleScreen.piece2.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,DoubleScreen.piece2.start b (by decide),(DoubleScreen.piece2.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit3
    have dim : i*t^72075000 < t^72750000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (DoubleScreen.piece3.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,DoubleScreen.piece3.start b (by decide),(DoubleScreen.piece3.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit4
    have dim : i*t^72675000 < t^73100000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (DoubleScreen.piece4.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,DoubleScreen.piece4.start b (by decide),(DoubleScreen.piece4.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit5
    have dim : i*t^73025000 < t^73300000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (DoubleScreen.piece5.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,DoubleScreen.piece5.start b (by decide),(DoubleScreen.piece5.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    right
    right
    right
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit6
    have dim : i*t^73225000 < t^73407600 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (DoubleScreen.piece6.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,DoubleScreen.piece6.start b (by decide),(DoubleScreen.piece6.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩

end Front
end BGT.Gap.Power.Rotations
