/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.StrideSelect
public import PowerGap.StrideCeiling
public import PowerGap.FrontSeventeenthStage
public import PowerGap.FrontEighteenthStage
public import PowerGap.FrontNineteenthStage
public import PowerGap.FrontTwentiethStage
public import PowerGap.FrontTwentyFirstStage

/-! Reducing a counterexample with arbitrary product-cover centres to a spectral block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes Runway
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
theorem refined_reduction (old : Earlier H) (prior : Prior Q 1195220 4195244)
    (xp : Runway.Scale t x) (base : t ≤ u) (f₁ : H ≤ t) (f₂ : Q ≤ t)
    (dim₀ : finrank ℝ F ≤ t^69329400) (high₀ : 2^(u^96517400) ≤ G.card)
    (num₀ : W.card ≤ 2^(u^96517912)) (packed : Packed G)
    (cover : ∀ U ∈ (symmetric G)^(2^(t^27187999)), ∃ Z ∈ W,
        ‖op U-Z‖ ≤ (((2^(t^27187999):ℕ):ℝ)^100)⁻¹) :
    Seventeenth.Remains t 1506598 ∨
    Eighteenth.Remains t 1506598 ∨
    Nineteenth.Remains t 1506598 ∨
    Twentieth.Remains t 1506598 ∨
    TwentyFirst.Remains t 1506598 := by
  let b := xp.toBase
  have big : 120000000 ≤ t := (by decide : 120000000 ≤ 2000000000).trans xp.many
  have cap := refined_centres old big f₁ base dim₀ high₀ num₀ packed cover
  have fine : W.card ≤ 2^(t^117000000) :=
    num₀.trans (Nat.pow_le_pow_right (by decide) cap.le)
  have yt : u ≤ t^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 96517912 ≠ 0)).mp
    rw [← pow_mul]
    exact cap.le.trans (Nat.pow_le_pow_right xp.pos (by decide))
  obtain ⟨_,al⟩ := xp.unit base yt
  rcases select_refined prior xp f₂ dim₀ high₀ packed num₀ cover al with hit1|hit2|hit3|hit4|hit5
  · left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit1
    have dim : i*t^65925000 < t^67760000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (Runway.piece1.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,Runway.piece1.start b (by decide),(Runway.piece1.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit2
    have dim : i*t^67685000 < t^68590000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (Runway.piece2.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,Runway.piece2.start b (by decide),(Runway.piece2.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit3
    have dim : i*t^68515000 < t^69000000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (Runway.piece3.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,Runway.piece3.start b (by decide),(Runway.piece3.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit4
    have dim : i*t^68925000 < t^69220000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (Runway.piece4.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,Runway.piece4.start b (by decide),(Runway.piece4.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    right
    right
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit5
    have dim : i*t^69145000 < t^69329400 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (Runway.piece5.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,Runway.piece5.start b (by decide),(Runway.piece5.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩

end Front
end BGT.Gap.Power.Rotations
