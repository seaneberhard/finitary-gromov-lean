/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.RampSelect
public import PowerGap.RampCeiling
public import PowerGap.FrontSeventhStage
public import PowerGap.FrontEighthStage
public import PowerGap.FrontNinthStage
public import PowerGap.FrontTenthStage
public import PowerGap.FrontEleventhStage

/-! Reducing a counterexample with arbitrary product-cover centres to a spectral block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes Relay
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
theorem larger_reduction (old : Earlier H) (prior : Prior Q 1285715 4285740)
    (xp : Relay.Scale t x) (base : t ≤ u) (f₁ : H ≤ t) (f₂ : Q ≤ t)
    (dim₀ : finrank ℝ F ≤ t^66459580) (high₀ : 2^(u^93647590) ≤ G.card)
    (num₀ : W.card ≤ 2^(u^93648102)) (packed : Packed G)
    (cover : ∀ U ∈ (symmetric G)^(2^(t^27187999)), ∃ Z ∈ W,
        ‖op U-Z‖ ≤ (((2^(t^27187999):ℕ):ℝ)^100)⁻¹) :
    Seventh.Remains t 1506598 ∨
    Eighth.Remains t 1506598 ∨
    Ninth.Remains t 1506598 ∨
    Tenth.Remains t 1506598 ∨
    Eleventh.Remains t 1506598 := by
  let b := xp.toBase
  have big : 120000000 ≤ t := (by decide : 120000000 ≤ 2000000000).trans xp.many
  have cap := large_centres old big f₁ base dim₀ high₀ num₀ packed cover
  have fine : W.card ≤ 2^(t^112000000) :=
    num₀.trans (Nat.pow_le_pow_right (by decide) cap.le)
  have yt : u ≤ t^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 93648102 ≠ 0)).mp
    rw [← pow_mul]
    exact cap.le.trans (Nat.pow_le_pow_right xp.pos (by decide))
  obtain ⟨_,al⟩ := xp.unit base yt
  rcases select_large prior xp f₂ dim₀ high₀ packed num₀ cover al with hit1|hit2|hit3|hit4|hit5
  · left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit1
    have dim : i*t^62925000 < t^64380000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (Relay.piece1.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,Relay.piece1.start b (by decide),(Relay.piece1.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit2
    have dim : i*t^64305000 < t^65250000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (Relay.piece2.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,Relay.piece2.start b (by decide),(Relay.piece2.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit3
    have dim : i*t^65175000 < t^65820000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (Relay.piece3.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,Relay.piece3.start b (by decide),(Relay.piece3.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    right
    left
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit4
    have dim : i*t^65745000 < t^66200000 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (Relay.piece4.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,Relay.piece4.start b (by decide),(Relay.piece4.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩
  · right
    right
    right
    right
    obtain ⟨i,K,k₁,k₂,k₃,S,B,L,R,_,ne,lo,hi,tr,strong⟩ := hit5
    have dim : i*t^66125000 < t^66459580 :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_left (lt_of_le_of_lt (Nat.zero_le _) lo)) hi
    have top := (Relay.piece5.ready_at (w:=1506598) (j:=18) b dim (by decide)).2
    exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,G,W,K,k₁,k₂,k₃,S,B,L,R,_,_,big,by decide,by decide,fine,cover,ne,lo,
      (Nat.le_add_right _ _).trans hi,Relay.piece5.start b (by decide),(Relay.piece5.ratio b i).2,
      top.trans (div_le_self (by positivity) (by norm_num)),tr,strong⟩

end Front
end BGT.Gap.Power.Rotations
