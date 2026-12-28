/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.PairedGrid

/-! Using the improved product estimate at five successive block sizes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch ShortProbes TwoWindow
set_option exponentiation.threshold 400000000

theorem TwoWindow.piece0 : Shape 69000000 68920000 27097000 := by
  constructor <;> decide

theorem TwoWindow.piece1 : Shape 69500000 68925000 26603170 := by
  constructor <;> decide

theorem TwoWindow.piece2 : Shape 69900000 69425000 26703340 := by
  constructor <;> decide

theorem TwoWindow.piece3 : Shape 70250000 69825000 26753510 := by
  constructor <;> decide

theorem TwoWindow.piece4 : Shape 70500000 70175000 26853680 := by
  constructor <;> decide

theorem TwoWindow.piece5 : Shape 70688800 70425000 26915050 := by
  constructor <;> decide

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

variable {Q i : ℕ}

variable [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
    {G : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}
set_option maxHeartbeats 1400000 in
theorem select_paired (prior : Prior Q 1176471 4176495) (scale : TwoWindow.Scale t x)
    (floor : Q ≤ t) (dim : finrank ℝ E ≤ t^70688800)
    (high : 2^l ≤ G.card) (packed : Packed G) (nu : W.card ≤ 2^c)
    (cover : ∀ U ∈ (symmetric G)^(TwoWindow.long t), ∃ Z ∈ W, ‖op U - Z‖ ≤ ((TwoWindow.long t:ℝ)^100)⁻¹)
    (u₀ : TwoWindow.Allowance t u l c) :
    PairHit (splitSchedule scale.toBase TwoWindow.piece1) (t^69000000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule scale.toBase TwoWindow.piece2) (t^69500000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule scale.toBase TwoWindow.piece3) (t^69900000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule scale.toBase TwoWindow.piece4) (t^70250000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule scale.toBase TwoWindow.piece5) (t^70500000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) := by
  let b := scale.toBase
  have g := TwoWindow.profile
  have s := b.span_p g
  let δ := ((duration_p t 1506598 18:ℝ)^24)⁻¹
  have pos : 0 ≤ δ := by unfold δ; positivity
  have big : 80000 ≤ (duration_p t 1506598 18:ℝ) := s.casts.2.2.2.1
  have bp : 80000 ≤ duration_p t 1506598 18 := by exact_mod_cast big
  have tp := b.pos
  by_contra fail
  have m0 : ¬ Hit (splitSchedule b TwoWindow.piece0) (t^69000000) (t^27187900)
      (duration_p t 1506598 18) G.attach (fun i => (i:Rot E)) := by
    rintro ⟨i,K,k₁,k₂,k₃,T,Z,L,R,_,_,lo,hi,_⟩
    exact lo.not_ge ((Nat.le_add_right _ _).trans hi)
  obtain ⟨m1,fail⟩ := not_or.mp fail
  obtain ⟨m2,fail⟩ := not_or.mp fail
  obtain ⟨m3,fail⟩ := not_or.mp fail
  obtain ⟨m4,fail⟩ := not_or.mp fail
  have m5 := fail
  have layer0 : LayerBound G.attach (fun i => (i:Rot E)) (t^69000000) (t^69000000)
      (t^68920000) (t^27187900) (duration_p t 1506598 18) 0 3
      ((splitSchedule scale.toBase TwoWindow.piece0).δ 0) (2*(δ/1024)) := first_bound (σ:=δ/1024) m0 bp (fun i idx => by
    obtain ⟨p,u⟩ := TwoWindow.piece0.precise b idx (by decide) big
    exact ⟨p,u.trans (by change δ/4096 ≤ _; linarith only [pos])⟩)
    (Nat.pow_le_pow_right tp (by decide))
  have size1 := TwoWindow.piece1.next_size (σ:=δ/256) (z:=68920000) (e':=68919999)
    TwoWindow.piece0 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/256 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/256); linarith only [pos])
  have layer1 : LayerBound G.attach (fun i => (i:Rot E)) (t^69500000) (t^69000000)
      (t^68919999) (t^27187900) (duration_p t 1506598 18) 1 6
      ((splitSchedule scale.toBase TwoWindow.piece1).δ 0) (2*(δ/256)) := size1.grow (k:=0) (c:=3)
    (by rw [show (δ/256)/2=2*(δ/1024) by ring]; exact layer0) m1
  have size2 := TwoWindow.piece2.next_size (σ:=δ/64) (z:=68919999) (e':=68919998)
    TwoWindow.piece1 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/64 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/64); linarith only [pos])
  have layer2 : LayerBound G.attach (fun i => (i:Rot E)) (t^69900000) (t^69000000)
      (t^68919998) (t^27187900) (duration_p t 1506598 18) 2 9
      ((splitSchedule scale.toBase TwoWindow.piece2).δ 0) (2*(δ/64)) := size2.grow (k:=1) (c:=6)
    (by rw [show (δ/64)/2=2*(δ/256) by ring]; exact layer1) m2
  have size3 := TwoWindow.piece3.next_size (σ:=δ/16) (z:=68919998) (e':=68919997)
    TwoWindow.piece2 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/16 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/16); linarith only [pos])
  have layer3 : LayerBound G.attach (fun i => (i:Rot E)) (t^70250000) (t^69000000)
      (t^68919997) (t^27187900) (duration_p t 1506598 18) 3 12
      ((splitSchedule scale.toBase TwoWindow.piece3).δ 0) (2*(δ/16)) := size3.grow (k:=2) (c:=9)
    (by rw [show (δ/16)/2=2*(δ/64) by ring]; exact layer2) m3
  have size4 := TwoWindow.piece4.next_size (σ:=δ/4) (z:=68919997) (e':=68919996)
    TwoWindow.piece3 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/4 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/4); linarith only [pos])
  have layer4 : LayerBound G.attach (fun i => (i:Rot E)) (t^70500000) (t^69000000)
      (t^68919996) (t^27187900) (duration_p t 1506598 18) 4 15
      ((splitSchedule scale.toBase TwoWindow.piece4).δ 0) (2*(δ/4)) := size4.grow (k:=3) (c:=12)
    (by rw [show (δ/4)/2=2*(δ/16) by ring]; exact layer3) m4
  have size5 := TwoWindow.piece5.next_size (σ:=δ) (z:=68919996) (e':=68919995)
    TwoWindow.piece4 b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ); linarith only [pos])
  have layer5 : LayerBound G.attach (fun i => (i:Rot E)) (t^70688800) (t^69000000)
      (t^68919995) (t^27187900) (duration_p t 1506598 18) 5 18
      ((splitSchedule scale.toBase TwoWindow.piece5).δ 0) (2*(δ)) := size5.grow (k:=4) (c:=15)
    (by rw [show (δ)/2=2*(δ/4) by ring]; exact layer4) m5
  have exp := (Nat.mul_pos (u₀.pos scale) (pow_pos scale.pos _)).trans_le u₀.high
  have nt : Nontrivial E := nontrivial_of_letters high exp
  obtain ⟨fees⟩ := u₀.fees scale
  have ap := (add_le_add scale.rescale (le_refl (2*(2*δ)))).trans s.other.1
  have last : ((2:ℝ)^(8*t^27118765))⁻¹+((2:ℝ)^(8*t^27118765))⁻¹ ≤
      invPower (t^70688800) 300 := by
    rw [s.casts.2.2.2.2]
    exact scale.last
  exact (scale.grid prior floor).no_cheap_chain scale.high (scale.window u₀)
    (scale.rich u) (u₀.sum_cost scale) dim scale.duration.1 (fees.carries dim nu cover)
    ap s.casts.2.2.2.2 last scale.duration.2 high exp packed (show t^70688800 ≤ t^1768805*t^68919995 by rw [← pow_add])
    (by positivity) (splitSchedule b TwoWindow.piece5).initial (u₀.high_cost scale) layer5

end Front
end BGT.Gap.Power.Rotations
