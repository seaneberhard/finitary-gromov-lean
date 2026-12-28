/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLayerSize
public import PowerGap.FrontLayerBudget
public import PowerGap.FrontFifthHit

/-! Successive choices of a block yield one of the required tests. -/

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

theorem sixth_shape : Shape 63438669 62950000 26689841 := by
  constructor <;> decide

theorem sixth_profile :
    Profile 63438669 27188000 1506598 4506600 18 53934995 17675326 := by
  constructor <;> decide

variable [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
    {G : Finset (Rot E)} {W : Finset (E →L[ℝ] E)}

theorem Case.sixth_hit (prior : Prior Q 1506598 4506600) (b : Base t x)
    (floor : Q ≤ t) (v : Case G W (2^(t^27187999)) (t^63438669) l c)
    (cost : t^90626669 ≤ l) :
    Hit (splitSchedule b second_shape) (t^54000000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule b first_shape) (t^58260000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule b third_shape) (t^59813600) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule b fourth_shape) (t^61173000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule b fifth_shape) (t^62330000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) ∨
    PairHit (splitSchedule b sixth_shape) (t^63022000) (t^27187900) (duration_p t 1506598 18)
        G.attach (fun i => (i:Rot E)) := by
  have g := sixth_profile
  have s := b.span_p g
  have len := use_length_p b g
  have base : duration_p t 1506598 18 ≤ 2^(t^27187999) :=
    (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans len)
  let δ := ((duration_p t 1506598 18:ℝ)^24)⁻¹
  have pos : 0 ≤ δ := by unfold δ; positivity
  have big : 80000 ≤ (duration_p t 1506598 18:ℝ) := s.casts.2.2.2.1
  have bp : 80000 ≤ duration_p t 1506598 18 := by exact_mod_cast big
  have tp := b.pos
  by_contra fail
  obtain ⟨m0,fail⟩ := not_or.mp fail
  obtain ⟨m1,fail⟩ := not_or.mp fail
  obtain ⟨m2,fail⟩ := not_or.mp fail
  obtain ⟨m3,fail⟩ := not_or.mp fail
  obtain ⟨m4,fail⟩ := not_or.mp fail
  have m5 := fail
  have layer0 : LayerBound G.attach (fun i => (i:Rot E)) (t^58260000) (t^54000000)
      (t^53935000) (t^27187900) (duration_p t 1506598 18) 0 3
      ((splitSchedule b second_shape).δ 0) (2*(δ/1024)) := first_bound (σ:=δ/1024) m0 bp (fun i idx => by
    obtain ⟨p,u⟩ := second_shape.precise b idx (by decide) big
    exact ⟨p,u.trans (by change δ/4096 ≤ _; linarith only [pos])⟩)
    (Nat.pow_le_pow_right tp (by decide))
  have size1 := first_shape.next_size (σ:=δ/256) (z:=53935000) (e':=53934999)
    second_shape b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/256 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/256); linarith only [pos])
  have layer1 : LayerBound G.attach (fun i => (i:Rot E)) (t^59813600) (t^54000000)
      (t^53934999) (t^27187900) (duration_p t 1506598 18) 1 6
      ((splitSchedule b first_shape).δ 0) (2*(δ/256)) := size1.grow (k:=0) (c:=3)
    (by rw [show (δ/256)/2=2*(δ/1024) by ring]; exact layer0) m1
  have size2 := third_shape.next_size (σ:=δ/64) (z:=53934999) (e':=53934998)
    first_shape b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/64 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/64); linarith only [pos])
  have layer2 : LayerBound G.attach (fun i => (i:Rot E)) (t^61173000) (t^54000000)
      (t^53934998) (t^27187900) (duration_p t 1506598 18) 2 9
      ((splitSchedule b third_shape).δ 0) (2*(δ/64)) := size2.grow (k:=1) (c:=6)
    (by rw [show (δ/64)/2=2*(δ/256) by ring]; exact layer1) m2
  have size3 := fourth_shape.next_size (σ:=δ/16) (z:=53934998) (e':=53934997)
    third_shape b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/16 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/16); linarith only [pos])
  have layer3 : LayerBound G.attach (fun i => (i:Rot E)) (t^62330000) (t^54000000)
      (t^53934997) (t^27187900) (duration_p t 1506598 18) 3 12
      ((splitSchedule b fourth_shape).δ 0) (2*(δ/16)) := size3.grow (k:=2) (c:=9)
    (by rw [show (δ/16)/2=2*(δ/64) by ring]; exact layer2) m3
  have size4 := fifth_shape.next_size (σ:=δ/4) (z:=53934997) (e':=53934996)
    fourth_shape b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ/4 ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ/4); linarith only [pos])
  have layer4 : LayerBound G.attach (fun i => (i:Rot E)) (t^63022000) (t^54000000)
      (t^53934996) (t^27187900) (duration_p t 1506598 18) 4 15
      ((splitSchedule b fifth_shape).δ 0) (2*(δ/4)) := size4.grow (k:=3) (c:=12)
    (by rw [show (δ/4)/2=2*(δ/16) by ring]; exact layer3) m4
  have size5 := sixth_shape.next_size (σ:=δ) (z:=53934996) (e':=53934995)
    fifth_shape b big (by decide) (by decide) (by decide) (by decide) (by decide)
    (by change δ ≤ δ; linarith only [pos])
    (by change δ ≤ 1024*(δ); linarith only [pos])
  have layer5 : LayerBound G.attach (fun i => (i:Rot E)) (t^63438669) (t^54000000)
      (t^53934995) (t^27187900) (duration_p t 1506598 18) 5 18
      ((splitSchedule b sixth_shape).δ 0) (2*(δ)) := size5.grow (k:=4) (c:=15)
    (by rw [show (δ)/2=2*(δ/4) by ring]; exact layer4) m5
  exact (build_grid_p prior g b floor).no_chain v s.time_fit.1 len (b.layer_time g
    (by decide : 5 ≤ 5))
    (lt_of_lt_of_le (by positivity) cost) (fits_count_p t g).le
    (by positivity) (splitSchedule b sixth_shape).initial pos s.other.1
    (freeze_fit s.casts.2.2.2.1 (by exact_mod_cast base)) s.other.2
    s.casts.2.2.2.2 s.comparison (b.twin_total g)
    ((b.layer_loss (by decide : 18 ≤ 18) g).trans cost)
    (b.layer_cost g (by decide)) layer5

end Front
end BGT.Gap.Power.Rotations
