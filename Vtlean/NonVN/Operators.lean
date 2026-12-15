import Vtlean.NonVN.DerivedGenerators

/-!
# Commutator estimates via the left compression

We measure leakage by ‖P π(g)(1−P)‖. Both g and g⁻¹ have the same
word length so the proof uses no singular-value identity. This costs
only an absolute factor in the error.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {A : Type v} [SeminormedRing A] {S : Finset G} {δ W R : ℝ} {m : ℕ}

/-- The data of an isometric group action and a bicontractive projection.
The algebra can be the real continuous endomorphisms of a Hilbert space. -/
structure Compression (G : Type u) [Group G] (A : Type v) [SeminormedRing A] where
  act : G →* A
  P : A
  act_le : ∀ x, ‖act x‖ ≤ 1
  idem : P * P = P
  proj : ‖P‖ ≤ 1
  compl : ‖1-P‖ ≤ 1

namespace Compression
variable (p : Compression G A)

def loss (g : G) := ‖p.P * p.act g * (1-p.P)‖

def move (g : G) := ‖p.P * (p.act g - 1)‖

def compression (g : G) := p.P * p.act g * p.P

theorem mul_contr_left {a b : A} (ha : ‖a‖ ≤ 1) : ‖a*b‖ ≤ ‖b‖ :=
  (norm_mul_le a b).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem mul_contr_right {a b : A} (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ ‖a‖ :=
  (norm_mul_le a b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)

theorem act_cancel (g : G) : p.act g * p.act g⁻¹ = 1 := by
  rw [←map_mul, mul_inv_cancel,map_one]

@[simp] theorem act_norm (B : A) (g : G) : ‖B * p.act g‖ = ‖B‖ := by
  apply le_antisymm (mul_contr_right (p.act_le g))
  have h : ‖B * p.act g * p.act g⁻¹‖ ≤ ‖B * p.act g‖ := mul_contr_right (p.act_le _)
  rwa [mul_assoc,p.act_cancel,mul_one] at h

theorem delta_norm (g : G) : ‖p.act g - 1‖ ≤ 2 := by
  have h := p.act_le 1
  rw [map_one] at h
  exact (norm_sub_le_of_le (p.act_le g) h).trans (by norm_num)

theorem proj_act (g : G) : ‖p.P * p.act g‖ ≤ 1 := by
  rw [p.act_norm]
  exact p.proj

theorem split (a b : A) :
    a*b = a*(p.P*b) + a*(1-p.P)*b := by noncomm_ring

theorem split_bound (a b : A) (ha : ‖a‖ ≤ 1) :
    ‖a*b‖ ≤ ‖p.P*b‖ + ‖a*(1-p.P)‖ * ‖b‖ := by
  rw [p.split a b]
  exact norm_add_le_of_le (mul_contr_left ha) (norm_mul_le _ _)

@[simp] theorem proj_compl : p.P * (1-p.P) = 0 := by rw [mul_sub,mul_one,p.idem,sub_self]

theorem loss_mul (g h : G) : p.loss (g*h) ≤ p.loss h + p.loss g := by
  unfold loss
  rw [map_mul,← mul_assoc,mul_assoc (p.P * p.act g)]
  have hh : ‖p.act h * (1-p.P)‖ ≤ 1 := (mul_contr_left (p.act_le h)).trans p.compl
  exact (p.split_bound _ _ (p.proj_act g)).trans (by
    rw [← mul_assoc p.P (p.act h)]
    exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hh))

@[simp] theorem loss_one : p.loss 1 = 0 := by simp [loss]

theorem word_loss (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ S, p.loss t ≤ δ) (hR : 0 ≤ R) {x : G} (hx : x ∈ ball S R) :
    p.loss x ≤ R * δ := by
  obtain ⟨w,hw,hl,rfl⟩ := (mem_ball_iff hR).mp hx
  apply le_trans _ (mul_le_mul_of_nonneg_right hl hδ)
  clear hx hl
  induction w with
  | nil => simp
  | cons t w ih =>
    rw [List.forall_mem_cons] at hw
    have ht : t ∈ S := hw.1.elim id (fun h => inv_inv t ▸ hs _ h)
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (p.loss_mul _ _).trans (add_le_add (ih hw.2) (hd _ ht))

@[simp] theorem move_inv (g : G) : p.move g⁻¹ = p.move g := by
  unfold move
  rw [← p.act_norm (p.P * (p.act g⁻¹ - 1)) g,mul_assoc,sub_mul,one_mul,
      ←map_mul,inv_mul_cancel,map_one,←neg_sub,mul_neg,norm_neg]

theorem move_conj (g t : G) :
    p.move (g⁻¹*t*g) ≤ p.move t + 2*p.loss g⁻¹ := by
  have he : p.P * (p.act (g⁻¹*t*g) - 1) = p.P*p.act g⁻¹*(p.act t-1)*p.act g := by
    rw [map_mul,map_mul,mul_sub,mul_one,mul_sub,mul_one,sub_mul,mul_assoc p.P (p.act g⁻¹) (p.act g),
      ←map_mul p.act g⁻¹ g,inv_mul_cancel,map_one,mul_one]
    noncomm_ring
  unfold move loss
  rw [he,p.act_norm]
  apply (p.split_bound _ _ (p.proj_act g⁻¹)).trans
  rw [mul_comm 2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (p.delta_norm t) (norm_nonneg _))

theorem double_bound (a b : G) :
    ‖p.P * (p.act a-1) * (p.act b-1)‖ ≤ p.move a * p.move b + p.loss a * 2 := by
  rw [p.split (p.P * (p.act a-1)) (p.act b-1)]
  apply norm_add_le_of_le (norm_mul_le _ _)
  have he : p.P * (p.act a-1) * (1-p.P) = p.P * p.act a * (1-p.P) := by
    rw [mul_sub p.P, mul_one,sub_mul,p.proj_compl,sub_zero]
  rw [he]
  exact norm_mul_le_of_le le_rfl (p.delta_norm b)

theorem delta_difference (a b : G) :
    p.act (a*b) - p.act (b*a) =
      (p.act a-1)*(p.act b-1) - (p.act b-1)*(p.act a-1) := by
  rw [map_mul,map_mul]
  noncomm_ring

theorem difference_bound (a b : G) :
    ‖p.P * (p.act (a*b) - p.act (b*a))‖ ≤
      2*p.move a*p.move b + 2*(p.loss a + p.loss b) := by
  rw [p.delta_difference, mul_sub, ← mul_assoc, ← mul_assoc]
  exact (norm_sub_le_of_le (p.double_bound a b) (p.double_bound b a)).trans (le_of_eq (by ring))

theorem bracket_difference (a b g : G) :
    p.act (g⁻¹*bracket a b*g) - 1 =
      p.act (g⁻¹*a⁻¹*b⁻¹) * (p.act (a*b)-p.act (b*a)) * p.act g := by
  rw [mul_sub,sub_mul,← map_mul,← map_mul,← map_mul,← map_mul,bracket_def]
  simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,one_mul,map_one]

theorem move_bracket (a b g : G) :
    p.move (g⁻¹*bracket a b*g) ≤
      2*p.move a*p.move b + 2*(p.loss a + p.loss b) + 2*p.loss (g⁻¹*a⁻¹*b⁻¹) := by
  unfold move
  rw [p.bracket_difference, ←mul_assoc, ←mul_assoc, p.act_norm]
  apply (p.split_bound _ _ (p.proj_act _)).trans
  rw [mul_comm 2 (p.loss _)]
  exact add_le_add (p.difference_bound a b) (mul_le_mul_of_nonneg_left
    ((norm_sub_le_of_le (p.act_le _) (p.act_le _)).trans (by norm_num)) (norm_nonneg _))

theorem comm_bound (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hδ : 0 ≤ δ)
    (hd : ∀ t ∈ S, p.loss t ≤ δ) (hW : 0 ≤ W) (m : ℕ) :
    CommBound S W m (10*(W+m)*δ) p.move := by
  intro a ha b hb g hg A hA ham hbm
  have h₁ := p.word_loss hs hδ hd hW ha
  have h₂ := p.word_loss hs hδ hd hW hb
  have h₃ := p.word_loss hs hδ hd (by positivity : 0 ≤ (m:ℝ)+W+W)
    (mem_ball_mul (by positivity) hW (mem_ball_mul (Nat.cast_nonneg _) hW (mem_ball_inv hg)
      (mem_ball_inv ha)) (mem_ball_inv hb))
  have hm := mul_le_mul ham hbm (show 0 ≤ p.move b from norm_nonneg _) hA
  apply (p.move_bracket a b g).trans
  nlinarith [mul_nonneg hW hδ,mul_nonneg (Nat.cast_nonneg m) hδ]

theorem compression_norm (g : G) : ‖p.compression g‖ ≤ 1 :=
  (mul_contr_right p.proj).trans (p.proj_act g)

/-- For a left compression compare the inverse orbit representatives.
This is the estimate used in the rank-D² covering argument. -/
theorem collision (x y : G) :
    p.move (x⁻¹*y) ≤ ‖p.compression x⁻¹-p.compression y⁻¹‖ + (p.loss x⁻¹+p.loss y⁻¹) := by
  have he : p.P * (p.act (x⁻¹*y)-1) * p.act y⁻¹ =
      (p.compression x⁻¹-p.compression y⁻¹) +
        (p.P*p.act x⁻¹*(1-p.P)-p.P*p.act y⁻¹*(1-p.P)) := by
    rw [mul_assoc, sub_mul,one_mul,←map_mul,mul_inv_cancel_right]
    unfold compression
    noncomm_ring
  unfold move
  rw [←p.act_norm _ y⁻¹,he]
  exact norm_add_le_of_le le_rfl (norm_sub_le _ _)

end Compression

end Vtlean.NonVN
