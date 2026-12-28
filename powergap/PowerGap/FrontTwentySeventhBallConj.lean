/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhTurnPrice

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Almost commutativity in a fixed operator ball for words satisfying the small-ball test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}

theorem near_pair (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000)
    (o : 1 ∈ D) (sym : D⁻¹ = D) (bp : 0 ≤ b)
    (u : BallWord D L₁ n (invPower t 3000000001) b X)
    (v : BallWord D L₁ n (invPower t 3000000001) b Y)
    (x : ‖offset X‖ ≤ 1/4) (y : ‖offset Y‖ ≤ 1/4)
    (len : t^16*n ≤ L₁)
    (c : b ≤ tower t 26238603*(tower t 26239270)⁻¹) :
    commError (op X) Y ≤ (tower t 26238603)⁻¹ := by
  obtain ⟨k,e,r,l⟩ := turn_depth big
  have tp : 6000001 ≤ t := by omega
  have d : 2*dR E ≤ tower t 26238603 :=
    (mul_le_mul ((by norm_num : (2:ℝ) ≤ 80000).trans (tower_big tp _ (by decide : 2 ≤ 3)))
      (dim_ceiling big dim) (dR_nonneg _) (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise tp (by decide) (by omega)))
  have h := turn_induction o sym bp u v (x.trans (by norm_num : (1:ℝ)/4 ≤ 1/2/2))
    (y.trans (by norm_num : (1:ℝ)/4 ≤ 1/2/2)) (by norm_num) e
    ((Nat.mul_le_mul_right _ l).trans len) _ d (tower_one _ _)
  have g : (16:ℝ)^k ≤ tower t 26238603 := by
    rw [← Nat.cast_ofNat (n:=16),← Nat.cast_pow]
    exact poly_under big l ((by omega : 16 ≤ t).trans (Nat.le_self_pow (by decide) _)) (by decide)
  rw [← turn_norm]
  exact turn_root (tower_one _ _) (tower_pos _ _) (norm_nonneg _) (by positivity)
    (h.trans (mul_le_mul g c bp (tower_pos _ _).le)) (turn_price big r)

end

/-! Testing a matrix against its adjoint. Adapted from PowerGap.MixedEntry and MixedWitness. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

theorem adjoint_test (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1) (M : E →L[ℝ] E) (R S : Rot E)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) :
    ∃ p w : E, ∃ g k : Rot E, LinePair J K Q p w ∧
      Admissible Q J K g ∧ Admissible Q J K k ∧
      bracketEntry (back g (reflectGap (fieldLine J K x) M))
        (back k (reflectGap (fieldLine J K x) (adjoint M))) p w R S =
        -(4:ℝ) * ⟪R.symm (offLine J K M x),S.symm (offLine J K M x)⟫ := by
  let L := fieldLine J K x
  have h : 12*(finrank ℝ (lineGuard Q L M)+8) < finrank ℝ E := by
    have i := guard_rank Q L M
    have l : finrank ℝ L ≤ 4 := line_rank_le _ _ _
    omega
  obtain ⟨p,w,e,u,v,y,z⟩ := pair_perp s R S (lineGuard Q L M)
    (show Q ≤ _ from le_trans le_sup_left le_sup_left) h
  have m := fieldLine_self J K x
  obtain ⟨u₁,u₂,u₃,_,_⟩ := guard_orthogonal m u
  obtain ⟨v₁,v₂,v₃,_,_⟩ := guard_orthogonal m v
  have st : lineGuard Q L M = lineGuard Q L (adjoint M) := by
    rw [lineGuard,lineGuard,adjoint_adjoint]
    exact congrArg ((Q ⊔ L) ⊔ ·) (sup_comm _ _)
  rw [st] at y
  obtain ⟨_,y₂,_,_,y₅⟩ := guard_orthogonal m y
  refine ⟨p,w,lineSwap J K (R p) x,lineSwap J K (S w) x,e,field_sign s (field_sub u₁ f),
    field_sign s (field_sub v₁ f),?_⟩
  unfold bracketEntry
  apply bracket_at
  · rw [back_at,swap_vanish (perp_symmetry y₂) z (y₅ _ (fieldLine_self _ _ _)),map_zero]
  · rw [back_at,swap_reflect s (by rw [R.norm_map,e.left,n]) u₂ u₃,map_smul]
    rfl
  · rw [adj_back,adj_back,adj_reflect,adjoint_adjoint,back_at,
      swap_reflect s (by rw [S.norm_map,e.right,n]) v₂ v₃,map_smul]
    rfl

theorem adjoint_witness (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1) (M : E →L[ℝ] E) (R S : Rot E)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) :
    ∃ p w : E, ∃ g k : Rot E, LinePair J K Q p w ∧
      Admissible Q J K g ∧ Admissible Q J K k ∧
      ⟪R.symm (offLine J K M x),S.symm (offLine J K M x)⟫^2 ≤
        (bracketEntry (back g M) (back k (adjoint M)) p w R S)^2 := by
  obtain ⟨p,w,g,k,e,u,v,i⟩ := adjoint_test s f n M R S d
  rw [reflectGap,reflectGap,back_sub,back_sub,← back_chain,← back_chain,bracket_rectangle] at i
  have a := field_sign s f
  rcases four_entries i with j|j|j|j
  · exact ⟨p,w,g,k,e,u,v,j⟩
  · exact ⟨p,w,_,_,e,a.product u,v,j⟩
  · exact ⟨p,w,_,_,e,u,a.product v,j⟩
  · exact ⟨p,w,_,_,e,a.product u,a.product v,j⟩

end

/-! The two inputs to the fourth-moment comparison can be different. Adapted from PowerGap.ChangingBrackets. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {R₀ S₀ : Rot E}

theorem shift_pair (l : Pace.Sketch.MomentLaw μ t Q J K) (u : Admissible Q J K R₀)
    (v : Admissible Q J K S₀) (o : 4 ≤ Pace.Sketch.momentOrder t (finrank ℝ E))
    (a : ‖M‖ ≤ 1) (b : ‖N‖ ≤ 1) (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ 1) :
    twoDraw μ (fun R S => (bracketEntry (back R₀ M) (back S₀ N) x y R S)^2) ≤
      twoDraw μ (fun R S => (bracketEntry M N x y R S)^2) + 8*(dR E)^6*(tower t 518560)⁻¹ := by
  let f (R S : Rot E) := (bracketEntry M N x y R S)^2
  have i := Pace.Sketch.shift_second (U:=S₀) l ⟨v.left,v.right,v.fix⟩ o (fun R S => f (R₀*R) S)
    (fun R => Pace.Sketch.test_bracket_second a b p q (R₀*R))
  have j := Pace.Sketch.shift_second (U:=R₀) l ⟨u.left,u.right,u.fix⟩ o (fun S R => f R S) (Pace.Sketch.test_bracket_first a b p q)
  have k : twoDraw μ (fun R S => f (R₀*R) (S₀*S)) ≤
      twoDraw μ f + 8*(dR E)^6*(tower t 518560)⁻¹ := by
    refine i.trans ?_
    rw [draws_comm, draws_comm μ f]
    rw [show Pace.Sketch.dR E = dR E from rfl] at j ⊢
    linarith only [j]
  simpa only [f,bracketEntry,back_chain] using k

theorem back_op (R X : Rot E) : back R (op X) = op (R⁻¹*X*R) := by
  rw [back,reverse_adj,map_mul,map_mul]

theorem adjoint_estimate
    (m : ∀ r ∈ law.atoms, ∀ s ∈ law.atoms,
      commError (op (r.2⁻¹*X*r.2)) (s.2⁻¹*X*s.2) ≤ a)
    (p : LinePair J K Q x y) :
    twoDraw law (fun R S => bracketEntry (op X) (adjoint (op X)) x y R S ^ 2) ≤ a^2 := by
  refine (two_draw_le law (g := fun _ _ => a^2) ?_).trans_eq ?_
  · intro r hr s hs
    have b := m r hr s hs
    rw [error_reversed,← commError_adjoint,commError,norm_sub_rev] at b
    rw [bracketEntry,← adj_back,back_op,back_op]
    apply (sq_abs _).symm.le.trans
    refine pow_le_pow_left₀ (abs_nonneg _) ((inner_estimate _ p.right.le).trans ?_) 2
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [p.left,mul_one]
    exact b
  simp only [twoDraw,Law.mean_const]

end

/-! Exponential column control from almost commuting conjugates, with no cubic remainder. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

theorem pair_fourth (z : Pace.Sketch.PulseData law u Q J K b) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1)
    (m : ∀ r ∈ law.atoms, ∀ s ∈ law.atoms,
      commError (op (r.2⁻¹*X*r.2)) (s.2⁻¹*X*s.2) ≤ a)
    (e : 8*(dR E)^6*(tower u 518560)⁻¹ ≤ a^2) :
    ‖offLine J K (op X) x‖^4 ≤ b^2*a^2 := by
  let v := offLine J K (op X) x
  let F (R S : Rot E) := ⟪R.symm v,S.symm v⟫^2
  have p : twoDraw law F ≤ ((finrank ℝ E:ℝ)^2+1)^4*(2*a^2) := by
    apply bracket_budget _ _ (by positivity)
    intro r hr w hw
    obtain ⟨x₀,y₀,R,S,i,j,k,h⟩ := adjoint_witness z.scalar f n (op X) r.2 w.2 z.dim
    refine ⟨_,_,_,_,h,(shift_pair z.moment j k z.order (norm_op X)
      ((adjoint.norm_map _).le.trans (norm_op X)) i.left.le i.right.le).trans ?_⟩
    linarith only [adjoint_estimate m i,e]
  refine (drawn_gram law v).trans ((mul_le_mul_of_nonneg_left p (by positivity)).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg a)
  refine le_trans ?_ z.large.le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [show 0 ≤ ((finrank ℝ E:ℝ)^2+1)^4 by positivity]

end

/-! Room for the fourth power estimates at the transverse scale. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem pair_margin (big : 120000000 ≤ t) (dim : d ≤ t^71300000) (y : RootWindow t u) :
    8*(d:ℝ)^6*(tower u 518560)⁻¹ ≤ ((tower t 26238603)⁻¹)^2 ∧
    (power t 400000000)^2*((tower t 26238603)⁻¹)^2 ≤ ((tower t 26237937)⁻¹)^4 := by
  have h : 6000001 ≤ t := by omega
  have b : power t 400000000 ≤ tower t 26237937 :=
    poly_under big le_rfl (le_trans (by decide : 400000000 ≤ 120000000^2)
      (Nat.pow_le_pow_left big 2)) (by decide)
  refine ⟨(pulse_noise big y dim).2.1.trans ?_,?_⟩
  · rw [inv_pow,inv_pow]
    apply inv_anti₀ (pow_pos (tower_pos _ _) _)
    exact (pow_le_pow_left₀ (tower_pos _ _).le (tower_mono h (by decide)) 2).trans
      (pow_le_pow_right₀ (tower_one _ _) (by decide))
  rw [← mul_pow,show (4:ℕ) = 2*2 by decide,pow_mul]
  apply pow_le_pow_left₀ (mul_nonneg (power_pos h _).le (inv_pos.mpr (tower_pos _ _)).le)
  rw [inv_pow,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _),one_mul]
  exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans
    ((pow_succ' _ 2).symm.le.trans (tower_raise h (by decide) (by omega)))

end

/-! Allowing conjugation by the averaging law while keeping the small-ball test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {U₁ U₂ : Rot E} {L₁ L₂ : ℕ} {σ₁ σ₂ : ℝ}

theorem BallWord.inv (h : BallWord D L₁ n δ b X) (sym : D⁻¹ = D) :
    BallWord D L₁ n δ b X⁻¹ :=
  ⟨word_inv sym h.mem,h.bound.inv⟩

omit [FiniteDimensional ℝ E] in
theorem BallWord.conj (h : BallWord D L₁ n δ b X) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (g : Y ∈ D^q) (le : L₂ + 2*q ≤ L₁) :
    BallWord D L₂ (n+2*q) δ b (Y⁻¹*X*Y) := by
  have m := inner_word sym (word_inv sym g) h.mem
  rw [inv_inv] at m
  exact ⟨m,h.bound.conj o sym g le⟩

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem shifted_size (Y X : Rot E) :
    ‖offset (Y⁻¹*X*Y)‖ = ‖offset X‖ := by
  simpa only [inv_inv] using inner_offset Y⁻¹ X

theorem BallWord.near_conjugates (h : BallWord D L₁ n (invPower t 3000000001) b X)
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000)
    (o : 1 ∈ D) (sym : D⁻¹ = D) (bp : 0 ≤ b)
    (x : ‖offset X‖ ≤ 1/4) (len : t^16*(n+2*q)+2*q ≤ L₁)
    (c : b ≤ tower t 26238603*(tower t 26239270)⁻¹) (u : Y ∈ D^q) (v : Z ∈ D^q) :
    commError (op (Y⁻¹*X*Y)) (Z⁻¹*X*Z) ≤ (tower t 26238603)⁻¹ :=
  near_pair big dim o sym bp (h.conj o sym u len) (h.conj o sym v len)
    ((shifted_size _ _).le.trans x) ((shifted_size _ _).le.trans x) le_rfl c

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
