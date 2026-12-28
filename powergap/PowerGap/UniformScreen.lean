/- Growth project. Powers at two lengths. Apache-2.0. -/
module
public import PowerGap.FrontSieveBlockAscent
public import PowerGap.UniformWeight

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A uniform bound on the bracket second moments for a normalized-small normal word. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

omit [DecidableEq (Rot E)] in
theorem adjoint_point (p : LinePair J K Q x y) (X R S : Rot E) :
    bracketEntry (op X) (adjoint (op X)) x y R S ^ 2 ≤
      commError (op (R⁻¹*X*R)) (S⁻¹*X*S)^2 := by
  rw [error_reversed,← commError_adjoint,commError,norm_sub_rev]
  rw [bracketEntry,← adj_back,back_op,back_op]
  apply (sq_abs _).symm.le.trans
  refine pow_le_pow_left₀ (abs_nonneg _) ((inner_estimate _ p.right.le).trans ?_) 2
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [p.left,mul_one]
  exact le_rfl

theorem FieldDesign.normal_average (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t (220000*Θ.v-5600*Θ.u) η) T n X)
    (le : n ≤ heightN t (220000*Θ.v-6800*Θ.u))
    (w : LawWords μ (relatives s B) (windowN t (220000*Θ.v-4400*Θ.u) η))
    (l : TravelLaw μ ((relatives s B)^windowN t (220000*Θ.v-5600*Θ.u) η) Q J K (t^10)
      (tower t (220000*Θ.v-5300*Θ.u))⁻¹)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20)
    (v : LinePair J K Q x y) :
    twoDraw μ (fun R S => bracketEntry (op X) (adjoint (op X)) x y R S ^ 2) ≤
      5*(tower t (220000*Θ.v-5600*Θ.u))⁻¹ := by
  have g := u.thin m.quiet (by positivity) h (normal_residual z.big z.large le)
  refine m.weighted z l g (fun _ _ => sq_nonneg _) ?_
    (test_bracket_first (norm_op X) ((adjoint.norm_map _).le.trans (norm_op X))
      v.left.le v.right.le) ?_
  · intro R S
    refine (adjoint_point v _ _ _).trans ?_
    rw [← turn_norm]
    exact (pow_le_pow_left₀ (norm_nonneg _) (offset_two _) 2).trans_eq (by norm_num)
  intro r hr i hi e
  have a := window_add z.big η (by (have := Θ.shape; omega) : 2 ≤ (220000*Θ.v-4400*Θ.u))
    (by (have := Θ.shape; omega) : (220000*Θ.v-5600*Θ.u) ≤ (220000*Θ.v-4400*Θ.u)) (by (have := Θ.shape; omega) : (220000*Θ.v-4400*Θ.u) < (220000*Θ.v-4100*Θ.u))
  have o : 1 ∈ relatives s B := rel_one z.ne
  have j := relatives_inv s B
  refine (adjoint_point v _ _ _).trans (m.normal_good z
    (u.back o j (w r hr) a) (u.back o j (w i hi) a) le ?_ (cross_good X _ _ e))
  rw [offset_hs]
  linarith only [h,dR_nonneg E]

end

/-! Translate the fourth-order bracket on the two independent draws. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

omit [DecidableEq (Rot E)]
variable {μ : Law E} {R₀ S₀ : Rot E}

theorem TravelLaw.pair (l : TravelLaw μ D Q J K k δ) (u : Admissible Q J K R₀)
    (v : Admissible Q J K S₀) (o : 4 ≤ k)
    (a : ‖M‖ ≤ 1) (b : ‖N‖ ≤ 1) (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ 1) :
    twoDraw μ (fun R S => (bracketEntry (back R₀ M) (back S₀ N) x y R S)^2) ≤
      twoDraw μ (fun R S => (bracketEntry M N x y R S)^2) + 8*(dR E)^6*δ := by
  let f (R S : Rot E) := (bracketEntry M N x y R S)^2
  have i := (abs_le.mp (shift_first (l.left S₀ v) l.pos o (fun S R => f (R₀*R) S)
    (fun R => test_bracket_second a b p q (R₀*R)))).1
  have j := (abs_le.mp (shift_first (l.left R₀ u) l.pos o f
    (test_bracket_first a b p q))).1
  have r : twoDraw μ (fun R S => f (R₀*R) (S₀*S)) ≤ twoDraw μ f + 8*(dR E)^6*δ := by
    rw [draws_comm μ (fun S R => f (R₀*R) S),
      draws_comm μ (fun S R => f (R₀*R) (S₀*S))] at i
    linarith only [i,j]
  simpa only [f,bracketEntry,back_chain] using r

theorem TravelLaw.fourth (l : TravelLaw μ D Q J K k δ) (s : ScalarList J K)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) (o : 4 ≤ k)
    (f : fieldLine J K x ≤ Qᗮ) (n : ‖x‖ = 1)
    (m : ∀ v w, LinePair J K Q v w →
      twoDraw μ (fun R S => bracketEntry (op X) (adjoint (op X)) v w R S ^ 2) ≤ 5*ε)
    (e : 8*(dR E)^6*δ ≤ ε) (p : 0 ≤ ε) :
    ‖offLine J K (op X) x‖^4 ≤ (dR E)*(((dR E)^2+1)^4*(6*ε)) := by
  let v := offLine J K (op X) x
  refine (drawn_gram μ v).trans (mul_le_mul_of_nonneg_left ?_ (dR_nonneg E))
  apply bracket_budget _ _ (by positivity)
  intro r _ w _
  obtain ⟨x₀,y₀,R,S,i,j,k,h⟩ := adjoint_witness s f n (op X) r.2 w.2 d
  refine ⟨_,_,_,_,h,(l.pair j k o (norm_op X)
    ((adjoint.norm_map _).le.trans (norm_op X)) i.left.le i.right.le).trans ?_⟩
  linarith only [m _ _ i,e]

end

/-! Absorb the dimension factors in the fourth-moment and commutator estimates. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

omit Θ in
theorem dim_fee (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim)
    (h : 3 < j) (p : a ≤ 80000) (l : k+1 ≤ t) : a*(d:ℝ)^k ≤ tower t j := by
  have tp : 6000001 ≤ t := by omega
  have r := p.trans (tower_big tp 3 (by decide))
  exact (mul_le_mul r (pow_le_pow_left₀ (by positivity) (dim_ceiling big wide dim) k)
    (by positivity) (tower_pos _ _).le).trans ((pow_succ' _ _).symm.le.trans
      (tower_raise tp h l))

theorem normal_fourth_price (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    8*(d:ℝ)^6*(tower t (220000*Θ.v-5300*Θ.u))⁻¹ ≤ (tower t (220000*Θ.v-5600*Θ.u))⁻¹ ∧
    (d:ℝ)*(((d:ℝ)^2+1)^4*(6*(tower t (220000*Θ.v-5600*Θ.u))⁻¹)) ≤ ((tower t (220000*Θ.v-5900*Θ.u))⁻¹)^4 := by
  refine ⟨inv_fee big (by (have := Θ.shape; omega)) (dim_fee big wide dim (by (have := Θ.shape; omega)) (by norm_num) (by omega)),?_⟩
  have h : 6000001 ≤ t := by omega
  have w : (power t (3400000*Θ.v))^2 ≤ tower t (220000*Θ.v-5900*Θ.u) := by
    rw [power_pow]
    exact poly_under big le_rfl (le_trans (by have := Θ.shape;omega : (3400000*Θ.v)*2 ≤ 15*t)
      ((Nat.mul_le_mul_right t (by omega : 15 ≤ t)).trans_eq (sq t).symm)) (by (have := Θ.shape; omega))
  have e : (d:ℝ)*(((d:ℝ)^2+1)^4*6) ≤ tower t (220000*Θ.v-5900*Θ.u) := by
    refine le_trans ?_ ((root_coeff big dim).2.1.le.trans w)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [show 0 ≤ ((d:ℝ)^2+1)^4 by positivity]
  rw [← mul_assoc _ 6,← mul_assoc]
  exact inv_gap big (by (have := Θ.shape; omega)) e (by omega)

theorem normal_commute_price (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) (dp : 1 ≤ (d:ℝ))
    (low : tower t (220000*Θ.v-1360*Θ.u) ≤ (m:ℝ)) :
    let r := (tower t (220000*Θ.v-5900*Θ.u))⁻¹
    (d:ℝ)*((d:ℝ)*(8*(2*r)+2*((m:ℝ)^6)⁻¹)+2*r) ≤ (tower t (220000*Θ.v-6200*Θ.u))⁻¹ := by
  let r := (tower t (220000*Θ.v-5900*Θ.u))⁻¹
  have rp : 0 ≤ r := (inv_pos.mpr (tower_pos _ _)).le
  have g := six_tiny big low (by (have := Θ.shape; omega) : (220000*Θ.v-5900*Θ.u) ≤ (220000*Θ.v-1360*Θ.u))
  have n : (d:ℝ)*(8*(2*r)+2*((m:ℝ)^6)⁻¹)+2*r ≤ (d:ℝ)*(20*r) := by
    change ((m:ℝ)^6)⁻¹ ≤ r at g
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d),
      le_mul_of_one_le_left rp dp]
  refine (mul_le_mul_of_nonneg_left n (Nat.cast_nonneg d)).trans ?_
  rw [show (d:ℝ)*((d:ℝ)*(20*r)) = (20*(d:ℝ)^2)*r by ring]
  exact inv_fee big (by (have := Θ.shape; omega)) (dim_fee big wide dim (by (have := Θ.shape; omega)) (by norm_num) (by omega))

end

/-! Column estimates for normalized-small words in the shorter normal alphabet. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

omit [DecidableEq (Rot E)] in
theorem hs_inv (X : Rot E) : ‖vec (offset X⁻¹)‖ = ‖vec (offset X)‖ := by
  rw [← vec_adjoint (offset X),offset,offset,map_sub,reverse_adj,adjoint_one]

theorem FieldDesign.normal_off (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t (220000*Θ.v-5600*Θ.u) η) T n X)
    (le : n ≤ heightN t (220000*Θ.v-6800*Θ.u))
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    GoodColumns J K Q (op X) (tower t (220000*Θ.v-5900*Θ.u))⁻¹ := by
  obtain ⟨μ,w,l⟩ := m.travel z
  obtain ⟨a,b⟩ := normal_fourth_price z.big z.wide z.dim
  have d := (pulse_ranks z.big z.high.le m.rank).1
  have i := z.big
  have j : 4 ≤ t^10 := le_trans (by omega : 4 ≤ t) (Nat.le_self_pow (by decide) _)
  intro x f r
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (inv_pos.mpr (tower_pos _ _)).le (by decide : 4 ≠ 0)).mp
  exact (l.fourth z.units d j f r (fun _ _ v => m.normal_average z u le w l h v)
    a (inv_nonneg.mpr (tower_pos _ _).le)).trans b

theorem FieldDesign.normal_both (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t (220000*Θ.v-5600*Θ.u) η) T n X)
    (le : n ≤ heightN t (220000*Θ.v-6800*Θ.u))
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    GoodColumns J K Q (op X) (tower t (220000*Θ.v-5900*Θ.u))⁻¹ ∧
      GoodColumns J K Q (adjoint (op X)) (tower t (220000*Θ.v-5900*Θ.u))⁻¹ := by
  rw [reverse_adj]
  exact ⟨m.normal_off z u le h,m.normal_off z u.inv le (by rwa [hs_inv])⟩

end

/-! Upgrade the normalized Hilbert--Schmidt ball to a fixed operator ball. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

theorem FieldDesign.normal_spread (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T n X)
    (le : n ≤ heightN t (220000*Θ.v-6800*Θ.u))
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    EnergyBound X (tower t (220000*Θ.v-6800*Θ.u))⁻¹ := by
  have r := (pulse_ranks z.big z.high.le m.rank).1
  have w : 6000001 ≤ t := le_trans (by decide) z.big
  have a := inv_gap z.big (by (have := Θ.shape; omega) : (220000*Θ.v-6200*Θ.u) < (220000*Θ.v-5900*Θ.u))
    ((by norm_num : (16:ℝ) ≤ 80000).trans (tower_big w _ (by (have := Θ.shape; omega)))) (by omega : 2+1 ≤ t)
  have b := inv_const z.big (by (have := Θ.shape; omega) : (220000*Θ.v-6800*Θ.u) < (220000*Θ.v-5900*Θ.u))
    (by (have := Θ.shape; omega)) (by norm_num : (32:ℝ) ≤ 80000)
  have e := six_tiny z.big z.large (by (have := Θ.shape; omega) : (220000*Θ.v-6200*Θ.u) ≤ (220000*Θ.v-1360*Θ.u))
  have c : (n:ℝ)*(((p:ℝ)^6)⁻¹*2+2*(tower t (220000*Θ.v-6200*Θ.u))⁻¹) ≤ (tower t (220000*Θ.v-6800*Θ.u))⁻¹ := by
    have l : (n:ℝ) ≤ tower t (220000*Θ.v-6800*Θ.u) := by rw [← height_cast];exact_mod_cast le
    have f : 4*(n:ℝ)*tower t (220000*Θ.v-6800*Θ.u) ≤ tower t (220000*Θ.v-6200*Θ.u) := by
      have k : 4 ≤ tower t (220000*Θ.v-6800*Θ.u) := le_trans (by norm_num) (tower_big w _ (by (have := Θ.shape; omega)))
      refine le_trans ?_ (tower_raise w (by (have := Θ.shape; omega) : (220000*Θ.v-6800*Θ.u) < (220000*Θ.v-6200*Θ.u)) (by omega : 3 ≤ t))
      rw [pow_succ,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul k l (by positivity) (tower_pos _ _).le)
        (tower_pos _ _).le
    have y : 4*(n:ℝ)*(tower t (220000*Θ.v-6200*Θ.u))⁻¹ ≤ (tower t (220000*Θ.v-6800*Θ.u))⁻¹ := by
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
      exact f
    linarith only [y,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n)]
  refine u.spread z.units m.field (by omega) (by omega) m.quiet (by positivity)
    (inv_nonneg.mpr (tower_pos _ _).le) (inv_nonneg.mpr (tower_pos _ _).le) a ?_ b c
  intro V v
  exact m.normal_both z (u.back (rel_one z.ne) (relatives_inv s B) v
    (window_add z.big η (by (have := Θ.shape; omega)) le_rfl (by (have := Θ.shape; omega)))) le (by rwa [offset_hs])

theorem FieldDesign.normal_upgrade (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T n X)
    (le : n ≤ heightN t (220000*Θ.v-6800*Θ.u))
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    ‖offset X‖ ≤ 1/8 := by
  have b := m.normal_spread z u le h
  have a := z.high
  have g : 0 < dR E := by unfold dR;exact_mod_cast (by omega : 0 < finrank ℝ E)
  have j := inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big
    (le_trans (by decide : 6000001 ≤ 120000000) z.big) (220000*Θ.v-6800*Θ.u) (by (have := Θ.shape; omega)))
  unfold EnergyBound at b
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ g
  linarith only [b,h,mul_le_mul_of_nonneg_left j g.le,g]

end

/-! The normalized ball commutes with the longer normal alphabet. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

theorem FieldDesign.normalized_gap (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T n X)
    (le : n ≤ heightN t (220000*Θ.v-6800*Θ.u))
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    ‖offset X‖ ≤ 1/8 ∧
    ∀ k ≤ heightN t (220000*Θ.v-6200*Θ.u), ∀ Y, NormalWord ((relatives s B)^windowN t (220000*Θ.v-4100*Θ.u) η) T k Y →
      commError (op X) Y ≤ (tower t (220000*Θ.v-4400*Θ.u))⁻¹ := by
  have a := m.normal_upgrade z u le h
  have b := window_mono z.big (by (have := Θ.shape; omega) : (220000*Θ.v-5900*Θ.u) ≤ (220000*Θ.v-4100*Θ.u)) η
  exact ⟨a,fun _ e _ v => m.normal_commute z
    (u.mono (pow_subset_pow_right (rel_one z.ne) b)) v
    (le.trans (height_le z.big (by (have := Θ.shape; omega)))) e a⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A single field-line coordinate controls all good columns with additive error. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

theorem line_control (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q M a)
    (h : x ∈ Qᗮ) (n : ‖x‖ = 1) (g : v ∈ Qᗮ) (e : ‖v‖ = 1) :
    ‖M x‖ ≤ ‖(fieldLine J K v).starProjection (M v)‖ + 9*a := by
  have l : ‖(fieldLine J K x).starProjection (M x)‖ ≤
      ‖(fieldLine J K v).starProjection (M v)‖ + 8*a := by
    refine unit_detect (by positivity) (starProjection_apply_mem _ _) ?_
    intro y r t
    rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr r]
    obtain ⟨A,w,rfl,u⟩ := line_scalar s r n t
    have b := line_compare s f dim p c w u h g n e
    have j : |⟪M v,A v⟫| ≤ ‖(fieldLine J K v).starProjection (M v)‖ := by
      have z : ‖A v‖ ≤ 1 := mesh_contract u e.le
      have i := inner_estimate ((fieldLine J K v).starProjection (M v)) z
      rwa [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (w.line _)] at i
    linarith only [j,b,abs_sub_abs_le_abs_sub ⟪M x,A x⟫ ⟪M v,A v⟫]
  have m := c x (field_free (Q:=Q) s (by rwa [f])) n
  unfold offLine at m
  have d := norm_add_le ((fieldLine J K x).starProjection (M x))
    ((fieldLine J K x)ᗮ.starProjection (M x))
  rw [starProjection_add_starProjection_orthogonal] at d
  linarith only [d,l,m]

end

/-! Remove the exceptional columns using the bound by normalized energy. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open Sketch.CutGram

theorem hs_columns (h : ∀ x ∈ Qᗮ, ‖x‖ = 1 → ‖M x‖ ≤ a) :
    ‖vec M‖^2 ≤ dR E*a^2+dR Q*‖M‖^2 := by
  obtain ⟨e,g,w⟩ := align Q
  have b : (g.card:ℝ) ≤ dR E := by
    unfold dR
    exact_mod_cast (show g.card ≤ finrank ℝ E by
      simpa only [Fintype.card_fin] using card_le_univ g)
  have k : (gᶜ.card:ℝ) ≤ dR Q := Nat.cast_le.mpr w.count
  rw [vec_norm e,← sum_add_sum_compl g]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right b (sq_nonneg _))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _)
      (h _ (w.left i hi) (e.orthonormal.norm_eq_one i)) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((M.le_opNorm _).trans_eq (by rw [e.orthonormal.norm_eq_one,mul_one])) _

theorem recover_columns (small : 12*(finrank ℝ Q + 20) < finrank ℝ E)
    (p : 0 ≤ a) (h : ∀ x ∈ Qᗮ, ‖x‖ = 1 → ‖M x‖ ≤ a)
    (g : dR E*‖M‖^2 ≤ 4*‖vec M‖^2 + dR E*ε) (b₀ : 0 ≤ b) (err : 2*ε ≤ b^2) :
    ‖M‖ ≤ 3*a+b := by
  have j : 8*dR Q ≤ dR E := by
    unfold dR; exact_mod_cast (by omega : 8*finrank ℝ Q ≤ finrank ℝ E)
  have d : 0 < dR E := by unfold dR; exact_mod_cast (by omega : 0 < finrank ℝ E)
  have r : ‖M‖^2 ≤ 8*a^2+2*ε := by
    apply le_of_mul_le_mul_left _ d
    linarith only [g,hs_columns h,mul_le_mul_of_nonneg_right j (sq_nonneg ‖M‖)]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [r,err,mul_nonneg p b₀,sq_nonneg a]

end

/-! Lengths, translation and Hilbert--Schmidt distances for a local family. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

def AtMost (A T : Finset (Rot E)) (n : ℕ) (X : Rot E) : Prop :=
  ∃ j ≤ n, NormalWord A T j X

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]

theorem AtMost.weaken (u : AtMost A₁ T n X) (l : n ≤ k) (f : A₁ ⊆ A₂) :
    AtMost A₂ T k X := by
  obtain ⟨i,a,b⟩ := u
  exact ⟨i,a.trans l,b.mono f⟩

theorem AtMost.mul (u : AtMost A₁ T n X) (v : AtMost A₁ T k Y) :
    AtMost A₁ T (n+k) (X*Y) := by
  obtain ⟨i,a,b⟩ := u
  obtain ⟨j,c,d⟩ := v
  exact ⟨i+j,Nat.add_le_add a c,b.mul d⟩

theorem AtMost.inv (u : AtMost A₁ T n X) : AtMost A₁ T n X⁻¹ := by
  obtain ⟨i,a,b⟩ := u
  exact ⟨i,a,b.inv⟩

theorem AtMost.one (A T : Finset (Rot E)) (n : ℕ) : AtMost A T n 1 :=
  ⟨0,Nat.zero_le _,.one⟩

theorem shift_distance (X Y Z : Rot E) : ‖op (Z*X)-op (Z*Y)‖ = ‖op X-op Y‖ := by
  rw [map_mul,map_mul,← mul_sub,op_left]

end

/-! Translation invariance of the two distances. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

theorem hs_left_op (X : Rot E) (M : E →L[ℝ] E) : ‖vec (op X*M)‖ = ‖vec M‖ := by
  refine le_antisymm (vec_left_contraction (norm_op _) _) ?_
  have w := vec_left_contraction (norm_op X⁻¹) (op X*M)
  rwa [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] at w

theorem shift_hs (X Y Z : Rot E) :
    ‖vec (op (Z*X)-op (Z*Y))‖ = ‖vec (op X-op Y)‖ := by
  rw [map_mul,map_mul,← mul_sub,hs_left_op]

theorem relative_hs (X Y : Rot E) : ‖vec (offset (X⁻¹*Y))‖ = ‖vec (op Y-op X)‖ := by
  have h := shift_hs Y X X⁻¹
  rwa [inv_mul_cancel,map_one] at h

end

/-! The distance to a second word is determined up to small error by a four-dimensional record. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

def lineCode (J K : E →L[ℝ] E) (x : E) (Y : Rot E) : fieldLine J K x :=
  (fieldLine J K x).orthogonalProjectionOnto (Y x)

theorem line_records (s : ScalarList J K) (f : forbidden J K Q = Q)
    (d : 12*(finrank ℝ Q+20) < finrank ℝ E) (p : 0 ≤ a)
    (u : GoodColumns J K Q (op X) a) (w : GoodColumns J K Q (op Y) a)
    (e : EnergyBound (Y⁻¹*X) ε) (m : 0 ≤ b) (price : 2*ε ≤ b^2)
    (h : x ∈ Qᗮ) (n : ‖x‖ = 1) :
    ‖op X-op Y‖ ≤ 3*‖lineCode J K x X-lineCode J K x Y‖ + 54*a+b := by
  unfold EnergyBound at e
  rw [relative_norm,relative_hs] at e
  have c := subtract_columns u w
  have q := recover_columns (M:=op X-op Y) d
    (show 0 ≤ ‖(fieldLine J K x).starProjection ((op X-op Y) x)‖ + 9*(2*a) by positivity)
    (fun _ i j => line_control s f (by omega) (by positivity) c i j h n) e m price
  rw [sub_apply,map_sub] at q
  change ‖op X-op Y‖ ≤ 3*(‖lineCode J K x X-lineCode J K x Y‖+9*(2*a))+b at q
  linarith only [q]

theorem line_cost (big : 120000000 ≤ t) :
    2*(tower t (220000*Θ.v-6800*Θ.u))⁻¹ ≤ ((tower t (220000*Θ.v-6900*Θ.u))⁻¹)^2 ∧
    54*(tower t (220000*Θ.v-5900*Θ.u))⁻¹+(tower t (220000*Θ.v-6900*Θ.u))⁻¹ ≤ (tower t (220000*Θ.v-7100*Θ.u))⁻¹ := by
  have h : 6000001 ≤ t := by omega
  refine ⟨inv_gap big (by (have := Θ.shape; omega)) ((by norm_num : (2:ℝ) ≤ 80000).trans
    (tower_big h _ (by (have := Θ.shape; omega)))) (by omega),?_⟩
  linarith only [inv_step big (by (have := Θ.shape; omega) : (220000*Θ.v-6900*Θ.u) ≤ (220000*Θ.v-5900*Θ.u)),
    inv_const big (by (have := Θ.shape; omega) : (220000*Θ.v-7100*Θ.u) < (220000*Θ.v-6900*Θ.u)) (by (have := Θ.shape; omega)) (by norm_num : (55:ℝ) ≤ 80000)]

end

/-! Local coordinates for a normalized-small family of normal words. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

theorem FieldDesign.code_pair (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-7100*Θ.u)) X)
    (v : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-7100*Θ.u)) Y)
    (r : ‖vec (offset X)‖^2 ≤ dR E/10^20)
    (e : ‖vec (offset Y)‖^2 ≤ dR E/10^20)
    (l : ‖vec (op X-op Y)‖^2 ≤ dR E/10^20)
    (h : x ∈ Qᗮ) (a : ‖x‖ = 1) :
    ‖op X-op Y‖ ≤ 3*‖lineCode J K x X-lineCode J K x Y‖ + (tower t (220000*Θ.v-7100*Θ.u))⁻¹ := by
  have j := height_factor z.big (le_refl (heightN t (220000*Θ.v-7100*Θ.u))) (by (have := Θ.shape; omega))
    (by (have := Θ.shape; omega) : (220000*Θ.v-7100*Θ.u) < (220000*Θ.v-6800*Θ.u)) (by decide : 2 ≤ 80000)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have q := pow_subset_pow_right o (window_mono z.big (by (have := Θ.shape; omega) : (220000*Θ.v-5900*Θ.u) ≤ (220000*Θ.v-5600*Θ.u)) η)
  obtain ⟨i,c,g⟩ := v.inv.mul u
  obtain ⟨_,d₁,w₁⟩ := u
  obtain ⟨_,d₂,w₂⟩ := v
  have t₁ := m.normal_spread z g (by omega) (by rwa [relative_hs])
  have t₂ := m.normal_off z (w₁.mono q) (by omega) r
  have t₃ := m.normal_off z (w₂.mono q) (by omega) e
  obtain ⟨f,k⟩ := line_cost z.big
  have y := line_records z.units m.field (pulse_ranks z.big z.high.le m.rank).1
    (inv_nonneg.mpr (tower_pos _ _).le) t₂ t₃ t₁ (inv_nonneg.mpr (tower_pos _ _).le) f h a
  linarith only [y,k]

end

/-! Local packing in operator distance costs at most four coordinates. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

theorem FieldDesign.local_count {Ω : Type} (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (w : Finset Ω) (R : Ω → Rot E)
    (words : ∀ i ∈ w, AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T
      (heightN t (220000*Θ.v-7400*Θ.u)) (R i))
    (loc : ∀ i ∈ w, ∀ j ∈ w, ‖vec (op (R i)-op (R j))‖^2 ≤ dR E/10^20)
    (sep : ∀ i ∈ w, ∀ j ∈ w, i ≠ j → ρ < ‖op (R i)-op (R j)‖)
    (floor : 4*(tower t (220000*Θ.v-7100*Θ.u))⁻¹ ≤ ρ)
    (fit : 10+ρ ≤ 2^k * ρ) : w.card ≤ 2^(k*4) := by
  by_cases ne : w.Nonempty
  · obtain ⟨i₀,h₀⟩ := ne
    have g := (pulse_ranks z.big z.high.le m.rank).1
    obtain ⟨x,h,n⟩ := perp_unit (P:=Q) (by omega)
    let U (i : Ω) := (R i₀)⁻¹ * R i
    let code (i : Ω) := lineCode J K x (U i)
    have j := height_factor z.big (le_refl (heightN t (220000*Θ.v-7400*Θ.u))) (by (have := Θ.shape; omega))
      (by (have := Θ.shape; omega) : (220000*Θ.v-7400*Θ.u) < (220000*Θ.v-7100*Θ.u)) (by decide : 2 ≤ 80000)
    have u (i : Ω) (e : i ∈ w) :
        AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-7100*Θ.u)) (U i) :=
      ((words i₀ h₀).inv.mul (words _ e)).weaken (by omega) (Subset.refl _)
    have l (i : Ω) (e : i ∈ w) : ‖vec (offset (U i))‖^2 ≤ dR E/10^20 := by
      unfold U
      rw [relative_hs]
      exact loc i e i₀ h₀
    have r : 0 < ρ := lt_of_lt_of_le (mul_pos (by norm_num) (inv_pos.mpr (tower_pos _ _))) floor
    have b (i : Ω) (_ : i ∈ w) : ‖code i‖ ≤ 1 :=
      ((fieldLine J K x).norm_starProjection_apply_le (U i x)).trans_eq
        (((U i).norm_map _).trans n)
    have a (i : Ω) (e : i ∈ w) (j : Ω) (f : j ∈ w) (ne : i ≠ j) :
        ρ/10+ρ/10 ≤ ‖code i-code j‖ := by
      have v := m.code_pair z (u i e) (u j f) (l i e) (l j f)
        (by unfold U;rw [shift_hs];exact loc i e j f) h n
      change ‖op ((R i₀)⁻¹ * R i)-op ((R i₀)⁻¹ * R j)‖ ≤ 3*‖code i-code j‖ + _ at v
      rw [shift_distance] at v
      linarith only [v,floor,r,sep i e j f ne]
    refine (ball_count w code (l:=k) (by positivity) ?_ b a).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (line_rank_le _ _ _)))
    linarith only [fit]
  simp [not_nonempty_iff_eq_empty.mp ne]

end

/-! Extract a family separated in normalized Hilbert--Schmidt norm with a four-coordinate loss. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

def HSSeparated (D : Finset (Rot E)) (r : ℝ) :=
  ∀ U ∈ D, ∀ V ∈ D, U ≠ V → r < ‖frame (op U) - frame (op V)‖

omit [DecidableEq (Rot E)] in
theorem hs_scale [Nontrivial E] (u : ‖frame (op X) - frame (op Y)‖ ≤ 1/10^10) :
    ‖vec (op X-op Y)‖^2 ≤ dR E/10^20 := by
  rw [vec_to_frame,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (dR_nonneg E),frame_sub]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u 2) (dR_nonneg E)).trans_eq
    (by ring)

theorem FieldDesign.code_extract (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (words : ∀ X ∈ A₁, AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T
      (heightN t (220000*Θ.v-7400*Θ.u)) X)
    (sep : UDSeparated A₁ ρ)
    (floor : 4*(tower t (220000*Θ.v-7100*Θ.u))⁻¹ ≤ ρ)
    (fit : 10+ρ ≤ 2^k*ρ) :
    ∃ A ⊆ A₁, HSSeparated A (1/10^11) ∧ A₁.card ≤ A.card*2^(k*4) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp ((Nat.zero_le _).trans_lt z.high)
  obtain ⟨A,a,b,c⟩ := net_exists A₁ (fun X => frame (op X))
    (by norm_num : (0:ℝ) ≤ 1/10^11)
  refine ⟨A,a,b,?_⟩
  let C (V : Rot E) := A₁.filter fun X => ‖frame (op X)-frame (op V)‖ ≤ 1/10^11
  have e (V : Rot E) : C V ⊆ A₁ := filter_subset _ _
  have l (V : Rot E) : (C V).card ≤ 2^(k*4) := by
    apply m.local_count z (C V) id (fun _ j => words _ (e V j)) _
      (fun _ j _ l => sep _ (e V j) _ (e V l)) floor fit
    intro X x Y y
    apply hs_scale
    have r := (mem_filter.mp x).2
    have u := (mem_filter.mp y).2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (frame (op V)) _).trans ?_
    rw [norm_sub_rev (frame (op V))]
    exact (add_le_add r u).trans (by norm_num)
  have sub : A₁ ⊆ A.biUnion C := by
    intro X x
    obtain ⟨V,v,g⟩ := c X x
    exact mem_biUnion.mpr ⟨V,v,mem_filter.mpr ⟨x,g⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum fun V _ => l V).trans_eq (by rw [sum_const,smul_eq_mul])

end

/-! Keep the initial entropy after passing to normalized distance. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem AtMost.letter (h : 1 ∈ A₁) (v : X ∈ T) (p : 1 ≤ n) : AtMost A₁ T n X := by
  refine ⟨1,p,?_⟩
  simpa using (NormalWord.letter h v)

theorem FieldDesign.initial (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) :
    ∃ A ⊆ T, HSSeparated A (1/10^11) ∧
      2^(finrank ℝ E*t^(220000*Θ.v-4*Θ.u-1)) < A.card := by
  have y := z.big
  have h : 6000001 ≤ t := by omega
  have one : 1 ∈ (relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η := one_mem_pow (rel_one z.ne)
  have v := inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big h (220000*Θ.v-7100*Θ.u) (by (have := Θ.shape; omega)))
  obtain ⟨A,a,b,c⟩ := m.code_extract z
    (fun _ x => AtMost.letter one x (height_pos _ _)) m.apart
    (by linarith only [v]) (by norm_num : (10:ℝ)+1/20000 ≤ 2^20*(1/20000))
  refine ⟨A,a,b,?_⟩
  have d := z.high
  have p : 80 ≤ finrank ℝ E := by
    have e : t ≤ t^(indexDim-160*Θ.u) := Nat.le_self_pow (by (have := Θ.shape; omega)) _
    omega
  have j : t^(220000*Θ.v-4*Θ.u-1)+1 ≤ t^(220000*Θ.v-4*Θ.u) :=
    Nat.pow_lt_pow_right (by omega) (by (have := Θ.shape; omega))
  have e := Nat.mul_le_mul_left (finrank ℝ E) j
  rw [mul_add,mul_one] at e
  by_contra! k
  refine m.many.not_ge (c.trans ((Nat.mul_le_mul_right _ k).trans ?_))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A finite-dimensional correlation bound by diagonal dominance. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

theorem gram_collision (v : Fin n → E) (h : finrank ℝ E < n)
    (p : 0 ≤ a) (r : ∀ i, ‖v i‖^2 = b)
    (q : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ a) : b ≤ (n:ℝ)*a := by
  have z : ¬LinearIndependent ℝ v := by
    intro c
    exact h.not_ge ((Fintype.card_fin _).symm.le.trans c.fintype_card_le_finrank)
  rw [Fintype.linearIndependent_iff] at z
  push Not at z
  obtain ⟨g,d,i,e⟩ := z
  obtain ⟨j,_,m⟩ := exists_max_image univ (fun k => |g k|) ⟨i,mem_univ _⟩
  have vj := (abs_pos.mpr e).trans_le (m i (mem_univ _))
  have s : ∑ k, g k*⟪v k,v j⟫ = 0 := by
    simp only [← real_inner_smul_left,← sum_inner,d,inner_zero_left]
  have l : |∑ k ∈ univ.erase j, g k*⟪v k,v j⟫| ≤
      ∑ _k : Fin n, |g j| * a := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (sum_le_sum_of_subset_of_nonneg (erase_subset j univ) fun _ _ _ => by positivity))
    apply sum_le_sum
    intro k hk
    rw [abs_mul]
    exact mul_le_mul (m k (mem_univ _)) (q k j (mem_erase.mp hk).1) (abs_nonneg _) vj.le
  rw [sum_erase_eq_sub (mem_univ _),s,zero_sub,abs_neg,abs_mul,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg ‖v j‖),r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm] at l
  exact le_of_mul_le_mul_left l vj

end

/-! A short positive power has substantial trace correlation with a given matrix. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct

theorem orbit_inner (X : Rot E) (M : E →L[ℝ] E) (p : n ≤ k) :
    ⟪vec (op (X^n)*M),vec (op (X^k)*M)⟫ =
      realTr (adjoint M * (op (X^(k-n))*M)) := by
  rw [vec_trace,transpose_mul,reverse_adj,mul_assoc,← mul_assoc (op (X^n)⁻¹),
    ← map_mul,show (X^n)⁻¹*X^k = X^(k-n) by
      rw [inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le p]]

theorem orbit_collision (X : Rot E) (M : E →L[ℝ] E) (p : 0 ≤ a)
    (h : ∀ j : ℕ, 0 < j → j ≤ (finrank ℝ E)^2 →
      |realTr (adjoint M * (op (X^j)*M))| ≤ a) :
    ‖M‖^2 ≤ ((dR E)^2+1)*a := by
  let N := (finrank ℝ E)^2+1
  let v (i : Fin N) := vec (op (X^i.val)*M)
  have e (i j : Fin N) (p : i < j) : |⟪v i,v j⟫| ≤ a := by
    unfold v
    rw [orbit_inner X M p.le]
    exact h _ (by omega) (by unfold N at *;omega)
  have r (i j : Fin N) (p : i ≠ j) : |⟪v i,v j⟫| ≤ a := by
    rcases lt_or_gt_of_ne p with l|l
    · exact e i j l
    have h' : ⟪v i,v j⟫ = ⟪v j,v i⟫ := real_inner_comm (v j) (v i)
    exact (congrArg abs h').le.trans (e j i l)
  have g : finrank ℝ (E ⊗[ℝ] E) < N := by
    rw [finrank_tensorProduct,← sq];exact Nat.lt_succ_self _
  have f := gram_collision v g p (b:=‖vec M‖^2)
    (fun i => by unfold v;rw [hs_left_op]) r
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_lt_vec _) _).trans (f.trans_eq
    (by simp only [N,dR,Nat.cast_add,Nat.cast_pow,Nat.cast_one]))

end

/-! Linearize the change of a positive power under conjugation. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

def conjugateDiff (X Y : Rot E) := op (Y⁻¹*X*Y)-op X

def turnResidual (X Y : Rot E) (M : E →L[ℝ] E) (j : ℕ) :=
  conjugateDiff (X^j) Y - (j:ℝ) • (op (X^j)*M)

omit [FiniteDimensional ℝ E]

theorem diff_turn (X Y : Rot E) :
    conjugateDiff X Y = op X * offset (turnComm X Y) := by
  rw [conjugateDiff,turnComm,offset,mul_sub,mul_one,← map_mul,mul_inv_cancel_left]

theorem residual_step (X Y : Rot E) (h : conjugateDiff X Y = op X*M) (j : ℕ) :
    turnResidual X Y M (j+1) =
      turnResidual X Y M j * op (Y⁻¹*X*Y) +
      (j:ℝ) • (op (X^j)*(M*op (Y⁻¹*X*Y)-op X*M)) := by
  have e : op (Y⁻¹*X*Y) = op X*M+op X := sub_eq_iff_eq_add.mp h
  have l : Y⁻¹*X^(j+1)*Y = Y⁻¹*X^j*Y*(Y⁻¹*X*Y) := by
    rw [pow_succ];simp only [mul_assoc,mul_inv_cancel_left]
  unfold turnResidual conjugateDiff
  rw [l,pow_succ,map_mul _ (Y⁻¹*X^j*Y),map_mul _ (X^j),Nat.cast_add,Nat.cast_one,
    add_smul,one_smul,sub_mul,sub_mul,smul_mul_assoc,mul_sub,smul_sub]
  simp only [mul_assoc (op (X^j))]
  rw [show op (X^j) * op (Y⁻¹*X*Y) = op (X^j) * (op X*M)+op (X^j)*op X by rw [e,mul_add]]
  abel

theorem residual_single (h : conjugateDiff X Y = op X*M) :
    ‖M*op (Y⁻¹*X*Y)-op X*M‖ ≤ commError M X + ‖M‖^2 := by
  have e : op (Y⁻¹*X*Y) = op X*M+op X := sub_eq_iff_eq_add.mp h
  rw [e,mul_add,add_sub_assoc,add_comm (commError M X),sq]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_mul_le _ _).trans_eq (by rw [op_left])

end

/-! The quadratic error and a cyclic trace estimate for powers. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

omit [FiniteDimensional ℝ E] in
theorem turn_residual_norm (h : conjugateDiff X Y = op X*M) (j : ℕ) :
    ‖turnResidual X Y M j‖ ≤ (j:ℝ)^2 * (commError M X + ‖M‖^2) := by
  induction j with
  | zero => simp [turnResidual,conjugateDiff]
  | succ j ih =>
    rw [residual_step _ _ h]
    refine (norm_add_le _ _).trans ?_
    rw [op_right,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),op_left,
      Nat.cast_add,Nat.cast_one]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left (residual_single h)
      (Nat.cast_nonneg j))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) j])
      (add_nonneg (commError_nonneg _ _) (sq_nonneg _))

theorem diff_trace (X Y : Rot E) (M : E →L[ℝ] E) :
    |realTr (adjoint M * conjugateDiff X Y)| ≤ dR E * commError M Y := by
  rw [diff_turn,← commError_adjoint]
  refine abs_le.mpr ⟨?_,comm_pairing X Y _⟩
  have c := comm_pairing X Y (-adjoint M)
  rw [neg_mul,map_neg,commError_neg] at c
  exact neg_le.mp c

theorem residual_trace (h : conjugateDiff X Y = op X*M) (j : ℕ) :
    |realTr (adjoint M * turnResidual X Y M j)| ≤
      dR E * (‖M‖ * ((j:ℝ)^2 * (commError M X + ‖M‖^2))) := by
  refine (realTr_bound _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans ?_) (dR_nonneg _))
  rw [adjoint.norm_map]
  exact mul_le_mul_of_nonneg_left (turn_residual_norm h _) (norm_nonneg _)

end

/-! An upper bound on all the positive-power correlations up to the dimension squared. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

theorem turn_correlation (h : conjugateDiff X Y = op X*M) (lo : 0 < j)
    (hi : j ≤ (finrank ℝ E)^2) (x : commError M X ≤ ε) (y : commError M Y ≤ ε) :
    |realTr (adjoint M * (op (X^j)*M))| ≤
      dR E*ε + dR E*‖M‖*(dR E)^2*(ε+‖M‖^2) := by
  have d := dR_nonneg E
  have jp : 1 ≤ (j:ℝ) := by exact_mod_cast lo
  have l : (j:ℝ) ≤ (dR E)^2 := by unfold dR;exact_mod_cast hi
  have g := residual_trace h j
  rw [turnResidual,mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul] at g
  have a := diff_trace (X^j) Y M
  have c := (abs_le.mp g)
  have e := abs_le.mp (a.trans (mul_le_mul_of_nonneg_left y d))
  have r := mul_le_mul_of_nonneg_left
    (mul_le_mul l (add_le_add_left x (‖M‖^2)) (add_nonneg (commError_nonneg _ _) (sq_nonneg _))
      (sq_nonneg _)) (mul_nonneg d (norm_nonneg M))
  have w := mul_le_mul_of_nonneg_right (show 0 ≤ (j:ℝ) - 1 by linarith only [jp])
    (mul_nonneg d ((commError_nonneg _ _).trans y))
  have z := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg j)
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ) by positivity)
  rw [show (j:ℝ) * |realTr (adjoint M * (op (X^j)*M))| =
      |(j:ℝ)*realTr (adjoint M * (op (X^j)*M))| by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]]
  exact abs_le.mpr ⟨by linarith only [z,w,c.2,e.1],by linarith only [z,w,c.1,e.2]⟩

theorem turn_collision (h : conjugateDiff X Y = op X*M)
    (x : commError M X ≤ ε) (y : commError M Y ≤ ε) :
    ‖M‖^2 ≤ (dR E^2+1)*(dR E*ε + dR E*‖M‖*dR E^2*(ε+‖M‖^2)) := by
  have d := dR_nonneg E
  have r := (commError_nonneg _ _).trans y
  exact orbit_collision X M (by positivity) (fun _ l u => turn_correlation h l u x y)

end

/-! Absorb the cubic remainder at polynomial resolution. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem turn_absorb (x : 1 ≤ a) (y : 0 ≤ b) (u : 0 ≤ ε)
    (h : 4*a^5*b ≤ 1)
    (z : b^2 ≤ (a^2+1)*(a*ε + a*b*a^2*(ε+b^2))) :
    b^2 ≤ 8*a^5*ε := by
  have l : 1 ≤ a^2 := one_le_pow₀ x
  have p := mul_le_mul_of_nonneg_right (show a^2+1 ≤ 2*a^2 by linarith)
    (show 0 ≤ a*ε + a*b*a^2*(ε+b^2) by positivity)
  have q := mul_le_mul_of_nonneg_right h (show 0 ≤ ε+b^2 by positivity)
  have r := mul_le_mul_of_nonneg_right
    (show a^3 ≤ a^5 from pow_le_pow_right₀ x (by decide)) u
  have s := mul_le_mul_of_nonneg_right (show 1 ≤ a^5 from one_le_pow₀ x) u
  linarith only [z,p,q,r,s,u]

end

/-! An inverse-polynomial commutator of normal words is exponentially small. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

theorem FieldDesign.turn_tiny (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-7100*Θ.u)) X)
    (v : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-7100*Θ.u)) Y)
    (h : 4 * dR E^5 * commError (op X) Y ≤ 1)
    (s₁ : commError (op X) Y ≤ 1/10^10) :
    commError (op X) Y ≤ (tower t (220000*Θ.v-5000*Θ.u))⁻¹ := by
  have a := height_factor z.big (le_refl (heightN t (220000*Θ.v-7100*Θ.u))) (by (have := Θ.shape; omega))
    (by (have := Θ.shape; omega) : (220000*Θ.v-7100*Θ.u) < (220000*Θ.v-6800*Θ.u)) (by decide : 4 ≤ 80000)
  have b := height_le z.big (by (have := Θ.shape; omega) : (220000*Θ.v-7100*Θ.u) ≤ (220000*Θ.v-6200*Θ.u))
  have o : 1 ∈ relatives s B := rel_one z.ne
  have f := pow_subset_pow_right o
    (window_mono z.big (by (have := Θ.shape; omega) : (220000*Θ.v-5900*Θ.u) ≤ (220000*Θ.v-4100*Θ.u)) η)
  have g : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-6800*Θ.u)) (turnComm X Y) :=
    (((u.inv.mul v.inv).mul u).mul v).weaken (by omega) (Subset.refl _)
  obtain ⟨j,l,n⟩ := g
  have e := (m.normalized_gap z n l (by
    refine (vec_bound _).trans ?_
    rw [turn_norm,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
      (commError_nonneg _ _) s₁ 2).trans (by norm_num)) (Nat.cast_nonneg _))).2
  obtain ⟨_,i,k⟩ := u.weaken b f
  obtain ⟨_,r,y⟩ := v.weaken b f
  have c := turn_collision (ε:=(tower t (220000*Θ.v-4400*Θ.u))⁻¹) (diff_turn X Y) (by rw [error_offset];exact e _ i _ k)
    (by rw [error_offset];exact e _ r _ y)
  rw [turn_norm] at c
  have d : 1 ≤ dR E := by
    unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by have := z.high;omega)
  have w := turn_absorb d (commError_nonneg _ _)
    (inv_nonneg.mpr (tower_pos _ _).le) h c
  have a₁ := dim_fee z.big z.wide z.dim (by (have := Θ.shape; omega) : 3 < (220000*Θ.v-5000*Θ.u))
    (by norm_num : (8:ℝ) ≤ 80000) (by have := z.big;omega : 5+1 ≤ t)
  have a₂ := inv_gap z.big (by (have := Θ.shape; omega) : (220000*Θ.v-5000*Θ.u) < (220000*Θ.v-4400*Θ.u)) a₁
    (by have := z.big;omega : 2+1 ≤ t)
  exact le_of_sq_le_sq (w.trans a₂) (inv_nonneg.mpr (tower_pos _ _).le)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A real diagonal formula for every power difference. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

theorem cos_diag_inner (h : Diagonal e (cosOp X) c₁) (i : ι) (n : ℕ) :
    ⟪op (X^n) (e i),e i⟫ = turnCos n (c₁ i) := by
  have w := congrArg (fun v => ⟪v,e i⟫) (cosOp_eval h n i)
  simp only [cosOp,← reverse_adj,smul_apply,add_apply,real_inner_smul_left,inner_add_left,
    adjoint_inner_left,real_inner_comm (e i) (op _ (e i)),real_inner_self_eq_norm_sq,
    e.orthonormal.norm_eq_one] at w
  rw [real_inner_comm]
  linarith only [w]

def lagIndex (n k : ℕ) := n-k+(k-n)

omit [FiniteDimensional ℝ E] in
theorem rotate_pair (X : Rot E) (x : E) (n k : ℕ) :
    ⟪op (X^n) x,op (X^k) x⟫ = ⟪op (X^(lagIndex n k)) x,x⟫ := by
  have aux (a b : ℕ) (p : b ≤ a) :
      ⟪op (X^a) x,op (X^b) x⟫ = ⟪op (X^(lagIndex a b)) x,x⟫ := by
    rw [show lagIndex a b = a-b by unfold lagIndex;omega,show X^a = X^b*X^(a-b) by
      rw [← pow_add,Nat.add_sub_of_le p]]
    exact (X^b).inner_map_map ((X^(a-b)) x) x
  rcases le_total k n with p|p
  · exact aux _ _ p
  rw [real_inner_comm,show lagIndex n k = lagIndex k n by unfold lagIndex;omega];exact aux _ _ p

theorem rotate_cosine (h : Diagonal e (cosOp X) c₁) (i : ι) (n k : ℕ) :
    ⟪op (X^n) (e i),op (X^k) (e i)⟫ = turnCos (lagIndex n k) (c₁ i) := by
  rw [rotate_pair,cos_diag_inner h]

end

/-! Double angle and positivity of the product kernel, over the reals. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

omit [FiniteDimensional ℝ E] in
theorem double_cos_op (X : Rot E) :
    cosOp (X^2) = (2:ℝ) • (cosOp X * cosOp X) - 1 := by
  simpa only [Nat.zero_add,pow_zero,cosOp_one,pow_one] using cosOp_rec X 0

omit [FiniteDimensional ℝ E] in
theorem cosine_double (h : Diagonal e (cosOp X) c₁) (i : ι) (n : ℕ) :
    turnCos (n*2) (c₁ i) = 2*turnCos n (c₁ i)^2 - 1 := by
  have a := cosOp_eval h (n*2) i
  rw [pow_mul,double_cos_op,sub_apply,smul_apply] at a
  change (2:ℝ) • cosOp (X^n) (cosOp (X^n) (e i)) - e i = _ at a
  rw [cosOp_eval h,map_smul,cosOp_eval h] at a
  have b := congrArg (fun v => ⟪v,e i⟫) a
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    e.orthonormal.norm_eq_one] at b
  linarith only [b]

def cosKernel (l : ℕ) (a b : ℝ) :=
  ∑ n ∈ range l, ∑ k ∈ range l, turnCos (lagIndex n k) a*turnCos (lagIndex n k) b

theorem cos_kernel_pos (h : Diagonal e (cosOp X) c₁) (i j : ι) (l : ℕ) :
    0 ≤ cosKernel l (c₁ i) (c₁ j) := by
  let u (n : ℕ) := op (X^n) (e i) ⊗ₜ[ℝ] op (X^n) (e j)
  have r := sq_nonneg ‖∑ n ∈ range l, u n‖
  rw [← real_inner_self_eq_norm_sq] at r
  rw [sum_inner] at r
  simpa only [cosKernel,u,inner_sum,inner_tmul,rotate_cosine h] using r

end

/-! A lower bound on the cosine kernel for neighboring eigenvalues. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

theorem cos_kernel_diag (h : Diagonal e (cosOp X) c₁) (i : ι) (l : ℕ) :
    (l:ℝ)^2 / 2 ≤ cosKernel l (c₁ i) (c₁ i) := by
  have r := sq_nonneg ‖∑ n ∈ range l, op (X^(n*2)) (e i)‖
  rw [← real_inner_self_eq_norm_sq] at r
  have a (n k : ℕ) : lagIndex (n*2) (k*2) = lagIndex n k * 2 := by
    unfold lagIndex; omega
  rw [sum_inner] at r
  simp only [inner_sum,rotate_cosine h,a,cosine_double h,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,← mul_sum] at r
  unfold cosKernel
  simp only [← sq]
  linarith only [r]

theorem cosine_compare (a₀ : |a| ≤ 1) (b₀ : |b| ≤ 1) (p : k ≤ l)
    (sm : (l:ℝ)^2*|a-b| ≤ 1/4) :
    turnCos k a * turnCos k a - turnCos k a * turnCos k b ≤ 1/4 := by
  rw [← mul_sub,← turnSlope_eq]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (turnCos_le _ a₀) (mul_le_mul_of_nonneg_left
    ((turnSlope_le k a₀ b₀).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr p) 2)) (abs_nonneg _)) (by positivity) zero_le_one).trans ?_
  rw [one_mul,mul_comm];exact sm

theorem cos_kernel_near (h : Diagonal e (cosOp X) c₁) (i j : ι)
    (sm : (l:ℝ)^2*|c₁ i-c₁ j| ≤ 1/4) :
    (l:ℝ)^2/4 ≤ cosKernel l (c₁ i) (c₁ j) := by
  have a : cosKernel l (c₁ i) (c₁ i) - cosKernel l (c₁ i) (c₁ j) ≤
      ∑ _ ∈ range l, ∑ _ ∈ range l, (1:ℝ)/4 := by
    unfold cosKernel
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro n hn
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro k hk
    apply cosine_compare (cosOp_unit h _) (cosOp_unit h _) _ sm
    simp only [mem_range] at hn hk
    unfold lagIndex;omega
  simp only [sum_const,card_range,nsmul_eq_mul] at a
  linarith only [a,cos_kernel_diag h i l]

end

/-! Spectral weights of a projection in a real orthonormal basis. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

def cosWeight (e : OrthonormalBasis ι ℝ E) (P : Submodule ℝ E) (i : ι) :=
  ⟪P.starProjection (e i),e i⟫

theorem cos_weight_unit (e : OrthonormalBasis ι ℝ E) (P : Submodule ℝ E) (i : ι) :
    0 ≤ cosWeight e P i ∧ cosWeight e P i ≤ 1 := by
  have p : cosWeight e P i = ‖P.starProjection (e i)‖^2 := by
    rw [cosWeight,← real_inner_self_eq_norm_sq,
      inner_starProjection_left_eq_right P (e i) (P.starProjection (e i)),
      starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),real_inner_comm]
  rw [p]
  exact ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) ((P.norm_starProjection_apply_le _).trans_eq
    (e.orthonormal.norm_eq_one _))⟩

theorem cos_weight_sum (e : OrthonormalBasis ι ℝ E) (P : Submodule ℝ E) :
    ∑ i, cosWeight e P i = realTr P.starProjection := (realTr_basis e _).symm

theorem cos_projected (P : Submodule ℝ E) (X : Rot E) :
    realTr (P.starProjection * op X) = realTr (P.starProjection * cosOp X) := by
  have a := realTr_adj (P.starProjection*op X)
  rw [transpose_mul,proj_adj,reverse_adj,realTr_comm] at a
  rw [cosOp,mul_smul_comm,mul_add,map_smul,map_add,a,smul_eq_mul]
  ring

theorem cos_weight_power (h : Diagonal e (cosOp X) c₁) (P : Submodule ℝ E) (n : ℕ) :
    realTr (P.starProjection*op (X^n)) = ∑ i, cosWeight e P i * turnCos n (c₁ i) := by
  rw [cos_projected,realTr_basis e]
  apply sum_congr rfl
  intro i _
  change ⟪P.starProjection (cosOp (X^n) (e i)),e i⟫ = _
  rw [cosOp_eval h,map_smul,real_inner_smul_left,mul_comm,cosWeight]

end

/-! Bounding a sum over positive and negative lags by two copies of one interval. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem lag_part (f : ℕ → ℝ) (p : ∀ n, 0 ≤ f n) (s : Finset ℕ)
    (a : ∀ k ∈ s, lagIndex n k < l)
    (b : Set.InjOn (lagIndex n) (s:Set ℕ)) :
    ∑ k ∈ s, f (lagIndex n k) ≤ ∑ k ∈ range l, f k := by
  rw [← sum_image b]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k h
    obtain ⟨i,w,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (a _ w)
  · exact fun k _ _ => p k

theorem lag_both (f : ℕ → ℝ) (p : ∀ n, 0 ≤ f n) (a : n < l) :
    ∑ k ∈ range l, f (lagIndex n k) ≤ 2*∑ k ∈ range l, f k := by
  rw [← sum_filter_add_sum_filter_not _ (fun k => k < n),two_mul]
  apply add_le_add <;> apply lag_part f p
  all_goals
    simp only [Set.InjOn,mem_coe,mem_filter,mem_range,lagIndex]
    omega

theorem lag_total (f : ℕ → ℝ) (p : ∀ n, 0 ≤ f n) (l : ℕ) :
    ∑ n ∈ range l, ∑ k ∈ range l, f (lagIndex n k) ≤
      (l:ℝ)*(2*∑ k ∈ range l, f k) := by
  exact (sum_le_sum fun _ h => lag_both f p (mem_range.mp h)).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

end

/-! The weighted cosine energy is controlled by the projected traces. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

theorem swap_double (l : ℕ) (f : ι → ι → ℕ → ℕ → ℝ) :
    (∑ i, ∑ j, ∑ n ∈ range l, ∑ k ∈ range l, f i j n k) =
      ∑ n ∈ range l, ∑ k ∈ range l, ∑ i, ∑ j, f i j n k := by
  let A := (univ : Finset ι) ×ˢ (univ : Finset ι)
  let B := range l ×ˢ range l
  have a := sum_comm (s:=A) (t:=B) (f:=fun i n => f i.1 i.2 n.1 n.2)
  simpa only [A,B,sum_product] using a

theorem cos_energy (h : Diagonal e (cosOp X) c₁) (P : Submodule ℝ E) (l : ℕ) :
    ∑ i, ∑ j, cosWeight e P i * cosWeight e P j * cosKernel l (c₁ i) (c₁ j) ≤
      (l:ℝ)*(2*∑ n ∈ range l, realTr (P.starProjection * op (X^n))^2) := by
  refine le_trans ?_ (lag_total (fun k => realTr (P.starProjection * op (X^k))^2)
    (fun _ => sq_nonneg _) l)
  simp only [cosKernel,mul_sum]
  rw [swap_double]
  apply le_of_eq
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro k _
  rw [cos_weight_power h,sq,sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end

/-! Partition a finite real spectrum at all its wide gaps. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

def upperCuts (v : ι → ℝ) (ρ x : ℝ) :=
  {y : ℝ | x ≤ y ∧ ∀ i, v i ≤ y ∨ y+ρ ≤ v i}

theorem cut_close {x₁ x₂ : ℝ} (v : ι → ℝ) (ρ : ℝ)
    (h : upperCuts v ρ x₁ = upperCuts v ρ x₂)
    (p : 0 ≤ ρ) : x₂ ≤ x₁+((Fintype.card ι:ℝ)+1)*ρ := by
  by_contra! ne
  have ex (i : Fin (Fintype.card ι+1)) :
      ∃ k, x₁+(i.val:ℝ)*ρ < v k ∧ v k < x₁+(i.val:ℝ)*ρ+ρ := by
    by_contra! r
    have w : x₁+(i.val:ℝ)*ρ ∈ upperCuts v ρ x₁ := by
      refine ⟨le_add_of_nonneg_right (by positivity),fun j => ?_⟩
      exact or_iff_not_imp_left.mpr fun l => r j (lt_of_not_ge l)
    rw [h] at w
    have d : (i.val:ℝ) ≤ (Fintype.card ι:ℝ)+1 := by exact_mod_cast i.isLt.le
    linarith only [w.1,ne,mul_le_mul_of_nonneg_right d p]
  choose f a b using ex
  have strict : StrictMono (fun i => v (f i)) := by
    intro i j ij
    have k : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ij)
    change v (f i) < v (f j)
    linarith only [b i,a j,mul_le_mul_of_nonneg_right k p]
  have g := Fintype.card_le_of_injective f
    (fun i j z => strict.injective (congrArg v z))
  rw [Fintype.card_fin] at g
  omega

def specCode (v : ι → ℝ) (ρ : ℝ) (i : ι) := upperCuts v ρ (v i)

theorem spec_near {i j : ι} (h : specCode c₁ ρ i = specCode c₁ ρ j) (p : 0 ≤ ρ) :
    |c₁ i-c₁ j| ≤ ((Fintype.card ι:ℝ)+1)*ρ := by
  rw [abs_le]
  constructor <;> linarith only [cut_close c₁ ρ h p,cut_close c₁ ρ h.symm p]

omit [Fintype ι] in
theorem spec_apart {i j : ι} (h : specCode c₁ ρ i ≠ specCode c₁ ρ j) :
    ρ ≤ |c₁ i-c₁ j| := by
  by_contra! p
  rw [abs_lt] at p
  refine h (Set.ext fun x => ⟨fun a => ⟨?_,a.2⟩,fun a => ⟨?_,a.2⟩⟩)
  · rcases a.2 j with b|b
    · exact b
    linarith only [p.1,a.1,b]
  · rcases a.2 i with b|b
    · exact b
    linarith only [p.2,a.1,b]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Weighted masses of spectral bands and the loss from discarding large bands. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

def bandIds (π₀ : ι → κ) := univ.image π₀

def bandSet (π₀ : ι → κ) (b : κ) := univ.filter (fun i => π₀ i = b)

def lightIds (π₀ : ι → κ) (m : ℕ) :=
  (bandIds π₀).filter fun b => (bandSet π₀ b).card ≤ m

def bandLoss [DecidableEq ι] (π₀ : ι → κ) (m : ℕ) :=
  univ.filter fun i => ∀ b ∈ lightIds π₀ m, i ∉ bandSet π₀ b

def bandMass (π₀ : ι → κ) (wt : ι → ℝ) (b : κ) :=
  ∑ i ∈ bandSet π₀ b, wt i

theorem band_mem (π₀ : ι → κ) (i : ι) : π₀ i ∈ bandIds π₀ :=
  mem_image_of_mem _ (mem_univ _)

theorem band_point (π₀ : ι → κ) (i : ι) (b : κ) :
    i ∈ bandSet π₀ b ↔ π₀ i = b := by simp [bandSet]

theorem band_id_bound (π₀ : ι → κ) (m : ℕ) : (lightIds π₀ m).card ≤ Fintype.card ι :=
  (card_filter_le _ _).trans (card_image_le.trans_eq card_univ)

theorem band_mass_sum (π₀ : ι → κ) (wt : ι → ℝ) :
    ∑ b ∈ bandIds π₀, bandMass π₀ wt b = ∑ i, wt i :=
  sum_fiberwise_of_maps_to (fun i _ => band_mem π₀ i) _

theorem band_card_sum (π₀ : ι → κ) :
    ∑ b ∈ bandIds π₀, ((bandSet π₀ b).card:ℝ) = Fintype.card ι := by
  simpa only [bandMass,sum_const,nsmul_eq_mul,mul_one,card_univ] using
    band_mass_sum π₀ (fun _ => 1)

end

/-! Control the total dimension of the large bands using a weighted sum of squares. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable [DecidableEq ι]

theorem band_loss_iff {i : ι} :
    i ∈ bandLoss π₀ m ↔ m < (bandSet π₀ (π₀ i)).card := by
  rw [bandLoss,Finset.mem_filter]
  simp only [mem_univ,true_and,lightIds,Finset.mem_filter,band_point]
  constructor
  · intro h
    exact lt_of_not_ge (fun w => h _ ⟨band_mem π₀ i,w⟩ rfl)
  · rintro h _ ⟨_,l⟩ rfl
    exact h.not_ge l

theorem band_loss_sum (π₀ : ι → κ) (m : ℕ) :
    ((bandLoss π₀ m).card:ℝ) =
      ∑ b ∈ bandIds π₀, if m < (bandSet π₀ b).card then ((bandSet π₀ b).card:ℝ) else 0 := by
  have e := band_mass_sum π₀ (fun i => if i ∈ bandLoss π₀ m then 1 else 0)
  rw [← sum_filter,show univ.filter (fun i => i ∈ bandLoss π₀ m) = bandLoss π₀ m by ext;simp,
    sum_const,nsmul_eq_mul,mul_one] at e
  rw [← e]
  apply sum_congr rfl
  intro b _
  unfold bandMass
  rw [show (if m < (bandSet π₀ b).card then ((bandSet π₀ b).card:ℝ) else 0) =
    ∑ _ ∈ bandSet π₀ b, if m < (bandSet π₀ b).card then (1:ℝ) else 0 by
      rw [sum_const,nsmul_eq_mul];split <;>simp]
  apply sum_congr rfl
  intro i h
  simp only [band_loss_iff,(band_point _ _ _).mp h]

theorem band_pay {u r : ℝ} (a : r ≤ u) :
    (m:ℝ)*(if (m:ℝ)<u then u else 0) ≤ 2*m*(u-r)+r^2 := by
  split
  · rename_i h
    nlinarith only [sq_nonneg (r-m),mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) m)]
  · rw [mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr a)) (sq_nonneg _)

end

/-! Sum the dimension estimate and express it through the trace deficit. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

theorem band_pay_total [DecidableEq ι] (π₀ : ι → κ) (m : ℕ) (a : ∀ i, wt i ≤ 1) :
    (m:ℝ)*(bandLoss π₀ m).card ≤
      2*m*((Fintype.card ι:ℝ)-∑ i, wt i) + ∑ b ∈ bandIds π₀, bandMass π₀ wt b^2 := by
  rw [band_loss_sum,← band_card_sum π₀,← band_mass_sum π₀,← sum_sub_distrib,
    mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro b _
  simpa only [Nat.cast_lt] using band_pay (m:=m) (show bandMass π₀ wt b ≤ ((bandSet π₀ b).card:ℝ) by
    unfold bandMass
    exact (sum_le_sum fun i _ => a i).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one]))

theorem band_pay_trace [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)
    (π₀ : ι → κ) (P : Submodule ℝ E) (m : ℕ) :
    (m:ℝ)*(bandLoss π₀ m).card ≤
      2*m*(dR E-realTr P.starProjection) +
        ∑ b ∈ bandIds π₀, bandMass π₀ (cosWeight e P) b^2 := by
  have a := band_pay_total π₀ m (fun i => (cos_weight_unit e P i).2)
  rw [cos_weight_sum,← finrank_eq_card_basis e.toBasis] at a
  exact a

end

/-! Use positivity outside a single band to estimate the weighted sum of squares. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

theorem band_square_cost (π₀ : ι → κ) (w : ∀ i, 0 ≤ wt i)
    (K : ι → ι → ℝ) (p : ∀ i j, 0 ≤ K i j)
    (h : ∀ i j, π₀ i = π₀ j → a ≤ K i j) :
    a*(∑ b ∈ bandIds π₀, bandMass π₀ wt b ^ 2) ≤
      ∑ i, ∑ j, wt i * wt j * K i j := by
  rw [mul_sum,← band_mass_sum π₀ (fun i => ∑ j, wt i * wt j * K i j)]
  apply sum_le_sum
  intro b _
  unfold bandMass
  rw [sq,sum_mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (bandSet π₀ b)) (fun j _ _ => mul_nonneg (mul_nonneg (w i) (w j)) (p i j)))
  apply sum_le_sum
  intro j hj
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left
    (h i j (((band_point _ _ _).mp hi).trans ((band_point _ _ _).mp hj).symm))
    (mul_nonneg (w i) (w j))

end

/-! A projected power-trace test for the mass of large spectral bands. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

theorem band_square_trace (h : Diagonal e (cosOp X) c₁) (P : Submodule ℝ E)
    (pl : 0 < l)
    (within : ∀ i j, π₀ i = π₀ j → (l:ℝ)^2*|c₁ i-c₁ j| ≤ 1/4) :
    (l:ℝ)*(∑ b ∈ bandIds π₀, bandMass π₀ (cosWeight e P) b ^ 2) ≤
      8*∑ n ∈ range l, realTr (P.starProjection * op (X^n))^2 := by
  have a := (band_square_cost π₀ (fun i => (cos_weight_unit e P i).1)
    _ (fun i j => cos_kernel_pos h i j l)
    (fun i j z => cos_kernel_near h i j (within i j z))).trans (cos_energy h P l)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<l by exact_mod_cast pl)
  linarith only [a]

theorem band_trace_square (P : Submodule ℝ E) (X : Rot E)
    (p : 0 < dR E) (l : ℕ) :
    ∑ n ∈ range l, realTr (P.starProjection * op (X^n))^2 =
      dR E^2 * ∑ n ∈ range l, tau (P.starProjection * op (X^n))^2 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [tau_eq,← mul_pow,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]

theorem band_loss_bound [DecidableEq ι] (h : Diagonal e (cosOp X) c₁)
    (p : 0 < dR E) (pl : 0 < l) (pm : 0 < m)
    (within : ∀ i j, π₀ i = π₀ j → (l:ℝ)^2*|c₁ i-c₁ j| ≤ 1/4)
    (high : dR E-realTr P.starProjection ≤ a*dR E)
    (power : dR E * (∑ n ∈ range l, tau (P.starProjection*op (X^n))^2) ≤ b*l*m) :
    ((bandLoss π₀ m).card:ℝ) ≤ (2*a+8*b)*dR E := by
  have r := band_pay_trace e π₀ P m
  have s := band_square_trace h P pl within
  rw [band_trace_square P X p] at s
  have t : (0:ℝ) < (l:ℝ)*m := by positivity
  apply le_of_mul_le_mul_left _ t
  linarith only [s,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) l),
    mul_le_mul_of_nonneg_left high t.le,mul_le_mul_of_nonneg_left power p.le]

end

/-! Concrete spectral bands at inverse-cubic cosine resolution. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

open scoped Classical

def angleBand (X : Rot E) : Fin (finrank ℝ E) → Set ℝ :=
  specCode (angleValues X) (8 * dR E^3)⁻¹

def bandSpace (X : Rot E) (b : Set ℝ) :=
  axis (angleBasis X) (bandSet (angleBand X) b)

theorem angle_band_near (p : 1 ≤ dR E) (l₀ : l ≤ finrank ℝ E)
    (i j : Fin (finrank ℝ E)) (e : angleBand X i = angleBand X j) :
    (l:ℝ)^2 * |angleValues X i-angleValues X j| ≤ 1/4 := by
  have a := spec_near (c₁:=angleValues X) (ρ:=(8*dR E^3)⁻¹) e (by positivity)
  rw [Fintype.card_fin] at a
  have h : (l:ℝ) ≤ dR E := by unfold dR;exact_mod_cast l₀
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2) a
    (abs_nonneg _) (sq_nonneg _)).trans ?_
  change dR E^2 * ((dR E+1)*(8*dR E^3)⁻¹) ≤ 1/4
  field_simp
  linarith only [p]

theorem angle_band_loss (p : 0 < l) (l₀ : l ≤ finrank ℝ E) (pm : 0 < m)
    (high : dR E-realTr P.starProjection ≤ a*dR E)
    (power : dR E * (∑ n ∈ range l, tau (P.starProjection*op (X^n))^2) ≤ b*l*m) :
    ((bandLoss (angleBand X) m).card:ℝ) ≤ (2*a+8*b)*dR E := by
  have d : 1 ≤ dR E := by unfold dR;exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  exact band_loss_bound (angle_diag X) (zero_lt_one.trans_le d) p pm
    (angle_band_near d l₀) high power

theorem band_dimension (X : Rot E) (z : Set ℝ) (h : z ∈ lightIds (angleBand X) m) :
    finrank ℝ (bandSpace X z) ≤ m := by
  rw [bandSpace,axis_rank];exact (mem_filter.mp h).2

theorem band_separation (X : Rot E) (z : Set ℝ) :
    Separated (bandSet (angleBand X) z) (angleValues X) (8 * dR E^3)⁻¹ := by
  intro i h j w
  apply spec_apart
  intro e
  exact w ((band_point _ _ _).mpr (e.symm.trans ((band_point _ _ _).mp h)))

end

/-! Independently correct the action on each spectral band. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

theorem band_correct (v : commError P.starProjection X ≤ δ) (sm : δ < 1) :
    ∃ U : Rot P, Shadows P.subtypeₗᵢ X U (2*δ) := by
  have p := (commError_nonneg _ _).trans v
  have e := compressed_action v
  have r (x : P) : (1-δ)*‖x‖ ≤ ‖Rotations.compress P (op X) x‖ := by
    have a := (norm_sub_norm_le _ _).trans (e x)
    rw [X.norm_map] at a
    change ‖x‖ - ‖Rotations.compress P (op X) x‖ ≤ δ*‖x‖ at a
    linarith only [a]
  obtain ⟨U,h⟩ := polar _ p sm ((compress_le P _).trans (norm_op X)) r
  refine ⟨U,fun x => ?_⟩
  rw [← sub_add_sub_cancel _ (P.subtypeₗᵢ (Rotations.compress P (op X) x)),two_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (e x) ?_)
  rw [← map_sub,LinearIsometry.norm_map,norm_sub_rev]
  exact ((op U-Rotations.compress P (op X)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem band_cos_comm (w : commError (op X) Y ≤ δ) :
    commError (cosOp X) Y ≤ δ := by
  have u := commError_add w ((commError_adjoint (op X) Y).le.trans w)
  rw [cosOp,← reverse_adj,commError_smul,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith only [u]

theorem band_comm (p : 0 < dR E) (w : commError (op X) Y ≤ δ) (z : Set ℝ) :
    commError (bandSpace X z).starProjection Y ≤ 8*dR E^5*δ := by
  have a := (angle_diag X).cut (band_separation X z) (by positivity) (band_cos_comm w)
  rw [Fintype.card_fin,inv_inv] at a
  refine le_trans a ?_
  unfold dR
  exact le_of_eq (by ring)

end

/-! Orthogonal maps on individual bands and comparison with an ambient rotation. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable [DecidableEq ι]

abbrev BandGroup (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :=
  ∀ b, Rot (axis e (bandSet π₀ b))

def Tracks (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    (X : Rot E) (U : BandGroup e π₀) (δ : ℝ) :=
  ∀ b, Shadows (axis e (bandSet π₀ b)).subtypeₗᵢ X (U b) δ

variable {g₁ g₂ : BandGroup e π₀}

omit [FiniteDimensional ℝ E] [DecidableEq ι]

theorem Tracks.inv (w : Tracks e π₀ X g₁ δ) : Tracks e π₀ X⁻¹ g₁⁻¹ δ :=
  fun b => (w b).symm

theorem Tracks.mul (u : Tracks e π₀ X g₁ δ) (v : Tracks e π₀ Y g₂ ε) :
    Tracks e π₀ (X*Y) (g₁*g₂) (δ+ε) := by
  rw [add_comm];exact fun b => (u b).mul (v b)

theorem Tracks.increase (u : Tracks e π₀ X g₁ δ) (l : δ ≤ ε) : Tracks e π₀ X g₁ ε :=
  fun b v => (u b v).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))

theorem Tracks.id (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :
    Tracks e π₀ 1 1 0 := by
  intro b x
  change ‖(x:E)-(x:E)‖ ≤ _
  simp

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Simultaneous correction with a uniform exponential accuracy. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open scoped Classical

def cellRadius (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  (10^11*dR E^5)⁻¹

omit [FiniteDimensional ℝ E] in
theorem cell_small (p : 1 ≤ dR E) (h : δ ≤ cellRadius E) :
    4*dR E^5*δ ≤ 1 ∧ δ ≤ 1/10^10 := by
  have g : 1 ≤ dR E^5 := one_le_pow₀ p
  have a : (10:ℝ)^11*dR E^5 * δ ≤ 1 := by
    rw [mul_comm,← le_div_iff₀ (by positivity),one_div];exact h
  have z : (10:ℝ)^10 ≤ 10^11*dR E^5 := by linarith only [g]
  refine ⟨by linarith only [a],h.trans (by rw [one_div];exact inv_anti₀ (by norm_num) z)⟩

theorem small_band_action (p : 0 < dR E) (v : commError (op X) Y ≤ δ)
    (h : 8*dR E^5*δ ≤ a) (sm : a < 1) :
    ∃ g : BandGroup (angleBasis X) (angleBand X),
      Tracks (angleBasis X) (angleBand X) Y g (2*a) := by
  have l (z : Set ℝ) := band_correct ((band_comm p v z).trans h) sm
  choose g hg using l
  exact ⟨g,hg⟩

omit [FiniteDimensional ℝ E] in
theorem conjugate_distance (X Y Z : Rot E) :
    commError (op X) (Z⁻¹*Y) = ‖op (Z*X*Z⁻¹) - op (Y*X*Y⁻¹)‖ := by
  rw [commError_as_conjugate,← map_mul,← map_mul,← op_left Z,← op_right Z⁻¹ (op Z * _),
    mul_sub,sub_mul]
  simp only [← map_mul,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,
    mul_inv_cancel,mul_one]

end

/-! For a cell of conjugators all relative elements have accurate block actions. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical

theorem FieldDesign.cell_action (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (v : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-7400*Θ.u)) X)
    (y : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-7400*Θ.u)) Y)
    (r : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-7400*Θ.u)) Z)
    (h : ‖op (Z*X*Z⁻¹)-op (Y*X*Y⁻¹)‖ ≤ cellRadius E) :
    ∃ g : BandGroup (angleBasis X) (angleBand X),
      Tracks (angleBasis X) (angleBand X) (Z⁻¹*Y) g (2*(tower t (220000*Θ.v-5600*Θ.u))⁻¹) := by
  have a := height_factor z.big (le_refl (heightN t (220000*Θ.v-7400*Θ.u))) (by (have := Θ.shape; omega))
    (by (have := Θ.shape; omega) : (220000*Θ.v-7400*Θ.u) < (220000*Θ.v-7100*Θ.u)) (by decide : 2 ≤ 80000)
  have d : 1 ≤ dR E := by
    unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by have := z.high;omega)
  rw [← conjugate_distance] at h
  obtain ⟨u,w⟩ := cell_small d h
  have c := m.turn_tiny z (v.weaken (by omega) (Subset.refl _))
    ((r.inv.mul y).weaken (by omega) (Subset.refl _)) u w
  have fee := dim_fee z.big z.wide z.dim (by (have := Θ.shape; omega) : 3 < (220000*Θ.v-5600*Θ.u))
    (by norm_num : (8:ℝ) ≤ 80000) (by have := z.big;omega : 5+1 ≤ t)
  apply small_band_action (zero_lt_one.trans_le d) c (inv_fee z.big (by (have := Θ.shape; omega)) fee)
  exact inv_lt_one_of_one_lt₀ ((by norm_num : (1:ℝ)<80000).trans_le
    (tower_big (by have := z.big;omega) _ (by (have := Θ.shape; omega))))

end

/-! Orthogonality and coordinates of the spectral summands. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

omit [FiniteDimensional ℝ E] in
theorem band_axis (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) (i : ι) :
    e i ∈ axis e (bandSet π₀ (π₀ i)) :=
  subset_span ⟨(⟨i,(band_point _ _ _).mpr rfl⟩ : bandSet π₀ (π₀ i)),rfl⟩

theorem band_orthogonal (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    {b c : κ} (h : b ≠ c) :
    axis e (bandSet π₀ b) ≤ (axis e (bandSet π₀ c))ᗮ := by
  classical
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  change e i ∈ (axis e (bandSet π₀ c))ᗮ
  rw [← starProjection_apply_eq_zero_iff,axis_proj]
  have w : i.val ∉ bandSet π₀ c := fun v => h
    (((band_point _ _ _).mp i.prop).symm.trans ((band_point _ _ _).mp v))
  rw [ite_eq_right w,zero_smul]

theorem down_orthogonal (h : v ∈ Pᗮ) :
    down P.subtypeₗᵢ v = 0 := by
  have a : ⟪down P.subtypeₗᵢ v,down P.subtypeₗᵢ v⟫ = 0 := by
    rw [down,adjoint_inner_right]
    exact h _ (down P.subtypeₗᵢ v).prop
  exact inner_self_eq_zero.mp a

omit [FiniteDimensional ℝ E] in
theorem band_vanish (e : OrthonormalBasis ι ℝ E) (h : u₀ ∉ bandIds π₀)
    (v : axis e (bandSet π₀ u₀)) : v = 0 := by
  suffices s : axis e (bandSet π₀ u₀) ≤ ⊥ by
    exact Subtype.ext (show (v:E) = 0 from s v.prop)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact False.elim (h (((band_point _ _ _).mp i.prop) ▸ band_mem π₀ i))

end

/-! The orthogonal direct sum of the individual band actions. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

def bandOp (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    (g : BandGroup e π₀) : E →L[ℝ] E :=
  ∑ b ∈ bandIds π₀, liftOp (axis e (bandSet π₀ b)).subtypeₗᵢ (op (g b))

theorem band_op_on (g : BandGroup e π₀) (b : κ) (v : axis e (bandSet π₀ b)) :
    bandOp e π₀ g (v:E) = (g b v:E) := by
  by_cases t : b ∈ bandIds π₀
  · rw [bandOp,sum_apply,sum_eq_single_of_mem b t]
    · exact lift_on (axis e (bandSet π₀ b)).subtypeₗᵢ (op (g b)) v
    intro c _ n
    rw [lift_apply,down_orthogonal (band_orthogonal e π₀ (Ne.symm n) v.prop),map_zero,map_zero]
  rw [band_vanish e t v]
  simp

theorem band_op_mul (g h : BandGroup e π₀) :
    bandOp e π₀ (g*h) = bandOp e π₀ g*bandOp e π₀ h := by
  apply basis_ext e
  intro i
  let v : axis e (bandSet π₀ (π₀ i)) := ⟨e i,band_axis e π₀ i⟩
  change bandOp e π₀ (g*h) (v:E) = bandOp e π₀ g (bandOp e π₀ h (v:E))
  rw [band_op_on,band_op_on,band_op_on]
  rfl

theorem band_op_one (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :
    bandOp e π₀ 1 = 1 := by
  apply basis_ext e
  intro i
  exact band_op_on (e:=e) (π₀:=π₀) 1 (π₀ i) ⟨e i,band_axis e π₀ i⟩

theorem band_op_rev (g : BandGroup e π₀) :
    bandOp e π₀ g⁻¹ = adjoint (bandOp e π₀ g) := by
  simp only [bandOp,map_sum,lift_adjoint,reverse_adj,Pi.inv_apply]

end

/-! Real coordinates for the block counting theorem. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

def chart (e : OrthonormalBasis ι ℝ E) (v : E) (i : ι) := ⟪e i,v⟫

def rowMatrix (e : OrthonormalBasis ι ℝ E) (M : E →L[ℝ] E) : Matrix ι ι ℝ :=
  fun i j => ⟪e i,M (e j)⟫

omit [FiniteDimensional ℝ E] in
theorem chart_sub (e : OrthonormalBasis ι ℝ E) (x y : E) :
    chart e x - chart e y = chart e (x-y) := by
  ext i
  exact (inner_sub_right _ _ _).symm

omit [FiniteDimensional ℝ E] in
theorem mag_chart (e : OrthonormalBasis ι ℝ E) (v : E) :
    mag (chart e v) = ‖v‖ := by
  apply (sq_eq_sq₀ (mag_nn _) (norm_nonneg _)).mp
  rw [mag_sq,dotProduct,← real_inner_self_eq_norm_sq,← e.sum_inner_mul_inner]
  apply sum_congr rfl
  intro i _
  rw [chart,real_inner_comm v]

omit [FiniteDimensional ℝ E] in
theorem chart_surj (e : OrthonormalBasis ι ℝ E) (u : ι → ℝ) :
    ∃ v : E, chart e v = u := by
  classical
  refine ⟨∑ i, u i • e i,?_⟩
  ext i
  simp [chart,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp e.orthonormal]

omit [FiniteDimensional ℝ E] in
theorem row_action (e : OrthonormalBasis ι ℝ E) (M : E →L[ℝ] E) (v : E) :
    rowMatrix e M *ᵥ chart e v = chart e (M v) := by
  ext i
  change (∑ j, ⟪e i,M (e j)⟫ * ⟪e j,v⟫) = ⟪e i,M v⟫
  conv => rhs; rw [← e.sum_repr' v,map_sum,inner_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,real_inner_smul_right,mul_comm]

end

/-! Real block action compatible with the finite ascent theorem. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

omit [FiniteDimensional ℝ E] in
theorem row_mul (e : OrthonormalBasis ι ℝ E) (M N : E →L[ℝ] E) :
    rowMatrix e (M*N) = rowMatrix e M * rowMatrix e N := by
  ext i j
  exact (congrFun (row_action e M (N (e j))) i).symm

omit [FiniteDimensional ℝ E] in
theorem row_one [DecidableEq ι] (e : OrthonormalBasis ι ℝ E) : rowMatrix e 1 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact (orthonormal_iff_ite.mp e.orthonormal) _ _

theorem row_reverse (e : OrthonormalBasis ι ℝ E) (M : E →L[ℝ] E) :
    rowMatrix e (adjoint M) = (rowMatrix e M)ᵀ := by
  ext i j
  rw [transpose_apply,rowMatrix,rowMatrix,adjoint_inner_right,real_inner_comm]

def bandMotion [DecidableEq ι] (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) :
    RealBlocks.Motion (BandGroup e π₀) ι where
  act g := rowMatrix e (bandOp e π₀ g)
  mul g h := by rw [band_op_mul,row_mul]
  id := by rw [band_op_one,row_one]
  inv g := by rw [band_op_rev,row_reverse]

theorem chart_axis (e : OrthonormalBasis ι ℝ E) (s : Finset ι) (v : E) :
    On s (chart e v) ↔ v ∈ axis e s := by
  classical
  constructor
  · intro h
    rw [← e.sum_repr' v]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (subset_span ⟨(⟨i,hi⟩:s),rfl⟩)
    have z : ⟪e i,v⟫ = 0 := h _ hi
    rw [z,zero_smul];exact zero_mem _
  · intro h i hi
    unfold chart
    have a := inner_starProjection_left_eq_right (axis e s) (e i) v
    rwa [axis_proj,ite_eq_right hi,zero_smul,inner_zero_left,
      starProjection_eq_self_iff.mpr h,eq_comm] at a

end

/-! The stable coordinates and exact restriction of the operator distance. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

variable [DecidableEq ι]

theorem motion_chart (g : BandGroup e π₀) (v : E) :
    (bandMotion e π₀).act g *ᵥ chart e v = chart e (bandOp e π₀ g v) := row_action _ _ _

theorem motion_stable (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ) (b : κ) :
    (bandMotion e π₀).stable (bandSet π₀ b) := by
  intro g u w
  obtain ⟨v,rfl⟩ := chart_surj e u
  let x : axis e (bandSet π₀ b) := ⟨v,(chart_axis _ _ _).mp w⟩
  rw [motion_chart,chart_axis]
  change bandOp e π₀ g (x:E) ∈ _
  rw [band_op_on]
  exact (g b x).prop

theorem band_distance_up (g h : BandGroup e π₀) (s : Finset ι) (p : 0 ≤ a)
    (w : ∀ x : E, x ∈ axis e s → ‖bandOp e π₀ g x-bandOp e π₀ h x‖ ≤ a*‖x‖) :
    (bandMotion e π₀).distance s g h ≤ a := by
  apply RealBlocks.Motion.upper _ p
  intro u z
  obtain ⟨v,rfl⟩ := chart_surj e u
  rw [motion_chart,motion_chart,chart_sub,mag_chart,mag_chart]
  exact w v ((chart_axis _ _ _).mp z)

theorem band_distance_low (g h : BandGroup e π₀) (s : Finset ι)
    (z : x ∈ axis e s) :
    ‖bandOp e π₀ g x-bandOp e π₀ h x‖ ≤ (bandMotion e π₀).distance s g h*‖x‖ := by
  have w := (bandMotion e π₀).attains g h ((chart_axis _ _ _).mpr z)
  rwa [motion_chart,motion_chart,chart_sub,mag_chart,mag_chart] at w

end

/-! The matrix gauge equals the operator distance on the whole space and on each band. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

variable [DecidableEq ι]

theorem motion_norm (g h : BandGroup e π₀) :
    (bandMotion e π₀).ambient.d g h = ‖bandOp e π₀ g - bandOp e π₀ h‖ := by
  apply le_antisymm
  · exact band_distance_up g h _ (norm_nonneg _) (fun x _ => (bandOp e π₀ g - bandOp e π₀ h).le_opNorm x)
  apply opNorm_le_bound _ ((bandMotion e π₀).distance_nn univ _ _)
  intro x
  apply band_distance_low
  rw [← chart_axis]
  intro i w
  exact False.elim (w (mem_univ _))

theorem motion_restrict (g h : BandGroup e π₀) (b : κ) :
    ((bandMotion e π₀).gauge (motion_stable e π₀ b)).d g h = ‖op (g b)-op (h b)‖ := by
  apply le_antisymm
  · apply band_distance_up g h _ (norm_nonneg _)
    intro x hx
    let v : axis e (bandSet π₀ b) := ⟨x,hx⟩
    change ‖bandOp e π₀ g (v:E)-bandOp e π₀ h (v:E)‖ ≤ _
    rw [band_op_on,band_op_on]
    exact (op (g b)-op (h b)).le_opNorm v
  · apply opNorm_le_bound _ ((bandMotion e π₀).distance_nn _ _ _)
    intro v
    have a := band_distance_low g h _ v.prop
    rw [band_op_on,band_op_on] at a
    exact a

theorem motion_square (g h : BandGroup e π₀) :
    (bandMotion e π₀).square g h = ‖vec (bandOp e π₀ g - bandOp e π₀ h)‖^2 := by
  rw [RealBlocks.Motion.by_cols,vec_norm e]
  apply sum_congr rfl
  intro i _
  have c : Pi.single i (1:ℝ) = chart e (e i) := by
    ext j
    simp only [Pi.single_apply,chart,orthonormal_iff_ite.mp e.orthonormal]
  rw [RealBlocks.Motion.colError,c,motion_chart,motion_chart,chart_sub,mag_chart,sub_apply]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Lifting words and separated sets through an isometric representation. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}

omit [FiniteDimensional ℝ E]

theorem image_word [DecidableEq (Rot E)] (Φ : G →* Rot E) (h : 1 ∈ W₁)
    (s : ∀ g ∈ W₁, g⁻¹ ∈ W₁) (r : W₂ ⊆ W₁)
    (x : X ∈ (symmetric (W₂.image Φ))^p) : ∃ g ∈ W₁^p, Φ g = X := by
  induction p generalizing X with
  | zero =>
    simp only [pow_zero,Finset.mem_one] at x
    exact ⟨1,by simp,(map_one Φ).trans x.symm⟩
  | succ p ih =>
    rw [pow_succ] at x ⊢
    obtain ⟨Y,a,Z,b,rfl⟩ := mem_mul.mp x
    obtain ⟨g,u,rfl⟩ := ih a
    have w : ∃ k ∈ W₁, Φ k = Z := by
      rcases mem_insert.mp b with rfl|l
      · exact ⟨1,h,map_one _⟩
      rcases mem_union.mp l with l|l
      · obtain ⟨k,q,rfl⟩ := mem_image.mp l
        exact ⟨k,r q,rfl⟩
      obtain ⟨V,k,rfl⟩ := Finset.mem_inv.mp l
      obtain ⟨j,e,rfl⟩ := mem_image.mp k
      exact ⟨j⁻¹,s _ (r e),map_inv _ _⟩
    obtain ⟨k,t,rfl⟩ := w
    exact ⟨g*k,mul_mem_mul u t,map_mul _ _ _⟩

omit [DecidableEq G] in
theorem image_apart [DecidableEq (Rot E)]
    (e : ∀ g h, D₀.d g h = ‖op (Φ g)-op (Φ h)‖)
    (p : 0 ≤ δ) (w : Phases.Apart D₀ δ W₂) :
    (W₂.image Φ).card = W₂.card ∧ UDSeparated (W₂.image Φ) δ := by
  constructor
  · apply card_image_of_injOn
    intro g a h b z
    by_contra ne
    have r := w g a h b ne
    rw [e,z,sub_self,norm_zero] at r
    exact p.not_gt r
  intro X x Y y ne
  obtain ⟨g,a,rfl⟩ := mem_image.mp x
  obtain ⟨h,b,rfl⟩ := mem_image.mp y
  exact (w g a h b (fun c => ne (congrArg Φ c))).trans_eq (e g h)

end

/-! Obtain the one-band packing step from a bound on covered products. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}

theorem image_step {H q' : ℕ} (e : ∀ g h, D₀.d g h = ‖op (Φ g)-op (Φ h)‖)
    (g : CoveredProducts p n (2^H) q') (d : finrank ℝ E ≤ n)
    (v : δ ≤ ((p:ℝ)^100)⁻¹) :
    D₀.Step p δ H q' := by
  classical
  intro S h s net W sub sep
  obtain ⟨T,_,size,cov⟩ := net
  obtain ⟨card,ap⟩ := image_apart e (by norm_num) sep
  rw [← card]
  apply le_of_lt
  refine g _ (T.image (fun x => op (Φ x))) d (card_image_le.trans size) ap ?_
  intro X x
  obtain ⟨u,a,rfl⟩ := image_word Φ h s sub x
  obtain ⟨y,b,l⟩ := cov u a
  exact ⟨op (Φ y),mem_image_of_mem _ b, (e u y).symm.le.trans (l.trans v)⟩

theorem one_band_step [DecidableEq ι] [DecidableEq (BandGroup e π₀)]
    (b : κ) (g : CoveredProducts p n (2^H) q) (d : (bandSet π₀ b).card ≤ n)
    (v : δ ≤ ((p:ℝ)^100)⁻¹) :
    ((bandMotion e π₀).gauge (motion_stable e π₀ b)).Step p δ H q := by
  let F : BandGroup e π₀ →* Rot (axis e (bandSet π₀ b)) :=
    { toFun := fun h => h b, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact image_step (Φ:=F) (fun x y => motion_restrict x y b) g
    ((axis_rank _ _).le.trans d) v

end

/-! Numerical input to the finite counting theorem on an orthogonal direct sum. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}

structure BandPlan (d n : ℕ) where
  a : ℝ
  b : ℝ
  c : ℝ
  η : ℝ
  t : ℕ
  k : ℕ
  j : ℕ
  l : ℕ
  e : ℕ
  J : ℕ
  h : ℕ
  z : ℕ
  N : ℕ
  p : ℕ
  u : ℕ
  w : ℕ
  v : ℕ
  H : ℕ → ℕ
  K : ℕ → ℕ
  q : ℕ → ℕ
  hc : 0 < c
  ha : 0 ≤ a
  hb : 0 ≤ b
  small : 2*(b+2*a) < c^2
  many : 2 < (t:ℝ)*c^2
  budget : (d:ℝ) ≤ k*a
  jk : 0 < j
  scale : (k:ℝ) ≤ (j:ℝ)^2*c
  dyadic : l = 2^e
  dim : (d:ℝ)^2 ≤ 2^l
  enough : 128*(l:ℝ)^2 ≤ J*b^2
  eta : 0 ≤ η
  pos : 0 < J
  blocks : d ≤ 2^h
  fit : t*(1+4*(h+z)) ≤ N
  precision : (4^N*(2*η))^2 ≤ b/2
  depth : (2*Phases.pulse z)^2 ≤ c
  hp : 0 < p
  hw : 0 < w
  grid : (d:ℝ) ≤ (w:ℝ)^2 * (27*c)
  last : 2^(v*4)*(8*w+1)^(d^2) < 2^(q u)
  cost : ∀ i < u, 2*(2^(v*4)*(8*(k+1)*j+1)^k) < 2^(H i)
  price : ∀ i < u, K i ≤ H i
  saving : ∀ i < u, (2*J)^(2*t)*H i ≤ q i
  fine : η ≤ ((p:ℝ)^100)⁻¹
  step : ∀ i < u, CoveredProducts p n (2^(K i)) (q (i+1))

def BandPlan.span {d n : ℕ} (B : BandPlan d n) := (4^B.N*B.p)^B.u

theorem BandPlan.miss {d n r : ℕ} (B : BandPlan d n) (h : (r:ℝ) ≤ B.c*d) :
    (2*Phases.pulse B.z)^2*d + 4*r ≤ (27*B.c)*d := by
  linarith only [h,mul_le_mul_of_nonneg_right B.depth (Nat.cast_nonneg (α:=ℝ) d),
    Nat.cast_nonneg (α:=ℝ) r]

end

/-! Apply finite backward counting to the action on all the light bands. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

variable [DecidableEq ι]

open Growth.Sieve.Phases
variable {s₁ s₂ : Finset (BandGroup e π₀)} {d : ℕ}

theorem BandPlan.ascend [DecidableEq (BandGroup e π₀)] [Nonempty ι]
    (plan : BandPlan d n) (dim : Fintype.card ι = d)
    (miss : ((bandLoss π₀ n).card:ℝ) ≤ plan.c*d)
    (one : 1 ∈ s₁) (sym : ∀ x ∈ s₁, x⁻¹ ∈ s₁)
    (loc : ∀ U ⊆ s₁^plan.span,
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖) →
      (∀ x ∈ U, ∀ y ∈ U, ‖vec (bandOp e π₀ x-bandOp e π₀ y)‖^2 ≤ (27*plan.c)*d) →
      U.card ≤ 2^(plan.v*4))
    (sub : s₂ ⊆ s₁)
    (sep : ∀ x ∈ s₂, ∀ y ∈ s₂, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖) :
    s₂.card < 2^(plan.q 0) := by
  subst d
  let F := bandMotion e π₀
  refine F.from_blocks (Q:=bandSet π₀) (r:=lightIds π₀ n)
    (q:=plan.q) (K:=plan.K) (H:=plan.H)
    one sym (motion_stable e π₀) plan.hc plan.ha plan.hb plan.small plan.many
    plan.budget plan.jk plan.scale plan.dyadic plan.dim plan.enough plan.eta plan.pos
    ((band_id_bound _ _).trans plan.blocks) plan.fit plan.precision
    (plan.miss miss) ?_ plan.hp plan.hw plan.grid plan.last plan.cost plan.price
    plan.saving ?_ sub ?_
  · intro U hu ap sm
    apply loc U hu
    · intro x hx y hy ne
      rw [← motion_norm];exact ap x hx y hy ne
    · intro x hx y hy
      rw [← motion_square];exact sm x hx y hy
  · intro i hi b hb
    exact one_band_step b (plan.step i hi) (mem_filter.mp hb).2 plan.fine
  · intro x hx y hy ne
    rw [motion_norm];exact sep _ hx _ hy ne

end

/-! Comparing corrected matrices in operator and Hilbert--Schmidt distance. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

theorem Tracks.norm (u : Tracks e π₀ X g₁ δ) (p : 0 ≤ δ) :
    ‖op X-bandOp e π₀ g₁‖ ≤ dR E^2 * δ := by
  unfold dR
  rw [finrank_eq_card_basis e.toBasis]
  apply entry_bound e _ p
  intro i j
  have z : ‖⟪e i,(op X-bandOp e π₀ g₁) (e j)⟫‖ ≤ ‖e i‖*‖(op X-bandOp e π₀ g₁) (e j)‖ :=
    norm_inner_le_norm _ _
  rw [Real.norm_eq_abs,e.orthonormal.norm_eq_one,one_mul] at z
  refine z.trans ?_
  let v : axis e (bandSet π₀ (π₀ j)) := ⟨e j,band_axis e π₀ j⟩
  change ‖op X (e j)-bandOp e π₀ g₁ (v:E)‖ ≤ _
  rw [band_op_on]
  have a := u (π₀ j) v
  exact a.trans_eq (by change δ*‖e j‖ = _;rw [e.orthonormal.norm_eq_one,mul_one])

omit [FiniteDimensional ℝ E] in
theorem matrix_compare {N₁ N₂ : E →L[ℝ] E} (h : ‖M-N₁‖ ≤ δ) (w : ‖N-N₂‖ ≤ δ) :
    ‖M-N‖ ≤ ‖N₁-N₂‖+2*δ := by
  have a := (norm_sub_le_norm_sub_add_norm_sub M N₁ N).trans
    (add_le_add h (norm_sub_le_norm_sub_add_norm_sub N₁ N₂ N))
  rw [norm_sub_rev N₂ N] at a
  linarith only [a,w]

theorem hs_compare {N₁ N₂ : E →L[ℝ] E} (h : ‖M-N₁‖ ≤ δ) (w : ‖N-N₂‖ ≤ δ) :
    ‖vec (M-N)‖^2 ≤ 2*‖vec (N₁-N₂)‖^2 + 8*dR E*δ^2 := by
  have e : M-N = (N₁-N₂) + ((M-N₁)-(N-N₂)) := by abel
  have a := (norm_sub_le (M-N₁) (N-N₂)).trans (add_le_add h w)
  rw [e,vec_add]
  refine (norm_pair_sq _ _).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left ((vec_bound _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a 2)
      (Nat.cast_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold dR
  exact le_of_eq (by ring)

end

/-! Lifting a whole product to a product of the original normal words. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

def HasLifts (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    (s : Finset (BandGroup e π₀)) (A T : Finset (Rot E)) (n : ℕ) (δ : ℝ) :=
  ∀ g ∈ s, ∃ X, AtMost A T n X ∧ Tracks e π₀ X g δ

omit [FiniteDimensional ℝ E]

theorem HasLifts.pow (h : HasLifts e π₀ s₁ A₁ T n δ) (l : ℕ) :
    HasLifts e π₀ (s₁^l) A₁ T (l*n) ((l:ℝ)*δ) := by
  induction l with
  | zero =>
    intro g x
    simp only [pow_zero,Finset.mem_one] at x
    subst g
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact ⟨1,AtMost.one _ _ _,Tracks.id _ _⟩
  | succ l ih =>
    intro g x
    rw [pow_succ] at x
    obtain ⟨f,a,g,b,rfl⟩ := mem_mul.mp x
    obtain ⟨X,i,j⟩ := ih _ a
    obtain ⟨Y,v,w⟩ := h _ b
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ⟨X*Y,i.mul v,j.mul w⟩

def withReverse {G : Type} [Group G] [DecidableEq G] (s : Finset G) :=
  insert 1 (s ∪ s⁻¹)

theorem HasLifts.sym (h : HasLifts e π₀ s₁ A₁ T n δ) (p : 0 ≤ δ) :
    HasLifts e π₀ (withReverse s₁) A₁ T n δ := by
  intro g x
  rcases mem_insert.mp x with rfl|x
  · exact ⟨1,AtMost.one _ _ _,(Tracks.id _ _).increase p⟩
  rcases mem_union.mp x with x|x
  · exact h _ x
  obtain ⟨f,y,rfl⟩ := Finset.mem_inv.mp x
  obtain ⟨X,u,w⟩ := h _ y
  exact ⟨X⁻¹,u.inv,w.inv⟩

end

/-! Uniform allowances for the local transfer through the full product length. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def BandPlan.FitsCell (P : BandPlan d n) (t : ℕ) :=
  P.span ≤ heightN t (220000*Θ.v-8000*Θ.u) ∧ P.c ≤ 1/10^24 ∧
  P.η ≤ 1/10^12 ∧ 8*(tower t (220000*Θ.v-7100*Θ.u))⁻¹ ≤ P.η ∧ 10+P.η/2 ≤ 2^P.v*(P.η/2)

theorem BandPlan.span_pos (P : BandPlan d n) : 1 ≤ P.span := by
  have := P.hp
  exact pow_pos (mul_pos (by positivity) this) _

theorem cell_total_length (big : 120000000 ≤ t)
    (l : k ≤ heightN t (220000*Θ.v-8000*Θ.u)) :
    k * (heightN t (220000*Θ.v-8000*Θ.u)+heightN t (220000*Θ.v-8000*Θ.u)) ≤ heightN t (220000*Θ.v-7400*Θ.u) := by
  have a := height_factor big (le_refl (heightN t (220000*Θ.v-8000*Θ.u))) (by (have := Θ.shape; omega))
    (by (have := Θ.shape; omega) : (220000*Θ.v-8000*Θ.u) < (220000*Θ.v-7700*Θ.u)) (by decide : 2 ≤ 80000)
  rw [← two_mul]
  refine (Nat.mul_le_mul (l.trans (height_le big (by (have := Θ.shape; omega) : (220000*Θ.v-8000*Θ.u) ≤ (220000*Θ.v-7700*Θ.u)))) a).trans ?_
  rw [← sq]
  exact height_raise big (by (have := Θ.shape; omega)) (by omega)

theorem cell_correction (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim)
    (l : k ≤ heightN t (220000*Θ.v-8000*Θ.u)) :
    (d:ℝ)^2 * ((k:ℝ)*(2*(tower t (220000*Θ.v-5600*Θ.u))⁻¹)) ≤ (tower t (220000*Θ.v-7100*Θ.u))⁻¹ := by
  have a := inv_count big l (by (have := Θ.shape; omega)) (by (have := Θ.shape; omega) : (220000*Θ.v-8000*Θ.u) < (220000*Θ.v-6200*Θ.u))
    (by (have := Θ.shape; omega) : (220000*Θ.v-6200*Θ.u) < (220000*Θ.v-5600*Θ.u)) (by norm_num : (2:ℝ) ≤ 80000)
  rw [mul_comm 2 (k:ℝ),mul_assoc] at a
  refine (mul_le_mul_of_nonneg_left a (sq_nonneg (d:ℝ))).trans ?_
  refine inv_fee big (by (have := Θ.shape; omega)) ?_
  simpa only [one_mul] using dim_fee big wide dim (by (have := Θ.shape; omega) : 3 < (220000*Θ.v-7100*Θ.u))
    (by norm_num : (1:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)

end

/-! The local bound for families of corrected actions over every required length. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem BandPlan.FitsCell.diameter (fit : plan.FitsCell t) (x : ℝ)
    (h : x ≤ 27*plan.c*(finrank ℝ E:ℝ)) :
    2*x+8*dR E*((tower t (220000*Θ.v-7100*Θ.u))⁻¹)^2 ≤ dR E/10^20 := by
  obtain ⟨_,a,b,l,_⟩ := fit
  have q := (inv_pos.mpr (tower_pos t (220000*Θ.v-7100*Θ.u))).le
  have u := pow_le_pow_left₀ q
    (show (tower t (220000*Θ.v-7100*Θ.u))⁻¹ ≤ 1/10^12 by linarith only [b,l]) 2
  change x ≤ 27*plan.c*dR E at h
  linarith only [h,mul_le_mul_of_nonneg_right a (dR_nonneg E),
    mul_le_mul_of_nonneg_left u (dR_nonneg E),dR_nonneg E]

theorem FieldDesign.band_cap (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (w : HasLifts e π₀ s₁ ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η)
      T (heightN t (220000*Θ.v-8000*Θ.u)+heightN t (220000*Θ.v-8000*Θ.u)) (2*(tower t (220000*Θ.v-5600*Θ.u))⁻¹))
    (U : Finset (BandGroup e π₀)) (sub : U ⊆ s₁^plan.span)
    (sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖)
    (small : ∀ x ∈ U, ∀ y ∈ U, ‖vec (bandOp e π₀ x-bandOp e π₀ y)‖^2 ≤
      (27*plan.c)*(finrank ℝ E:ℝ)) :
    U.card ≤ 2^(plan.v*4) := by
  have a := cell_correction z.big z.wide z.dim fit.1
  have l := cell_total_length z.big fit.1
  have g := w.pow plan.span
  have aux (x) (hx : x ∈ U) : ∃ Y, AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η)
      T (heightN t (220000*Θ.v-7400*Θ.u)) Y ∧ ‖op Y-bandOp e π₀ x‖ ≤ (tower t (220000*Θ.v-7100*Θ.u))⁻¹ := by
    obtain ⟨Y,y,b⟩ := g x (sub hx)
    exact ⟨Y,y.weaken l (Subset.refl _), (b.norm (by
      have := tower_pos t (220000*Θ.v-5600*Θ.u);positivity)).trans a⟩
  choose! R c r using aux
  have h := fit.2.2.2.1
  refine m.local_count z U R c ?_ ?_ (by linarith only [h] :
    4*(tower t (220000*Θ.v-7100*Θ.u))⁻¹ ≤ plan.η/2) fit.2.2.2.2
  · intro x hx y hy
    exact (hs_compare (r x hx) (r y hy)).trans (fit.diameter _ (small _ hx _ hy))
  · intro x hx y hy ne
    have a := matrix_compare (M:=bandOp e π₀ x) (N:=bandOp e π₀ y)
      (N₁:=op (R x)) (N₂:=op (R y))
      ((norm_sub_rev _ _).le.trans (r x hx)) ((norm_sub_rev _ _).le.trans (r y hy))
    linarith only [a,h,sep _ hx _ hy ne,plan.eta]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Preserve separated labels in the corrected representation. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}

theorem reverse_in {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    S ⊆ withReverse S ∧ 1 ∈ withReverse S ∧ ∀ x ∈ withReverse S, x⁻¹ ∈ withReverse S := by
  refine ⟨fun _ a => mem_insert_of_mem (mem_union_left _ a),mem_insert_self _ _,?_⟩
  intro x h
  rcases mem_insert.mp h with rfl|h
  · rw [inv_one];exact mem_insert_self _ _
  apply mem_insert_of_mem
  rcases mem_union.mp h with j|j
  · exact mem_union_right _ (Finset.mem_inv.mpr ⟨x,j,rfl⟩)
  obtain ⟨y,v,rfl⟩ := Finset.mem_inv.mp j
  rw [inv_inv];exact mem_union_left _ v

omit [DecidableEq (Rot E)] [DecidableEq (BandGroup e π₀)] in
theorem corrected_separation (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : finrank ℝ E ≤ t^indexDim)
    (fit : plan.FitsCell t)
    (h : Tracks e π₀ X g₁ (2*(tower t (220000*Θ.v-5600*Θ.u))⁻¹))
    (l : Tracks e π₀ Y g₂ (2*(tower t (220000*Θ.v-5600*Θ.u))⁻¹))
    (s : 2*plan.η < ‖op X-op Y‖) :
    plan.η < ‖bandOp e π₀ g₁-bandOp e π₀ g₂‖ := by
  have a := cell_correction big wide dim (height_pos t (220000*Θ.v-8000*Θ.u))
  rw [Nat.cast_one,one_mul] at a
  have p : 0 ≤ 2*(tower t (220000*Θ.v-5600*Θ.u))⁻¹ := mul_nonneg (by norm_num)
    (inv_nonneg.mpr (tower_pos _ _).le)
  have b := matrix_compare ((h.norm p).trans a) ((l.norm p).trans a)
  linarith only [s,b,fit.2.2.2.1,plan.eta]

end

/-! Count an indexed family by its corrected actions. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}

theorem FieldDesign.band_packing [DecidableEq ι] {Ω : Type}
    (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (miss : ((bandLoss π₀ n).card:ℝ) ≤ plan.c*(finrank ℝ E:ℝ))
    (U : Finset Ω) (W : Ω → Rot E) (g : Ω → BandGroup e π₀)
    (w : ∀ i ∈ U, AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η)
      T (heightN t (220000*Θ.v-8000*Θ.u)+heightN t (220000*Θ.v-8000*Θ.u)) (W i))
    (tr : ∀ i ∈ U, Tracks e π₀ (W i) (g i) (2*(tower t (220000*Θ.v-5600*Θ.u))⁻¹))
    (sep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 2*plan.η < ‖op (W i)-op (W j)‖) :
    U.card < 2^(plan.q 0) := by
  have dim := (finrank_eq_card_basis e.toBasis).symm
  have : Nonempty ι := Fintype.card_pos_iff.mp
    ((Nat.zero_le _).trans_lt (z.high.trans_eq dim.symm))
  have a (i) (x : i ∈ U) (j) (y : j ∈ U) (h : i ≠ j) :=
    corrected_separation z.big z.wide z.dim fit (tr i x) (tr j y) (sep _ x _ y h)
  have inj : Set.InjOn g (U:Set Ω) := by
    intro i x j y r
    by_contra ne
    have b := a i x j y ne
    rw [r,sub_self,norm_zero] at b
    exact plan.eta.not_gt b
  have v : HasLifts e π₀ (U.image g) ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η)
      T (heightN t (220000*Θ.v-8000*Θ.u)+heightN t (220000*Θ.v-8000*Θ.u)) (2*(tower t (220000*Θ.v-5600*Θ.u))⁻¹) := by
    intro h t
    obtain ⟨i,x,rfl⟩ := mem_image.mp t
    exact ⟨W i,w i x,tr _ x⟩
  obtain ⟨sub,one,rev⟩ := reverse_in (U.image g)
  rw [← card_image_of_injOn inj]
  refine plan.ascend dim miss one rev (m.band_cap z fit (v.sym ?_)) sub ?_
  · have := tower_pos t (220000*Θ.v-5600*Θ.u);positivity
  intro x hx y hy ne
  obtain ⟨i,p,rfl⟩ := mem_image.mp hx
  obtain ⟨j,q,rfl⟩ := mem_image.mp hy
  exact a i p j q (fun h => ne (congrArg g h))

end

/-! A finite bound for a cell of conjugators, conditional on the lower-dimensional packing scales. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {plan : BandPlan (finrank ℝ E) n}

def FitsBands (X : Rot E) (plan : BandPlan (finrank ℝ E) n) :=
  ((bandLoss (angleBand X) n).card:ℝ) ≤ plan.c*(finrank ℝ E:ℝ)

theorem FieldDesign.cell_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-8000*Θ.u)) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T
      (heightN t (220000*Θ.v-8000*Θ.u)) Y)
    (sep : UDSeparated A₁ (2*plan.η))
    (h : ∀ Z ∈ A₁, ∀ Y ∈ A₁, ‖op (Z*X*Z⁻¹)-op (Y*X*Y⁻¹)‖ ≤ cellRadius E) :
    A₁.card < 2^(plan.q 0) := by
  by_cases ne : A₁.Nonempty
  · obtain ⟨Z,r⟩ := ne
    have a := height_le z.big (by (have := Θ.shape; omega) : (220000*Θ.v-8000*Θ.u) ≤ (220000*Θ.v-7400*Θ.u))
    have g (Y : Rot E) (y : Y ∈ A₁) :=
      m.cell_action z (v.weaken a (Subset.refl _)) ((w _ y).weaken a (Subset.refl _))
      ((w _ r).weaken a (Subset.refl _)) (h _ r _ y)
    choose! G k using g
    refine m.band_packing z fit bands A₁ (fun Y => Z⁻¹*Y) G
      (fun _ y => (w _ r).inv.mul (w _ y)) k ?_
    intro U u V q l
    rw [shift_distance]
    exact sep _ u _ q l
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  positivity

end

/-! Maximal separated conjugates and the resulting loss in cardinality. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {plan : BandPlan (finrank ℝ E) n}

theorem FieldDesign.cell_net (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-8000*Θ.u)) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T
      (heightN t (220000*Θ.v-8000*Θ.u)) Y)
    (sep : UDSeparated A₁ (2*plan.η))
    (p : 0 ≤ ρ) (sm : 2*ρ ≤ cellRadius E) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), UDSeparated C ρ ∧
      A₁.card ≤ C.card*2^(plan.q 0) := by
  let f (Y : Rot E) := Y*X*Y⁻¹
  obtain ⟨C,u,a,e⟩ := ud.net (A₁.image f) p
  refine ⟨C,u,a,?_⟩
  let V (Z : Rot E) := A₁.filter fun Y => ‖op (f Y)-op Z‖ ≤ ρ
  have h (Z) : V Z ⊆ A₁ := filter_subset _ _
  have g (Z : Rot E) : (V Z).card ≤ 2^(plan.q 0) := by
    apply le_of_lt
    refine m.cell_count z fit bands v (fun _ j => w _ (h Z j))
      (fun _ j _ i => sep _ (h Z j) _ (h Z i)) ?_
    intro R r S s
    refine (norm_sub_le_norm_sub_add_norm_sub (op (f R)) (op Z) (op (f S))).trans ?_
    rw [norm_sub_rev (op Z)]
    exact (add_le_add (mem_filter.mp r).2 (mem_filter.mp s).2).trans
      ((two_mul ρ).symm.le.trans sm)
  have sub : A₁ ⊆ C.biUnion V := by
    intro Y y
    obtain ⟨Z,l,t⟩ := e _ (mem_image_of_mem f y)
    exact mem_biUnion.mpr ⟨Z,l,mem_filter.mpr ⟨y,t⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum fun Z _ => g Z).trans_eq (by rw [sum_const,smul_eq_mul])))

end

/-! A packing of conjugates in normalized distance from a projected trace-of-powers test. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {plan : BandPlan (finrank ℝ E) n}

omit [DecidableEq (Rot E)] in
theorem bands_from_powers (pl : 0 < l) (l₀ : l ≤ finrank ℝ E) (pn : 0 < n)
    (high : dR E-realTr P.starProjection ≤ plan.c/4*dR E)
    (power : dR E * (∑ k ∈ range l, tau (P.starProjection*op (X^k))^2) ≤
      plan.c/16*l*n) : FitsBands X plan := by
  refine (angle_band_loss pl l₀ pn high power).trans_eq ?_
  change _ = plan.c*dR E
  ring

theorem FieldDesign.many_conjugates (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t) (fine : plan.η ≤ cellRadius E)
    (bands : FitsBands X plan)
    (v : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-8000*Θ.u)) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T
      (heightN t (220000*Θ.v-8000*Θ.u)) Y)
    (sep : UDSeparated A₁ (2*plan.η)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(plan.q 0+plan.v*4) := by
  obtain ⟨D,u,g,a⟩ := m.cell_net z fit bands v w sep (half_pos (lt_of_lt_of_le
    (mul_pos (by norm_num) (inv_pos.mpr (tower_pos t (220000*Θ.v-7100*Θ.u)))) fit.2.2.2.1)).le
      (by linarith only [fine] : 2*(plan.η/2) ≤ cellRadius E)
  have j := height_factor z.big (le_refl (heightN t (220000*Θ.v-8000*Θ.u))) (by (have := Θ.shape; omega))
    (by (have := Θ.shape; omega) : (220000*Θ.v-8000*Θ.u) < (220000*Θ.v-7400*Θ.u)) (by decide : 3 ≤ 80000)
  have k (Z) (z : Z ∈ D) : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η)
      T (heightN t (220000*Θ.v-7400*Θ.u)) Z := by
    obtain ⟨Y,h,rfl⟩ := mem_image.mp (u z)
    exact (((w _ h).mul v).mul (w _ h).inv).weaken (by omega) (Subset.refl _)
  obtain ⟨C,h,ap,r⟩ := m.code_extract z k g (by linarith only [fit.2.2.2.1]) fit.2.2.2.2
  refine ⟨C,h.trans u,ap,a.trans ((Nat.mul_le_mul_right _ r).trans_eq ?_)⟩
  rw [pow_add,mul_assoc,mul_comm (2^(plan.v*4))]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! An entry grid shared by the terminal volume bound and each smaller test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def gridCount (d : ℕ) := 10^52*d

theorem ProbeSpace.large (s : ProbeSpace t) : 10^160 ≤ t :=
  s.1.trans (Nat.log_le_self _ _)

theorem ProbeSpace.width (s : ProbeSpace t) : (indexDim+1)*2+1 ≤ t := by
  have := Θ.shape
  have := s.2.2.trans (Nat.log_le_self _ _)
  omega

theorem grid_count_le (s : ProbeSpace t) (d : ℕ) : gridCount d ≤ t*d :=
  Nat.mul_le_mul_right _ (le_trans (by decide) s.large)

theorem grid_bound (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^indexDim) :
    8*(gridCount d+1)*gridCount d+1 ≤ 2^(t^2) := by
  have kp : 0 < gridCount d := by unfold gridCount; positivity
  have k := (grid_count_le s d).trans (Nat.mul_le_mul_left _ dim)
  rw [← pow_succ'] at k
  have a : 8*(gridCount d+1)*gridCount d+1 ≤ 17*gridCount d^2 := by
    nlinarith only [kp]
  refine a.trans ((Nat.mul_le_mul (by omega : 17 ≤ t) (Nat.pow_le_pow_left k 2)).trans ?_)
  rw [← pow_mul,← pow_succ']
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self : t < 2^t).le _).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ s.width)

theorem grid_last_base (d : ℕ) : 8*gridCount d+1 ≤ 8*(gridCount d+1)*gridCount d+1 := by
  nlinarith only [Nat.zero_le ((gridCount d)^2)]

end

/-! Covering the local cap and the entry grid without consuming the price margin. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_overhead (big : 120000000 ≤ t) (floor : (550000*Θ.v) ≤ A)
    (inc : d*t^4 ≤ t^A) (k₀ : k ≤ t*d) :
    t^(220000*Θ.v-9000*Θ.u)*4+t^2*k+1 < t^A := by
  have tp : 0 < t := by omega
  have sh := Θ.shape
  have a := Nat.pow_le_pow_right tp (by omega : (220000*Θ.v-9000*Θ.u)+1 ≤ A)
  rw [pow_succ] at a
  have b := (Nat.mul_le_mul_right (t^(220000*Θ.v-9000*Θ.u)) (by omega : 16 ≤ t)).trans
    ((mul_comm _ _).le.trans a)
  have c : 2*(t^2*k) ≤ t^A := by
    refine le_trans ?_ inc
    have l := Nat.mul_le_mul (by omega : 2 ≤ t) (Nat.mul_le_mul_left (t^2) k₀)
    exact l.trans_eq (by ring)
  have p : 0 < t^(220000*Θ.v-9000*Θ.u) := by positivity
  omega

theorem grid_cost (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^indexDim)
    (floor : (550000*Θ.v) ≤ A) (inc : d*t^4 ≤ t^A) :
    2*(2^(t^(220000*Θ.v-9000*Θ.u)*4)*(8*(gridCount d+1)*gridCount d+1)^gridCount d) < 2^(t^A) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (grid_bound big s dp dim) _)))
  rw [← pow_mul,← pow_add,← pow_succ']
  exact Nat.pow_lt_pow_right (by decide) (grid_overhead big floor inc (grid_count_le s d))

end

/-! The terminal bound for the sequence of product covers. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_last (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^indexDim) (A : ℕ) :
    2^(t^(220000*Θ.v-9000*Θ.u)*4)*(8*gridCount d+1)^(d^2) < 2^(t^(A+4*t+2)) := by
  have tp : 0 < t := by omega
  have sh := Θ.shape
  have wide := s.width
  have h := (grid_last_base d).trans (grid_bound big s dp dim)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have v : d^2*t^4 ≤ t^(A+4*t+2) := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dim 2)).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right tp (by omega)
  exact lt_trans (Nat.lt_succ_self _) (grid_overhead big (by omega) v
    (Nat.le_mul_of_pos_left _ tp))

end

/-! All backward steps fit in the adjusted product window. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_shrink (big : 120000000 ≤ t) :
    4^t ≤ heightN t (220000*Θ.v-10000*Θ.u) := by
  have a : 4 ≤ heightN t 4 := height_const big (by decide) (by decide)
  exact (Nat.pow_le_pow_left a t).trans (height_raise big (by (have := Θ.shape; omega)) le_rfl)

theorem grid_span (big : 120000000 ≤ t) :
    (4^t*heightN t (220000*Θ.v-10000*Θ.u))^t ≤ heightN t (220000*Θ.v-8000*Θ.u) := by
  have a := Nat.mul_le_mul_right (heightN t (220000*Θ.v-10000*Θ.u)) (grid_shrink big)
  rw [← sq] at a
  have b := a.trans (height_raise big (by (have := Θ.shape; omega) : (220000*Θ.v-10000*Θ.u) < (220000*Θ.v-8800*Θ.u)) (by omega))
  exact (Nat.pow_le_pow_left b t).trans (height_raise big (by (have := Θ.shape; omega)) le_rfl)

def gridTheta (t : ℕ) : ℝ := (tower t (220000*Θ.v-9400*Θ.u))⁻¹

theorem grid_fine (big : 120000000 ≤ t) :
    gridTheta t ≤ ((heightN t (220000*Θ.v-10000*Θ.u):ℝ)^100)⁻¹ := by
  rw [height_cast]
  exact inv_anti₀ (pow_pos (tower_pos _ _) _) (tower_raise (by omega) (by (have := Θ.shape; omega)) (by omega))

theorem grid_macro (big : 120000000 ≤ t) (s : ProbeSpace t) (lo : 3 ≤ j) :
    (tower t j)⁻¹ ≤ 1/10^160 := by
  have p : 0 < t := by omega
  have a : t ≤ heightN t j :=
    height_poly big (by rw [pow_one] : t ≤ t^1) (one_le_pow₀ p) lo
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  rw [← height_cast]
  exact_mod_cast s.large.trans a

end

/-! Resolution checks for block correction and the local four-dimensional count. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_precision (big : 120000000 ≤ t) (s : ProbeSpace t) :
    ((4:ℝ)^t*(2*gridTheta t))^2 ≤ 1/10^52/2 := by
  have h : (4:ℝ)^t ≤ tower t (220000*Θ.v-10000*Θ.u) := by
    rw [← height_cast]
    exact_mod_cast grid_shrink big
  have a := inv_fee big (by (have := Θ.shape; omega) : (220000*Θ.v-10000*Θ.u) < (220000*Θ.v-9400*Θ.u)) h
  have b := grid_macro big s (by (have := Θ.shape; omega) : 3 ≤ (220000*Θ.v-10000*Θ.u))
  unfold gridTheta
  rw [mul_left_comm]
  refine (pow_le_pow_left₀ (by have := tower_pos t (220000*Θ.v-9400*Θ.u); positivity)
    (mul_le_mul_of_nonneg_left (a.trans b) (by norm_num : (0:ℝ) ≤ 2)) 2).trans ?_
  norm_num

theorem grid_fit (big : 120000000 ≤ t) (s : ProbeSpace t) :
    gridTheta t ≤ 1/10^12 ∧ 8*(tower t (220000*Θ.v-7100*Θ.u))⁻¹ ≤ gridTheta t ∧
      10+gridTheta t/2 ≤ 2^(t^(220000*Θ.v-9000*Θ.u))*(gridTheta t/2) := by
  have z := grid_macro big s (by (have := Θ.shape; omega) : 3 ≤ (220000*Θ.v-9400*Θ.u))
  refine ⟨z.trans (by norm_num),inv_const big (by (have := Θ.shape; omega)) (by (have := Θ.shape; omega)) (by norm_num),?_⟩
  have b := inv_const big (by (have := Θ.shape; omega) : (220000*Θ.v-9400*Θ.u) < (220000*Θ.v-9000*Θ.u)) (by (have := Θ.shape; omega))
    (by norm_num : (21:ℝ) ≤ 80000)
  have p : 21 ≤ tower t (220000*Θ.v-9000*Θ.u) * gridTheta t := by
    rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),mul_comm] at b
    exact b
  change 10+(tower t (220000*Θ.v-9400*Θ.u))⁻¹/2 ≤ tower t (220000*Θ.v-9000*Θ.u)*((tower t (220000*Θ.v-9400*Θ.u))⁻¹/2)
  unfold gridTheta at p
  linarith only [p,z]

end

/-! Resolution relative to the inverse polynomial commutator test. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_radius (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^indexDim) :
    gridTheta t ≤ ((10:ℝ)^11*(d:ℝ)^5)⁻¹ := by
  have p : 0 < (d:ℝ) := by exact_mod_cast dp
  apply inv_anti₀ (by positivity)
  have c : (10:ℝ)^11 ≤ t := by exact_mod_cast (le_trans (by decide) s.large : 10^11 ≤ t)
  have y : (t:ℝ) ≤ tower t 4 := by
    rw [← height_cast]
    exact_mod_cast height_poly big (by rw [pow_one] : t ≤ t^1)
      (one_le_pow₀ (by omega : 1 ≤ t)) (by decide : 3 ≤ 4)
  have u : (d:ℝ)^5 ≤ tower t 4 := by
    simpa only [one_mul] using dim_fee big (by have := s.width;omega) dim (by decide : 3 < 4)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 5+1 ≤ t)
  refine (mul_le_mul (c.trans y) u (by positivity) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise (by omega) (by (have := Θ.shape; omega)) (by omega)

end

/-! Integer margins in the sampling cost and the final four-coordinate charge. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem grid_numbers (dp : 0 < d) :
    0 < gridCount d ∧ (d:ℝ) ≤ gridCount d * (1/10^52:ℝ) ∧
      (gridCount d:ℝ) ≤ (gridCount d:ℝ)^2*(1/10^24:ℝ) ∧
      (d:ℝ) ≤ (gridCount d:ℝ)^2*(27*(1/10^24:ℝ)) := by
  have p : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have k : (d:ℝ) ≤ (d:ℝ)^2 := le_self_pow₀ p (by decide)
  unfold gridCount
  push_cast
  exact ⟨by positivity,by linarith only [],by linarith only [k,p],by linarith only [k,p]⟩

theorem grid_savings (big : 120000000 ≤ t) (e : ℕ)
    (h : (2*probeBits (2^e))^(2*10^49) ≤ t) (A i : ℕ) :
    (2*probeBits (2^e))^(2*10^49)*t^(A+4*i) ≤ t^(A+4*i+2) := by
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem grid_bits (big : 120000000 ≤ t) (floor : (550000*Θ.v) ≤ A) :
    t^(A+4*0+2)+t^(220000*Θ.v-9000*Θ.u)*4 ≤ t^(A+3) := by
  have tp : 0 < t := by omega
  have sh := Θ.shape
  have a := Nat.pow_le_pow_right tp (by omega : (220000*Θ.v-9000*Θ.u) ≤ A+2)
  have h := Nat.mul_le_mul_left (t^(A+2)) (by omega : 5 ≤ t)
  rw [← pow_succ,show A+2+1=A+3 from rfl] at h
  rw [mul_zero,add_zero]
  omega

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A fully specified block plan with no residual asymptotic assumptions beyond a scale cutoff. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem GridCovers.ready (grid : GridCovers t n A)
    (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^indexDim)
    (floor : (550000*Θ.v) ≤ A) (inc : d*t^4 ≤ t^A) :
    ∃ plan : BandPlan d n, plan.FitsCell t ∧ plan.η = gridTheta t ∧
      plan.c = 1/10^24 ∧ plan.q 0+plan.v*4 ≤ t^(A+3) := by
  obtain ⟨e,l,c⟩ := probe_degree s dim
  obtain ⟨k,b,a,g⟩ := grid_numbers dp
  have h : d ≤ 2^(2^e) := (Nat.le_self_pow (by decide) _).trans l
  have p : 0 ≤ gridTheta t := (inv_pos.mpr (tower_pos _ _)).le
  have j : 0 < probeBits (2^e) := by unfold probeBits; positivity
  have tp : 0 < t := by omega
  let plan : BandPlan d n :=
    { a := 1/10^52, b := 1/10^52, c := 1/10^24, η := gridTheta t
      t := 10^49, k := gridCount d, j := gridCount d, l := 2^e, e := e,
      J := probeBits (2^e), h := 2^e, z := 6, N := t, p := heightN t (220000*Θ.v-10000*Θ.u),
      u := t, w := gridCount d, v := t^(220000*Θ.v-9000*Θ.u)
      H := fun i => t^(A+4*i), K := fun i => t^(A+4*i), q := fun i => t^(A+4*i+2)
      hc := by norm_num
      ha := by norm_num
      hb := by norm_num
      small := by norm_num
      many := by norm_num
      budget := b, jk := k, scale := a, dyadic := rfl
      dim := by exact_mod_cast l
      enough := probe_enough _, eta := p, pos := j, blocks := h
      fit := probe_depth e c, precision := grid_precision big s
      depth := probe_pulse, hp := height_pos _ _, hw := k, grid := g
      last := grid_last big s dp dim A
      cost := fun i _ => grid_cost big s dp dim (by omega : (550000*Θ.v) ≤ A+4*i)
        (inc.trans (Nat.pow_le_pow_right tp (by omega)))
      price := fun _ _ => le_rfl
      saving := fun i _ => grid_savings big e c A i
      fine := grid_fine big
      step := fun i _ => grid i }
  exact ⟨plan,⟨grid_span big,le_rfl,grid_fit big s⟩,rfl,rfl,grid_bits big floor⟩

end

/-! The projected trace implication with the packing and word budgets discharged. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

def PowersOn (X : Rot E) (P : Submodule ℝ E) (n l : ℕ) : Prop :=
  0 < l ∧ l ≤ finrank ℝ E ∧ 0 < n ∧
  dR E-realTr P.starProjection ≤ 1/10^24/4*dR E ∧
  dR E * (∑ k ∈ range l, tau (P.starProjection*op (X^k))^2) ≤ 1/10^24/16*l*n

theorem FieldDesign.grid_count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (grid : GridCovers t n A) (floor : (550000*Θ.v) ≤ A) (inc : finrank ℝ E*t^4 ≤ t^A)
    (pow : PowersOn X P n l)
    (v : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-8000*Θ.u)) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T
      (heightN t (220000*Θ.v-8000*Θ.u)) Y)
    (sep : UDSeparated A₁ (2*gridTheta t)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(t^(A+3)) := by
  have d := (Nat.zero_le _).trans_lt z.high
  obtain ⟨plan,f,h,c,u⟩ := grid.ready z.big g d z.dim floor inc
  obtain ⟨pl,le,pn,hi,wt⟩ := pow
  have b : FitsBands X plan :=
    bands_from_powers pl le pn (by rw [c]; exact hi) (by rw [c]; exact wt)
  have fine : plan.η ≤ cellRadius E := h.le.trans (grid_radius z.big g d z.dim)
  rw [← h] at sep
  obtain ⟨C,a,b,e⟩ := m.many_conjugates z f fine b v w sep
  exact ⟨C,a,b,e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u))⟩

end

/-! The cost at the actual dimension, with no assumption that the dimension is a power. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

structure BandBill (t d k b : ℕ) : Prop where
  available : ∃ n A : ℕ, 0 < n ∧ d*t^(100*Θ.u) ≤ t^k*n ∧
    GridCovers t n A ∧ (550000*Θ.v) ≤ A ∧ d*t^4 ≤ t^A ∧ t^(A+3) ≤ d*t^b

theorem band_bill (big : 120000000 ≤ t) (low : t^(indexDim-160*Θ.u) < d) (dim : d ≤ t^indexDim)
    (enough : 4 ≤ r) (space : k ≤ (indexDim-160*Θ.u))
    (give : ∀ e, (indexDim-160*Θ.u) < e → e ≤ indexDim →
      GridCovers t (t^(e+(100*Θ.u)-k)) (e+r)) :
    BandBill t d k (r+4) := by
  have tp : 0 < t := by omega
  have shape := Θ.shape
  have ex : ∃ e : ℕ, d ≤ t^e := ⟨_,dim⟩
  let e := Nat.find ex
  have hi : e ≤ indexDim := Nat.find_min' ex dim
  have u : d ≤ t^e := Nat.find_spec ex
  have l : (indexDim-160*Θ.u) < e := by
    by_contra! j
    exact low.not_ge (u.trans (Nat.pow_le_pow_right tp j))
  have p : t^(e-1) < d := lt_of_not_ge (Nat.find_min ex (by omega : e-1 < e))
  refine ⟨t^(e+(100*Θ.u)-k),e+r,by positivity,?_,give e l hi,by omega,?_,?_⟩
  · rw [← pow_add,Nat.add_sub_of_le (by omega : k ≤ e+(100*Θ.u)),pow_add]
    exact Nat.mul_le_mul_right _ u
  · rw [pow_add]
    exact Nat.mul_le_mul u (Nat.pow_le_pow_right tp enough)
  · rw [show e+r+3=e-1+(r+4) by omega,pow_add]
    exact Nat.mul_le_mul_right _ p.le

end

/-! Pricing a test on one of the smaller grids. -/

section
open Sketch Growth.Uniform
variable {t d j g : ℕ}

/-- The net cost paid per dimension for a gain of index g. -/
def price (g : ℕ) := 220000*Θ.v-g-500*Θ.u+4

def Funds (j g : ℕ) : Prop :=
  (j=165000*Θ.v ∧ g=fast Θ.u Θ.v) ∨
  (57200*Θ.v ≤ j ∧ j ≤ 165000*Θ.v ∧ g ≤ flex Θ.v j)

theorem Funds.limit (f : Funds j g) : j ≤ 165000*Θ.v ∧ g+3000*Θ.u ≤ 220000*Θ.v := by
  obtain ⟨_,h,_⟩ := Θ.shape
  rcases f with ⟨rfl,rfl⟩|⟨lo,hi,l⟩
  · unfold fast; omega
  have w := (flex_bound h lo hi).1
  unfold Growth.Uniform.E at w
  omega

theorem band_data (grids : AllGrids Θ.u Θ.v t) (f : Funds j g)
    (big : 120000000 ≤ t) (low : t^(indexDim-160*Θ.u) < d) (dim : d ≤ t^indexDim) :
    BandBill t d j (price g) := by
  have sh := Θ.shape
  have z := f.limit
  unfold price
  refine band_bill (r:=220000*Θ.v-g-500*Θ.u) big low dim (by omega) (by omega) ?_
  intro e l h
  have a := grids e (by omega) (by unfold nextDim;omega)
  have s : Growth.Uniform.Grid Θ.u Θ.v t e j g := by
    rcases f with ⟨rfl,rfl⟩ | ⟨lo,hi,x⟩
    · exact a.1
    exact a.2 j lo hi g x
  rw [show e+(220000*Θ.v-g-500*Θ.u)=cash Θ.u Θ.v e g by unfold cash Growth.Uniform.E;omega]
  exact s

end

/-! A band condition stated without any cost-plan data. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

def LightAt (X : Rot E) (t k : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → finrank ℝ E*t^(100*Θ.u) ≤ t^k*n →
    ((bandLoss (angleBand X) n).card:ℝ) ≤ 1/10^24*dR E

omit [DecidableEq (Rot E)] in
theorem light_power (s : ProbeSpace t) (pl : 0 < l)
    (hi : l ≤ finrank ℝ E) (lo : t^k ≤ l)
    (small : dR E-realTr P.starProjection ≤ 1/10^24/4*dR E)
    (powers : ∑ i ∈ range l, tau (P.starProjection*op (X^i))^2 ≤ (t:ℝ)^(20*Θ.u)) :
    LightAt X t k := by
  intro n pn v
  have big : (16:ℝ)*10^24 ≤ t := by
    exact_mod_cast (le_trans (by decide) s.large : 16*10^24 ≤ t)
  have tp : (1:ℝ) ≤ t := by linarith only [big]
  have a : (16:ℝ)*10^24*(t:ℝ)^(20*Θ.u) ≤ (t:ℝ)^(100*Θ.u) := by
    refine (mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (t:ℝ)^(20*Θ.u))).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ tp (by (have := Θ.shape; omega))
  have b : dR E*(t:ℝ)^(100*Θ.u) ≤ (l:ℝ)*n := by
    unfold dR
    exact_mod_cast v.trans (Nat.mul_le_mul_right _ lo)
  have c : dR E*(∑ i ∈ range l, tau (P.starProjection*op (X^i))^2) ≤
      1/10^24/16*l*n := by
    refine (mul_le_mul_of_nonneg_left powers (show 0 ≤ dR E from Nat.cast_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ dR E from Nat.cast_nonneg _),b]
  refine (angle_band_loss pl hi pn small c).trans_eq ?_
  ring

end

/-! The count for conjugates of a word with light spectral bands, at actual dimension. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

theorem FieldDesign.count_light (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (bill : BandBill t (finrank ℝ E) k A)
    (light : LightAt X t k)
    (v : AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-8000*Θ.u)) X)
    (w : ∀ Y ∈ A₁, AtMost ((relatives s B)^windowN t (220000*Θ.v-5900*Θ.u) η) T
      (heightN t (220000*Θ.v-8000*Θ.u)) Y)
    (sep : UDSeparated A₁ (2*gridTheta t)) :
    ∃ C ⊆ A₁.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A₁.card ≤ C.card*2^(finrank ℝ E*t^A) := by
  obtain ⟨n,r,pn,l,grid,floor,inc,cost⟩ := bill.available
  have d := (Nat.zero_le _).trans_lt z.high
  obtain ⟨plan,f,h,c,u⟩ := grid.ready z.big g d z.dim floor inc
  have b : FitsBands X plan := by
    unfold FitsBands
    rw [c]
    exact light n pn l
  have fine : plan.η ≤ cellRadius E := h.le.trans (grid_radius z.big g d z.dim)
  rw [← h] at sep
  obtain ⟨C,a,b,e⟩ := m.many_conjugates z f fine b v w sep
  exact ⟨C,a,b,e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (u.trans cost)))⟩

end

/-! The two uniform conjugate counts under the original pair of covered-product estimates. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

def CountAt (D T : Finset (Rot E)) (η : ℝ) (t k b : ℕ) :=
  ∀ X, LightAt X t k →
    AtMost (D^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-8000*Θ.u)) X →
    ∀ A : Finset (Rot E), (∀ Y ∈ A, AtMost (D^windowN t (220000*Θ.v-5900*Θ.u) η) T
      (heightN t (220000*Θ.v-8000*Θ.u)) Y) →
    UDSeparated A (2*gridTheta t) →
    ∃ C ⊆ A.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      A.card ≤ C.card*2^(finrank ℝ E*t^b)

theorem FieldDesign.count (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (scope : ProbeSpace t)
    (cp : Growth.Uniform.AllGrids Θ.u Θ.v t) (f : Funds k j) :
    CountAt (relatives s B) T η t k (price j) := by
  intro X l x A w sep
  exact m.count_light z scope (band_data cp f z.big z.high z.dim) l x w sep

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Two simultaneous word-length constraints permit conjugation by external short words. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E]

/-- A normal word of length at most n, with both its individual conjugators and
its total word in D of length at most n*q. -/
def normalRange (D T : Finset (Rot E)) (q n : ℕ) :=
  (D^(n*q)).filter (AtMost (D^(n*q)) T n)

theorem in_range :
    X ∈ normalRange D T q n ↔ X ∈ D^(n*q) ∧ AtMost (D^(n*q)) T n X :=
  mem_filter

theorem range_one (one : 1 ∈ D) (T : Finset (Rot E)) (q n : ℕ) :
    1 ∈ normalRange D T q n :=
  in_range.mpr ⟨one_mem_pow one,AtMost.one _ _ _⟩

theorem range_letter (one : 1 ∈ D) (sub : T ⊆ D^q) :
    T ⊆ normalRange D T q 1 := by
  intro V h
  rw [in_range,one_mul]
  exact ⟨sub h,AtMost.letter (one_mem_pow one) h le_rfl⟩

theorem range_le (one : 1 ∈ D) (le : n ≤ m) :
    normalRange D T q n ⊆ normalRange D T q m := by
  intro Y y
  obtain ⟨i,h⟩ := in_range.mp y
  have r := pow_subset_pow_right one (Nat.mul_le_mul_right q le)
  exact in_range.mpr ⟨r i,h.weaken le r⟩

theorem range_inv (sym : D⁻¹ = D) (v : X ∈ normalRange D T q n) :
    X⁻¹ ∈ normalRange D T q n :=
  in_range.mpr ⟨word_inv sym (in_range.mp v).1,(in_range.mp v).2.inv⟩

theorem range_mul (one : 1 ∈ D) (v : X ∈ normalRange D T q n)
    (w : Y ∈ normalRange D T q k) : X*Y ∈ normalRange D T q (n+k) := by
  obtain ⟨i,h⟩ := in_range.mp v
  obtain ⟨j,l⟩ := in_range.mp w
  rw [in_range,add_mul]
  constructor
  · rw [pow_add];exact mul_mem_mul i j
  exact (h.weaken le_rfl (pow_subset_pow_right one (Nat.le_add_right _ _))).mul
    (l.weaken le_rfl (pow_subset_pow_right one (Nat.le_add_left _ _)))

end

/-! External conjugation and taking powers in the simultaneous range. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E]

theorem range_act (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : X ∈ normalRange D T q n) (y : Y ∈ D^(m*q)) :
    Y*X*Y⁻¹ ∈ normalRange D T q (n+2*m) := by
  obtain ⟨a,j,h,w⟩ := in_range.mp x
  rw [in_range,add_mul,mul_assoc]
  constructor
  · rw [show n*q+2*(m*q)=m*q+n*q+m*q by omega,pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul y a) (word_inv sym y)
  exact ⟨j,by omega,w.lift one y (by omega)⟩

theorem range_pow (one : 1 ∈ D) (x : X ∈ normalRange D T q n) (k : ℕ) :
    X^k ∈ normalRange D T q (k*n) := by
  induction k with
  | zero => rw [pow_zero];exact range_one one _ _ _
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact range_mul one ih x

theorem range_normal (one : 1 ∈ D) (x : X ∈ normalRange D T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) n)
    (big : 120000000 ≤ t) (l : n ≤ heightN t (220000*Θ.v-8000*Θ.u)) :
    AtMost (D^windowN t (220000*Θ.v-5900*Θ.u) η) T (heightN t (220000*Θ.v-8000*Θ.u)) X :=
  (in_range.mp x).2.weaken l (pow_subset_pow_right one
    (Nat.mul_le_mul_right _ (l.trans (height_le big (by (have := Θ.shape; omega))))))

end

/-! A maximum separated set with the matching operator cover. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)]

structure BestNet (D A : Finset (Rot E)) (δ : ℝ) : Prop where
  sub : A ⊆ D
  sep : UDSeparated A δ
  cover : UDMesh D A δ
  bound : ∀ F ⊆ D, UDSeparated F δ → F.card ≤ A.card

theorem best_net (D : Finset (Rot E)) (p : 0 ≤ δ) : ∃ A, BestNet D A δ := by
  classical
  let s := D.powerset.filter (fun u => UDSeparated u δ)
  have ne : s.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [UDSeparated]⟩⟩
  obtain ⟨A,a,h⟩ := exists_max_image s Finset.card ne
  obtain ⟨inD,sep⟩ := mem_filter.mp a
  have sub := mem_powerset.mp inD
  have bound : ∀ F ⊆ D, UDSeparated F δ → F.card ≤ A.card :=
    fun F f g => h F (mem_filter.mpr ⟨mem_powerset.mpr f,g⟩)
  refine ⟨A,sub,sep,?_,bound⟩
  intro X x
  by_contra! far
  have miss : X ∉ A := by
    intro i
    have f := far _ i
    rw [ud,sub_self,norm_zero] at f
    exact p.not_gt f
  have v : UDSeparated (insert X A) δ := by
    intro Y y Z z d
    rcases mem_insert.mp y with rfl|y' <;> rcases mem_insert.mp z with rfl|z'
    · exact (d rfl).elim
    · exact far _ z'
    · rw [ud,norm_sub_rev];exact far _ y'
    exact sep _ y' _ z' d
  have l := bound _ (insert_subset x sub) v
  rw [card_insert_of_notMem miss] at l
  omega

theorem BestNet.positive (a : BestNet D A₁ δ) (p : D.Nonempty) : 0 < A₁.card := by
  obtain ⟨Y,h⟩ := p
  obtain ⟨X,x,_⟩ := a.cover _ h
  exact card_pos.mpr ⟨X,x⟩

end

/-! A uniform polynomial ceiling on the number of bits at the chosen fine resolution. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)] in
theorem range_volume (big : 120000000 ≤ t) (g : ProbeSpace t)
    (dim : finrank ℝ E ≤ t^indexDim) (ap : UDSeparated A₁ (2*gridTheta t)) :
    A₁.card ≤ 2^(t^(1600000*Θ.v)) := by
  have p : 0 < gridTheta t := inv_pos.mpr (tower_pos _ _)
  have h := (grid_fit big g).2.2
  have v : 1+gridTheta t ≤ (2:ℝ)^(t^(220000*Θ.v-9000*Θ.u))*gridTheta t := by linarith only [h]
  have c := ball_count A₁ (fun x => op x) p v (fun x _ => norm_op x)
    (fun x i y j e => (two_mul _).symm.le.trans (ap _ i _ j e).le)
  rw [BGT.Walks.end_dim] at c
  refine c.trans (Nat.pow_le_pow_right (by decide) ?_)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 2)).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega : 0 < t) (by (have := Θ.shape; omega))

end

/-! An interval with a small relative increase of the packing price. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem slow_double (H : ℕ → ℕ) (pk : 0 < k) (s : ℕ)
    (step : ∀ i < k, (k+1)*H (s+i) ≤ k*H (s+i+1)) :
    2*H s ≤ H (s+k) := by
  have h (i : ℕ) (l : i ≤ k) :
      k*H s+i*H s ≤ k*H (s+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := ih (by omega)
      have b : H s ≤ H (s+i) :=
        Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans a) pk
      rw [Nat.succ_mul,Nat.add_succ]
      refine le_trans ?_ (step i l)
      rw [Nat.succ_mul,← add_assoc]
      exact Nat.add_le_add a b
  apply Nat.le_of_mul_le_mul_left _ pk
  rw [← mul_assoc,mul_comm k, mul_assoc,two_mul]
  exact h k le_rfl

theorem slow_interval (H : ℕ → ℕ) (pk : 0 < k) (p : 0 < H 0)
    (ceiling : H (m*k) < 2^m) :
    ∃ i < m*k, k*H (i+1) ≤ (k+1)*H i := by
  by_contra! loss
  have h (j : ℕ) (l : j ≤ m) : 2^j ≤ H (j*k) := by
    induction j with
    | zero => simpa using (show 1 ≤ H 0 from p)
    | succ j ih =>
      rw [pow_succ',Nat.succ_mul j]
      refine (Nat.mul_le_mul_left 2 (ih (by omega))).trans (slow_double H pk _ ?_)
      intro i a
      have b := Nat.mul_le_mul_right k l
      rw [Nat.succ_mul] at b
      exact (loss _ ((Nat.add_lt_add_left a _).trans_le b)).le
  exact ceiling.not_ge (h m le_rfl)

end

/-! A sufficiently long interval with explicit endpoints and a polynomial relative saving. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def expandAt (t : ℕ) := heightN t (10000*Θ.u)
def testCount (t : ℕ) := t^(220000*Θ.v-30000*Θ.u)

theorem span_window (t : ℕ) :
    expandAt t^(t^2*testCount t) = heightN t (220000*Θ.v-20000*Θ.u+2) := by
  rw [expandAt,heightN,heightN,testCount,← pow_mul,← pow_add,← pow_add]
  have := Θ.shape
  congr 2
  omega

theorem cost_under (g : ProbeSpace t) :
    t^(1600000*Θ.v) < 2^(t^2) := by
  have b := g.large
  have sh := Θ.shape
  have cap := g.2.2.trans (Nat.log_le_self _ _)
  have u : 0 < (1600000*Θ.v) := by (have := Θ.shape; omega)
  refine (Nat.pow_lt_pow_left (Nat.lt_two_pow_self : t < 2^t) u.ne').trans_le ?_
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem slow_window (g : ProbeSpace t) (f : ℕ → ℕ) (pos : 0 < f 1)
    (cap : ∀ m, f m ≤ t^(1600000*Θ.v)) :
    ∃ n : ℕ, 0 < n ∧ expandAt t*n ≤ heightN t (220000*Θ.v-20000*Θ.u+2) ∧
      testCount t*f (expandAt t*n) ≤ (testCount t+1)*f n := by
  have b := g.large
  let H := fun i : ℕ => f (expandAt t^i)
  have q : 0 < expandAt t := height_pos _ _
  obtain ⟨i,a,r⟩ := slow_interval H (by unfold testCount;positivity : 0 < testCount t)
    (by simpa [H] using pos) ((cap _).trans_lt (cost_under g))
  refine ⟨expandAt t^i,pow_pos q _,?_,?_⟩
  · rw [← pow_succ',← span_window]
    exact Nat.pow_le_pow_right q a
  rw [← pow_succ']
  exact r

end

/-! The two maximum packings at a scale where the number of bits changes slowly. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

structure RangePair (D T : Finset (Rot E)) (q t n : ℕ)
    (A C : Finset (Rot E)) : Prop where
  pos : 0 < n
  span : expandAt t*n ≤ heightN t (220000*Θ.v-20000*Θ.u+4)
  small : BestNet (normalRange D T q n) A (2*gridTheta t)
  large : BestNet (normalRange D T q (expandAt t*n)) C (2*gridTheta t)
  bits : finrank ℝ E*t^(220000*Θ.v-4*Θ.u) ≤ Nat.log 2 A.card
  slow : testCount t*Nat.log 2 C.card ≤ (testCount t+1)*Nat.log 2 A.card

omit [FiniteDimensional ℝ E] in
theorem BestNet.enough (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sub : T ⊆ D^q) (a : UDSeparated T (1/20000))
    (size : 2^(finrank ℝ E*t^(220000*Θ.v-4*Θ.u)) < T.card) (p : 0 < n)
    (net : BestNet (normalRange D T q n) A₁ (2*gridTheta t)) :
    finrank ℝ E*t^(220000*Θ.v-4*Θ.u) ≤ Nat.log 2 A₁.card := by
  have low := (grid_fit big g).1
  have ap : UDSeparated T (2*gridTheta t) := by
    intro X x Y y d
    exact lt_trans (by linarith only [low]) (a _ x _ y d)
  have h := size.trans_le (net.bound T ((range_letter one sub).trans (range_le one p)) ap)
  have pos := lt_trans (by positivity : 0 < (2:ℕ)^(finrank ℝ E*t^(220000*Θ.v-4*Θ.u))) h
  exact (Nat.le_log_iff_pow_le (by decide) pos.ne').mpr h.le

omit [DecidableEq (Rot E)] in
theorem BestNet.ceiling (big : 120000000 ≤ t) (g : ProbeSpace t)
    (dim : finrank ℝ E ≤ t^indexDim)
    (net : BestNet D A₁ (2*gridTheta t)) :
    Nat.log 2 A₁.card ≤ t^(1600000*Θ.v) := by
  have b := range_volume big g dim net.sep
  exact (Nat.log_mono_right b).trans_eq (Nat.log_pow (by decide) _)

end

/-! Extraction of a scale and a common rounding set from the input field data. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem FieldDesign.pair (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) :
    ∃ n A C, expandAt t*n ≤ heightN t (220000*Θ.v-20000*Θ.u+2) ∧ RangePair (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) t n A C := by
  let q := reachField η (tower t (220000*Θ.v-1360*Θ.u))
  let D := relatives s B
  have one : 1 ∈ D := rel_one z.ne
  have p : 0 ≤ 2*gridTheta t := by unfold gridTheta; have := tower_pos t (220000*Θ.v-9400*Θ.u); positivity
  choose F h using (fun j : ℕ => best_net (normalRange D T q j) p)
  have sub : T ⊆ D^q := m.words.trans (pow_subset_pow_right one z.short_to_law)
  have u (j : ℕ) (p : 0 < j) := (h j).enough z.big g one sub m.apart m.many p
  have tp : 0 < t := by have := z.big;omega
  have dp : 0 < finrank ℝ E := lt_of_le_of_lt (Nat.zero_le _) z.high
  obtain ⟨n,pn,l,v⟩ := slow_window g (fun j => Nat.log 2 (F j).card)
    (lt_of_lt_of_le (by positivity) (u 1 (by decide))) (fun j => (h j).ceiling z.big g z.dim)
  exact ⟨n,F n,F (expandAt t*n),l,pn,l.trans (height_le z.big (by (have := Θ.shape; omega))),h _,h _,u n pn,v⟩

/-! A second interval separated from the first by a prescribed factor. -/

theorem FieldDesign.later_pair (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n) (sn : expandAt t*n ≤ heightN t (220000*Θ.v-20000*Θ.u+2)) :
    ∃ l A C, heightN t (220000*Θ.v-25000*Θ.u)*n ≤ l ∧ RangePair (relatives s B) T (reachField η (tower t (220000*Θ.v-1360*Θ.u))) t l A C := by
  let q := reachField η (tower t (220000*Θ.v-1360*Θ.u))
  let D := relatives s B
  have one : 1 ∈ D := rel_one z.ne
  have p : 0 ≤ 2*gridTheta t := by unfold gridTheta; have := tower_pos t (220000*Θ.v-9400*Θ.u); positivity
  choose F h using (fun j : ℕ => best_net (normalRange D T q j) p)
  have sub : T ⊆ D^q := m.words.trans (pow_subset_pow_right one z.short_to_law)
  have u (j : ℕ) (p : 0 < j) := (h j).enough z.big g one sub m.apart m.many p
  have tp : 0 < t := by have := z.big;omega
  have dp : 0 < finrank ℝ E := lt_of_le_of_lt (Nat.zero_le _) z.high
  let e := heightN t (220000*Θ.v-25000*Θ.u)*n
  have ep : 0 < e := Nat.mul_pos (height_pos _ _) pn
  obtain ⟨k,pk,l,v⟩ := slow_window g (fun j => Nat.log 2 (F (j*e)).card)
    (lt_of_lt_of_le (by positivity) (u (1*e) (by simpa using ep)))
    (fun j => (h _).ceiling z.big g z.dim)
  have b := z.big
  have w : n ≤ heightN t (220000*Θ.v-20000*Θ.u+2) := le_trans (Nat.le_mul_of_pos_left _ (height_pos _ _)) sn
  have ep₁ : e ≤ heightN t (220000*Θ.v-20000*Θ.u+3) := by
    refine (Nat.mul_le_mul (height_le b (by (have := Θ.shape; omega) : (220000*Θ.v-25000*Θ.u) ≤ (220000*Θ.v-20000*Θ.u+2))) w).trans ?_
    rw [← sq]
    exact height_raise b (by (have := Θ.shape; omega)) (by omega)
  have span : expandAt t*(k*e) ≤ heightN t (220000*Θ.v-20000*Θ.u+4) := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul (l.trans (height_le b (by (have := Θ.shape; omega) : (220000*Θ.v-20000*Θ.u+2) ≤ (220000*Θ.v-20000*Θ.u+3)))) ep₁).trans ?_
    rw [← sq]
    exact height_raise b (by (have := Θ.shape; omega)) (by omega)
  rw [mul_assoc (expandAt t)] at v
  exact ⟨k*e,F (k*e),F (expandAt t*(k*e)),Nat.le_mul_of_pos_left e pk,
    Nat.mul_pos pk ep,span,h _,h _,u _ (Nat.mul_pos pk ep),v⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A gap above one quarter for the mean of projections. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem slice_gap {ι : Type} [Fintype ι] {val₀ : ι → ℝ}
    (gp : 0 < δ) (fit : (Fintype.card ι:ℝ)*δ ≤ 1/4)
    (nn : ∀ i, 0 ≤ val₀ i) (tr : ∑ i, val₀ i ≤ (m:ℝ)) :
    ∃ s : Finset ι, s.card ≤ 4*m ∧ Separated s val₀ δ ∧ ∀ i ∉ s, |val₀ i| ≤ 1/2 := by
  classical
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => val₀ i-1/4) gp
  let s : Finset ι := {i | 1/4+x < val₀ i}
  have low (i) (p : i ∉ s) : val₀ i ≤ 1/4+x :=
    le_of_not_gt (fun e => p (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (h : i ∈ s) : 1/4+x+δ ≤ val₀ i := by
    have a := (mem_filter.mp h).2
    rcases gap i with y|y <;> linarith
  refine ⟨s,?_,?_,?_⟩
  · have u : (s.card:ℝ)*(1/4) ≤ m := by
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun i a => by linarith only [high i a,xp,gp])).trans
        ((sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => nn i)).trans tr)
    exact_mod_cast (show (s.card:ℝ) ≤ 4*m by linarith only [u])
  · intro i hi j hj
    exact le_trans (by linarith only [high i hi,low j hj] : δ ≤ val₀ i-val₀ j) (le_abs_self _)
  intro i hi
  rw [abs_of_nonneg (nn i)]
  linarith only [low _ hi,bound,fit]

end

/-! Exact commutation and spectral control on the complement of the selected upper space. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem axis_orthogonal_op (P : Submodule ℝ E) :
    Pᗮ.starProjection = 1-P.starProjection := by
  ext x
  exact starProjection_orthogonal_val x

theorem upper_comm (h : Diagonal e₀ M val₀) (sep : Separated s₀ val₀ δ)
    (p : 0 < δ) (c : M*N=N*M) :
    (axis e₀ s₀)ᗮ.starProjection * N = N * (axis e₀ s₀)ᗮ.starProjection := by
  have v := h.cut (X:=N) (e:=0) sep p (by rw [c,sub_self,norm_zero])
  have g : (axis e₀ s₀).starProjection*N=N*(axis e₀ s₀).starProjection := by
    rw [mul_zero,mul_zero] at v
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm v (norm_nonneg _)))
  rw [axis_orthogonal_op,sub_mul,mul_sub,one_mul,mul_one,g]

theorem lower_cut (h : Diagonal e₀ M val₀) (sep : Separated s₀ val₀ δ)
    (p : 0 < δ) (l : ∀ i ∉ s₀, |val₀ i| ≤ 1/2) :
    ‖M*(axis e₀ s₀)ᗮ.starProjection‖ ≤ 1/2 := by
  have a := h.residual s₀ 0 (by norm_num : (0:ℝ) ≤ 1/2) (by simpa using l)
  rw [zero_smul,sub_zero,upper_comm h sep p rfl] at a
  exact a

theorem fixed_orthogonal (h : Fixed D id P.starProjection ε) :
    Fixed D id Pᗮ.starProjection ε := by
  intro U u
  rw [commError,axis_orthogonal_op,sub_mul,mul_sub,mul_one,one_mul,sub_sub_sub_cancel_left,
    norm_sub_rev]
  exact h _ u

end

/-! A large projection on which the averaged exceptional projection has norm at most one half. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

structure Screen (Q P : Submodule ℝ E) (μ : Law E) : Prop where
  rk : finrank ℝ Pᗮ ≤ 4*finrank ℝ Q
  reduce : ∀ N, μ.mean (tilted Q)*N = N*μ.mean (tilted Q) →
    P.starProjection*N = N*P.starProjection
  small : ‖μ.mean (tilted Q)*P.starProjection‖ ≤ 1/2

theorem screen_exists (μ : Law E) (Q : Submodule ℝ E)
    (gp : 0 < δ) (fit : dR E*δ ≤ 1/4)
    (fix : Fixed D id (μ.mean (tilted Q)) ε)
    (room : dR E^2*(δ⁻¹*ε) ≤ a) :
    ∃ P, Screen Q P μ ∧ Fixed D id P.starProjection a := by
  obtain ⟨f,v,h⟩ := exists_diagonal (tilted_symmetric μ Q)
  have tr := trace_tilt_mean Q μ
  rw [realTr_basis f] at tr
  simp only [diag_entry h] at tr
  have nn (i) : 0 ≤ v i := by
    rw [← diag_entry h,real_inner_comm]
    simp only [Law.mean,_root_.sum_apply,smul_apply,inner_sum,real_inner_smul_right,
      tilted_inner]
    exact sum_nonneg fun j hj => mul_nonneg (μ.pos j hj) (sq_nonneg _)
  obtain ⟨u,s,c,l⟩ := slice_gap gp (by rw [Fintype.card_fin];exact fit) nn tr
  refine ⟨(axis f u)ᗮ,⟨?_,fun N e => upper_comm h c gp e,lower_cut h c gp l⟩,
    fixed_orthogonal ?_⟩
  · rw [orthogonal_orthogonal,axis_rank]
    exact s
  intro X x
  have w := h.cut (X:=op X) c gp (fix _ x)
  rw [Fintype.card_fin] at w
  exact w.trans room

end

/-! An estimate on the good columns of every conjugate transfers to the selected projection. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem Screen.absorb (s : Screen Q P μ) (h : ‖M*(1-μ.mean (tilted Q))‖ ≤ ε) :
    ‖M*P.starProjection‖ ≤ 2*ε := by
  let Z := μ.mean (tilted Q)
  let R := P.starProjection
  have c : R*Z = Z*R := s.reduce _ rfl
  have p : R*R=R := by
    ext x
    exact starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)
  have r : ‖R‖ ≤ 1 := by simpa [R,tilted] using tilted_bound P 1
  have b := (norm_mul_le (M*R) (Z*R)).trans
    (mul_le_mul_of_nonneg_left s.small (norm_nonneg _))
  rw [← mul_assoc, mul_assoc M R, c, mul_assoc M, mul_assoc Z,p] at b
  have a : ‖M*(1-Z)*R‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) r).trans h)
  have e : M*R=M*(1-Z)*R+M*(Z*R) := by
    rw [mul_sub,mul_one,sub_mul,mul_assoc M Z,sub_add_cancel]
  have n : ‖M*R‖ ≤ ‖M*(1-Z)*R‖+‖M*(Z*R)‖ := (congrArg norm e).le.trans (norm_add_le _ _)
  change ‖M*R‖ ≤ 2*ε
  linarith only [a,b,n]

end

/-! A transfer estimate for operators that almost commute with the averaging support. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem screen_column (x : ‖M*Qᗮ.starProjection‖ ≤ a) (y : commError M X ≤ b) :
    ‖M*tilted Qᗮ X‖ ≤ a+b := by
  have p : ‖Qᗮ.starProjection‖ ≤ 1 := by simpa [tilted] using tilted_bound Qᗮ 1
  have g := (norm_mul_le (M*op X-op X*M) Qᗮ.starProjection).trans
    ((mul_le_of_le_one_right (norm_nonneg _) p).trans y)
  rw [sub_mul,mul_assoc (op X)] at g
  rw [tilted,← mul_assoc,← mul_assoc,op_right]
  refine (norm_le_norm_add_norm_sub (op X*(M*Qᗮ.starProjection))
    (M*op X*Qᗮ.starProjection)).trans ?_
  rw [op_left]
  rw [norm_sub_rev]
  exact add_le_add x g

theorem Screen.transfer (s : Screen Q P μ) (x : ‖M*Qᗮ.starProjection‖ ≤ a)
    (y : ∀ i ∈ μ.atoms, commError M i.2 ≤ b) :
    ‖M*P.starProjection‖ ≤ 2*(a+b) := by
  have e : 1-μ.mean (tilted Q)=μ.mean (tilted Qᗮ) := by
    rw [sub_eq_iff_eq_add',Law.mean,Law.mean,← sum_add_distrib]
    simp only [← smul_add,split_tilt,← sum_smul,μ.total,one_smul]
  refine s.absorb ?_
  rw [e,Law.mean,Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ μ.atoms, μ.mass i*(a+b) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_smul_comm,norm_smul,Real.norm_of_nonneg (μ.pos i hi)]
      exact mul_le_mul_of_nonneg_left (screen_column x (y i hi)) (μ.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,μ.total,one_mul]

end

/-! A common precision for two levels of averaging within the slow interval. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def sideSteps (t d : ℕ) :=
  heightN t 40000*(t^(220000*Θ.v-1)*d^2+0+1)

theorem side_steps (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    sideSteps t d ≤ heightN t 60000 := by
  have h : 6000001 ≤ t := by omega
  have c : t^(220000*Θ.v-1)*d^2+0+1 ≤ heightN t 40000 := by
    rw [← Nat.cast_le (α:=ℝ),height_cast]
    obtain ⟨p,m,_⟩ := pair_room big wide
    have one : 2 ≤ pairScale t := by linarith
    have a := (show (d:ℝ) ≤ power t indexDim from Nat.cast_le.mpr dim).trans m
    have c := ((power_mono h (by (have := Θ.shape; omega) : (220000*Θ.v-1) ≤ (indexDim:ℕ)))).trans m
    have q : 1 ≤ pairScale t := by linarith
    rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow d]
    calc
      _ ≤ pairScale t*(pairScale t)^2+1 :=
        add_le_add (mul_le_mul c (pow_le_pow_left₀ (by positivity) a _) (by positivity)
          (zero_le_one.trans q)) le_rfl
      _ ≤ pairScale t ^ 4 := by
        rw [← pow_succ' _ 2,show (2:ℕ)+1=3 by decide,pow_succ' _ 3]
        linarith only [one_le_pow₀ q (n:=3),
          mul_le_mul_of_nonneg_right one (show 0 ≤ pairScale t^3 by positivity)]
      _ ≤ _ := tower_raise h (by decide) (by omega)
  refine (Nat.mul_le_mul_left (heightN t 40000) c).trans ?_
  rw [← sq]
  exact height_raise big (by decide) (by omega)

theorem side_length (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim)
    (k n q : ℕ) (min : 60000 ≤ k) (next : k < j) :
    heightN t k*n*q * sideSteps t d ≤ heightN t j*n*q := by
  rw [show heightN t k*n*q*sideSteps t d=heightN t k*sideSteps t d*n*q by ring]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  refine (Nat.mul_le_mul_left _ ((side_steps big wide dim).trans (height_le big min))).trans ?_
  rw [← sq]
  exact height_raise big next (by omega)

end

/-! A short averaging law at any of the intermediate lengths. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

def sideErr (t : ℕ) := (tower t 40000)⁻¹

theorem side_law (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : finrank ℝ E ≤ t^indexDim)
    (one : 1 ∈ D) (n q : ℕ) (lo : 60000 ≤ k) (hi : k < j) :
    ∃ μ, LawWords μ D (heightN t j*n*q) ∧
      μ.Compares (D^(heightN t k*n*q)) (sideErr t) (sideErr t) (sideErr t) := by
  have h : 6000001 ≤ t := by omega
  let c := tower t 40000
  let e := c⁻¹
  have cp : 0 < c := tower_pos _ _
  have ep : 0 < e := inv_pos.mpr cp
  have le : e ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big h _ (by decide)))
  have a : (tower t (220000*Θ.v-2))⁻¹ ≤ e := inv_anti₀ cp (tower_mono h (by (have := Θ.shape; omega)))
  have b : 1 ≤ (heightN t 40000:ℝ)*e := by
    rw [height_cast];exact (mul_inv_cancel₀ cp.ne').symm.le
  obtain ⟨μ,w,m⟩ := short_law (q:=sideSteps t (finrank ℝ E)) (a:=0)
    (D^(heightN t k*n*q)) ep ep (orient_box big a le) b le_rfl
  rw [pow_zero,inv_one,mul_one] at m
  refine ⟨μ,?_,m⟩
  intro r hr
  obtain ⟨a,v⟩ := mem_marks.mp (w hr)
  rw [← pow_mul] at v
  exact pow_subset_pow_right one ((Nat.mul_le_mul_left _ a).trans (side_length big wide dim k n q lo hi)) v

end

/-! Spending the precision of the first average on a spectral gap. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem side_accuracy (big : 120000000 ≤ t) :
    2*sideErr t+(1+sideErr t)*(2*sideErr t)+2*sideErr t ≤ 8*sideErr t := by
  have a : sideErr t ≤ 1 :=
    inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big (by omega : 6000001 ≤ t) _ (by decide)))
  have b : 0 ≤ sideErr t := inv_nonneg.mpr (tower_pos _ _).le
  linarith only [mul_le_mul_of_nonneg_right a b]

omit Θ in
theorem side_price (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    (d:ℝ)*(tower t 20000)⁻¹ ≤ 1/4 ∧
    (d:ℝ)^2*(((tower t 20000)⁻¹)⁻¹*(8*sideErr t)) ≤ (tower t 10000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have b : 4*(d:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big wide dim (by decide : 3 < 20000)
      (by norm_num : (4:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have u := dim_fee big wide dim (by decide : 3 < 20000)
    (by norm_num : (8:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num)]
    linarith only [b]
  rw [inv_inv,show (d:ℝ)^2*(tower t 20000*(8*sideErr t))=
    (8*(d:ℝ)^2)*(tower t 20000*sideErr t) by ring]
  refine le_trans ?_ (inv_step big (by decide : 10000 ≤ 20000))
  unfold sideErr
  rw [← mul_assoc]
  have k := mul_le_mul_of_nonneg_right u (tower_pos t 20000).le
  rw [← sq] at k
  exact (mul_le_mul_of_nonneg_right k (inv_pos.mpr (tower_pos t 40000)).le).trans
    (by rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
             one_mul,← pow_succ]
        exact tower_raise h (by decide) (by omega))

end

/-! The trace deficit of the selected projection is negligible relative to dimension. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]
variable {ι : Type} [Fintype ι] {e₀ : OrthonormalBasis ι ℝ E} {val₀ : ι → ℝ} {s₀ : Finset ι}

theorem Screen.rank (v : Screen Q P μ)
    (big : 120000000 ≤ t) (low : t^(indexDim-160*Θ.u) < finrank ℝ E)
    (rk : finrank ℝ Q ≤ t^(indexDim-360*Θ.u)) :
    finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E := by
  have tp : 0 < t := by omega
  refine (Nat.mul_le_mul_right _ (v.rk.trans (Nat.mul_le_mul (by omega : 4 ≤ t) rk))).trans ?_
  rw [← pow_succ',← pow_add]
  exact (Nat.pow_le_pow_right tp (by (have := Θ.shape; omega))).trans low.le

theorem screen_trace (v : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E) :
    (dR E-realTr P.starProjection)*(t:ℝ)^70000 ≤ dR E := by
  have h : realTr Pᗮ.starProjection ≤ dR Pᗮ := by
    simpa only [dR,tilted,inv_one,map_one,one_mul,mul_one] using trace_tilt Pᗮ 1
  rw [axis_orthogonal_op,map_sub,realTr_one] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t:ℝ)^70000)).trans ?_
  unfold dR
  exact_mod_cast v

end

/-! Choosing a large subspace for the projected energy increment. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

structure Shield (D : Finset (Rot E)) (t n q : ℕ) (Q P : Submodule ℝ E) : Prop where
  rk : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E
  fix : Fixed (D^(heightN t 70000*n*q)) id P.starProjection (tower t 10000)⁻¹
  lift : ∃ μ, Screen Q P μ ∧ LawWords μ D (heightN t 80000*n*q)

theorem FieldDesign.shield (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (n q : ℕ) :
    ∃ P, Shield (relatives s B) t n q Q P := by
  obtain ⟨μ,supp,u⟩ := side_law z.big z.wide z.dim (rel_one z.ne) n q
    (by decide : 60000 ≤ 70000) (by decide : 70000 < 80000)
  have ep : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have fix := tilted_fix Q u ep ep
  obtain ⟨fit,room⟩ := side_price z.big z.wide z.dim
  obtain ⟨P,w,f⟩ := screen_exists μ Q (inv_pos.mpr (tower_pos t 20000)) fit
    (ε:=8*sideErr t) (D:=(relatives s B)^(heightN t 70000*n*q))
    (fun _ h => (fix _ h).trans (side_accuracy z.big)) room
  exact ⟨P,w.rank z.big z.high m.rank,f,μ,w,supp⟩

theorem Shield.trace (v : Shield D t n q Q P) :
    (dR E-realTr P.starProjection)*(t:ℝ)^70000 ≤ dR E :=
  screen_trace v.rk

theorem Shield.transfer (v : Shield D t n q Q P) (x : ‖M*Qᗮ.starProjection‖ ≤ a)
    (y : Fixed (D^(heightN t 80000*n*q)) id M b) :
    ‖M*P.starProjection‖ ≤ 2*(a+b) := by
  obtain ⟨μ,scr,supp⟩ := v.lift
  exact scr.transfer x fun _ hi => y _ (supp _ hi)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The two-sided conjugation operator for arbitrary contractions. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

def carryOp (M : E →L[ℝ] E) (U : Rot E) : E →L[ℝ] E :=
  op U*M*op U⁻¹

omit [FiniteDimensional ℝ E] in
theorem carryOp_bound (a : ‖M‖ ≤ 1) (U : Rot E) : ‖carryOp M U‖ ≤ 1 := by
  rw [carryOp,op_right,op_left];exact a

theorem carryOp_change (a : ‖M‖ ≤ 1) (U V : Rot E)
    (h : ‖op U-op V‖ ≤ ρ) : ‖carryOp M U - carryOp M V‖ ≤ 2*ρ := by
  have g : ‖op U⁻¹ - op V⁻¹‖ ≤ ρ := by
    change ‖op U.symm-op V.symm‖ ≤ ρ
    rw [← counit,← counit,← map_sub,adjoint.norm_map]
    exact h
  have e : carryOp M U-carryOp M V = (op U-op V)*M*op U⁻¹ +
      op V*(M*(op U⁻¹-op V⁻¹)) := by
    rw [carryOp,carryOp,sub_mul,sub_mul,← mul_assoc,mul_sub]
    abel
  rw [e,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [op_right]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) a).trans h)
  rw [op_left]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans g)

omit [FiniteDimensional ℝ E] in
theorem carryOp_shift (M : E →L[ℝ] E) (V U : Rot E) :
    carryOp M (V*U) = op V * carryOp M U * op V⁻¹ := by
  simp only [carryOp,mul_inv_rev,map_mul,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem carryOp_mean (law : Law E) (M : E →L[ℝ] E) (V : Rot E) :
    law.mean (fun U => carryOp M (V*U)) =
      op V * law.mean (carryOp M) * op V⁻¹ := by
  simp only [Law.mean,carryOp_shift,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

theorem carryOp_fix (a : ‖M‖ ≤ 1)
    (h : law.Compares A₁ ρ ε ε) (p : 0 ≤ ρ) (q : 0 ≤ ε) :
    Fixed A₁ id (law.mean (carryOp M)) (2*ε+(1+ε)*(2*ρ)+2*ε) := by
  intro V hv
  have b :
      ‖law.mean (fun U => carryOp M (V*U))-law.mean (carryOp M)‖ ≤
        2*ε+(1+ε)*(2*ρ)+2*ε := by
    refine opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
    have u (U) : ‖carryOp M U z‖ ≤ 1 := (le_opNorm _ _).trans
      ((mul_le_of_le_one_right (by positivity) hz.le).trans (carryOp_bound a U))
    have g (U W : Rot E) (d : ‖op U - op W‖ ≤ ρ) :
        ‖carryOp M U z-carryOp M W z‖ ≤ 2*ρ := by
      rw [← sub_apply]
      exact (le_opNorm _ _).trans
        ((mul_le_of_le_one_right (by positivity) hz.le).trans (carryOp_change a U W d))
    simpa only [Law.mean,_root_.sum_apply,smul_apply,sub_apply] using
      h.vector q hv (f := fun U => carryOp M U z) u g (by positivity)
  rw [carryOp_mean,← op_right V,sub_mul,mul_assoc _ (op V⁻¹),← map_mul,inv_mul_cancel,
    map_one,mul_one,norm_sub_rev] at b
  exact b

end

/-! Conjugation by a ratio of two independent rotations with the same distribution. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

def twirl (μ : Law E) (M : E →L[ℝ] E) :=
  μ.mean (carryOp (μ.mean fun V => carryOp M V⁻¹))

omit [FiniteDimensional ℝ E] in
theorem twirl_contract (μ : Law E) (u : ‖M‖ ≤ 1) : ‖twirl μ M‖ ≤ 1 :=
  mean_norm μ (carryOp_bound (mean_norm μ fun _ => carryOp_bound u _))

theorem twirl_fix (u : ‖M‖ ≤ 1)
    (big : 120000000 ≤ t)
    (h : μ.Compares A₁ (sideErr t) (sideErr t) (sideErr t)) :
    Fixed A₁ id (twirl μ M) (8*sideErr t) := by
  have e : 0 ≤ sideErr t := (inv_pos.mpr (tower_pos _ _)).le
  have z : ‖μ.mean (fun V => carryOp M V⁻¹)‖ ≤ 1 :=
    mean_norm μ fun _ => carryOp_bound u _
  exact fun _ hv => (carryOp_fix z h e e _ hv).trans (side_accuracy big)

omit [FiniteDimensional ℝ E] in
theorem twirl_expand (μ : Law E) (M : E →L[ℝ] E) :
    twirl μ M = μ.mean fun U => μ.mean fun V => carryOp M (U*V⁻¹) := by
  simp only [twirl,Law.mean,carryOp,mul_inv_rev,map_mul,mul_assoc,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]

end

/-! Expressing matrix entries of a conjugate as sums of degree two tests. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] in
theorem carry_entry (e : OrthonormalBasis (Fin n) ℝ E) (M : E →L[ℝ] E)
    (x y : E) (U : Rot E) :
    ⟪carryOp M U x,y⟫ =
      ∑ i, testProd ![e i,M (e i)] ![x,y] U := by
  change ⟪U (M (U.symm x)),y⟫ = _
  rw [← e.sum_repr' (U.symm x)]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,testProd,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  refine sum_congr rfl fun i _ => ?_
  rw [← U.inner_map_map (e i) (U.symm x),U.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
theorem carry_average (e : OrthonormalBasis (Fin n) ℝ E) (M : E →L[ℝ] E)
    (x y : E) (law : Law E) (f : Rot E → Rot E) :
    ⟪law.mean (fun U => carryOp M (f U)) x,y⟫ =
      ∑ i, law.mean (fun U => testProd ![e i,M (e i)] ![x,y] (f U)) := by
  simp only [Law.mean,_root_.sum_apply,smul_apply,sum_inner,real_inner_smul_left,
    carry_entry e,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]

end

/-! Second moment comparison implies commutation in operator norm. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem LeftMoments.degree_two (f : LeftMoments law Q J K k δ)
    (q : 2 ≤ k) (v : Admissible Q J K X) (u : ‖M‖ ≤ 1)
    (p : 0 ≤ δ) :
    commError (law.mean (carryOp M)) X ≤ dR E*δ := by
  let e := stdOrthonormalBasis ℝ E
  rw [commError_as_conjugate,← carryOp_mean]
  unfold dR
  refine opNorm_le_of_unit_norm (by positivity) fun x nx => norm_from_tests _ fun y ny => ?_
  rw [sub_apply,inner_sub_left,carry_average e M x y law (fun U => U),carry_average e M x y law (fun U => X*U),← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin (finrank ℝ E), δ := by
      apply sum_le_sum
      intro i _
      have h := (e.orthonormal.norm_eq_one i).le
      refine le_trans (le_abs_self _) (f X v (Ω:=Fin 2) (by simpa only [Fintype.card_fin] using q)
        ![e i,M (e i)] ![x,y] ?_ ?_)
      · intro j
        fin_cases j
        · exact h
        exact mesh_contract u h
      intro j
      fin_cases j
      · exact nx.le
      exact ny
    _ = _ := by simp

end

/-! Removing the auxiliary mean for an already almost invariant operator. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [FiniteDimensional ℝ E] in
theorem mean_carry_close (w : LawWords law D n) (u : Fixed (D^n) id M ε) :
    ‖M-law.mean (carryOp M)‖ ≤ ε := by
  have e : M = ∑ i ∈ law.atoms, law.mass i • M := by
    rw [← sum_smul,law.total,one_smul]
  unfold Law.mean
  conv_lhs => arg 1;lhs;rw [e]
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ law.atoms, law.mass i*ε := by
      refine sum_le_sum fun i hi => ?_
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (law.pos i hi)]
      have b : commError M i.2 ≤ ε := u _ (w i hi)
      rw [commError_as_conjugate] at b
      exact mul_le_mul_of_nonneg_left b (law.pos i hi)
    _ = _ := by rw [← Finset.sum_mul,law.total,one_mul]

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem carry_perturb (v : commError N X ≤ a) (w : ‖M-N‖ ≤ b) :
    commError M X ≤ a+2*b := by
  have p : ‖(M-N)*op X-op X*(M-N)‖ ≤ 2*b := by
    refine (norm_sub_le _ _).trans ?_
    rw [op_right,op_left,two_mul]
    exact add_le_add w w
  unfold commError at *
  refine (norm_le_norm_add_norm_sub (N*op X-op X*N) (M*op X-op X*M)).trans (add_le_add v ?_)
  rw [norm_sub_rev]
  rw [sub_mul,mul_sub] at p
  convert p using 2
  abel

end

/-! Testing commutation against all field rotations fixing the exceptional space pointwise. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

theorem FieldDesign.admissible_error (m : FieldDesign t p D T J K Q law η)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (u : ‖M‖ ≤ 1)
    (fix : Fixed (D^n) id M ε)
    (le : reachField η (tower t (220000*Θ.v-1360*Θ.u)) ≤ n) (v : Admissible Q J K X) :
    commError M X ≤ dR E*(tower t (220000*Θ.v-1560*Θ.u))⁻¹+2*ε := by
  have w : LawWords law D n := fun _ h =>
    pow_subset_pow_right one le (m.atom one h)
  have q : 2 ≤ t^(99000*Θ.v) := le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by (have := Θ.shape; omega)) _)
  exact carry_perturb (m.test.degree_two q v u (inv_pos.mpr (tower_pos _ _)).le)
    (mean_carry_close w fix)

end

/-! Selecting a scalar from a possibly nonunit vector, and bounding its error at one point. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem line_fit (s : ScalarList J K) (h : y ∈ fieldLine J K x)
    (n : ‖x‖ = 1) (m : ‖y‖ ≤ 1) :
    ∃ M, LineScalar J K M ∧ M x = y ∧ ‖M‖ ≤ 1 := by
  obtain ⟨l,u,r,v,rfl⟩ := mem_sup.mp h
  obtain ⟨i,h₁,j,h₂,rfl⟩ := mem_sup.mp u
  obtain ⟨k,h₃,g,h₄,rfl⟩ := mem_sup.mp v
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp h₁
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp h₂
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp h₃
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp h₄
  let M := a • (1:E →L[ℝ] E)+b • J+c • K+d • (J*K)
  have w : M x = a • x + b • J x + (c • K x + d • J (K x)) := by
    rw [← add_assoc]
    rfl
  refine ⟨M,⟨a,b,c,d,rfl⟩,w,?_⟩
  rw [← w] at m
  obtain ⟨q,p,e⟩ : Scaled M := s.scaled a b c d
  have id : ‖M x‖^2 = q := by
    rw [← real_inner_self_eq_norm_sq,← M.adjoint_inner_left]
    change ⟪(adjoint M * M) x,x⟫ = q
    rw [e,smul_apply,real_inner_smul_left]
    change q*⟪x,x⟫ = q
    rw [real_inner_self_eq_norm_sq,n,one_pow,mul_one]
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,← norm_gram,e,norm_smul,Real.norm_of_nonneg p,← id]
  refine (mul_le_of_le_one_right (sq_nonneg _) ?_).trans (pow_le_one₀ (norm_nonneg _) m)
  exact opNorm_le_bound _ zero_le_one fun z => by simp

theorem sign_distance (r : x ∈ P) (n : ‖x‖ = 1)
    (h : commError M (negateOn P) ≤ a) :
    ‖M x-P.starProjection (M x)‖ ≤ a := by
  have v : M x-P.starProjection (M x) = Pᗮ.starProjection (M x) := by
    rw [sub_eq_iff_eq_add',starProjection_add_starProjection_orthogonal]
  have t : ‖M (negateOn P x)-negateOn P (M x)‖ ≤ a :=
    ((M*op (negateOn P)-op (negateOn P)*M).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) n.le).trans h)
  rw [negateOn_flip r,map_neg,negateOn,reflection_apply,two_smul] at t
  rw [show -M x-(Pᗮ.starProjection (M x)+Pᗮ.starProjection (M x)-M x) = -((2:ℝ) • Pᗮ.starProjection (M x))
    by rw [two_smul];abel,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at t
  rw [v]
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans t

end

/-! Field transitivity transports the one-point approximation to every good direction. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)]

theorem restrict_op (p : 0 ≤ a) (u : ∀ x ∈ Q, ‖x‖ = 1 → ‖M x‖ ≤ a) :
    ‖M*Q.starProjection‖ ≤ a := by
  have z : ‖M.comp Q.subtypeL‖ ≤ a :=
    opNorm_le_of_unit_norm p fun x hx => u _ x.prop hx
  apply opNorm_le_of_unit_norm p
  intro x hx
  exact ((M.comp Q.subtypeL).le_opNorm ⟨Q.starProjection x,starProjection_apply_mem _ _⟩).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((Q.norm_starProjection_apply_le x).trans hx.le)).trans z)

theorem scalar_approx (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (u : ‖M‖ ≤ 1) (p : 0 ≤ a)
    (v : ∀ X, Admissible Q J K X → commError M X ≤ a) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ ‖(M-N)*Qᗮ.starProjection‖ ≤ 2*a := by
  obtain ⟨x,h,n⟩ := perp_unit (P:=Q) (by omega)
  let F := fieldLine J K x
  have fx : x ∈ F := (scalar_one J K).line x
  have sm := sign_distance fx n (v _ (field_sign s (field_free (Q:=Q) s (by rwa [f]))))
  obtain ⟨N,l,k,d⟩ := line_fit s (starProjection_apply_mem F (M x)) n
    ((F.norm_starProjection_apply_le _).trans (mesh_contract u n.le))
  refine ⟨N,l,d,restrict_op (by positivity) ?_⟩
  intro y g e
  obtain ⟨U,t,rfl⟩ := good_transitive s f dim h g (n.trans e.symm)
  have b : ‖M (U x)-U (M x)‖ ≤ a :=
    ((M*op U-op U*M).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) n.le).trans (v _ t))
  have j : N (U x) = U (N x) := DFunLike.congr_fun (l.comm t.left t.right) x
  rw [sub_apply,j,k,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (M x)) _).trans (add_le_add b ?_)
  rw [← map_sub,U.norm_map]
  exact sm

end

/-! Transferring scalar approximation through the averaged projection. -/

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

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

variable {μ : Law E} {R₀ S₀ : Rot E}

open scoped Classical
variable {x₀ A e r₀ : ℕ}

variable {G₀ : Finset (Rot E)} {b₀ i₀ c₀ n₀ d₀ : ℕ}

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem comm_shift (k : N*op X = op X*N) :
    commError (M-N) X = commError M X := by
  rw [commError,commError,sub_mul,mul_sub,k,sub_sub_sub_cancel_right]

theorem Shield.scalar (v : Shield (relatives s B) t n (reachField η (tower t (220000*Θ.v-1360*Θ.u))) Q P)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (r : 0 < n) (u : ‖M‖ ≤ 1) (ep : 0 ≤ ε)
    (fix : Fixed ((relatives s B)^(heightN t 80000*n*reachField η (tower t (220000*Θ.v-1360*Θ.u)))) id M ε) :
    ∃ N, LineScalar J K N ∧ ‖N‖ ≤ 1 ∧ ‖(M-N)*P.starProjection‖ ≤
      2*(2*(dR E*(tower t (220000*Θ.v-1560*Θ.u))⁻¹+2*ε)+ε) := by
  have h := (pulse_ranks z.big z.high.le m.rank).1
  have k (X : Rot E) := m.admissible_error (X:=X) z.big (rel_one z.ne) u fix
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (height_pos _ _) r))
  have p : 0 ≤ dR E*(tower t (220000*Θ.v-1560*Θ.u))⁻¹+2*ε := by
    have := tower_pos t (220000*Θ.v-1560*Θ.u)
    unfold dR
    positivity
  obtain ⟨N,l,g,a⟩ := scalar_approx z.units m.field (by omega) u p k
  refine ⟨N,l,g,v.transfer a ?_⟩
  intro X h
  rw [id_eq,comm_shift (l.comm (word_central z.left h) (word_central z.right h))]
  exact fix _ h

end

end Moving
end Front
end BGT.Gap.Power.Rotations
