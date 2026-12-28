/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhNormalProduct

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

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
    (u : NormalWord ((relatives s B)^windowN t 26235270 η) T n X)
    (le : n ≤ heightN t 26233270)
    (w : LawWords μ (relatives s B) (windowN t 26236603 η))
    (l : TravelLaw μ ((relatives s B)^windowN t 26235270 η) Q J K (t^10)
      (tower t 26235603)⁻¹)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20)
    (v : LinePair J K Q x y) :
    twoDraw μ (fun R S => bracketEntry (op X) (adjoint (op X)) x y R S ^ 2) ≤
      5*(tower t 26235270)⁻¹ := by
  have g := u.thin m.quiet (by positivity) h (normal_residual z.big z.large le)
  refine m.weighted z l g (fun _ _ => sq_nonneg _) ?_
    (test_bracket_first (norm_op X) ((adjoint.norm_map _).le.trans (norm_op X))
      v.left.le v.right.le) ?_
  · intro R S
    refine (adjoint_point v _ _ _).trans ?_
    rw [← turn_norm]
    exact (pow_le_pow_left₀ (norm_nonneg _) (offset_two _) 2).trans_eq (by norm_num)
  intro r hr i hi e
  have a := window_add z.big η (by decide : 2 ≤ 26236603)
    (by decide : 26235270 ≤ 26236603) (by decide : 26236603 < 26237270)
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

theorem dim_fee (big : 120000000 ≤ t) (dim : d ≤ t^71300000)
    (h : 3 < j) (p : a ≤ 80000) (l : k+1 ≤ t) : a*(d:ℝ)^k ≤ tower t j := by
  have tp : 6000001 ≤ t := by omega
  have r := p.trans (tower_big tp 3 (by decide))
  exact (mul_le_mul r (pow_le_pow_left₀ (by positivity) (dim_ceiling big dim) k)
    (by positivity) (tower_pos _ _).le).trans ((pow_succ' _ _).symm.le.trans
      (tower_raise tp h l))

theorem normal_fourth_price (big : 120000000 ≤ t) (dim : d ≤ t^71300000) :
    8*(d:ℝ)^6*(tower t 26235603)⁻¹ ≤ (tower t 26235270)⁻¹ ∧
    (d:ℝ)*(((d:ℝ)^2+1)^4*(6*(tower t 26235270)⁻¹)) ≤ ((tower t 26234603)⁻¹)^4 := by
  refine ⟨inv_fee big (by decide) (dim_fee big dim (by decide) (by norm_num) (by omega)),?_⟩
  have h : 6000001 ≤ t := by omega
  have w : (power t 400000000)^2 ≤ tower t 26234603 := by
    rw [power_pow]
    exact poly_under big le_rfl (le_trans (by decide : 400000000*2 ≤ 120000000^2)
      (Nat.pow_le_pow_left big 2)) (by decide)
  have e : (d:ℝ)*(((d:ℝ)^2+1)^4*6) ≤ tower t 26234603 := by
    refine le_trans ?_ ((root_coeff big dim).2.1.le.trans w)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [show 0 ≤ ((d:ℝ)^2+1)^4 by positivity]
  rw [← mul_assoc _ 6,← mul_assoc]
  exact inv_gap big (by decide) e (by omega)

theorem normal_commute_price (big : 120000000 ≤ t) (dim : d ≤ t^71300000) (dp : 1 ≤ (d:ℝ))
    (low : tower t 26268770 ≤ (m:ℝ)) :
    let r := (tower t 26234603)⁻¹
    (d:ℝ)*((d:ℝ)*(8*(2*r)+2*((m:ℝ)^6)⁻¹)+2*r) ≤ (tower t 26233937)⁻¹ := by
  let r := (tower t 26234603)⁻¹
  have rp : 0 ≤ r := (inv_pos.mpr (tower_pos _ _)).le
  have g := six_tiny big low (by decide : 26234603 ≤ 26268770)
  have n : (d:ℝ)*(8*(2*r)+2*((m:ℝ)^6)⁻¹)+2*r ≤ (d:ℝ)*(20*r) := by
    change ((m:ℝ)^6)⁻¹ ≤ r at g
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d),
      le_mul_of_one_le_left rp dp]
  refine (mul_le_mul_of_nonneg_left n (Nat.cast_nonneg d)).trans ?_
  rw [show (d:ℝ)*((d:ℝ)*(20*r)) = (20*(d:ℝ)^2)*r by ring]
  exact inv_fee big (by decide) (dim_fee big dim (by decide) (by norm_num) (by omega))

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
    (u : NormalWord ((relatives s B)^windowN t 26235270 η) T n X)
    (le : n ≤ heightN t 26233270)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    GoodColumns J K Q (op X) (tower t 26234603)⁻¹ := by
  obtain ⟨μ,w,l⟩ := m.travel z
  obtain ⟨a,b⟩ := normal_fourth_price z.big z.dim
  have d := (pulse_ranks z.big z.high.le m.rank).1
  have i := z.big
  have j : 4 ≤ t^10 := le_trans (by omega : 4 ≤ t) (Nat.le_self_pow (by decide) _)
  intro x f r
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (inv_pos.mpr (tower_pos _ _)).le (by decide : 4 ≠ 0)).mp
  exact (l.fourth z.units d j f r (fun _ _ v => m.normal_average z u le w l h v)
    a (inv_nonneg.mpr (tower_pos _ _).le)).trans b

theorem FieldDesign.normal_both (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 26235270 η) T n X)
    (le : n ≤ heightN t 26233270)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    GoodColumns J K Q (op X) (tower t 26234603)⁻¹ ∧
      GoodColumns J K Q (adjoint (op X)) (tower t 26234603)⁻¹ := by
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
    (u : NormalWord ((relatives s B)^windowN t 26234603 η) T n X)
    (le : n ≤ heightN t 26233270)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    EnergyBound X (tower t 26233270)⁻¹ := by
  have r := (pulse_ranks z.big z.high.le m.rank).1
  have w : 6000001 ≤ t := le_trans (by decide) z.big
  have a := inv_gap z.big (by decide : 26233937 < 26234603)
    ((by norm_num : (16:ℝ) ≤ 80000).trans (tower_big w _ (by decide))) (by omega : 2+1 ≤ t)
  have b := inv_const z.big (by decide : 26233270 < 26234603)
    (by decide) (by norm_num : (32:ℝ) ≤ 80000)
  have e := six_tiny z.big z.large (by decide : 26233937 ≤ 26268770)
  have c : (n:ℝ)*(((p:ℝ)^6)⁻¹*2+2*(tower t 26233937)⁻¹) ≤ (tower t 26233270)⁻¹ := by
    have l : (n:ℝ) ≤ tower t 26233270 := by rw [← height_cast];exact_mod_cast le
    have f : 4*(n:ℝ)*tower t 26233270 ≤ tower t 26233937 := by
      have k : 4 ≤ tower t 26233270 := le_trans (by norm_num) (tower_big w _ (by decide))
      refine le_trans ?_ (tower_raise w (by decide : 26233270 < 26233937) (by omega : 3 ≤ t))
      rw [pow_succ,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul k l (by positivity) (tower_pos _ _).le)
        (tower_pos _ _).le
    have y : 4*(n:ℝ)*(tower t 26233937)⁻¹ ≤ (tower t 26233270)⁻¹ := by
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
      exact f
    linarith only [y,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n)]
  refine u.spread z.units m.field (by omega) (by omega) m.quiet (by positivity)
    (inv_nonneg.mpr (tower_pos _ _).le) (inv_nonneg.mpr (tower_pos _ _).le) a ?_ b c
  intro V v
  exact m.normal_both z (u.back (rel_one z.ne) (relatives_inv s B) v
    (window_add z.big η (by decide) le_rfl (by decide))) le (by rwa [offset_hs])

theorem FieldDesign.normal_upgrade (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η)
    (u : NormalWord ((relatives s B)^windowN t 26234603 η) T n X)
    (le : n ≤ heightN t 26233270)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    ‖offset X‖ ≤ 1/8 := by
  have b := m.normal_spread z u le h
  have a := z.high
  have g : 0 < dR E := by unfold dR;exact_mod_cast (by omega : 0 < finrank ℝ E)
  have j := inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big
    (le_trans (by decide : 6000001 ≤ 120000000) z.big) 26233270 (by decide))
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
    (u : NormalWord ((relatives s B)^windowN t 26234603 η) T n X)
    (le : n ≤ heightN t 26233270)
    (h : ‖vec (offset X)‖^2 ≤ dR E/10^20) :
    ‖offset X‖ ≤ 1/8 ∧
    ∀ k ≤ heightN t 26233937, ∀ Y, NormalWord ((relatives s B)^windowN t 26237270 η) T k Y →
      commError (op X) Y ≤ (tower t 26236603)⁻¹ := by
  have a := m.normal_upgrade z u le h
  have b := window_mono z.big (by decide : 26234603 ≤ 26237270) η
  exact ⟨a,fun _ e _ v => m.normal_commute z
    (u.mono (pow_subset_pow_right (rel_one z.ne) b)) v
    (le.trans (height_le z.big (by decide))) e a⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
