/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import PowerGap.EvaluationWeights
public import PowerGap.PilotPrelude
public import PowerGap.PulseMatrix
public import PowerGap.SuccinctFieldColumn
public import PowerGap.SuccinctJetRoom
public import PowerGap.SuccinctJointCluster
public import PowerGap.SuccinctNearScalar
public import PowerGap.SuccinctRawFit
public import PowerGap.SuccinctWordTest

/-! Polynomial factors absorbed by the lower scale in the commutator argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


theorem tower_up (big : 6000001 ≤ t) (a : ℕ) (v : 2 ≤ a) (h : x ≤ 80000) :
    x ≤ tower t a := h.trans (tower_big big a v)

theorem tower_times (big : 6000001 ≤ t) {a b c : ℕ} (x₀ : x ≤ tower t a)
    (y₀ : y ≤ tower t b) (u : a < c) (v : b < c) (z : 0 ≤ y) :
    x*y ≤ tower t c :=
  (mul_le_mul x₀ y₀ z (tower_pos _ _).le).trans (radix_product big u v)

theorem tower_steps (big : 6000001 ≤ t) {a c : ℕ} (h : x ≤ tower t a)
    (u : a < c) (n : k ≤ t) (z : 0 ≤ x) : x^k ≤ tower t c :=
  (pow_le_pow_left₀ z h _).trans (tower_raise big u n)

theorem pulse_fourth (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    16*(d:ℝ)^2 < (tower t 12)^5 := by
  have a : 32*(d:ℝ)^2 ≤ tower t 12 :=
    tower_times big (tower_up big 3 (by decide) (by norm_num))
      (tower_steps big (strong_dim big dim 3 (by decide)) (by decide : 3 < 4)
        (by omega) (by positivity)) (by decide) (by decide) (by positivity)
  refine lt_of_lt_of_le ?_ (le_self_pow₀ (tower_one t 12) (by decide : 5 ≠ 0))
  linarith only [a,tower_pos t 12]

theorem pulse_large (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ)*(52*((d:ℝ)^2+1)^4+2) < (tower t 12)^2 := by
  have h := strong_dim big dim 3 (by decide)
  have a : (d:ℝ)^2+1 ≤ tower t 5 := by
    have x := tower_steps big h (by decide : 3 < 4) (by omega : 2 ≤ t) (by positivity)
    have y : 2*tower t 4 ≤ tower t 5 := tower_times big (tower_up big 3 (by decide)
      (by norm_num)) le_rfl (by decide) (by decide) (tower_pos _ _).le
    linarith only [x,y,tower_one t 4]
  have c : 52*((d:ℝ)^2+1)^4+2 ≤ tower t 7 := by
    have x := tower_steps big a (by decide : 5 < 6) (by omega : 4 ≤ t) (by positivity)
    have y : 54*tower t 6 ≤ tower t 7 := tower_times big (tower_up big 3 (by decide)
      (by norm_num)) le_rfl (by decide) (by decide) (tower_pos _ _).le
    linarith only [x,y,tower_one t 6]
  refine (tower_times big h c (by decide : 3 < 12) (by decide) (by positivity)).trans_lt ?_
  nlinarith only [tower_big big 12 (by decide)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! There is room at both ends of the interval of displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


theorem tower_margin (big : 6000001 ≤ t) {a b c : ℕ} (x₀ : x ≤ tower t a)
    (u : a < c) (v : b+1 < c) (q : k ≤ t) :
    x * (tower t c)⁻¹ ≤ ((tower t b)⁻¹)^k := by
  rw [← div_eq_mul_inv,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _)
    (pow_pos (tower_pos _ _) _),one_mul]
  exact tower_times big x₀ (tower_raise big (by omega : b < b+1) q) u v
    (pow_nonneg (tower_pos _ _).le _)

theorem pulse_digits (big : 6000001 ≤ t) (a : 2323999 ≤ e) (v : e ≤ 3000001) :
    (4*((digitRank t e * digitBase t e:ℕ):ℝ)^2)^2 * (tower t 479885)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul]
  have u := tower_steps big (digit_count big v) (by omega : (5123000-2*e)+22 < 479875)
    (by omega : 2 ≤ t) (Nat.cast_nonneg _)
  have y := tower_times big (tower_up big 3 (by decide) (by norm_num : (4:ℝ) ≤ 80000)) u
    (by decide : 3 < 479876) (by decide) (sq_nonneg _)
  exact tower_steps big y (by decide) (by omega) (by positivity)

theorem pulse_parameters (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    2*(tower t 480910)⁻¹ ≤ ((tower t 480660)⁻¹)^6 ∧
    8*(d:ℝ)^6*(tower t 480810)⁻¹ ≤ ((tower t 480660)⁻¹)^6 ∧
    (d:ℝ)^8*(tower t 480810)⁻¹ ≤ ((tower t 480660)⁻¹)^3 := by
  have g := strong_dim big dim 3 (by decide)
  have u := tower_times big (tower_up big 3 (by decide) (by norm_num : (8:ℝ) ≤ 80000))
    (tower_steps big g (by decide : 3 < 4) (by omega : 6 ≤ t) (by positivity))
    (by decide : 3 < 5) (by decide) (by positivity)
  exact ⟨tower_margin big (tower_up big 3 (by decide) (by norm_num)) (by decide)
      (by decide) (by omega),tower_margin big u (by decide) (by decide) (by omega),
    tower_margin big (tower_steps big g (by decide : 3 < 4) (by omega) (by positivity))
      (by decide) (by decide) (by omega)⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Select a pair imposing line orthogonality also after applying the second rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {P Q : Submodule ℝ E}

theorem triple_perp (s : ScalarList J K) (R S : Rot E) (P : Submodule ℝ E)
    (d : 12*finrank ℝ P < finrank ℝ E) :
    ∃ p : E, ‖p‖ = 1 ∧ fieldLine J K p ≤ Pᗮ ∧
      fieldLine J K (R p) ≤ Pᗮ ∧ fieldLine J K (S p) ≤ Pᗮ := by
  let F := forbidden J K P
  let G (V : Rot E) := F.map (adjoint (op V)).toLinearMap
  let H := F ⊔ (G R ⊔ G S)
  have r : finrank ℝ F ≤ 4*finrank ℝ P := forbidden_rank _ _ _
  have g (V : Rot E) : finrank ℝ (G V) ≤ finrank ℝ F := finrank_map_le _ _
  have a : finrank ℝ H < finrank ℝ E := by
    have c := add_rank_bound F (G R ⊔ G S)
    have e := add_rank_bound (G R) (G S)
    have m := g R
    have n := g S
    unfold H
    omega
  obtain ⟨p,f,u⟩ := perp_unit a
  have h (V : Rot E) (v : G V ≤ H) : V p ∈ Fᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro y hy
    have i : adjoint (op V) y ∈ G V := ⟨y,hy,rfl⟩
    have l := (mem_orthogonal _ _).mp f _ (v i)
    rw [adjoint_inner_left] at l
    exact l
  exact ⟨p,u,field_free s (orthogonal_le (show F ≤ H from le_sup_left) f),
    field_free s (h R (le_trans le_sup_left le_sup_right)),
    field_free s (h S (le_trans le_sup_right le_sup_right))⟩

theorem pair_perp (s : ScalarList J K) (R S : Rot E) (P : Submodule ℝ E)
    (i : Q ≤ P) (d : 12*(finrank ℝ P + 8) < finrank ℝ E) :
    ∃ p w : E, LinePair J K Q p w ∧ fieldLine J K (R p) ≤ Pᗮ ∧
      fieldLine J K (S w) ≤ Pᗮ ∧ fieldLine J K (S p) ≤ Pᗮ ∧
      fieldLine J K (S w) ≤ (fieldLine J K (S p))ᗮ := by
  obtain ⟨p,u,a,b,c⟩ := triple_perp s R S P (by omega)
  let A := fieldLine J K p
  let B := fieldLine J K (S p)
  let T := P ⊔ (A ⊔ B)
  have h : 12*finrank ℝ T < finrank ℝ E := by
    have j : finrank ℝ A ≤ 4 := line_rank_le _ _ _
    have k : finrank ℝ B ≤ 4 := line_rank_le _ _ _
    have l := add_rank_bound A B
    have m := add_rank_bound P (A ⊔ B)
    unfold T
    omega
  obtain ⟨w,v,e,_,f⟩ := triple_perp s R S T h
  have j := orthogonal_le (show P ≤ T from le_sup_left)
  have k := orthogonal_le (show A ≤ T from le_trans le_sup_left le_sup_right)
  have l := orthogonal_le (show B ≤ T from le_trans le_sup_right le_sup_right)
  exact ⟨p,w,⟨u,v,a.trans (orthogonal_le i),e.trans (j.trans (orthogonal_le i)),
    perp_symmetry (e.trans k)⟩,b,f.trans j,c,f.trans l⟩

def lineGuard (Q L : Submodule ℝ E) (M : E →L[ℝ] E) :=
  (Q ⊔ L) ⊔ (L.map M.toLinearMap ⊔ L.map (adjoint M).toLinearMap)

theorem guard_rank (Q L : Submodule ℝ E) (M : E →L[ℝ] E) :
    finrank ℝ (lineGuard Q L M) ≤ finrank ℝ Q + 3*finrank ℝ L := by
  refine (add_rank_bound _ _).trans ?_
  refine (Nat.add_le_add (add_rank_bound _ _) (add_rank_bound _ _)).trans ?_
  refine (Nat.add_le_add le_rfl
    (Nat.add_le_add (finrank_map_le _ _) (finrank_map_le _ _))).trans ?_
  omega

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A lower bound on a mixed entry obtained by two independent rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open TensorProduct

variable {a c : E} {h : ℝ} {μ : Law E}

theorem drawn_gram (μ : Law E) (a : E) :
    ‖a‖^4 ≤ (finrank ℝ E:ℝ)*twoDraw μ
      (fun R S => ⟪R.symm a,S.symm a⟫^2) := by
  let v (R : Rot E) := R.symm a ⊗ₜ[ℝ] R.symm a
  let T := μ.mean v
  let O := vec (1 : E →L[ℝ] E)
  have d : ⟪T,O⟫ = ‖a‖^2 := by
    rw [show T = μ.mean v from rfl, Law.mean_inner]
    have e (R : Rot E) : ⟪v R,O⟫ = ‖a‖^2 := by
      refine (real_inner_comm O (v R)).trans ?_
      unfold v O
      rw [← mat_inner,mat_vec,one_apply_eq_self,
        real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map]
    simp_rw [e]
    exact μ.mean_const _
  have g : ‖T‖^2 = twoDraw μ (fun R S => ⟪R.symm a,S.symm a⟫^2) := by
    rw [← real_inner_self_eq_norm_sq]
    unfold T twoDraw
    rw [Law.mean_inner]
    have e (R : Rot E) : ⟪v R,μ.mean v⟫ =
        μ.mean (fun S => ⟪R.symm a,S.symm a⟫^2) := by
      refine (real_inner_comm (μ.mean v) (v R)).trans ?_
      rw [Law.mean_inner]
      unfold v
      simp only [inner_tmul,real_inner_comm _ (R.symm a),sq]
    simp_rw [e]
  have w := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) T O) 2
  rw [Real.norm_eq_abs,sq_abs,d,mul_pow _ _ 2,g,show ‖O‖^2 = (finrank ℝ E:ℝ) from vec_id_sq,mul_comm] at w
  rwa [← pow_mul] at w

omit [FiniteDimensional ℝ E] in
theorem two_draw_le (μ : Law E) {f g : Rot E → Rot E → ℝ}
    (h : ∀ R ∈ μ.atoms, ∀ S ∈ μ.atoms, f R.2 S.2 ≤ g R.2 S.2) :
    twoDraw μ f ≤ twoDraw μ g := by
  simp only [twoDraw,Law.mean,smul_eq_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h i hi j hj) (μ.pos j hj)) (μ.pos i hi)

theorem gram_cross (μ : Law E) (na : ‖a‖ ≤ h) (cl : ‖a+c‖ ≤ h^2) :
    ‖a‖^4 ≤ (finrank ℝ E:ℝ)*(2*twoDraw μ (fun R S => ⟪R.symm a,S.symm c⟫^2)+2*h^6) := by
  have hp := (norm_nonneg a).trans na
  refine (drawn_gram μ a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let f (R S : Rot E) := 2*⟪R.symm a,S.symm c⟫^2+2*h^6
  have b (R S : Rot E) : ⟪R.symm a,S.symm a⟫^2 ≤ f R S := by
    have t := norm_inner_le_norm (𝕜 := ℝ) (R.symm a) (S.symm (a+c))
    rw [Real.norm_eq_abs, R.symm.norm_map, S.symm.norm_map] at t
    have u := t.trans (mul_le_mul na cl (by positivity) hp)
    rw [map_add,inner_add_right] at u
    have j := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at j
    unfold f
    nlinarith only [j,sq_nonneg (⟪R.symm a,S.symm a⟫+2*⟪R.symm a,S.symm c⟫)]
  refine (two_draw_le (g := f) μ (fun R _ S _ => b R.2 S.2)).trans_eq ?_
  have l (Z : Rot E → ℝ) :
      μ.mean (fun X => 2*Z X+2*h^6) = 2*μ.mean Z + 2*h^6 := by
    rw [Law.mean_add,Law.mean_const]
    simp only [Law.mean,smul_eq_mul,mul_sum,mul_left_comm (2:ℝ)]
  unfold f twoDraw
  simp_rw [l]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Transport a degree-four test separately in its two independent rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

variable {Q : Submodule ℝ E} {μ : Law E} {t m : ℕ} {C : ℝ}

theorem back_chain (U V : Rot E) (M : E →L[ℝ] E) :
    back (U*V) M = back V (back U M) := by
  simp only [back,reverse_adj]
  simp only [mul_inv_rev,map_mul,mul_assoc]

theorem test_back (a : ‖A‖ ≤ 1) :
    MatrixTest 2 ((dR E)^2) (fun U => back U A) := by
  have t := ((test_op.adj.mul (MatrixTest.fixed a)).mul test_op)
  exact t.weaken (by decide) (by ring_nf; exact le_rfl)

theorem test_delta {F G : Rot E → E →L[ℝ] E} {C D : ℝ}
    {m n : ℕ} (f : MatrixTest m C F) (g : MatrixTest n D G)
    (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) :
    PolyTest ((m+n)+(m+n)) (4*(dR E * (C*D))^2)
      (fun R => ⟪lieDelta (F R) (G R) x,z⟫^2) := by
  have d := (f.mul g x z p q).sub ((g.mul f x z p q).weaken (le_of_eq (Nat.add_comm n m))
    (show dR E * (D*C) ≤ dR E * (C*D) by rw [mul_comm D C]))
  simp only [lieDelta,sub_apply,inner_sub_left,sq]
  exact (d.mul d).weaken le_rfl (by ring_nf; exact le_rfl)

theorem test_bracket_first (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) (S : Rot E) :
    PolyTest 4 (4*(dR E)^6) (fun R => (bracketEntry A B x z R S)^2) :=
  (test_delta (test_back a) (MatrixTest.fixed ((back_bound B S).trans b)) p q).weaken
    (by decide) (by ring_nf; exact le_rfl)

theorem test_bracket_second (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1)
    (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) (R : Rot E) :
    PolyTest 4 (4*(dR E)^6) (fun S => (bracketEntry A B x z R S)^2) :=
  (test_delta (MatrixTest.fixed ((back_bound A R).trans a)) (test_back b) p q).weaken
    (by decide) (by ring_nf; exact le_rfl)

omit [FiniteDimensional ℝ E] in
theorem draws_comm (μ : Law E) (f : Rot E → Rot E → ℝ) :
    twoDraw μ f = twoDraw μ (fun R S => f S R) := by
  simp only [twoDraw,Law.mean,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [FiniteDimensional ℝ E] in
theorem shift_second (l : MomentLaw μ t Q J K) (u : Admissible Q J K U)
    (o : m ≤ momentOrder t (finrank ℝ E)) (f : Rot E → Rot E → ℝ)
    (poly : ∀ R, PolyTest m C (f R)) :
    twoDraw μ (fun R S => f R (U*S)) ≤ twoDraw μ f + C*(tower t 480810)⁻¹ := by
  have p (R : Rot E) : μ.mean (fun S => f R (U*S)) ≤ μ.mean (f R) + C*(tower t 480810)⁻¹ :=
    sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (l.poly u o (poly R)))
  unfold twoDraw
  refine le_trans ?_ ((μ.mean_add _ (fun _ => C*(tower t 480810)⁻¹)).trans
    (congrArg (_ + ·) (μ.mean_const _))).le
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (p _) (μ.pos i hi)

theorem shift_bracket (l : MomentLaw μ t Q J K) (u : Admissible Q J K U)
    (v : Admissible Q J K V) (o : 4 ≤ momentOrder t (finrank ℝ E))
    (a : ‖M‖ ≤ 1) (p : ‖x‖ ≤ 1) (q : ‖z‖ ≤ 1) :
    twoDraw μ (fun R S => (bracketEntry (back U M) (back V M) x z R S)^2) ≤
      twoDraw μ (fun R S => (bracketEntry M M x z R S)^2) + 8*(dR E)^6*(tower t 480810)⁻¹ := by
  let f (R S : Rot E) := (bracketEntry M M x z R S)^2
  have i := shift_second l v o (fun R S => f (U*R) S)
    (fun R => test_bracket_second a a p q (U*R))
  have j := shift_second l u o (fun S R => f R S) (test_bracket_first a a p q)
  have k : twoDraw μ (fun R S => f (U*R) (V*S)) ≤
      twoDraw μ f + 8*(dR E)^6*(tower t 480810)⁻¹ := by
    refine i.trans ?_
    rw [draws_comm, draws_comm μ f]
    linarith only [j]
  simpa only [f,bracketEntry,back_chain] using k

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The difference of two conjugates isolates the part of a column outside one field line. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {P Q L : Submodule ℝ E} {y w : E}

def reflectGap (L : Submodule ℝ E) (M : E →L[ℝ] E) := M - back (negateOn L) M

theorem back_at (V : Rot E) (M : E →L[ℝ] E) (x : E) :
    back V M x = V⁻¹ (M (V x)) := by
  rw [back,reverse_adj]
  rfl

theorem adj_back (V : Rot E) (M : E →L[ℝ] E) :
    adjoint (back V M) = back V (adjoint M) := by
  rw [back,transpose_mul,transpose_mul,adjoint_adjoint,back,mul_assoc]

theorem adj_reflect (L : Submodule ℝ E) (M : E →L[ℝ] E) :
    adjoint (reflectGap L M) = reflectGap L (adjoint M) := by
  rw [reflectGap,map_sub,adj_back]
  rfl

theorem reflect_at (v : x ∈ L) (M : E →L[ℝ] E) :
    reflectGap L M x = (2:ℝ) • Lᗮ.starProjection (M x) := by
  rw [reflectGap,sub_apply,back_at,negateOn_inv,negateOn_flip v,
    map_neg,map_neg,sub_neg_eq_add,negateOn,reflection_apply,two_smul,two_smul]
  abel

theorem reflect_zero (v : y ∈ Lᗮ) (h : M y ∈ Lᗮ) : reflectGap L M y = 0 := by
  rw [reflectGap,sub_apply,back_at,negateOn_inv,negateOn_fix v,negateOn_fix h,sub_self]

theorem guard_orthogonal (a : x ∈ L) (b : P ≤ (lineGuard Q L M)ᗮ) :
    P ≤ Qᗮ ∧ P ≤ Lᗮ ∧ M x ∈ Pᗮ ∧ adjoint M x ∈ Pᗮ ∧
    ∀ y ∈ P, M y ∈ Lᗮ := by
  have c := perp_symmetry b
  have j : L.map M.toLinearMap ≤ Pᗮ := (le_trans le_sup_left le_sup_right).trans c
  have k : L.map (adjoint M).toLinearMap ≤ Pᗮ := (le_trans le_sup_right le_sup_right).trans c
  refine ⟨b.trans (orthogonal_le (le_trans le_sup_left le_sup_left)),
    b.trans (orthogonal_le (le_trans le_sup_right le_sup_left)),
    j ⟨x,a,rfl⟩,k ⟨x,a,rfl⟩,?_⟩
  intro y hy
  apply (mem_orthogonal _ _).mpr
  intro z hz
  rw [← adjoint_inner_left]
  exact (mem_orthogonal' _ _).mp (k ⟨z,hz,rfl⟩) y hy

theorem projected_guard (a : P ≤ Lᗮ) (b : z ∈ Pᗮ) :
    Lᗮ.starProjection z ∈ Pᗮ := by
  rw [starProjection_orthogonal_val]
  exact sub_mem b (perp_symmetry a (L.starProjection_apply_mem _))

def lineSwap (J K : E →L[ℝ] E) (y x : E) := negateOn (fieldLine J K (y-x))

theorem swap_reflect (s : ScalarList J K) (e : ‖y‖ = ‖x‖)
    (p : fieldLine J K y ≤ (fieldLine J K x)ᗮ)
    (b : M x ∈ (fieldLine J K y)ᗮ) :
    back (lineSwap J K y x) (reflectGap (fieldLine J K x) M) y =
      (2:ℝ) • (fieldLine J K x)ᗮ.starProjection (M x) := by
  have c := projected_guard p b
  have d := (fieldLine J K x)ᗮ.starProjection_apply_mem (M x)
  have f := perp_symmetry (field_sub (perp_symmetry (field_orthogonal s c))
    (perp_symmetry (field_orthogonal s d)))
  rw [lineSwap,back_at,negateOn_inv,field_swap s e p,
    reflect_at (fieldLine_self _ _ _),map_smul,negateOn_fix (f (fieldLine_self _ _ _))]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A mixed correlation is a commutator entry for two reflected differences. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {Q L : Submodule ℝ E} {p w a c : E}

def offLine (J K M : E →L[ℝ] E) (x : E) :=
  (fieldLine J K x)ᗮ.starProjection (M x)

theorem bracket_at {p w : E}
    (b : B p = 0) (i : A p = (2:ℝ) • a) (j : adjoint B w = (2:ℝ) • c) :
    ⟪lieDelta A B p,w⟫ = -(4:ℝ) * ⟪a,c⟫ := by
  rw [lieDelta,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    b,map_zero,zero_sub,inner_neg_left,← adjoint_inner_right,i,j,
    real_inner_smul_right,real_inner_smul_left]
  ring

theorem swap_vanish (m : fieldLine J K x ≤ (fieldLine J K p)ᗮ)
    (a : fieldLine J K w ≤ (fieldLine J K p)ᗮ) (b : M p ∈ (fieldLine J K x)ᗮ) :
    back (lineSwap J K w x) (reflectGap (fieldLine J K x) M) p = 0 := by
  have i := perp_symmetry (field_sub a m) (fieldLine_self _ _ _)
  rw [back_at,lineSwap,negateOn_fix i,
    reflect_zero (perp_symmetry m (fieldLine_self _ _ _)) b,map_zero]

theorem bracket_mixed (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1) (M : E →L[ℝ] E) (R S : Rot E)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) :
    ∃ p w : E, ∃ g k : Rot E, LinePair J K Q p w ∧
      Admissible Q J K g ∧ Admissible Q J K k ∧
      bracketEntry (back g (reflectGap (fieldLine J K x) M))
        (back k (reflectGap (fieldLine J K x) M)) p w R S =
        -(4:ℝ) * ⟪R.symm (offLine J K M x),S.symm (offLine J K (adjoint M) x)⟫ := by
  let L := fieldLine J K x
  have h : 12*(finrank ℝ (lineGuard Q L M)+8) < finrank ℝ E := by
    have i := guard_rank Q L M
    have l : finrank ℝ L ≤ 4 := line_rank_le _ _ _
    omega
  obtain ⟨p,w,e,u,v,y,z⟩ := pair_perp s R S (lineGuard Q L M)
    (show Q ≤ _ from le_trans le_sup_left le_sup_left) h
  have m := fieldLine_self J K x
  obtain ⟨u₁,u₂,u₃,_,_⟩ := guard_orthogonal m u
  obtain ⟨v₁,v₂,_,v₄,_⟩ := guard_orthogonal m v
  obtain ⟨_,y₂,_,_,y₅⟩ := guard_orthogonal m y
  refine ⟨p,w,lineSwap J K (R p) x,lineSwap J K (S w) x,e,field_sign s (field_sub u₁ f),
    field_sign s (field_sub v₁ f),?_⟩
  unfold bracketEntry
  apply bracket_at
  · rw [back_at,swap_vanish (perp_symmetry y₂) z (y₅ _ (fieldLine_self _ _ _)),map_zero]
  · rw [back_at,swap_reflect s (by rw [R.norm_map,e.left,n]) u₂ u₃,map_smul]
    rfl
  · rw [adj_back,adj_back,adj_reflect,back_at,
      swap_reflect s (by rw [S.norm_map,e.right,n]) v₂ v₄,map_smul]
    rfl

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! One of the four ordinary entries controls the mixed correlation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

variable {Q : Submodule ℝ E} {p w : E}

theorem bracket_rectangle (A B C D : E →L[ℝ] E) (p w : E) (R S : Rot E) :
    bracketEntry (A-B) (C-D) p w R S = bracketEntry A C p w R S -
      bracketEntry B C p w R S - (bracketEntry A D p w R S - bracketEntry B D p w R S) := by
  simp only [bracketEntry,lieDelta,back_sub,mul_sub,sub_mul,sub_apply,inner_sub_left]
  ring

theorem four_entries {a b c d y : ℝ} (h : a-b-(c-d) = -4*y) :
    y^2 ≤ a^2 ∨ y^2 ≤ b^2 ∨ y^2 ≤ c^2 ∨ y^2 ≤ d^2 := by
  by_contra! w
  obtain ⟨e,f,g,k⟩ := w
  have u := congrArg (· * y) h
  nlinarith only [e,f,g,k,u,sq_nonneg (a+y),sq_nonneg (b-y),sq_nonneg (c-y),sq_nonneg (d+y)]

theorem mixed_witness (s : ScalarList J K) (f : fieldLine J K x ≤ Qᗮ)
    (n : ‖x‖ = 1) (M : E →L[ℝ] E) (R S : Rot E)
    (d : 12*(finrank ℝ Q + 20) < finrank ℝ E) :
    ∃ p w : E, ∃ g k : Rot E, LinePair J K Q p w ∧
      Admissible Q J K g ∧ Admissible Q J K k ∧
      ⟪R.symm (offLine J K M x),S.symm (offLine J K (adjoint M) x)⟫^2 ≤
        (bracketEntry (back g M) (back k M) p w R S)^2 := by
  obtain ⟨p,w,g,k,e,u,v,i⟩ := bracket_mixed s f n M R S d
  rw [reflectGap,back_sub,back_sub,← back_chain,← back_chain,bracket_rectangle] at i
  have a := field_sign s f
  rcases four_entries i with j|j|j|j
  · exact ⟨p,w,g,k,e,u,v,j⟩
  · exact ⟨p,w,_,_,e,a.product u,v,j⟩
  · exact ⟨p,w,_,_,e,u,a.product v,j⟩
  · exact ⟨p,w,_,_,e,a.product u,a.product v,j⟩

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Dimension accounting for products of spaces of scalar functions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Finset I}

variable {V W : Submodule ℝ (I → ℝ)} {m n : ℕ}

def HasList (V : Submodule ℝ (I → ℝ)) (m : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (u : A → I → ℝ),
    V = Submodule.span ℝ (Set.range u) ∧ Fintype.card A ≤ m

theorem HasList.bound (l : HasList V n) : finrank ℝ V ≤ n := by
  obtain ⟨A,_,u,rfl,h⟩ := l
  exact (finrank_range_le_card u).trans h

theorem HasList.mul (v : HasList V m) (w : HasList W n) :
    HasList (V*W) (m*n) := by
  obtain ⟨A,_,u,rfl,h⟩ := v
  obtain ⟨B,_,t,rfl,k⟩ := w
  refine ⟨A × B, inferInstance, fun x => u x.1 * t x.2, ?_, by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul h k⟩
  rw [Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩

theorem HasList.pow (v : HasList V m) (k : ℕ) :
    HasList (V^k) (m^k) := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,?_,by simp⟩
    rw [pow_zero,Submodule.one_eq_span]
    simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul v

theorem list_of_finrank [Fintype I] (V : Submodule ℝ (I → ℝ)) :
    HasList V (finrank ℝ V) := by
  let b := finBasis ℝ V
  refine ⟨Fin (finrank ℝ V),inferInstance,fun i => (b i).val,?_,by simp⟩
  have q := congrArg (Submodule.map V.subtype) b.span_eq
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,
    ← Set.range_comp] at q
  exact q.symm

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A determinant of size k multiplies the degree budget by k. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I A R : Type} [CommRing R] [Algebra ℝ R]
  {W : Submodule ℝ R}

theorem row_prod {s : Finset A} {f : A → R} (h : ∀ i ∈ s, f i ∈ W) :
    ∏ i ∈ s, f i ∈ W ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty,pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,pow_succ']
    exact Submodule.mul_mem_mul (h _ (mem_insert_self _ _))
      (ih (fun i hi => h _ (mem_insert_of_mem hi)))

variable [Fintype A]

theorem row_det [DecidableEq A] (M : Matrix A A R) (h : ∀ i j, M i j ∈ W) :
    M.det ∈ W ^ Fintype.card A := by
  rw [Matrix.det_apply]
  apply Submodule.sum_mem
  intro σ _
  have u : ∏ i, M (σ i) i ∈ W ^ Fintype.card A := by
    rw [← card_univ]
    exact row_prod fun i _ => h _ _
  exact (W^Fintype.card A).toAddSubgroup.zsmul_mem u (Equiv.Perm.sign σ : ℤ)

omit [Algebra ℝ R] in
theorem eval_det [DecidableEq A] (M : Matrix A A (I → R)) (i : I) :
    M.det i = (Matrix.of fun j k => M j k i).det := by
  exact (RingHom.map_det (Pi.evalRingHom _ i) M)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Entrywise polynomial constraints lifted to moving orthonormal eigenbases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

variable {b : OrthonormalBasis A ℝ E}

def specOp (b : OrthonormalBasis A ℝ E) (z : A → ℝ) : E →L[ℝ] E :=
  ∑ i, z i • InnerProductSpace.rankOne ℝ (b i) (b i)

theorem specOp_apply (z : A → ℝ) (i : A) :
    specOp b z (b i) = z i • b i := by
  simp [specOp,_root_.sum_apply,smul_apply,rankOne_apply,
    orthonormal_iff_ite.mp b.orthonormal,ite_smul]

theorem specOp_ext {T : E →L[ℝ] E} {z : A → ℝ}
    (h : ∀ i, T (b i) = z i • b i) : specOp b z = T := by
  apply ContinuousLinearMap.coe_injective
  exact b.toBasis.ext fun i => (specOp_apply z i).trans (h i).symm

theorem specOp_mul (z w : A → ℝ) :
    specOp b (z*w) = specOp b z * specOp b w := by
  apply specOp_ext
  intro i
  change specOp b z (specOp b w (b i)) = _
  rw [specOp_apply,map_smul,specOp_apply,smul_smul,mul_comm]
  rfl

theorem specOp_one : specOp b 1 = 1 := by
  apply specOp_ext
  intro i
  simp

def liftRows (b : I → OrthonormalBasis A ℝ E) (W : Submodule ℝ (I → ℝ)) :
    Submodule ℝ (I → A → ℝ) where
  carrier := {z | ∀ x y : E, (fun i => ⟪specOp (b i) (z i) x,y⟫) ∈ W}
  add_mem' := by
    intro z w hz hw x y
    have e (i : I) : specOp (b i) ((z+w) i) = specOp (b i) (z i)+specOp (b i) (w i) := by
      apply specOp_ext
      intro j
      simp only [add_apply,specOp_apply,← add_smul,Pi.add_apply]
    simp_rw [e,add_apply,inner_add_left]
    exact W.add_mem (hz x y) (hw x y)
  zero_mem' := by
    intro x y
    simp [specOp]
    exact W.zero_mem
  smul_mem' := by
    intro r z hz x y
    have e (i : I) : specOp (b i) ((r • z) i) = r • specOp (b i) (z i) := by
      apply specOp_ext
      intro j
      simp only [smul_apply,specOp_apply,smul_smul,Pi.smul_apply,smul_eq_mul]
    simp_rw [e,smul_apply,real_inner_smul_left]
    exact W.smul_mem r (hz x y)

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Products and powers of spaces in moving coordinates, charged in the fixed coordinates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

variable (b : I → OrthonormalBasis A ℝ E) {V : Submodule ℝ (I → ℝ)}

theorem liftRows_mono (h : V ≤ W) : liftRows b V ≤ liftRows b W :=
  fun _ u x y => h (u x y)

theorem liftRows_one (h : (1 : I → ℝ) ∈ W) :
    (1 : I → A → ℝ) ∈ liftRows b W := by
  intro x y
  simp only [Pi.one_apply,specOp_one]
  convert W.smul_mem ⟪x,y⟫ h using 1
  ext
  simp

theorem liftRows_scalar {a : I → ℝ} (h : a ∈ W) :
    (fun i _ => a i) ∈ liftRows b W := by
  intro x y
  have e (i : I) : specOp (b i) (fun _ => a i) = a i • (1 : E →L[ℝ] E) := by
    apply specOp_ext
    simp
  simp_rw [e,smul_apply,real_inner_smul_left]
  convert W.smul_mem ⟪x,y⟫ h using 1
  ext
  simp [mul_comm]

variable [FiniteDimensional ℝ E]

theorem liftRows_mul : liftRows b V * liftRows b W ≤ liftRows b (V*W) := by
  refine Submodule.mul_le.mpr ?_
  intro z hz w hw x y
  let c := stdOrthonormalBasis ℝ E
  have e (i : I) :
      ⟪specOp (b i) ((z*w) i) x,y⟫ =
        ∑ j, ⟪specOp (b i) (z i) (c j),y⟫ * ⟪specOp (b i) (w i) x,c j⟫ := by
    rw [Pi.mul_apply,specOp_mul]
    change ⟪specOp (b i) (z i) (specOp (b i) (w i) x),y⟫ = _
    conv_lhs => rw [← c.sum_repr' (specOp (b i) (w i) x)]
    rw [map_sum,sum_inner]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,real_inner_smul_left,real_inner_comm (c j),mul_comm]
  simp_rw [e]
  let u (j : Fin (finrank ℝ E)) (i : I) := ⟪specOp (b i) (z i) (c j),y⟫
  let v (j : Fin (finrank ℝ E)) (i : I) := ⟪specOp (b i) (w i) x,c j⟫
  have h : ∑ j, u j * v j ∈ V*W :=
    Submodule.sum_mem _ fun j _ => Submodule.mul_mem_mul (hz (c j) y) (hw x (c j))
  convert h using 1
  ext
  simp [Finset.sum_apply,u,v]

theorem liftRows_pow (n : ℕ) : liftRows b W ^ n ≤ liftRows b (W^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Submodule.one_le]
    exact liftRows_one b (Submodule.one_le.mp le_rfl)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine le_trans ?_ (liftRows_mul b)
    exact Submodule.mul_le.mpr fun _ f _ g => Submodule.mul_mem_mul (ih f) g

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! In a fixed basis the elementary symmetric function of the eigenvalues is a sum of principal minors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical

variable {E I A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype A] [DecidableEq A] {W : Submodule ℝ (I → ℝ)} {m n : ℕ}

variable (b c : OrthonormalBasis A ℝ E) (z : A → ℝ)

def specMatrix : Matrix A A ℝ :=
  Matrix.of fun j k => ⟪specOp b z (c k),c j⟫

theorem specMatrix_toMatrix : specMatrix b c z =
    LinearMap.toMatrix c.toBasis c.toBasis (specOp b z).toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix_apply,c.coe_toBasis_repr_apply,c.repr_apply_apply,
    c.coe_toBasis,coe_coe,real_inner_comm]
  rfl

theorem specMatrix_diagonal : specMatrix b b z = Matrix.diagonal z := by
  ext i j
  rw [specMatrix,Matrix.of_apply,specOp_apply,real_inner_smul_left,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases e : i = j
  · subst j
    simp
  · simp [e,Ne.symm e]

theorem specMatrix_det : (specMatrix b c z).det = ∏ j, z j := by
  calc
    _ = (specMatrix b b z).det := by
      rw [specMatrix_toMatrix,specMatrix_toMatrix,LinearMap.det_toMatrix,LinearMap.det_toMatrix]
    _ = _ := by rw [specMatrix_diagonal,Matrix.det_diagonal]

def minorSum (M : Matrix A A ℝ) (h : ℕ) : ℝ :=
  ∑ s ∈ (univ : Finset A).powersetCard h, (M.submatrix (Subtype.val : s → A)
    (Subtype.val : s → A)).det

def elemSum (z : A → ℝ) (h : ℕ) : ℝ :=
  ∑ s ∈ (univ : Finset A).powersetCard h, ∏ i ∈ s, z i

theorem specMatrix_minor [FiniteDimensional ℝ E] {h : ℕ} (lim : h ≤ Fintype.card A) :
    minorSum (specMatrix b c z) h = elemSum z h := by
  have e : (specMatrix b c z).charpoly = (specMatrix b b z).charpoly := by
    rw [specMatrix_toMatrix,specMatrix_toMatrix,LinearMap.charpoly_toMatrix,
      LinearMap.charpoly_toMatrix]
  have p := congrArg (fun f : Polynomial ℝ => f.coeff (Fintype.card A - h)) e
  rw [Matrix.charpoly_coeff_eq_sum_minors _ h lim,
    Matrix.charpoly_coeff_eq_sum_minors _ h lim] at p
  have y : minorSum (specMatrix b c z) h = minorSum (specMatrix b b z) h :=
    mul_left_cancel₀ (by simp : (-1:ℝ)^h ≠ 0) p
  rw [y,specMatrix_diagonal,minorSum,elemSum]
  refine sum_congr rfl fun s _ => ?_
  have u : (Matrix.diagonal z).submatrix (Subtype.val : s → A)
       (Subtype.val : s → A) = Matrix.diagonal (fun i : s => z i) := by
    ext i j
    simp [Matrix.diagonal_apply]
  rw [u,Matrix.det_diagonal]
  exact Finset.prod_attach s z

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
