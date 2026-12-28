/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhBallEnd

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Maximum finite packings in a bounded image, including for infinite index sets. -/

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

variable {G₁ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {P₁ : I → Prop} {u₁ : I → G₁} {l₁ : ℕ} {F₁ : Finset I}

structure MaximumNet (P : I → Prop) (f : I → G₁) (ρ : ℝ) (s : Finset I) : Prop where
  good : ∀ i ∈ s, P i
  apart : Rotations.Apart s (fun i j => ‖f i-f j‖) ρ
  maximum : ∀ v : Finset I, (∀ i ∈ v, P i) →
    Rotations.Apart v (fun i j => ‖f i-f j‖) ρ → v.card ≤ s.card

theorem maximum_net (P : I → Prop) (f : I → G₁) (hp : ∃ i, P i)
    (unit : ∀ i, P i → ‖f i‖ ≤ 1) (rp : 0 < ρ) :
    ∃ s : Finset I, s.Nonempty ∧ MaximumNet P f ρ s := by
  classical
  obtain ⟨l,h⟩ := pow_unbounded_of_one_lt ((1+ρ/2)/(ρ/2)) (by norm_num : (1:ℝ)<2)
  have m := (div_lt_iff₀ (by positivity : 0 < ρ/2)).mp h
  let N := 2^(l*finrank ℝ G₁)
  let ok (s : Finset I) := (∀ i ∈ s, P i) ∧ Rotations.Apart s (fun i j => ‖f i-f j‖) ρ
  have bound (s : Finset I) (v : ok s) : s.card ≤ N :=
    ball_count s f (by positivity) m.le (fun i hi => unit _ (v.1 _ hi)) fun i hi j hj ne =>
      le_trans (by linarith : ρ/2+ρ/2 ≤ ρ) (v.2 i hi j hj ne).le
  let C := (range (N+1)).filter fun n => ∃ s : Finset I, ok s ∧ s.card = n
  have keep (s : Finset I) (v : ok s) : s.card ∈ C :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound s v)),s,v,rfl⟩
  obtain ⟨i,u⟩ := hp
  have e : ({i} : Finset I).card ∈ C := keep _ (by simp [ok,Rotations.Apart,u])
  obtain ⟨n,g,b⟩ := exists_max_image C id ⟨_,e⟩
  obtain ⟨s,v,rfl⟩ := (mem_filter.mp g).2
  refine ⟨s,card_pos.mp ((by simp : 0 < ({i} : Finset I).card).trans_le (b _ e)),
    v.1,v.2,?_⟩
  exact fun t r a => b _ (keep t ⟨r,a⟩)

end

/-! Finite comparison under every isometry preserving the admissible set. -/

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

variable {G₁ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {P₁ : I → Prop} {u₁ : I → G₁} {l₁ : ℕ} {F₁ : Finset I}

omit [FiniteDimensional ℝ G₁] [NormedSpace ℝ G₁]

theorem MaximumNet.cover (g : MaximumNet P₁ u₁ ρ F₁) (rp : 0 ≤ ρ)
    (i : I) (p : P₁ i) : ∃ j ∈ F₁, ‖u₁ i-u₁ j‖ ≤ ρ := by
  classical
  by_contra! a
  have d : i ∉ F₁ := fun v => (a _ v).not_ge (by simpa using rp)
  have v : ∀ j ∈ insert i F₁, P₁ j := by
    intro j h
    rcases mem_insert.mp h with rfl|l
    · exact p
    exact g.good j l
  have r : Rotations.Apart (insert i F₁) (fun x y => ‖u₁ x-u₁ y‖) ρ := by
    intro j h k w ne
    rcases mem_insert.mp h with rfl|l <;> rcases mem_insert.mp w with eq|m
    · exact (ne eq.symm).elim
    · exact a _ m
    · rw [eq]; exact (a _ l).trans_eq (norm_sub_rev _ _)
    exact g.apart _ l _ m ne
  have t := g.maximum _ v r
  rw [card_insert_of_notMem d] at t
  omega

theorem MaximumNet.shift (g : MaximumNet P₁ u₁ ρ F₁) (rp : 0 ≤ ρ)
    (T : I → I) (inj : Function.Injective T) (mem : ∀ i, P₁ i → P₁ (T i))
    (iso : ∀ i j, ‖u₁ (T i)-u₁ (T j)‖ = ‖u₁ i-u₁ j‖)
    {f h : I → ℝ} (fp : ∀ i, 0 ≤ f i) (hp : ∀ i, 0 ≤ h i)
    (w : ∀ i j, ‖u₁ (T i)-u₁ j‖ ≤ ρ → f i ≤ h j) :
    ∑ i ∈ F₁, f i ≤ ∑ i ∈ F₁, h i := by
  classical
  have m : ∀ i ∈ F₁ ∪ F₁.image T, P₁ i := by
    intro i v
    rcases mem_union.mp v with b|c
    · exact g.good i b
    obtain ⟨j,q,rfl⟩ := mem_image.mp c
    exact mem j (g.good _ q)
  have c : Optimal F₁ (F₁ ∪ F₁.image T) (fun i j => ‖u₁ i-u₁ j‖) ρ (fun _ => 1) := by
    refine ⟨subset_union_left,g.apart,?_⟩
    intro v e a
    simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_le] using
      (Nat.cast_le (α:=ℝ)).mpr (g.maximum v (fun i hi => m _ (e hi)) a)
  simpa only [one_mul] using c.test (Finset.Subset.refl F₁) (fun _ _ => norm_sub_rev _ _)
    (fun i => by simpa using rp) (fun _ _ => zero_le_one) T inj
    (fun i hi => mem_union_right _ (mem_image_of_mem T hi)) iso
    (F:=f) (G:=h) (fun i _ => fp i) (fun i _ => hp i) (fun i _ j _ => w i j)

end

/-! Two field reflections send any vector on the good space to any vector of equal length. -/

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

theorem good_transitive (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (g : x ∈ Qᗮ) (h : y ∈ Qᗮ) (eq : ‖x‖ = ‖y‖) :
    ∃ U, Admissible Q J K U ∧ U x = y := by
  let P := fieldLine J K x ⊔ fieldLine J K y
  have t : finrank ℝ P ≤ 4+4 :=
    (add_rank_bound _ _).trans (Nat.add_le_add (line_rank_le _ _ _) (line_rank_le _ _ _))
  have b := add_rank_bound Q P
  obtain ⟨u,d,e⟩ := perp_unit (P:=Q ⊔ P) (by omega)
  let z := ‖x‖ • u
  have k : z ∈ Qᗮ := Qᗮ.smul_mem _ (orthogonal_le (show Q ≤ Q ⊔ P from le_sup_left) d)
  have w : z ∈ Pᗮ := Pᗮ.smul_mem _ (orthogonal_le (show P ≤ Q ⊔ P from le_sup_right) d)
  have n : ‖z‖ = ‖x‖ := by rw [show z = _ from rfl,norm_smul,e,mul_one,Real.norm_of_nonneg
    (norm_nonneg _)]
  have i := field_orthogonal s (orthogonal_le (show fieldLine J K x ≤ P from le_sup_left) w)
  have j := field_orthogonal s (orthogonal_le (show fieldLine J K y ≤ P from le_sup_right) w)
  have r (v : E) (q : v ∈ Qᗮ) : fieldLine J K v ≤ Qᗮ :=
    field_free s (by rwa [f])
  refine ⟨_,(field_sign s (field_sub (r _ k) (r _ h))).product
    (field_sign s (field_sub (r _ g) (r _ k))),?_⟩
  change negateOn _ (negateOn _ x) = y
  rw [field_swap s n.symm (perp_symmetry i),field_swap s (n.trans eq) j]

end

/-! Finite rotation averages comparable after translating any unit coordinate test. -/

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

omit [FiniteDimensional ℝ E] in
theorem rot_entry_shift (U X Y : Rot E) (c : ‖op (X*U)-op Y‖ ≤ ρ)
    (u : ‖x‖ ≤ 1) (v : ‖y‖ ≤ 1) :
    ⟪x,U y⟫ ≤ ρ + ⟪X x,Y y⟫ := by
  rw [← X.inner_map_map x (U y),← sub_le_iff_le_add,← inner_sub_right]
  change ⟪X x,(op (X*U)-op Y) y⟫ ≤ ρ
  refine (real_inner_le_norm _ _).trans ?_
  rw [X.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) u).trans
    (((op (X*U)-op Y).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) v).trans c))

theorem finite_rotations (Q : Submodule ℝ E) (J K : E →L[ℝ] E) (a : ℝ) (p : 0 < ρ) :
    ∃ T : Finset (Rot E), T.Nonempty ∧ (∀ U ∈ T, Admissible Q J K U) ∧
      ∀ X, Admissible Q J K X → ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      (∑ U ∈ T, exp (|a| * ⟪x,U y⟫)) ≤ exp (|a| * ρ) * ∑ U ∈ T, exp (|a| * ⟪X x,U y⟫) := by
  have one : Admissible Q J K 1 :=
    ⟨by rw [map_one,mul_one,one_mul],by rw [map_one,mul_one,one_mul],fun _ _ => rfl⟩
  obtain ⟨T,t,g⟩ := maximum_net (Admissible Q J K) op ⟨1,one⟩ (fun U _ => norm_op U) p
  refine ⟨T,t,g.good,?_⟩
  intro X h x y u v
  rw [Finset.mul_sum]
  refine g.shift p.le (X*·) (mul_right_injective _) (fun _ i => h.product i)
    (fun i j => by rw [map_mul,map_mul,← mul_sub,op_left]) (fun _ => by positivity)
      (fun _ => by positivity) ?_
  intro U V c
  rw [← exp_add,← mul_add,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (rot_entry_shift U X V c u v) (abs_nonneg _)

end

/-! An elementary subgaussian estimate for a finite average of signs. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def rademacher (s : Bool) : ℝ := if s then 1 else -1

theorem sign_pair (a : ℝ) :
    ∑ b : Bool, exp (rademacher b * a) ≤ 2*exp (a^2) := by
  simp only [Fintype.sum_bool,rademacher,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul]
  by_cases h : |a| ≤ 1
  · have i := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
    have j := (abs_le.mp (abs_exp_sub_one_sub_id_le (by rwa [abs_neg] : |-a| ≤ 1))).2
    rw [even_two.neg_pow] at j
    linarith only [i,j,Real.add_one_le_exp (a^2)]
  have v := le_self_pow₀ (le_of_not_ge h : 1 ≤ |a|) (by decide : 2 ≠ 0)
  rw [sq_abs] at v
  linarith only [exp_le_exp.mpr ((le_abs_self _).trans v),
    exp_le_exp.mpr ((neg_le_abs _).trans v)]

theorem sign_exp (f : Fin n → ℝ) :
    ∑ s : Fin n → Bool, exp (∑ i, rademacher (s i) * f i) ≤
      (Fintype.card (Fin n → Bool):ℝ)*exp (∑ i, (f i)^2) := by
  let g (i : Fin n) (s : Bool) := exp (rademacher s*f i)
  have h : ∏ i, ∑ b, g i b ≤ ∏ i, (2*exp ((f i)^2)) :=
    prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => (exp_pos _).le)) (fun i _ => sign_pair _)
  rw [Fintype.prod_sum,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
  simp only [g,← Real.exp_sum] at h
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat] using h

end

/-! Flat sign vectors in a real orthonormal basis. -/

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

omit [FiniteDimensional ℝ E]

def signAxis (b₀ : OrthonormalBasis (Fin n) ℝ E) (w : Fin n → Bool) : E :=
  ∑ i, rademacher (w i) • b₀ i

theorem sign_axis_norm (b₀ : OrthonormalBasis (Fin n) ℝ E) (w : Fin n → Bool) :
    ‖signAxis b₀ w‖^2 = (n:ℝ) := by
  have h (i : Fin n) : ⟪signAxis b₀ w,b₀ i⟫ = rademacher (w i) := by
    rw [signAxis,sum_inner]
    simp [real_inner_smul_left,b₀.inner_eq_ite]
  rw [← real_inner_self_eq_norm_sq,← b₀.sum_inner_mul_inner]
  calc
    _ = ∑ _i : Fin n, (1:ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [real_inner_comm (signAxis b₀ w),h]
      cases w i <;> norm_num [rademacher]
    _ = _ := by simp

theorem axis_square (b₀ : OrthonormalBasis (Fin n) ℝ E) (y : E) (c : ℝ) :
    ∑ i, (c*⟪b₀ i,y⟫)^2 = c^2*‖y‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b₀.sum_inner_mul_inner,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,real_inner_comm (b₀ i),sq ⟪b₀ i,y⟫]

theorem sign_axis_exp (b₀ : OrthonormalBasis (Fin n) ℝ E) (p : ‖y‖ ≤ 1) (a c : ℝ) :
    ∑ w : Fin n → Bool, exp (a*⟪c • signAxis b₀ w,y⟫) ≤
      (Fintype.card (Fin n → Bool):ℝ)*exp ((a*c)^2) := by
  have i := sign_exp (fun i => (a*c)*⟪b₀ i,y⟫)
  rw [axis_square] at i
  refine le_trans ?_ (i.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg y) p)))
    (Nat.cast_nonneg _)))
  apply le_of_eq
  apply sum_congr rfl
  intro w _
  rw [real_inner_smul_left,signAxis,sum_inner,Finset.mul_sum,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left]
  ring

end

/-! Subgaussian coordinates on a unit sphere in the good subspace. -/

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

theorem sign_space (P : Submodule ℝ E) (h : 0 < finrank ℝ P)
    (x : E) (a : ℝ) :
    ∃ v : (Fin (finrank ℝ P) → Bool) → E,
      (∀ w, v w ∈ P ∧ ‖v w‖ = ‖x‖) ∧
      ∀ y : E, ‖y‖ ≤ 1 →
        ∑ w, exp (a*⟪v w,y⟫) ≤
          (Fintype.card (Fin (finrank ℝ P) → Bool):ℝ)*exp (a^2*‖x‖^2/(finrank ℝ P:ℝ)) := by
  let e := stdOrthonormalBasis ℝ P
  let z := (finrank ℝ P:ℝ)
  have hp : 0 < z := by unfold z; exact_mod_cast h
  let c := ‖x‖ / √z
  let v (w : Fin (finrank ℝ P) → Bool) := c • signAxis e w
  refine ⟨fun w => v w,fun w => ⟨(v w).prop,?_⟩,?_⟩
  · change ‖c • signAxis e w‖ = ‖x‖
    have g := congrArg Real.sqrt (sign_axis_norm e w)
    rw [sqrt_sq (norm_nonneg _)] at g
    rw [norm_smul,g,Real.norm_of_nonneg (show 0 ≤ c by unfold c; positivity)]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne'
  intro y u
  have n : ‖P.orthogonalProjectionOnto y‖ ≤ 1 := (P.norm_starProjection_apply_le y).trans u
  have b := sign_axis_exp e n a c
  rw [show (a*c)^2 = a^2*‖x‖^2/z by
    unfold c
    rw [mul_pow,div_pow,sq_sqrt hp.le,mul_div_assoc]] at b
  refine le_trans ?_ b
  apply sum_le_sum
  intro w _
  change exp (a*⟪(v w : E),y⟫) ≤ exp (a*⟪(v w : E),P.starProjection y⟫)
  rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr (v w).prop]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
