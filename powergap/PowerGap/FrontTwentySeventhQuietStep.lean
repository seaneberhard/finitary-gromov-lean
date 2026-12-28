/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhLineScalar

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Homogeneous off-line bounds for the polarization test. -/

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
theorem scaled_line (J K : E →L[ℝ] E) (x : E) (c : ℝ) :
    fieldLine J K (c • x) ≤ fieldLine J K x := by
  obtain ⟨a,b,d,e⟩ := (fieldLine_le (J:=J) (K:=K) (x:=x)).mp le_rfl
  rw [fieldLine_le,map_smul,map_smul,map_smul]
  exact ⟨smul_mem _ _ a,smul_mem _ _ b,smul_mem _ _ d,smul_mem _ _ e⟩

theorem off_bound (p : 0 ≤ a) (c : GoodColumns J K Q A₀ a)
    (h : fieldLine J K x ≤ Qᗮ) (w : y ∈ (fieldLine J K x)ᗮ)
    (u : ‖x‖ ≤ 2) (v : ‖y‖ ≤ 2) :
    |⟪A₀ x,y⟫| ≤ 4*a := by
  by_cases z : x = 0
  · rw [z,map_zero,inner_zero_left,abs_zero]
    positivity
  have d := norm_pos_iff.mpr z
  have m := scaled_line J K x ‖x‖⁻¹
  have l : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.le),inv_mul_cancel₀ d.ne']
  have r := (abs_real_inner_le_norm (offLine J K A₀ (‖x‖⁻¹ • x)) y).trans
    (mul_le_mul (c _ (m.trans h) l) v (norm_nonneg _) p)
  rw [offLine,inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (orthogonal_le m w),map_smul,real_inner_smul_left,
    abs_mul,abs_of_pos (inv_pos.mpr d),inv_mul_le_iff₀ d] at r
  exact r.trans ((mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ a*2)).trans_eq (by ring))

end

/-! Comparing the diagonal tests of two mutually perpendicular field lines. -/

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

theorem polar_test (s : ScalarList J K) (f : forbidden J K Q = Q)
    (p : 0 ≤ a) (c : GoodColumns J K Q A₀ a)
    (l : LineScalar J K M) (r : ‖M‖ ≤ 1) (h : x ∈ Qᗮ) (g : y ∈ Qᗮ)
    (n : ‖x‖ = 1) (m : ‖y‖ = 1) (w : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    |⟪A₀ x,M x⟫-⟪A₀ y,M y⟫| ≤ 4*a := by
  have u := field_orthogonal s (field_swap_perp s (n.trans m.symm) w)
  have b (z : E) (v : z ∈ Qᗮ) : fieldLine J K z ≤ Qᗮ :=
    field_free s (by rwa [f])
  have t : ‖x+y‖ ≤ 2 := (norm_add_le x y).trans (by rw [n,m];norm_num)
  have d : ‖x-y‖ ≤ 2 := (norm_sub_le x y).trans (by rw [n,m];norm_num)
  have e (z : E) (w : ‖z‖ ≤ 2) : ‖M z‖ ≤ 2 :=
    (M.le_opNorm z).trans ((mul_le_of_le_one_left (norm_nonneg z) r).trans w)
  have i := off_bound p c (b _ (Qᗮ.sub_mem h g)) (u (l.line _)) d (e _ t)
  have j := off_bound p c (b _ (Qᗮ.add_mem h g)) (perp_symmetry u (l.line _)) t (e _ d)
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    abs_le] at i j
  rw [abs_le]
  constructor <;> linarith only [i.1,i.2,j.1,j.2]

end

/-! A common orthogonal test line compares arbitrary good diagonal coefficients. -/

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

theorem line_compare (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (c : GoodColumns J K Q A₀ a)
    (l : LineScalar J K M) (r : ‖M‖ ≤ 1) (h : x ∈ Qᗮ) (g : y ∈ Qᗮ)
    (n : ‖x‖ = 1) (m : ‖y‖ = 1) :
    |⟪A₀ x,M x⟫-⟪A₀ y,M y⟫| ≤ 8*a := by
  let P := fieldLine J K x ⊔ fieldLine J K y
  have r₀ : finrank ℝ P ≤ 4+4 :=
    (add_rank_bound _ _).trans (Nat.add_le_add (line_rank_le _ _ _) (line_rank_le _ _ _))
  have r₁ := add_rank_bound Q P
  obtain ⟨u,d,e⟩ := perp_unit (P:=Q ⊔ P) (by omega)
  have k : u ∈ Qᗮ := orthogonal_le (show Q ≤ Q ⊔ P from le_sup_left) d
  have z : u ∈ Pᗮ := orthogonal_le (show P ≤ Q ⊔ P from le_sup_right) d
  have i := polar_test s f p c l r k h e n
    (field_orthogonal s (orthogonal_le (show fieldLine J K x ≤ P from le_sup_left) z))
  have j := polar_test s f p c l r k g e m
    (field_orthogonal s (orthogonal_le (show fieldLine J K y ≤ P from le_sup_right) z))
  rw [abs_le] at i j ⊢
  constructor <;> linarith only [i.1,i.2,j.1,j.2]

end

/-! Using a vanishing twisted trace to recover the common diagonal value. -/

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

theorem gate_total {f : Fin n → ℝ} (g : Finset (Fin n))
    (cnt : 0 < g.card) (e : ∑ i, f i = 0)
    (u : ∀ i, |(if i ∈ g then b else 0)-f i| ≤ a) :
    |b| ≤ (n:ℝ)*a := by
  have v := (abs_sum_le_sum_abs (fun i => (if i ∈ g then b else 0)-f i) univ).trans
    (sum_le_sum (s:=univ) fun i _ => u i)
  rw [sum_sub_distrib,e,sub_zero,← sum_filter] at v
  have h : univ.filter (fun i => i ∈ g) = g := by ext i; simp
  rw [h,sum_const,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  exact (le_mul_of_one_le_left (abs_nonneg b) (by exact_mod_cast cnt : (1:ℝ) ≤ g.card)).trans v

omit [FiniteDimensional ℝ E] in
theorem in_field_space (f : forbidden J K Q = Q) (h : x ∈ Q) (l : LineScalar J K M) :
    M x ∈ Q := by
  suffices w : fieldLine J K x ≤ forbidden J K Q from f ▸ w (l.line x)
  have a : Q ≤ forbidden J K Q := le_trans le_sup_left le_sup_left
  have b : Q.map J.toLinearMap ≤ forbidden J K Q := le_trans le_sup_right le_sup_left
  have c : Q.map K.toLinearMap ≤ forbidden J K Q := le_trans le_sup_left le_sup_right
  have d : Q.map (J*K).toLinearMap ≤ forbidden J K Q := le_trans le_sup_right le_sup_right
  exact fieldLine_le.mpr ⟨a h,b ⟨x,h,rfl⟩,c ⟨x,h,rfl⟩,d ⟨x,h,rfl⟩⟩

end

/-! Combining polarization with all scalar twists of the trace. -/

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

open Sketch.CutGram

def SmallCorner (Q : Submodule ℝ E) (A : E →L[ℝ] E) (b : ℝ) :=
  ∀ x ∈ Q, ∀ y ∈ Q, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → |⟪A x,y⟫| ≤ b

def TwistZero (J K A : E →L[ℝ] E) :=
  ∀ M, LineScalar J K M → realTr (adjoint M*A) = 0

theorem line_trace (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (q : 0 ≤ b) (c : GoodColumns J K Q A₀ a)
    (co : SmallCorner Q A₀ b) (tr : TwistZero J K A₀)
    (l : LineScalar J K M) (r : ‖M‖ ≤ 1) (h : x ∈ Qᗮ) (n : ‖x‖ = 1) :
    |⟪A₀ x,M x⟫| ≤ dR E*(8*a+b) := by
  obtain ⟨e,g,w⟩ := align Q
  have y : 0 < g.card := by
    by_contra! z
    have k := w.count
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero z),compl_empty,card_univ,Fintype.card_fin] at k
    omega
  have t := tr M l
  rw [realTr_basis e] at t
  apply gate_total g y t
  intro i
  change |(if i ∈ g then ⟪A₀ x,M x⟫ else 0)-⟪(adjoint M) (A₀ (e i)),e i⟫| ≤ _
  rw [adjoint_inner_left]
  have k := e.orthonormal.norm_eq_one i
  split
  next u => exact (line_compare s f dim p c l r h (w.left i u) n k).trans (le_add_of_nonneg_right q)
  next u =>
    rw [zero_sub,abs_neg]
    have m := w.right i u
    exact (co _ m _ (in_field_space f m l) k.le ((M.le_opNorm _).trans
      (by rw [k,mul_one];exact r))).trans (le_add_of_nonneg_left (by positivity))

end

/-! Closing the operator norm estimate without storing the exceptional square. -/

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

theorem total_test (s : ScalarList J K) (f : forbidden J K Q = Q)
    (dim : finrank ℝ Q + 8 < finrank ℝ E)
    (p : 0 ≤ a) (q : 0 ≤ b) (c : GoodColumns J K Q A₀ a)
    (d : GoodColumns J K Q (adjoint A₀) a)
    (co : SmallCorner Q A₀ b) (tr : TwistZero J K A₀) :
    ‖A₀‖ ≤ dR E*(dR E*(8*a+b)+a) := by
  have dp : 1 ≤ dR E := by unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have u : b ≤ dR E*(8*a+b) :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 8*a)).trans (le_mul_of_one_le_left (by positivity) dp)
  refine square_op_norm s p c d ?_
  rw [f,Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (q.trans u)).mpr
    intro i
    let e := stdOrthonormalBasis ℝ Q
    change ‖Q.starProjection (A₀ (e i))‖ ≤ _
    refine le_trans (unit_detect q (Q.starProjection_apply_mem _) ?_) u
    intro y m n
    rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr m]
    exact co _ (e i).prop _ m (e.orthonormal.norm_eq_one i).le n.le
  apply (pi_norm_le_iff_of_nonneg (q.trans u)).mpr
  intro i
  let e := stdOrthonormalBasis ℝ Qᗮ
  let P := fieldLine J K (e i)
  change ‖P.starProjection (A₀ (e i))‖ ≤ _
  refine unit_detect (q.trans u) (P.starProjection_apply_mem _) ?_
  intro y m n
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr m]
  have k : ‖(e i : E)‖ = 1 := e.orthonormal.norm_eq_one i
  obtain ⟨M,l,rfl,r⟩ := line_scalar s m k n
  exact line_trace s f dim p q c co tr l r (e i).prop k

end

/-! A conjugate difference has zero trace against every commuting scalar. -/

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

theorem twist_cancel (X : Rot E) (j : J*op Z = op Z*J) (k : K*op Z = op Z*K) :
    TwistZero J K (op (Z⁻¹*X*Z)-op X) := by
  intro M l
  have h := congrArg (adjoint (E:=E) (F:=E)) (l.comm j k)
  rw [transpose_mul,transpose_mul,reverse_adj] at h
  rw [map_mul op,map_mul op,mul_sub,map_sub,← mul_assoc,← mul_assoc,← h,
    mul_assoc (op Z⁻¹),realTr_comm _ (op Z),← mul_assoc,← map_mul,mul_inv_cancel,
    map_one,one_mul,sub_self]

theorem conjugate_entry (X Z : Rot E) (x y : E) :
    ⟪(op (Z⁻¹*X*Z) - op X) x,y⟫ =
      ⟪X (Z x-x),Z y⟫ + ⟪X x,Z y-y⟫ := by
  rw [map_mul,map_mul,mul_assoc,← reverse_adj,sub_apply,inner_sub_left]
  change ⟪(adjoint (op Z)) (X (Z x)),y⟫-⟪X x,y⟫ = _
  rw [adjoint_inner_left,op_apply,map_sub,inner_sub_left,inner_sub_right]
  ring

theorem quiet_corner (X : Rot E) (v : ∀ x ∈ Q, ‖Z x-x‖ ≤ b*‖x‖) (p : 0 ≤ b) :
    SmallCorner Q (op (Z⁻¹*X*Z)-op X) (2*b) := by
  intro x h y g n m
  rw [conjugate_entry,two_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · refine (abs_real_inner_le_norm _ _).trans ?_
    rw [X.norm_map,Z.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) m).trans
      ((v x h).trans (mul_le_of_le_one_right p n))
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [X.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) n).trans
    ((v y g).trans (mul_le_of_le_one_right p m))

end

/-! Absorbing the polynomial column error and exponentially small corner error. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

theorem quiet_budget (big : 120000000 ≤ t) (dim : d ≤ t^71300000)
    (p : tower t 26268770 ≤ a) (lo : (tower t 26239270)⁻¹ ≤ b) :
    100*(d:ℝ)^2*invPower t 200000000 ≤ 1 ∧
    100*(d:ℝ)^2*(a^6)⁻¹ ≤ b := by
  have h : 6000001 ≤ t := by omega
  have y : (d:ℝ) ≤ power t 71300000 := Nat.cast_le.mpr dim
  have g := dim_ceiling big dim
  have o : 100 ≤ tower t 3 := le_trans (by norm_num) (tower_big h _ (by decide))
  have q : 100*(d:ℝ)^2 ≤ tower t 26239270 :=
    (mul_le_mul o (pow_le_pow_left₀ (by positivity) g 2) (by positivity) (tower_pos _ _).le).trans
      ((pow_succ' _ 2).symm.le.trans (tower_raise h (by decide) (by omega)))
  have u : tower t 26239937 ≤ a^6 :=
    ((tower_mono h (by decide)).trans p).trans (le_self_pow₀ ((tower_one _ _).trans p) (by decide))
  have l := noise_floor big q u 1 (by decide)
  rw [pow_one] at l
  refine ⟨?_,l.trans lo⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) y 2) (by norm_num)) (invPower_pos h _).le).trans ?_
  rw [power_pow]
  exact (power_inv_gain (k:=1) h (by decide) (by norm_num)).trans (invPower_one h _)

theorem quiet_absorb {d : ℝ} (dp : 1 ≤ d) (v : 0 ≤ a) (hp : 0 < b)
    (u : 100*d^2*a ≤ 1) (w : 100*d^2*δ ≤ b) :
    d*(d*(8*(2*a*b)+2*δ)+2*a*b) < b := by
  have p := mul_le_mul_of_nonneg_right u hp.le
  have q := mul_le_mul_of_nonneg_right (le_self_pow₀ dp (by decide : 2 ≠ 0))
    (mul_nonneg v hp.le)
  linarith only [p,q,w,hp]

end

/-! Every small word with a sufficiently short commutator almost commutes with the quiet set. -/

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

theorem FieldDesign.quiet_step (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (h : Z ∈ T)
    (mem : X⁻¹*(Z⁻¹*X*Z) ∈ (relatives s B)^reachLong t η)
    (x : ‖offset X‖ ≤ invPower t 3000000001) :
    ‖op (Z⁻¹*X*Z)-op X‖ < (tower t 26239270)⁻¹ := by
  by_contra! lo
  have y : ‖offset (Z⁻¹*X*Z)‖ ≤ invPower t 3000000001 := by
    rw [offset,shift_back]
    exact (back_bound _ _).trans x
  obtain ⟨c,d⟩ := m.off_difference z mem lo x y
  have q := quiet_corner X (m.quiet Z h) (by positivity)
  have w := twist_cancel X (word_central z.left (m.words h)) (word_central z.right (m.words h))
  have a := (pulse_ranks z.big z.high.le m.rank).1
  have dp : 1 ≤ dR E := by unfold dR; exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have b := z.big
  have v := (invPower_pos (by omega : 6000001 ≤ t) 200000000).le
  have i := (inv_pos.mpr (tower_pos _ _)).trans_le lo
  have o := total_test z.units m.field (by omega) (by positivity) (by positivity) c d q w
  obtain ⟨u,g⟩ := quiet_budget z.big z.dim z.large lo
  exact (quiet_absorb dp v i u g).not_ge o

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
