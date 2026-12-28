/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhNormalEnd

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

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
    2*(tower t 26233270)⁻¹ ≤ ((tower t 26232937)⁻¹)^2 ∧
    54*(tower t 26234603)⁻¹+(tower t 26232937)⁻¹ ≤ (tower t 26232603)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  refine ⟨inv_gap big (by decide) ((by norm_num : (2:ℝ) ≤ 80000).trans
    (tower_big h _ (by decide))) (by omega),?_⟩
  linarith only [inv_step big (by decide : 26232937 ≤ 26234603),
    inv_const big (by decide : 26232603 < 26232937) (by decide) (by norm_num : (55:ℝ) ≤ 80000)]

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
    (u : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26232603) X)
    (v : AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26232603) Y)
    (r : ‖vec (offset X)‖^2 ≤ dR E/10^20)
    (e : ‖vec (offset Y)‖^2 ≤ dR E/10^20)
    (l : ‖vec (op X-op Y)‖^2 ≤ dR E/10^20)
    (h : x ∈ Qᗮ) (a : ‖x‖ = 1) :
    ‖op X-op Y‖ ≤ 3*‖lineCode J K x X-lineCode J K x Y‖ + (tower t 26232603)⁻¹ := by
  have j := height_factor z.big (le_refl (heightN t 26232603)) (by decide)
    (by decide : 26232603 < 26233270) (by decide : 2 ≤ 80000)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have q := pow_subset_pow_right o (window_mono z.big (by decide : 26234603 ≤ 26235270) η)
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
    (words : ∀ i ∈ w, AtMost ((relatives s B)^windowN t 26234603 η) T
      (heightN t 26231937) (R i))
    (loc : ∀ i ∈ w, ∀ j ∈ w, ‖vec (op (R i)-op (R j))‖^2 ≤ dR E/10^20)
    (sep : ∀ i ∈ w, ∀ j ∈ w, i ≠ j → ρ < ‖op (R i)-op (R j)‖)
    (floor : 4*(tower t 26232603)⁻¹ ≤ ρ)
    (fit : 10+ρ ≤ 2^k * ρ) : w.card ≤ 2^(k*4) := by
  by_cases ne : w.Nonempty
  · obtain ⟨i₀,h₀⟩ := ne
    have g := (pulse_ranks z.big z.high.le m.rank).1
    obtain ⟨x,h,n⟩ := perp_unit (P:=Q) (by omega)
    let U (i : Ω) := (R i₀)⁻¹ * R i
    let code (i : Ω) := lineCode J K x (U i)
    have j := height_factor z.big (le_refl (heightN t 26231937)) (by decide)
      (by decide : 26231937 < 26232603) (by decide : 2 ≤ 80000)
    have u (i : Ω) (e : i ∈ w) :
        AtMost ((relatives s B)^windowN t 26234603 η) T (heightN t 26232603) (U i) :=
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
    (words : ∀ X ∈ A₁, AtMost ((relatives s B)^windowN t 26234603 η) T
      (heightN t 26231937) X)
    (sep : UDSeparated A₁ ρ)
    (floor : 4*(tower t 26232603)⁻¹ ≤ ρ)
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
      2^(finrank ℝ E*t^27187899) < A.card := by
  have y := z.big
  have h : 6000001 ≤ t := by omega
  have one : 1 ∈ (relatives s B)^windowN t 26234603 η := one_mem_pow (rel_one z.ne)
  have v := inv_anti₀ (by norm_num : (0:ℝ) < 80000) (tower_big h 26232603 (by decide))
  obtain ⟨A,a,b,c⟩ := m.code_extract z
    (fun _ x => AtMost.letter one x (height_pos _ _)) m.apart
    (by linarith only [v]) (by norm_num : (10:ℝ)+1/20000 ≤ 2^20*(1/20000))
  refine ⟨A,a,b,?_⟩
  have d := z.high
  have p : 80 ≤ finrank ℝ E := by
    have e : t ≤ t^70479000 := Nat.le_self_pow (by decide) _
    omega
  have j : t^27187899+1 ≤ t^27187900 :=
    Nat.pow_lt_pow_right (by omega) (by decide)
  have e := Nat.mul_le_mul_left (finrank ℝ E) j
  rw [mul_add,mul_one] at e
  by_contra! k
  refine m.many.not_ge (c.trans ((Nat.mul_le_mul_right _ k).trans ?_))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
