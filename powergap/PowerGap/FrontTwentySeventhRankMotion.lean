/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhFieldCase

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! The rank selection argument of Growth.Sieve.Flexible.rank_step, specialized below to field projections. Adapted from FlexRank.lean (23 December 2026). -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

/-- At round i+1, a larger invariant projection would have to fit the
same dimension cap as every other permitted extension. -/
theorem rank_increment {A : Type} (allowed : ℕ → A → Prop) (rank : A → ℕ)
    (B N : ℕ) (pos : 0 < N) (bound : ∀ i ≤ N, ∀ a, allowed i a → rank a ≤ B)
    (seed : ∃ a, allowed 0 a) :
    ∃ i < N, ∃ a, allowed i a ∧
      ∀ b, allowed (i+1) b → ∀ r, rank a + r ≤ rank b → N*r ≤ B := by
  by_contra bad
  have chain : ∀ i, i ≤ N → ∃ a, allowed i a ∧ i * (B+1) ≤ N * rank a := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨a,ha⟩ := seed
      exact ⟨a, ha, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨a,ha,h⟩ := ih (by omega)
      have fail : ¬ ∀ b, allowed (i+1) b → ∀ r, rank a + r ≤ rank b → N*r ≤ B :=
        fun good => bad ⟨i,hi,a,ha,good⟩
      obtain ⟨b,hb,r,add,w⟩ : ∃ b, allowed (i+1) b ∧
          ∃ r, rank a + r ≤ rank b ∧ B < N*r := by
        push Not at fail
        exact fail
      refine ⟨b,hb,?_⟩
      have q := Nat.mul_le_mul_left N add
      rw [Nat.mul_add] at q
      rw [Nat.succ_mul]
      omega
  obtain ⟨a,ha,h⟩ := chain N le_rfl
  have q := Nat.mul_le_mul_left N (bound N le_rfl a ha)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

end

/-! Two equivalent estimates for approximate inclusion and the effect on dimension. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

structure AlmostIn (P C : Submodule ℝ E) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  small : δ ≤ 1/4
  inwards : ∀ x ∈ P, ‖Cᗮ.starProjection x‖ ≤ δ*‖x‖
  outwards : ∀ x ∈ Cᗮ, ‖P.starProjection x‖ ≤ δ*‖x‖

theorem contained (cap : Captures D id r η δ C)
    (lo : 0 ≤ δ) (hi : δ ≤ 1/4) (rank : finrank ℝ P ≤ r)
    (fix : Fixed D id P.starProjection η) : AlmostIn P C δ :=
  ⟨lo,hi,fun _ hx => cap.dual rank fix hx lo,fun _ hx => cap.unit rank fix hx⟩

theorem proj_mem (P : Submodule ℝ E) (x : E) : P.starProjection x ∈ P :=
  (P.orthogonalProjectionOnto x).prop

theorem proj_zero (h : x ∈ P) : Pᗮ.starProjection x = 0 := by
  rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
  exact h

theorem perp_zero (h : x ∈ Pᗮ) : P.starProjection x = 0 :=
  (starProjection_apply_eq_zero_iff _).mpr h

theorem proj_lower (P : Submodule ℝ E) (x : E) :
    ‖x‖ ≤ ‖P.starProjection x‖ + ‖Pᗮ.starProjection x‖ :=
  (congrArg norm (starProjection_add_starProjection_orthogonal (K:=P) x)).symm.le.trans
    (norm_add_le _ _)

theorem AlmostIn.upper (a : AlmostIn P C δ) (hx : x ∈ P) :
    ‖x‖ ≤ 2*‖C.starProjection x‖ := by
  linarith only [a.inwards _ hx,proj_lower C x,mul_le_mul_of_nonneg_right a.small
    (norm_nonneg x),norm_nonneg x]

theorem AlmostIn.inf (a : AlmostIn P C δ) : P ⊓ Cᗮ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot,← norm_le_zero_iff]
  have b := a.upper hx.1
  rw [perp_zero hx.2,norm_zero,mul_zero] at b
  exact b

end

/-! A common capturing space pays for mutually orthogonal nearly invariant projections in full. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem orthogonal_parts (sep : Q ≤ Pᗮ) (hx : x ∈ P ⊔ Q) :
    P.starProjection x + Q.starProjection x = x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,map_add,starProjection_eq_self_iff.mpr hu,starProjection_eq_self_iff.mpr hv,
    perp_zero (sep hv),perp_zero (perp_symmetry sep hu),add_zero,zero_add]

theorem orthogonal_sum (sep : Q ≤ Pᗮ) :
    finrank ℝ (P ⊔ Q : Submodule ℝ E) = finrank ℝ P + finrank ℝ Q := by
  have e : P ⊓ Q = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left P sep).trans (inf_orthogonal_eq_bot P).le)
  have v := finrank_sup_add_finrank_inf_eq P Q
  rwa [e,finrank_bot,add_zero] at v

theorem AlmostIn.rank_sum (a : AlmostIn P C δ) (b : AlmostIn Q C δ) (sep : Q ≤ Pᗮ) :
    finrank ℝ P + finrank ℝ Q ≤ finrank ℝ C := by
  have e : (P ⊔ Q) ⊓ Cᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    rw [Submodule.mem_bot,← norm_le_zero_iff]
    have u := norm_add_le (P.starProjection x) (Q.starProjection x)
    rw [orthogonal_parts sep hx.1] at u
    linarith only [a.outwards _ hx.2,b.outwards _ hx.2,u,
      mul_le_mul_of_nonneg_right a.small (norm_nonneg x)]
  have z := finrank_sup_add_finrank_inf_eq (P ⊔ Q) Cᗮ
  rw [e,finrank_bot,orthogonal_sum sep] at z
  have u := Submodule.finrank_le ((P ⊔ Q) ⊔ Cᗮ)
  have v := C.finrank_add_finrank_orthogonal
  omega

end

/-! The additional part of the common projection and its complement. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

def extra (P C : Submodule ℝ E) := Pᗮ ⊓ C
def mergeSpace (P C : Submodule ℝ E) := P ⊔ extra P C

omit [FiniteDimensional ℝ E] in
theorem extra_le : extra P C ≤ C := inf_le_right

omit [FiniteDimensional ℝ E] in
theorem extra_perp : extra P C ≤ Pᗮ := inf_le_left

theorem extra_split (h : x ∈ (extra P C)ᗮ) :
    ∃ v ∈ P, ∃ y ∈ Cᗮ, v+y=x := by
  have e : (extra P C)ᗮ = P ⊔ Cᗮ := by
    rw [extra,← orthogonal_orthogonal (K:=P ⊔ Cᗮ),← inf_orthogonal,
      orthogonal_orthogonal]
  exact Submodule.mem_sup.mp (e ▸ h)

theorem AlmostIn.extra_rank (a : AlmostIn P C δ) :
    finrank ℝ P + finrank ℝ (extra P C) ≤ finrank ℝ C := by
  refine a.rank_sum ⟨a.pos,a.small,?_,?_⟩ extra_perp
  · intro x hx
    rw [proj_zero (extra_le hx),norm_zero]
    exact mul_nonneg a.pos (norm_nonneg _)
  · intro x hx
    rw [perp_zero (orthogonal_le extra_le hx),norm_zero]
    exact mul_nonneg a.pos (norm_nonneg _)

theorem AlmostIn.merge_rank (a : AlmostIn P C δ) :
    finrank ℝ (mergeSpace P C) ≤ finrank ℝ C :=
  (orthogonal_sum extra_perp).le.trans a.extra_rank

end

/-! Stable control of the distance to the extra space using the two original projections. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem AlmostIn.decompose (a : AlmostIn P C δ)
    (vP : v ∈ P) (yC : y ∈ Cᗮ) (e : v+y=x) :
    ‖v‖ + ‖y‖ ≤ 2*(‖P.starProjection x‖ + ‖Cᗮ.starProjection x‖) := by
  subst x
  rw [map_add,map_add,starProjection_eq_self_iff.mpr vP,starProjection_eq_self_iff.mpr yC]
  have u := norm_sub_le (v+P.starProjection y) (P.starProjection y)
  have f := norm_sub_le (Cᗮ.starProjection v+y) (Cᗮ.starProjection v)
  rw [add_sub_cancel_right] at u
  rw [add_sub_cancel_left] at f
  linarith only [u,f,a.outwards _ yC,a.inwards _ vP,
    mul_le_mul_of_nonneg_right a.small (norm_nonneg v),
    mul_le_mul_of_nonneg_right a.small (norm_nonneg y),norm_nonneg v,norm_nonneg y]

theorem proj_nested (h : P ≤ C) (x : E) :
    P.starProjection (C.starProjection x) = P.starProjection x :=
  DFunLike.congr_fun (starProjection_comp_starProjection_of_le h) x

theorem AlmostIn.distance (a : AlmostIn P C δ) (x : E) :
    ‖(extra P C)ᗮ.starProjection x‖ ≤
      2*(‖P.starProjection x‖ + ‖Cᗮ.starProjection x‖) := by
  obtain ⟨v,vP,y,yC,h⟩ := extra_split (proj_mem (extra P C)ᗮ x)
  have u := a.decompose vP yC h
  rw [proj_nested (perp_symmetry extra_perp),proj_nested (orthogonal_le extra_le)] at u
  exact (congrArg norm h).symm.le.trans ((norm_add_le _ _).trans u)

end

/-! The enlarged exceptional space contains the first one exactly and retains the common bound. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem AlmostIn.merge_away (a : AlmostIn P C δ)
    (hx : x ∈ (mergeSpace P C)ᗮ) : ‖C.starProjection x‖ ≤ 2*δ*‖x‖ := by
  have xp := orthogonal_le (show P ≤ mergeSpace P C from le_sup_left) hx
  have xs := orthogonal_le (show extra P C ≤ mergeSpace P C from le_sup_right) hx
  obtain ⟨v,vP,y,yC,e⟩ := extra_split xs
  have b := a.decompose vP yC e
  rw [perp_zero xp,norm_zero,zero_add] at b
  have yl : ‖y‖ ≤ 2*‖x‖ := by
    linarith only [b,norm_nonneg v,Cᗮ.norm_starProjection_apply_le x]
  have small := (a.outwards _ yC).trans (mul_le_mul_of_nonneg_left yl a.pos)
  have z := perp_zero xp
  rw [← e,map_add,starProjection_eq_self_iff.mpr vP] at z
  rw [← neg_eq_iff_add_eq_zero.mpr z,norm_neg] at small
  refine le_trans ?_ (show δ*(2*‖x‖) ≤ 2*δ*‖x‖ by exact le_of_eq (by ring))
  rw [← e,map_add,perp_zero yC,add_zero]
  rw [← e] at small
  exact (C.norm_starProjection_apply_le v).trans small

theorem AlmostIn.merge_capture (a : AlmostIn P C δ)
    (cap : Captures D id r η δ C) :
    Captures D id r η (3*δ) (mergeSpace P C) := by
  intro L rk f x hx n
  have m := a.merge_away hx
  have u := (L.norm_starProjection_apply_le _).trans m
  have v := (cap.unit rk f (proj_mem Cᗮ x)).trans
    (mul_le_mul_of_nonneg_left (Cᗮ.norm_starProjection_apply_le x) a.pos)
  rw [n,mul_one] at u v
  rw [← starProjection_add_starProjection_orthogonal (K:=C) x,map_add]
  exact (norm_add_le _ _).trans (by linarith only [u,v])

end

/-! Mobility of an intersection at controlled angles. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem proj_motion (h : commError P.starProjection X ≤ η) (hx : x ∈ P) :
    ‖Pᗮ.starProjection (X x)‖ ≤ η*‖x‖ := by
  have e := ((P.starProjection*op X - op X*P.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _ at e
  rw [starProjection_eq_self_iff.mpr hx,norm_sub_rev] at e
  rw [starProjection_orthogonal]
  exact e

theorem proj_off (h : commError P.starProjection X ≤ η) (hx : x ∈ Pᗮ) :
    ‖P.starProjection (X x)‖ ≤ η*‖x‖ := by
  have e := ((P.starProjection*op X - op X*P.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _ at e
  rwa [perp_zero hx,map_zero,sub_zero] at e

theorem proj_compare (h : P ≤ C) (x : E) : ‖P.starProjection x‖ ≤ ‖C.starProjection x‖ :=
  (congrArg norm (proj_nested h x)).symm.le.trans (P.norm_starProjection_apply_le _)

theorem AlmostIn.motion (a : AlmostIn P C δ)
    (p₁ : commError P.starProjection X ≤ η) (c₁ : commError C.starProjection X ≤ η)
    (h : x ∈ extra P C) : ‖(extra P C)ᗮ.starProjection (X x)‖ ≤ 4*η*‖x‖ :=
  (a.distance _).trans (by linarith only [proj_motion c₁ (extra_le h),proj_off p₁ (extra_perp h)])

end

/-! Both off-diagonal blocks control the commutator, with no inverse-closure hypothesis. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem AlmostIn.off (a : AlmostIn P C δ) (e : 0 ≤ η)
    (p₁ : commError P.starProjection X ≤ η) (c₁ : commError C.starProjection X ≤ η)
    (h : x ∈ (extra P C)ᗮ) : ‖(extra P C).starProjection (X x)‖ ≤ 4*η*‖x‖ := by
  obtain ⟨v,hv,y,hy,z⟩ := extra_split h
  have f := a.decompose hv hy z
  have d : ‖v‖ + ‖y‖ ≤ 4*‖x‖ := by
    linarith only [f,P.norm_starProjection_apply_le x,Cᗮ.norm_starProjection_apply_le x]
  have k := mul_le_mul_of_nonneg_left d e
  have g := (proj_compare (extra_perp (P:=P) (C:=C)) (X v)).trans (proj_motion p₁ hv)
  have i := (proj_compare (extra_le (P:=P) (C:=C)) (X y)).trans (proj_off c₁ hy)
  subst x
  rw [map_add,map_add]
  exact (norm_add_le _ _).trans (by linarith only [k,g,i])

theorem two_sides (e : 0 ≤ η)
    (on : ∀ x ∈ P, ‖Pᗮ.starProjection (X x)‖ ≤ η*‖x‖)
    (off : ∀ x ∈ Pᗮ, ‖P.starProjection (X x)‖ ≤ η*‖x‖) :
    commError P.starProjection X ≤ 2*η := by
  let S := P.starProjection*op X-op X*P.starProjection
  have l (x : E) (h : x ∈ P) : ‖S x‖ ≤ η*‖x‖ := by
    change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _
    rw [starProjection_eq_self_iff.mpr h,norm_sub_rev]
    have v := on x h
    rw [starProjection_orthogonal] at v
    exact v
  have r (x : E) (h : x ∈ Pᗮ) : ‖S x‖ ≤ η*‖x‖ := by
    change ‖P.starProjection (X x)-X (P.starProjection x)‖ ≤ _
    rw [perp_zero h,map_zero,sub_zero]
    exact off _ h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖S x‖ ≤ _
  have u := (l _ (proj_mem P x)).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) e)
  have v := (r _ (proj_mem Pᗮ x)).trans
    (mul_le_mul_of_nonneg_left (Pᗮ.norm_starProjection_apply_le x) e)
  have f := (norm_add_le _ _).trans (add_le_add u v)
  rwa [← map_add,starProjection_add_starProjection_orthogonal,← two_mul,← mul_assoc] at f

end

/-! The exact nested exceptional spaces have commutator error at most nine times the larger input error. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

theorem orthogonal_projection_sum (sep : Q ≤ Pᗮ) :
    (P ⊔ Q : Submodule ℝ E).starProjection = P.starProjection + Q.starProjection := by
  ext x
  have f := orthogonal_parts sep (proj_mem (P ⊔ Q) x)
  rw [proj_nested le_sup_left,proj_nested le_sup_right] at f
  exact f.symm

theorem AlmostIn.extra_fixed (a : AlmostIn P C δ) (e : 0 ≤ η)
    (fp : Fixed D id P.starProjection η) (fc : Fixed D id C.starProjection η) :
    Fixed D id (extra P C).starProjection (8*η) := by
  intro X hx
  rw [show 8*η=2*(4*η) by ring]
  exact two_sides (by positivity)
    (fun _ h => a.motion (fp _ hx) (fc _ hx) h)
    (fun _ h => a.off e (fp _ hx) (fc _ hx) h)

theorem AlmostIn.merge_fixed (a : AlmostIn P C δ) (e : 0 ≤ η)
    (fp : Fixed D id P.starProjection η) (fc : Fixed D id C.starProjection η) :
    Fixed D id (mergeSpace P C).starProjection (9*η) := by
  intro X hx
  have f := a.extra_fixed e fp fc X hx
  rw [mergeSpace,orthogonal_projection_sum extra_perp,commError,add_mul,mul_add,
    add_sub_add_comm,show 9*η=η+8*η by ring]
  exact (norm_add_le _ _).trans (add_le_add (fp _ hx) f)

end

/-! Closure of nested exceptional spaces under the scalar operators. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem field_closed : forbidden J K P = P ↔
    (∀ x ∈ P, J x ∈ P) ∧ (∀ x ∈ P, K x ∈ P) := by
  constructor
  · intro eq
    have l : P.map J.toLinearMap ≤ P :=
      (show P.map J.toLinearMap ≤ forbidden J K P from le_trans le_sup_right le_sup_left).trans eq.le
    have r : P.map K.toLinearMap ≤ P :=
      (show P.map K.toLinearMap ≤ forbidden J K P from le_trans le_sup_left le_sup_right).trans eq.le
    exact ⟨fun _ hx => l ⟨_,hx,rfl⟩,fun _ hx => r ⟨_,hx,rfl⟩⟩
  rintro ⟨l,r⟩
  refine le_antisymm (sup_le (sup_le le_rfl ?_) (sup_le ?_ ?_)) (le_trans le_sup_left le_sup_left)
  · rintro _ ⟨x,hx,rfl⟩
    exact l x hx
  · rintro _ ⟨x,hx,rfl⟩
    exact r x hx
  · rintro _ ⟨x,hx,rfl⟩
    exact l _ (r x hx)

theorem extra_field (s : ScalarList J K) (f : forbidden J K P = P)
    (g : forbidden J K C = C) : forbidden J K (extra P C) = extra P C := by
  obtain ⟨j,k,_⟩ := field_skew s
  obtain ⟨l,r⟩ := field_closed.mp f
  obtain ⟨l',r'⟩ := field_closed.mp g
  exact field_closed.mpr
    ⟨fun x hx => ⟨skew_preserves_orthogonal j l hx.1,l' x hx.2⟩,
     fun x hx => ⟨skew_preserves_orthogonal k r hx.1,r' x hx.2⟩⟩

theorem merge_field (s : ScalarList J K) (f : forbidden J K P = P)
    (g : forbidden J K C = C) : forbidden J K (mergeSpace P C) = mergeSpace P C := by
  obtain ⟨l,r⟩ := field_closed.mp f
  obtain ⟨a,b⟩ := field_closed.mp (extra_field s f g)
  refine field_closed.mpr ⟨?_,?_⟩
  all_goals
    intro x hx
    obtain ⟨v,hv,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
  · exact Submodule.add_mem_sup (l _ hv) (a _ hy)
  · exact Submodule.add_mem_sup (r _ hv) (b _ hy)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
