/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEleventhDescentEnd
public import PowerGap.RankAllowance
public import PowerGap.ConjugateMoments

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Eleventh

/-! An integral base adapted to the dimension of the surviving block. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

structure Adjusted (t d u : ℕ) : Prop where
  big : 120000000 ≤ t
  low : t^29 ≤ u
  high : u^4 ≤ t^144
  floor : u^1503779*t^13564999 ≤ d
  top : d ≤ u^1503779*t^13565000
  ambient : d ≤ t^66459580

theorem fit_floor (g : ProbeSpace t) (big : 120000000 ≤ t) (p : 0 < x)
    (a : x^1503779*t^13565000 < d) :
    (x+1)^1503779*t^13564999 ≤ d := by
  have l : 2^1503779 ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_trans (by decide : 1503779 ≤ 10^160) g.1)).trans
      (Nat.pow_log_le_self 2 (by omega))
  refine le_trans ?_ a.le
  have w := Nat.pow_le_pow_left (show x+1 ≤ x*2 by omega) 1503779
  refine (Nat.mul_le_mul_right _ w).trans ?_
  rw [mul_pow,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  exact (Nat.mul_le_mul_right _ l).trans_eq (pow_succ' t 13564999).symm

theorem fit_ceiling (big : 120000000 ≤ t) (f : u^1503779*t^13564999 ≤ d)
    (hi : d ≤ t^66459580) : u^4 ≤ t^144 := by
  have tp : 0 < t := by omega
  have e : u^1503779 ≤ t^52894581 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos tp 13564999)
    rw [← pow_add]
    exact f.trans hi
  apply le_of_pow_le_pow_left₀ (by decide : (375944:ℕ) ≠ 0) (by omega)
  rw [← pow_mul,← pow_mul]
  by_cases a : 0 < u
  · exact (Nat.pow_le_pow_right a (by decide : 4*375944 ≤ 1503779)).trans
      (e.trans (Nat.pow_le_pow_right tp (by decide)))
  rw [show u=0 by omega,zero_pow (by decide : 4*375944 ≠ 0)]
  exact Nat.zero_le _

theorem adjust (g : ProbeSpace t) (big : 120000000 ≤ t) (lo : t^66199000 < d)
    (hi : d ≤ t^66459580) : ∃ u, Adjusted t d u := by
  have tp : 0 < t := by omega
  have m : ∃ x : ℕ, d ≤ x^1503779*t^13565000 := by
    exact ⟨d,(Nat.le_self_pow (by decide) d).trans
      (Nat.le_mul_of_pos_right _ (pow_pos tp _))⟩
  let u := Nat.find m
  have a : d ≤ u^1503779*t^13565000 := Nat.find_spec m
  have b : t^29 < u := by
    by_contra! e
    apply lo.not_ge
    refine (a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _))).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  have c : 0 < u-1 := by have := Nat.le_self_pow (by decide : 29 ≠ 0) t; omega
  have f : (u-1)^1503779*t^13565000 < d :=
    lt_of_not_ge (Nat.find_min m (show u-1 < u by omega))
  have r := fit_floor g big c f
  rw [Nat.sub_add_cancel (show 1 ≤ u by omega)] at r
  exact ⟨u,big,b.le,fit_ceiling big r hi,r,a,hi⟩

end

/-! The adjusted base gives room for the existing moment estimates. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.huge (a : Adjusted t d u) : 6000001 ≤ u :=
  le_trans (by have := a.big; omega : 6000001 ≤ t) ((Nat.le_self_pow (by decide) _).trans a.low)

theorem Adjusted.up (a : Adjusted t d u) (h : 144*i ≤ 4*j) : u^i ≤ t^j := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul,mul_comm i,pow_mul,← pow_mul t j 4]
  refine (Nat.pow_le_pow_left a.high _).trans ?_
  rw [← pow_mul,mul_comm j]
  exact Nat.pow_le_pow_right (by have := a.big; omega) h

theorem Adjusted.down (a : Adjusted t d u) (h : i ≤ 29*j) : t^i ≤ u^j := by
  refine le_trans ?_ (Nat.pow_le_pow_left a.low _)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by have := a.big; omega) h

theorem Adjusted.dim (a : Adjusted t d u) : d ≤ u^3000001 := by
  refine a.top.trans ((Nat.mul_le_mul_left _
    (a.down (by decide : 13565000 ≤ 29*1496222))).trans ?_)
  rw [← pow_add]

theorem Adjusted.floor_log (a : Adjusted t d u) : 1700000 ≤ Nat.log u d := by
  apply Nat.le_log_of_pow_le (by have := a.huge; omega)
  refine le_trans ?_ a.floor
  rw [show 1700000=1503779+196221 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (a.up (by decide))

theorem Adjusted.dim_pos (a : Adjusted t d u) : 0 < d := by
  have h : 0 < t := by have := a.big;omega
  have b : 0 < u := by have := a.huge;omega
  exact lt_of_lt_of_le (by positivity) a.floor

theorem Adjusted.top_log (a : Adjusted t d u) : Nat.log u d ≤ 2100000 := by
  apply le_of_not_gt
  intro k
  have h := Nat.pow_lt_pow_right (by have := a.huge;omega : 1 < u) k
  refine h.not_ge ((Nat.pow_log_le_self u a.dim_pos.ne').trans (a.top.trans ?_))
  rw [show 2100000=1503779+596221 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (a.down (by decide))

end

/-! Two-sided estimates for the order of the design in the adjusted base. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.order_low (a : Adjusted t d u) : t^13564000 ≤ momentOrder u d := by
  have y := a.huge
  have p := a.floor_log
  have q := a.top_log
  have k : Nat.log u d+1 ≤ 1503779+(powerLength u d+20)+2 := by
    unfold powerLength
    omega
  have b := a.floor.trans ((Nat.lt_pow_succ_log_self (by omega : 1 < u) d).le.trans
    (Nat.pow_le_pow_right (by omega) k))
  rw [pow_add u (1503779+(powerLength u d+20)) 2,pow_add u 1503779 (powerLength u d+20),mul_assoc] at b
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < u) 2)
  refine le_trans ?_ (Nat.le_of_mul_le_mul_left b (pow_pos (by omega) _))
  refine (Nat.mul_le_mul_left _ (a.up (by decide : 144*2 ≤ 4*999))).trans ?_
  rw [← pow_add]

theorem Adjusted.order_high (a : Adjusted t d u) : momentOrder u d ≤ t^13565000 := by
  have y := a.huge
  have p := a.floor_log
  have k : 1503779+(powerLength u d+20) ≤ Nat.log u d := by unfold powerLength; omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < u) 1503779)
  rw [momentOrder,← pow_add]
  exact (Nat.pow_le_pow_right (by omega) k).trans ((Nat.pow_log_le_self _ a.dim_pos.ne').trans a.top)

theorem Adjusted.fee (a : Adjusted t d u) : (tower t 26819870)⁻¹ ≤ (tower u 758469)⁻¹ := by
  apply inv_anti₀ (tower_pos _ _)
  rw [← height_cast,← height_cast]
  have tp : 0 < t := by have := a.big; omega
  have e : u^1503779 ≤ t^52894581 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos tp 13564999)
    rw [← pow_add]
    exact a.floor.trans a.ambient
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide)
    (grid_lower tp (by decide) e (by decide)))

end

/-! The exceptional field space is small enough for short unprojected rows. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Adjusted.rank (a : Adjusted t d u) (high : t^66199000 < d) (m : r ≤ t^66125000) :
    r ≤ u^(Nat.log u d-2000) := by
  have y := a.huge
  have k := a.floor_log
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < u) 2001)
  rw [← pow_add,show Nat.log u d-2000+2001=Nat.log u d+1 by omega]
  refine le_trans ?_ (Nat.lt_pow_succ_log_self (by omega : 1 < u) d).le
  refine (Nat.mul_le_mul m (a.up (by decide : 144*2001 ≤ 4*74000))).trans ?_
  rw [← pow_add]
  exact high.le

theorem Adjusted.small (a : Adjusted t d u) : 10*u^1+17 ≤ momentOrder u d := by
  have y := a.huge
  refine le_trans ?_ ((a.up (by decide : 144*2 ≤ 4*13564000)).trans a.order_low)
  rw [pow_one]
  nlinarith only [y]

theorem Adjusted.tight (a : Adjusted t d u) : 2*(power u 2)⁻¹ ≤ 1/10^40 := by
  have b : 120000000 ≤ t := a.big
  have e : 2*10^40 ≤ u^2 := le_trans (by decide : 2*10^40 ≤ 120000000^58)
    ((Nat.pow_le_pow_left b _).trans (a.down (by decide)))
  rw [← div_eq_mul_inv,div_le_div_iff₀ (power_pos a.huge _) (by norm_num : (0:ℝ) < 10^40),
    one_mul,power]
  exact_mod_cast e

end

/-! The original law with the adjusted moment order. -/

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

theorem FieldDesign.adjusted (m : FieldDesign t p D T J K Q law η)
    (a : Adjusted t (finrank ℝ E) u) : MomentLaw law u Q J K := by
  intro V v I _ r x y z w
  exact (m.test V v (r.trans (a.order_high.trans
    (Nat.pow_le_pow_right (by have := a.big; omega) (by decide)))) x y z w).trans a.fee

theorem FieldDesign.diffs (m : FieldDesign t p D T J K Q law η)
    (one : 1 ∈ D) (sym : D⁻¹=D) {x : Mark E} (h : x ∈ (symLaw law).atoms) :
    x.2 ∈ D^(2*reachField η (tower t 26829870)) := by
  obtain ⟨k,u,l⟩ := m.short
  obtain ⟨b,c⟩ := mem_marks.mp (sym_short sym u h)
  exact pow_subset_pow_right one (b.trans (Nat.mul_le_mul_left 2 l)) c

theorem FieldDesign.short_rows [Nontrivial E]
    (m : FieldDesign t p D T J K Q law η)
    (a : Adjusted t (finrank ℝ E) u) (high : t^66199000 < finrank ℝ E)
    (s : ScalarList J K) (x : ‖M‖ ≤ 1) (z : ‖N‖ ≤ 1) :
    (symLaw law).mean (scaledErrors u 1 2 (units4 J K) M N) ≤ 1/2 := by
  have v := a.floor_log
  have i : power u (Nat.log u (finrank ℝ E)) ≤ dR E :=
    Nat.cast_le.mpr (Nat.pow_log_le_self u a.dim_pos.ne')
  have r : dR Q ≤ power u (Nat.log u (finrank ℝ E)-2000) :=
    Nat.cast_le.mpr (a.rank high m.rank)
  have f := rank_allowance (s:=Nat.log u (finrank ℝ E)-3000) a.huge i r (dR_nonneg Q)
    (by omega)
  exact relaxed_errors a.huge a.dim (m.adjusted a).sym (reversible_sym _) s x z a.small i f
    (by omega)

end

/-! The two short loop equations for one relative draw. -/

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

open scoped commutatorElement

theorem read_short {A B : MomentGrid} (h : Meets (u^1) (2*(power u 2)⁻¹) A B)
    (a : Adjusted t n u) : Meets 2 (1/10^40) A B := by
  have k : 2 ≤ u^1 := by rw [pow_one]; have := a.huge; omega
  intro m ml
  exact (sum_le_sum_of_subset_of_nonneg (range_mono k) (fun _ _ _ => norm_nonneg _)).trans
    ((h m (ml.trans k)).trans (mul_le_mul_of_nonneg_right a.tight (by positivity)))

theorem square_rows [Nontrivial E] (s : ScalarList J K) (a : Adjusted t n u)
    (x : Commute J (op X)) (v : Commute J (op Y))
    (p : scaledErrors u 1 2 (units4 J K) (op X) (adjoint (op X)) Y ≤ 1) :
    SquaresBias 2 (1/10^40) J X ⁅X,Y⁆ := by
  obtain ⟨l,r⟩ := read_errors a.huge p
  have j := (field_skew s).1
  have z := commute_adj x j
  exact commutator_step s v le_rfl (by norm_num)
    (read_short (l.meets s x (commute_spun v j z)) a)
    (read_short (reversed_equations s x z v r) a)

end

/-! Cost of a commutator with a relative draw from the short law. -/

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

open scoped commutatorElement

omit [FiniteDimensional ℝ E] in
theorem range_comm (big : 120000000 ≤ t) (o : 1 ∈ D) (sym : D⁻¹ = D)
    (r : 0 < n) (h : 3 ≤ l)
    (x : X ∈ normalRange D T q (heightN t l*n)) (y : Y ∈ D^(2*q)) :
    ⁅X,Y⁆ ∈ normalRange D T q (heightN t (l+1)*n) := by
  have m := range_mul o x (range_act o sym (range_inv sym x) y)
  rw [commutatorElement_def,mul_assoc X Y,mul_assoc X (Y*X⁻¹)]
  refine range_le o ?_ m
  have w := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t l)) (by omega)
    (by omega : l < l+1) (by decide : 6 ≤ 80000))
  rw [mul_assoc] at w
  have p := Nat.mul_pos (height_pos t l) r
  omega

end

/-! The squaring assertion follows from the existing field design. -/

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

theorem FieldDesign.square (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (g : ProbeSpace t) (pn : 0 < n) :
    SquareStep (relatives s B) T J t n (reachField η (tower t 26829870)) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨u,a⟩ := adjust g z.big z.high z.dim
  intro l h _ X x
  have b := m.short_rows a z.high z.units (norm_op X)
    (show ‖adjoint (op X)‖ ≤ 1 by rw [adj_op_inv]; exact norm_op _)
  obtain ⟨w,r,c,_⟩ := one_atom_pair (fun _ => scaledErrors_nonneg a.huge _ _)
    (fun _ => scaledErrors_nonneg a.huge _ _) b b
  have y := m.diffs o (relatives_inv s B) r
  exact ⟨_,range_comm z.big o (relatives_inv s B) pn (by omega) x y,
    square_rows z.units a (word_central z.left (in_range.mp x).1) (word_central z.left y) c⟩

end

end Eleventh
end Front
end BGT.Gap.Power.Rotations
