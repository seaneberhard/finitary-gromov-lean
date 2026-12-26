/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NearLongDesignAscent
public import PowerGap.NearLongOneRemoval
public import PowerGap.NearLongPrelude
public import PowerGap.NearLongRayScore
public import PowerGap.NearLongSampleSelection
public import PowerGap.NearLongShellCost
public import PowerGap.NearLongStableSum

/-! On an exceptional space fixed pointwise to tolerance δ, the squared displacement costs O(δ²). -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 1200000

omit [DecidableEq (Rot E)]

theorem step_identity (X Y U : Rot E) :
    tau (defect Y*spun (defect X) U) = ‖frame ((op Y-1)*op U*(op X⁻¹-1))‖^2 := by
  rw [← defect_inv X,frame_square,transpose_mul,transpose_mul,mul_assoc,
    tau_comm (adjoint (op X⁻¹-1)),mul_assoc (adjoint (op U)) (adjoint (op Y-1)),
    mul_assoc (op Y-1),← mul_assoc (adjoint (op Y-1)),defect_right,
    mul_assoc (adjoint (op U)),tau_comm (adjoint (op U))]
  simp only [spun,defect,mul_assoc]

theorem step_input [Nontrivial E] (h : ∀ v ∈ P, ‖X v-v‖ ≤ δ*‖v‖) (p : 0 ≤ δ) :
    ‖frame (P.starProjection*(op X⁻¹-1))‖^2 ≤ δ^2 := by
  rw [← ray_frame_adjoint,transpose_mul,map_sub,adj_op_inv,inv_inv,adjoint_one,proj_adj]
  refine pow_le_pow_left₀ (norm_nonneg _) ((frame_small _).trans ?_) _
  refine opNorm_le_bound _ p fun v => ?_
  exact (h _ (P.starProjection_apply_mem v)).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le _) p)

theorem step_half (M : E →L[ℝ] E) :
    ‖frame ((1/2:ℝ) • M)‖^2 = (1/4:ℝ)*‖frame M‖^2 := by
  rw [frame,vec_smul,smul_comm,← frame,norm_smul,Real.norm_of_nonneg (by norm_num),mul_pow]
  ring

omit [FiniteDimensional ℝ E] in
theorem step_bound (Y : Rot E) : ‖(1/2:ℝ) • (op Y-1)‖ ≤ 1 := by
  have b : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by simpa only [map_one] using norm_op (1 : Rot E)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith only [norm_sub_le (op Y) 1,norm_op Y,b]

theorem step_discard (B : E →L[ℝ] E) (p : ‖B‖ ≤ 1) (U : Rot E)
    (small : ‖frame (P.starProjection*C)‖^2 ≤ δ^2) :
    ‖frame (B*op U*C)‖^2 ≤ 2*‖frame (B*op U*(Pᗮ.starProjection*C))‖^2 + 2*δ^2 := by
  have v := (ray_frame_left (mul_small p (norm_op U)) _).trans small
  let x := frame (B*op U*C)
  let y := frame (B*op U*(P.starProjection*C))
  have e : frame (B*op U*(Pᗮ.starProjection*C)) = x-y := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,sub_mul,one_mul,mul_sub,frame_sub]
  rw [e]
  change ‖x‖^2 ≤ _
  change ‖y‖^2 ≤ _ at v
  have a := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2
  rw [sq_abs] at a
  nlinarith only [v,a,sq_nonneg (‖x‖-2*‖y‖)]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! Mix the squared displacement of a letter that almost fixes the exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)] in
theorem step_mean (law : Law E) (B : E →L[ℝ] E) (p : ‖B‖ ≤ 1)
    (small : ‖frame (P.starProjection*C)‖^2 ≤ δ^2) :
    law.mean (fun U => ‖frame (B*op U*C)‖^2) ≤
      2*law.mean (fun U => ‖frame (B*op U*(Pᗮ.starProjection*C))‖^2)+2*δ^2 := by
  rw [← expect_scale,← law.mean_const (2*δ^2),← Law.mean_add]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (step_discard _ p i.2 small) (law.pos _ hi)

omit [DecidableEq (Rot E)] in
theorem step_law [Nontrivial E] (big : 6000001 ≤ t) (h : MomentLaw law t Q J K)
    (sym : Reversible law) (u : ScalarList J K) (dim : 8*finrank ℝ Q + 8 ≤ finrank ℝ E)
    (b : ‖B‖ ≤ 1) (small : ‖frame ((forbidden J K Q).starProjection*C)‖^2 ≤ r^2)
    (size : ‖frame C‖^2 ≤ r) (dust : dR E*(tower t 629673)⁻¹ ≤ r) :
    law.mean (fun U => ‖frame (B*op U*C)‖^2) ≤ 4*r*‖frame B‖^2+4*r^2 := by
  let P := forbidden J K Q
  have l := ray_operator (C := Pᗮ.starProjection*C) big h u dim b
    (fun x => Pᗮ.starProjection_apply_mem (C x))
  rw [sym (fun U => ‖frame (B*op U*(Pᗮ.starProjection*C))‖^2)] at l
  have a := (ray_frame_left Pᗮ.starProjection_norm_le C).trans size
  have e := mul_le_mul a (add_le_add (le_refl (2*‖frame B‖^2)) dust)
    (add_nonneg (by positivity) (mul_nonneg (dR_nonneg _) (inv_pos.mpr (tower_pos _ _)).le))
    ((sq_nonneg _).trans size)
  refine (step_mean law _ b small).trans ?_
  change 2*law.mean (fun U => ‖frame (B*op U*(Pᗮ.starProjection*C))‖^2)+_ ≤ _
  linarith only [l.trans e]

variable [Finite I]

theorem step_good (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (h : ∀ v ∈ forbidden J K Q, ‖X v-v‖ ≤ r*‖v‖)
    (size : ‖vector X‖^2 ≤ r) (dust : dR E*(tower t 629673)⁻¹ ≤ r) : StepMix law r X := by
  let := Ready.nontrivial p
  intro Y
  have g : ‖frame (op X⁻¹-1)‖^2 ≤ r := by
    rw [frame_square,defect_right,defect_inv,defect_trace]
    exact size
  have m := step_law big d.moments d.sym p.units (ray_capacity p d)
    (step_bound Y) (step_input h ((sq_nonneg _).trans size)) g dust
  simp only [smul_mul_assoc,step_half,← vector_eq] at m
  rw [expect_scale] at m
  simp only [step_identity]
  linarith only [m]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! The first increase can save one quarter of the separation exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

variable [Finite I]

theorem step_rise {x H y d : ℕ} (big : 6000001 ≤ t) (small : 3*d+11 ≤ x)
    (large : d ≤ 45675) (heq : H = 2*d+10) (yeq : x = y+d)
    (low : invPower t x ≤ ρ) (high : ρ < invPower t y)
    (p : Ready big i h S R J K) (lawful : Design law Q q t i h S R J K)
    (frozen : ∀ X ∈ D, ∀ v ∈ forbidden J K Q, ‖X v-v‖ ≤ (tower t 9)⁻¹*‖v‖)
    (fit : x+d+10 ≤ 950001) :
    FeasibleOn law D q (coarseBlock t q) ρ (invPower t y) := by
  have tp : 0 < t := by omega
  have u := pow_le_pow_left₀ (invPower_pos big _).le low 2
  have v := pow_le_pow_left₀ ((invPower_pos big _).le.trans low) high.le 2
  rw [sq (invPower _ _),invPower_mul] at u v
  have mv (z : ℕ) (p : H ≤ z) : (↑(t^H:ℕ):ℝ)*invPower t z = invPower t (z-H) := by
    have a := scale_move big H (z-H)
    rwa [Nat.add_sub_of_le p] at a
  have v' := v.trans (invPower_mono big (by omega : x+d+10 ≤ y+y))
  refine ⟨invPower t (x+d+10),t^H,?_,v',by positivity,?_,?_,?_,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right tp (by omega))⟩
  · intro X hx size
    refine step_good p lawful (fun a ha => (frozen X hx a ha).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) ?_ ?_
    · exact inv_anti₀ (power_pos big _) (polynomial_le_tower big (by omega) _ (by decide))
    · exact size.trans ((mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 4)).trans
        (invPower_gain big (by omega) (by norm_num)))
    refine le_trans ?_ (invPower_mono big fit)
    rw [invPower,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul]
    refine le_trans ?_ (polynomial_le_tower (k := 1900002) big (by decide) _ (by decide))
    have e := Nat.mul_le_mul p.dim (le_refl (t^950001))
    rw [← pow_add] at e
    unfold dR power
    exact_mod_cast e
  · rw [mul_assoc,mv _ (by omega)]
    exact (million_shift big (by omega : 0+2 ≤ x+d+10-H)).trans (by simp [invPower,power])
  · rw [mul_assoc,sq (invPower _ _),invPower_mul,mv _ (by omega)]
    exact (million_shift big (by omega : x+x+2 ≤ (x+d+10+(x+d+10))-H)).trans u
  rw [sq (invPower _ _),invPower_mul]
  have a := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (t^H))
  rw [mv _ (by omega)] at a
  exact (million_shift big (by omega : x+x-H+2 ≤ y+y)).trans a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! A large subpacking whose differences fix the chosen exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W X Y Z : Rot E} {B M A C J K : E →L[ℝ] E} {law : Law E} {r : ℝ}
  {P Q : Submodule ℝ E}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t i h k : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)] in
theorem step_partition (g : I → ℕ) (large : (s.image g).card*N < s.card) :
    ∃ a ⊆ s, N < a.card ∧ ∀ x ∈ a, ∀ y ∈ a, g x = g y := by
  classical
  by_contra bad
  have step (b) (_ : b ∈ s.image g) : (s.filter (fun i => g i = b)).card ≤ N :=
    le_of_not_gt fun more => bad ⟨_,filter_subset _ _,more,fun x hx y hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  apply large.not_ge
  rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, g x ∈ s.image g from fun x hx => mem_image_of_mem g hx)]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum step

variable [Finite I]

theorem step_record (p : Ready big i h S R J K) (sub : s ⊆ S)
    (many : 2^(finrank ℝ E*t^768195) < s.card)
    (rank : finrank ℝ P ≤ 4*t^(splitSize t (finrank ℝ E)))
    (stable : Fixed (relatives S R) id P.starProjection (blockTrack t i h*tower t 629737)) :
    ∃ a ⊆ s, 2^(finrank ℝ E*t^768194) < a.card ∧
      ∀ X ∈ relatives a R, ∀ v ∈ P, ‖X v-v‖ ≤ (tower t 9)⁻¹*‖v‖ := by
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  let F := fun a => (R x)⁻¹*R a
  have f : Fixed s F P.starProjection (tower t 629645)⁻¹ := by
    intro a ha
    have y := stable (F a) (mem_image.mpr ⟨(x,a),mem_product.mpr ⟨sub hx,sub ha⟩,rfl⟩)
    refine y.trans ((mul_le_mul_of_nonneg_left (tower_mono big (by decide : 629737 ≤ 629745))
      (turn_positive big i h).le).trans (turn_tiny big p.index p.stage))
  have v := stable_charge big (Nat.zero_le (t^768139)) (stable_square big p.rank rank)
  rw [zero_mul,mul_zero,add_zero] at v
  obtain ⟨g,b,l⟩ := record f (inv_pos.mpr (tower_pos _ _)).le (freeze_precision big) v
  have u : finrank ℝ E*t^768168+finrank ℝ E*t^768194 ≤ finrank ℝ E*t^768195 := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (power_add (by omega) (by decide) (by decide))
  obtain ⟨a,inc,large,same⟩ := step_partition g
    ((Nat.mul_le_mul_right (2^(finrank ℝ E*t^768194)) b).trans_lt (by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) u).trans_lt many))
  refine ⟨a,inc,large,?_⟩
  intro X hX z hz
  obtain ⟨⟨y,w⟩,h,rfl⟩ := mem_image.mp hX
  obtain ⟨hy,hw⟩ := mem_product.mp h
  have m := l w (inc hw) y (inc hy) (same w hw y hy) ⟨z,hz⟩
  change ‖(R x).symm (R w z)-(R x).symm (R y z)‖ ≤ (tower t 9)⁻¹*‖z‖ at m
  rw [← map_sub,LinearIsometryEquiv.norm_map] at m
  change ‖(R y).symm (R w z)-z‖ ≤ _
  rwa [← (R y).norm_map ((R y).symm (R w z)-z),map_sub,LinearIsometryEquiv.apply_symm_apply]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! First increase the separation of letters fixing the exceptional space. Then use uniform mixing. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

omit [Finite I] in
/-- Reserve three short steps before using equal decrements. The distance
to the available mixing scale doubles at each of those steps. -/
theorem stair_three {l x w z u : ℕ} (big : 6000001 ≤ t)
    (small : 800 ≤ z) (large : z ≤ 96000) (fit : z+(z+199)/200+10 ≤ w)
    (left : x+u = z+(z+199)/200) (right : 2^j*u = 8*((z+199)/200))
    (dp : 0 < l)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (diff : relatives S R ⊆ D)
    (short : ∀ U ∈ law.atoms, U.2 ∈ D^(2*q)) (mix : Mixes law (invPower t w))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(l*t^(k+5*(33+j))) < s.card) :
    ∃ f ⊆ D^(stairLength t q (32+j)), Apart f (invPower t 100) ∧ 2^(l*t^k) < f.card := by
  induction j generalizing I R S D s q x u with
  | zero =>
    rw [pow_zero,one_mul] at right
    exact stair_amplify (d := x/37) (j := 32) (k := k) big
      (by omega) (by omega) (by omega) (by omega)
      (by omega : x+x/37+10 ≤ w) (by omega) (by omega) dp
      one sym diff short mix sub sep many
  | succ j ih =>
    rw [pow_succ,mul_assoc] at right
    have ub : 2*u ≤ 8*((z+199)/200) :=
      (Nat.le_mul_of_pos_left (2*u) (by positivity : 0 < (2:ℕ)^j)).trans_eq right
    let y := x-u
    have eq : x = y+u := by unfold y; omega
    let m := coarseBlock t q
    have lm : 2*q+1 ≤ m := block_short big q
    obtain ⟨a,sa,fa,ca⟩ := amplify (invPower_pos big y) (invPower_pos big x)
      (scale_span big (by omega) (by omega)) one sym (by omega : 1 ≤ m) diff short
      (fun _ lo hi => stair_shell big (by omega) (by omega : u ≤ 2750) rfl eq
        (by omega : x+u+10 ≤ w) lo hi mix q) sub sep
      ((pack_cost big dp (by omega : k+5*(33+j)+5 ≤ k+5*(33+(j+1)))).trans_lt many)
    let A := D^(m+m)
    have ha : 1 ∈ A := one_mem_pow one
    have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
    have v : ∀ U ∈ law.atoms, U.2 ∈ A^(2*1) := by
      intro r hr
      rw [show 2*1=1+1 by decide,pow_add,pow_one]
      simpa using mul_mem_mul (show r.2 ∈ A from pow_subset_pow_right one
        (by omega : 2*q ≤ m+m) (short _ hr)) ha
    have sep₂ : Separated id a (invPower t y) := fa
    obtain ⟨f,sf,af,cf⟩ := ih (x := y) (u := 2*u) (by omega) right
      ha ia (relatives_block sym sa) v Subset.rfl sep₂ ca
    refine ⟨f,sf.trans ?_,af,cf⟩
    unfold A
    rw [← pow_mul]
    exact pow_subset_pow_right one (stair_length big q (32+j))

theorem step_amplify {x y : ℕ} (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (small : 1200 ≤ x) (large : x ≤ 96000) (eq : y = x-min 45675 ((x-11)/3))
    (mix : Mixes law (invPower t (y+(y+199)/200+10)))
    (sub : s ⊆ S) (sep : Separated R s (invPower t x))
    (many : 2^(finrank ℝ E*t^768195) < s.card) (j : ℕ) :
    ∃ f ⊆ (relatives S R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^768009) < f.card := by
  let := Ready.nontrivial p
  let D := relatives S R
  have one : 1 ∈ D := Ready.has_one p
  have sym : D⁻¹ = D := relatives_inv _ _
  have short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q) := fun _ => atom_word p d
  obtain ⟨u,inc,bound,frozen⟩ := step_record p sub many
    ((forbidden_rank J K Q).trans (Nat.mul_le_mul_left _ d.rank)) d.stable
  have diff : relatives u R ⊆ D := by
    intro W hw
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨sub (inc ha),sub (inc hb)⟩,rfl⟩
  have apart : Separated R u (invPower t x) :=
    fun a ha b hb => sep a (inc ha) b (inc hb)
  let m := coarseBlock t q
  have lm : 2*q+1 ≤ m := block_short big q
  obtain ⟨a,sa,fa,ca⟩ := amplify_on (invPower_pos big y) (invPower_pos big x)
    (scale_span big (by omega) (by omega)) one sym (by omega : 1 ≤ m) diff short
    (fun _ lo hi => step_rise (d := min 45675 ((x-11)/3)) big (by omega) (by omega) rfl (by omega)
      lo hi p d frozen (by omega)) Subset.rfl apart
    ((pack_cost big finrank_pos (by decide : 768189+5 ≤ 768194)).trans_lt bound)
  let A := D^(m+m)
  have ha : 1 ∈ A := one_mem_pow one
  have ia : A⁻¹ = A := by unfold A; rw [← inv_pow,sym]
  have v : ∀ u ∈ law.atoms, u.2 ∈ A^(2*1) := by
    intro z hz
    rw [show 2*1=1+1 by decide,pow_add,pow_one]
    simpa using mul_mem_mul (show z.2 ∈ A from pow_subset_pow_right one
      (by omega : 2*q ≤ m+m) (short _ hz)) ha
  have sep₂ : Separated id a (invPower t y) := fa
  obtain ⟨f,sf,af,cf⟩ := stair_three (j := 3) (z := y) (u := (y+199)/200) (k := 768009) big
    (by omega) (by omega) le_rfl rfl rfl
    finrank_pos ha ia (relatives_block sym sa) v mix Subset.rfl sep₂ ca
  refine ⟨f,sf.trans ?_,af,cf⟩
  unfold A
  rw [← pow_mul]
  exact pow_subset_pow_right one ((stair_length big q 35).trans
    (orbit_poly big q j (183101+36*91551) (by decide)))

end Sampling
end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! Successive short signed products give an alphabet at the required separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem stair_letters (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (j : ℕ) :
    ∃ f ⊆ (relatives S R)^(orbitLength t q j), Apart f (invPower t 100) ∧
      2^(finrank ℝ E*t^768009) < f.card := by
  let := Ready.nontrivial p
  obtain ⟨e,sc⟩ := locate_block big
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide)).trans p.rank) p.dim
  let x := max 1200 ((e-768195)/2+10)
  have l := sc.lo
  have h := sc.hi
  have low : 1200 ≤ x := by unfold x; omega
  have high : x ≤ 91201 := by unfold x; omega
  have u : 2*(invPower t x)^2 ≤ invPower t (e+1-768189) := by
    rw [sq,invPower_mul]
    exact invPower_gain big (by unfold x; omega) (by norm_num)
  obtain ⟨s,ss,large,far⟩ := Ready.scaled_packing (u := e+1-768189)
    (sc.upto.trans (Nat.pow_le_pow_right (by omega) (by omega))) p (invPower_pos big _) u
  exact step_amplify p d low (by omega) rfl
    (all_scales p d sc.lower (by rw [sc.split_eq]; unfold x Rotations.NearLong.splitAt; split <;> omega)) ss far large j

end Sampling
end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! Translate a cluster of the orbit by the amplified packing to force a uniform variance floor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem coarse_ceiling (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (ep : 0 < ε) (coarse : ε ≤ invPower t 100)
    (fine : 2*fixedFine t ≤ fixedS t) (gap : 4*fixedFine t ≤ ε)
    (size : c.card ≤ 2^k*a.card) (budget : k+1 ≤ finrank ℝ E*t^768009) :
    ε^2/32 < 1-meanScore a := by
  let := Ready.nontrivial p
  by_contra! high
  obtain ⟨f,sf,large,diam⟩ := half_diameter ne ep high
  obtain ⟨s,ss,ap,more⟩ := stair_letters p d j
  have far : Apart f (fixedS t) := o.apart.restrict (sf.trans sub)
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count (A := id) (ap.mono coarse) far diam fine gap ?_
    intro y hy X hx
    apply o.net.covers
    refine pow_subset_pow_right (Ready.has_one p)
      (show orbitLength t q j+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add]
    exact mul_mem_mul (ss hy) (o.words (sub (sf hx)))
  have z := (cost.trans size).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_succ] at z
  have fp : 0 < f.card := Nat.pos_of_mul_pos_left (ne.card_pos.trans_le large)
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fp).not_ge z

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! Iteration inside a fixed separated orbit. The ambient net, dimension, word length and resolution never change. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem score_path_at (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {r₀ : ℕ} (low' : 1 ≤ r₀) (top : r₀ ≤ 766999)
    (prec : 64*(dR Q+1)*(dR E)⁻¹ ≤ invPower t r₀)
    (o : LargeOrbit (relatives S R) t q j b c) (seed : u ≤ meanScore b)
    (positive : 10*invPower t r₀ ≤ u) (ep : 0 < ε) (tiny : ε ≤ invPower t 100)
    (gap : 4*fixedFine t ≤ ε) (price : c.card ≤ 2^k*b.card)
    (budget : ∀ w ≤ n, charges t k w+1 ≤ finrank ℝ E*t^768009)
    (vp : 0 ≤ v) (low : v ≤ ε^2/32) (slack : 40000*invPower t r₀ ≤ u*v) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧ u ≤ meanScore f ∧
      ((1999/1000)^n*u)*(1-meanScore f) ≤ meanScore f := by
  induction n with
  | zero =>
    have up := (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (invPower_pos big r₀).le).trans positive
    refine ⟨b,Subset.rfl,o.nonempty (Ready.has_one p),price,seed,?_⟩
    rw [pow_zero,one_mul]
    exact (mul_le_of_le_one_right up (sub_le_self _ (meanScore_nonneg _))).trans seed
  | succ n ih =>
    obtain ⟨a,r,h,z,y,g⟩ := ih (fun w e => budget w (by omega))
    have ce := Sampling.coarse_ceiling p d o r h ep tiny (last_room big (t^32)) gap z (budget n (by omega))
    obtain ⟨f,s,m,l,w⟩ := Design.ascend_at p d low' top prec o r h z (positive.trans y)
    have gain := score_odds (meanScore_nonneg a) (low.trans_lt ce) (meanScore_le m)
      (invPower_pos big _).le y vp slack w g
    refine ⟨f,s.trans r,m,l,gain.1,?_⟩
    rw [pow_succ' (1999/1000:ℝ),mul_assoc _ _ u]
    exact gain.2

theorem score_path (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (seed : u ≤ meanScore b)
    (positive : 10*invPower t 2000 ≤ u) (ep : 0 < ε) (tiny : ε ≤ invPower t 100)
    (gap : 4*fixedFine t ≤ ε) (price : c.card ≤ 2^k*b.card)
    (budget : ∀ w ≤ n, charges t k w+1 ≤ finrank ℝ E*t^768009)
    (vp : 0 ≤ v) (low : v ≤ ε^2/32) (slack : 40000*invPower t 2000 ≤ u*v) :
    ∃ f ⊆ b, f.Nonempty ∧ c.card ≤ 2^charges t k n*f.card ∧ u ≤ meanScore f ∧
      ((1999/1000)^n*u)*(1-meanScore f) ≤ meanScore f :=
  score_path_at p d (by decide) (by decide) (Design.accurate p d) o seed positive ep tiny gap
    price budget vp low slack

theorem score_limit (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (seed : u ≤ meanScore b)
    (positive : 10*invPower t 2000 ≤ u) (ep : 0 < ε) (tiny : ε ≤ invPower t 100)
    (gap : 4*fixedFine t ≤ ε) (price : c.card ≤ 2^k*b.card)
    (budget : ∀ w ≤ n, charges t k w+1 ≤ finrank ℝ E*t^768009)
    (vp : 0 ≤ v) (low : v ≤ ε^2/32) (slack : 40000*invPower t 2000 ≤ u*v) :
    (1999/1000)^n*(u*v) ≤ 1 := by
  obtain ⟨a,r,h,z,_,g⟩ := score_path p d o seed positive ep tiny gap price budget vp low slack
  have ce := Sampling.coarse_ceiling p d o r h ep tiny (last_room big (t^32)) gap z (budget n le_rfl)
  have up := (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (invPower_pos big 2000).le).trans positive
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (low.trans ce.le) (by positivity)).trans (g.trans (meanScore_le h))

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! A nonnegative kernel given by squared inner products preserves a common lower bound on projection. No sign condition is imposed on the original pairings. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem paired_sum (f : I → E) (s : Finset I) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪f i,f j⟫ := by
  simp_rw [← inner_sum]
  rw [← sum_inner,real_inner_self_eq_norm_sq]
  positivity

theorem projected_mean (x : I → E) (g : I → F) (v : E) (s : Finset I)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫) :
    ‖v‖^2/4*(∑ i ∈ s, ∑ j ∈ s, ⟪g i,g j⟫^2) ≤
      ∑ i ∈ s, ∑ j ∈ s, ⟪x i,x j⟫*⟪g i,g j⟫^2 := by
  let y := fun i => x i - (1/2:ℝ) • v
  let z := fun i => y i ⊗ₜ[ℝ] (g i ⊗ₜ[ℝ] g i)
  have h := paired_sum z s
  simp only [z,inner_tmul,← sq] at h
  apply sub_nonneg.mp
  simp_rw [Finset.mul_sum,← sum_sub_distrib]
  refine h.trans (sum_le_sum fun i hi => sum_le_sum fun j hj => ?_)
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold y
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (x j) v]
  linarith only [dir i hi,dir j hj]

theorem frame_rank [FiniteDimensional ℝ F] (g : I → F) (s : Finset I)
    (unit : ∀ i ∈ s, ‖g i‖ = 1) :
    (s.card:ℝ)^2 ≤ finrank ℝ F * ∑ i ∈ s, ∑ j ∈ s, ⟪g i,g j⟫^2 := by
  have h := power_rank (stdOrthonormalBasis ℝ F) 1 unit
  simpa only [Sym.card_sym_eq_choose,Fintype.card_fin,Nat.add_sub_cancel,Nat.choose_one_right,mul_one] using h

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! Extract many labels above a threshold and group complex phases. The index type of the original finite set can be infinite. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem positive_fraction {f : I → ℝ} (ne : s.Nonempty)
    (pos : 0 < N) (rp : 0 ≤ r) (small : ∀ i ∈ s, f i ≤ 1)
    (high : r+(N:ℝ)⁻¹ ≤ 𝔼 i ∈ s, f i) :
    ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*u.card ∧ ∀ i ∈ u, r ≤ f i := by
  classical
  let u := s.filter fun i => r ≤ f i
  have z := sum_le_sum (s := s) (f := f)
    (g := fun i => r + if r ≤ f i then (1:ℝ) else 0) (by
      intro i hi
      split_ifs with h
      · exact (small i hi).trans (le_add_of_nonneg_left rp)
      rw [add_zero]; exact (not_le.mp h).le)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,← card_mul_expect] at z
  have t : (s.card:ℝ)*(N:ℝ)⁻¹ ≤ u.card := by
    change (s.card:ℝ) * _ ≤ _ + (u.card:ℝ) at z
    linarith only [z,mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) s.card)]
  rw [← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr pos),mul_comm] at t
  have h : s.card ≤ N*u.card := by exact_mod_cast t
  exact ⟨u,filter_subset _ _,card_pos.mp (Nat.pos_of_mul_pos_left
    (ne.card_pos.trans_le h)),h,fun _ l => (mem_filter.mp l).2⟩

theorem complex_cell (ne : s.Nonempty) (f : I → ℂ) (bd : ∀ i ∈ s, ‖f i‖ ≤ 1) (l : ℕ) :
    ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ 2^((l+3)*2)*u.card ∧
      ∀ i ∈ u, ∀ j ∈ u, ‖f i-f j‖ ≤ ((2:ℝ)^l)⁻¹ := by
  classical
  let Z := fun _ : ↥s => (0:ℝ)
  have cost := unit_family_cost s.attach (fun x => f x.val)
    (fun x _ => bd _ x.property) l
  rw [Complex.finrank_real_complex] at cost
  have n : s.attach.Nonempty := card_pos.mp (by rw [card_attach]; exact ne.card_pos)
  obtain ⟨a,_,good,price,agree⟩ := select_data n (by positivity) cost Z (-1)
  have cheap := (card_le_cost (s := s.attach) (A := Z)
    (ρ := -1) (fun _ _ _ _ _ => by unfold Z; norm_num)).trans
      (price.trans (Nat.mul_le_mul_left _ (cost_le_card _ _ _)))
  refine ⟨a.image Subtype.val,?_,good.image _,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  · rw [card_image_of_injective _ Subtype.val_injective]
    rwa [card_attach] at cheap
  intro i hi j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  exact agree k hk m hm

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! Select a row and then many columns in that row while retaining positive scores. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem rich_row (ne : s.Nonempty) (r : ℝ) (f : I → I → ℝ)
    (high : r*(s.card:ℝ)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, f i j) :
    ∃ i ∈ s, r ≤ 𝔼 j ∈ s, f i j := by
  apply exists_le_of_le_expect ne
  have p := Nat.cast_pos (α := ℝ) |>.mpr ne.card_pos
  apply le_of_mul_le_mul_left _ p
  apply le_of_mul_le_mul_left _ p
  rw [card_mul_expect,Finset.mul_sum]
  simp_rw [card_mul_expect]
  exact le_trans (le_of_eq (by ring)) high

theorem many_projections (ne : s.Nonempty) (pos : 0 < N)
    (r0 : 0 ≤ r) (small : ∀ i ∈ s, ∀ j ∈ s, ⟪x i,x j⟫ ≤ 1)
    (mean : r*2*(s.card:ℝ)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪x i,x j⟫)
    (eps : (N:ℝ)⁻¹ ≤ r) :
    ∃ i ∈ s, ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*u.card ∧ ∀ j ∈ u, r ≤ ⟪x i,x j⟫ := by
  obtain ⟨i,hi,h⟩ := rich_row ne _ _ mean
  exact ⟨i,hi,positive_fraction ne pos r0 (small i hi)
    ((by linarith only [eps] : r+(N:ℝ)⁻¹ ≤ r*2).trans h)⟩

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! A positive density of useful column indices for at least one row. The reciprocal loss pays both for subtracting the trace threshold and for the dimension of the test vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem row_total [FiniteDimensional ℝ F] (x : I → E) (g : I → F)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (unit : ∀ i ∈ s, ‖g i‖ = 1)
    (margin : r+2*(N:ℝ)⁻¹*finrank ℝ F ≤ ‖v‖^2/4) :
    2*(N:ℝ)⁻¹*(s.card:ℝ)^2 ≤
      ∑ i ∈ s, ∑ j ∈ s, (⟪x i,x j⟫-r)*⟪g i,g j⟫^2 := by
  have h := projected_mean x g v s dir
  have c := mul_le_mul_of_nonneg_right margin
    (show 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪g i,g j⟫^2 from
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [sub_mul,sum_sub_distrib,← Finset.mul_sum]
  have z := mul_le_mul_of_nonneg_left (frame_rank g s unit)
    (show 0 ≤ 2*(N:ℝ)⁻¹ by positivity)
  linarith only [c,h,z]

theorem kernel_rows [FiniteDimensional ℝ F] (ne : s.Nonempty) (pos : 0 < N)
    (rp : 0 ≤ r) (x : I → E) (g : I → F)
    (dir : ∀ i ∈ s, ‖v‖^2/2 ≤ ⟪x i,v⟫)
    (norm : ∀ i ∈ s, ‖x i‖ = 1) (unit : ∀ i ∈ s, ‖g i‖ = 1)
    (margin : r+2*(N:ℝ)⁻¹*finrank ℝ F ≤ ‖v‖^2/4) :
    ∃ i ∈ s, ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*u.card ∧
      ∀ j ∈ u, r ≤ ⟪x i,x j⟫ ∧ (N:ℝ)⁻¹ ≤ ⟪g i,g j⟫^2 := by
  let f := fun i j => (⟪x i,x j⟫-r)*⟪g i,g j⟫^2
  obtain ⟨i,hi,h⟩ := rich_row ne _ f (row_total x g dir unit margin)
  have up (j : I) (hj : j ∈ s) : f i j ≤ ⟪g i,g j⟫^2 := by
    have k := real_inner_le_norm (x i) (x j)
    rw [norm i hi,norm j hj,one_mul] at k
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  have small (j : I) (hj : j ∈ s) : f i j ≤ 1 := by
    have k := abs_real_inner_le_norm (g i) (g j)
    rw [unit i hi,unit j hj,one_mul] at k
    refine (up j hj).trans ?_
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) k
  rw [two_mul] at h
  obtain ⟨u,sub,n,c,q⟩ := positive_fraction ne pos (by positivity) small h
  refine ⟨i,hi,u,sub,n,c,fun j hj => ⟨?_,(q j hj).trans (up j (sub hj))⟩⟩
  by_contra! z
  have a : f i j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z.le) (sq_nonneg _)
  exact (inv_pos.mpr (Nat.cast_pos.mpr pos : (0:ℝ) < N)).not_ge ((q j hj).trans a)

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end

/-! The squared exterior inner product can cost exponentially many labels in the dimension. This is small compared with the available packing. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.NearLong
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {t d r : ℕ}
set_option exponentiation.threshold 25000000

def rowLoss (d : ℕ) : ℕ := 2^(4*d)

theorem rowLoss_pos (d : ℕ) : 0 < rowLoss d := by unfold rowLoss; positivity

theorem row_afford (big : 6000001 ≤ t) (large : t^768196 ≤ d)
    (cost : r ≤ 2^(2*d)) :
    2*(rowLoss d:ℝ)⁻¹*r ≤ invPower t 91550 := by
  have p : 0 < t := by omega
  have a : t^4 ≤ d := (Nat.pow_le_pow_right p (by decide)).trans large
  have z : t^91550 ≤ (2:ℕ)^(t^4) := by
    have h := polynomial_le_tower big (by decide : 91550 ≤ 10000000) 4 (by decide)
    unfold power tower at h
    exact_mod_cast h
  have c : 2*r*t^91550 ≤ rowLoss d := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ cost) z).trans ?_
    rw [← pow_succ',← pow_add]
    have q : 1 ≤ t^4 := one_le_pow₀ p
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_right_comm,← div_eq_mul_inv,invPower,← one_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr (rowLoss_pos _)) (power_pos big _),one_mul]
  unfold power
  exact_mod_cast c

theorem row_small (big : 6000001 ≤ t) (large : t^768196 ≤ d) :
    (rowLoss d:ℝ)⁻¹ ≤ invPower t 91550 := by
  have h := row_afford big large (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ 2^(2*d))
  rw [Nat.cast_one,mul_one] at h
  linarith only [h,inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (rowLoss d))]

theorem row_detect (big : 6000001 ≤ t) (dp : 0 < d) :
    invPower t 1^d < (rowLoss d:ℝ)⁻¹ := by
  rw [invPower,inv_pow]
  apply (inv_lt_inv₀ (pow_pos (power_pos big _) _) (Nat.cast_pos.mpr (rowLoss_pos _))).mpr
  have e : rowLoss d < (t^1)^d := by
    rw [rowLoss,pow_mul,pow_one]
    exact Nat.pow_lt_pow_left (by omega) dp.ne'
  unfold power
  exact_mod_cast e

end Sketch
end BGT.Gap.Power.Rotations.NearLong
end
