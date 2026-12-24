/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndGramMean
public import PowerGap.TightEndJetRoom
public import PowerGap.TightEndLineFit
public import PowerGap.TightEndPhaseAverage
public import PowerGap.TightEndPlaneCommon
public import PowerGap.TightEndPowerSieve
public import PowerGap.TightEndSliceSlots
public import PowerGap.TightEndSummandActions
public import PowerGap.TightEndTermAllClose

/-! Packing with two digits in high dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem slice_digit_window (big : 6000001 ≤ t) (e q j : ℕ) :
    orbitLength t q j * (16*(16^(t^492785))) * (digitRank t e*2) ≤ pulseLength t e q j := by
  have h : 2 ≤ digitBase t e := by
    unfold digitBase
    apply le_self_pow₀ (by decide)
    exact (pow_pos (by omega : 0 < t) _).ne'
  unfold pulseLength
  rw [pow_succ' 16 (t^492885)]
  have b : (16:ℕ)^(t^492785) ≤ 16^(t^492885) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_left _ h)
  rw [show ∀ a b : ℕ, 3*(a*(2*b)) = 6*(b*a) by intros; ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6))

theorem Design.slice_cap (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 5095015 ≤ 2*e) (step : j ≤ t^493650) :
    SmallPacking (((relatives S R)^orbitLength t q j)^(16*(16^(t^492785))))
      (digitRank t e) 2 (tower t 493910)⁻¹ := by
  intro F u f
  rw [← pow_mul (relatives S R),← pow_mul] at u
  have w := u.trans (pow_subset_pow_right (Ready.has_one p) (slice_digit_window big e q j))
  refine lt_of_le_of_lt (p.cap _ (pulse_limit big (reserveLevel p scale) scale.hi d.length step) F w ?_) ?_
  · intro V v W w ne
    exact (pulse_width big (reserveLevel p scale) scale.hi p.index p.stage d.error step).trans_lt (f V v W w ne)
  rw [digitRank]
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by omega : 1 < t) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The binary packing hypotheses in a selected block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem Design.slice_limit (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (hp : 0 ≤ h) (hs : h*(power t 18000000)^4 ≤ 1) :
    SliceLimit E Q J K t (t^(e-2)) (digitRank t e) 2 h
      (tower t 493710)⁻¹ (power t 18000000) (tower t 493910)⁻¹ := by
  obtain ⟨a,b,c⟩ := slice_uncertainty big (dR_nonneg E) (strong_dim big p.dim _ (by decide))
  exact ⟨hp,(d.slice_data scale p).base,slice_dimension big p.dim,slice_size big scale.hi,hs,
    inv_pos.mpr (tower_pos _ _),(digit_dimensions big scale d.rank).1,
    slice_slots big scale d.rank _ _,a,b,inv_nonneg.mpr (tower_pos _ _).le,c⟩

theorem slice_horizon (big : 6000001 ≤ t) :
    1+4*(t^493710)+2 ≤ 16^(t^492785) := by
  have a : t^493710 ≤ (2:ℕ)^(t^3) := by
    have u := polynomial_le_tower big (by decide : 493710 ≤ 10000000) 3 (by decide)
    unfold tower at u
    exact_mod_cast u
  have p : 1 ≤ t^493710 := one_le_pow₀ (by omega)
  refine (show 1+4*(t^493710)+2 ≤ 8*(2:ℕ)^(t^3) by omega).trans ?_
  refine (Nat.mul_le_mul (show 8 ≤ (2:ℕ)^3 by decide) le_rfl).trans ?_
  rw [← pow_add]
  apply le_trans _ (Nat.pow_le_pow_left (show 2 ≤ 16 by decide) _)
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.add_le_add_right (by omega : 3 ≤ t) _).trans ?_
  simpa only [pow_one] using power_add (by omega : 2 ≤ t)
    (by decide : 1 < 492785) (by decide : 3 < 492785)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Every sufficiently small word is close to a scalar off the exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem slice_span_bound (big : 6000001 ≤ t) :
    32*(2^(t^492755)+2^(t^492755)+1)+4*t^493710+2 ≤ 16^(t^492785) := by
  have a : t^493710 ≤ (2:ℕ)^(t^492755) := by
    have u := polynomial_le_tower big (by decide : 493710 ≤ 10000000) 492755 (by decide)
    unfold tower at u
    exact_mod_cast u
  have p : 1 ≤ t^493710 := one_le_pow₀ (by omega)
  refine le_trans (b := 128*(2:ℕ)^(t^492755)) (by omega) ?_
  refine (Nat.mul_le_mul (show 128 ≤ (2:ℕ)^7 by decide) le_rfl).trans ?_
  rw [← pow_add]
  apply le_trans _ (Nat.pow_le_pow_left (show 2 ≤ 16 by decide) _)
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.add_le_add_right (by omega : 7 ≤ t) _).trans ?_
  simpa only [pow_one] using power_add (by omega : 2 ≤ t)
    (by decide : 1 < 492785) (by decide : 492755 < 492785)

theorem Design.slice_word (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 5095015 ≤ 2*e) (step : j ≤ t^493650)
    {L : ℕ} (size : L+4*t^493710+2 ≤ 16^(t^492785))
    (w : Y ∈ ((relatives S R)^orbitLength t q j)^L)
    (limit : ‖offset Y‖*(power t 18000000)^4 ≤ 1) :
    ∃ u : ℂ, SliceNorm (forbidden J K Q)ᗮ (op Y-scaleMatrix J u)
      (13*(tower t 493710)⁻¹) := by
  let := Ready.nontrivial p
  have a := d.slice_data scale p
  have b := d.slice_limit scale p (norm_nonneg _) limit
  have hn : ‖offset Y‖ < 1 := by
    have v : (2:ℝ) ≤ (power t 18000000)^4 :=
      (le_trans (by norm_num) a.base).trans
        (le_self_pow₀ (le_trans (by norm_num) a.base) (by decide))
    linarith only [limit,mul_le_mul_of_nonneg_left v (norm_nonneg (offset Y))]
  have rise : ‖offset Y‖ < 2^(t^493710)*(tower t 493710)⁻¹ := by
    rw [show (2:ℝ)^(t^493710) = tower t 493710 from rfl,
      mul_inv_cancel₀ (tower_pos _ _).ne']
    exact hn
  have short : ∀ r ∈ law.atoms, r.2 ∈ (relatives S R)^orbitLength t q j := by
    intro r hr
    have c := orbit_poly big q j 1 (by decide)
    rw [pow_one] at c
    have u := Nat.mul_le_mul_right (q+1) (show 2 ≤ t by omega)
    exact pow_subset_pow_right (Ready.has_one p) (by omega) (atom_word p d hr)
  have f : ∀ k, ∀ U ∈ ((relatives S R)^orbitLength t q j)^k, Commute J (op U) := by
    intro k U u
    rw [← pow_mul] at u
    exact word_central p.left u
  obtain ⟨u,y⟩ := a.relative_fit (Y:=Y) (L:=L)
    (S:=(relatives S R)^orbitLength t q j) (j:=t^493710) (N:=16^(t^492785)) b (one_mem_pow (Ready.has_one p))
    (by rw [← inv_pow,relatives_inv]) short f (d.slice_cap scale p high step)
    size rise w le_rfl
  refine ⟨1+u,?_⟩
  have add : op Y-scaleMatrix J (1+u) = offset Y-scaleMatrix J u := by
    simp only [scaleMatrix,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      zero_add,add_smul,one_smul,offset]
    abel
  rw [add]
  exact y.action

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Conjugates of short words use the same comparison window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem slice_offset_shift (U V : Rot E) :
    ‖offset (U⁻¹*V*U)‖ ≤ ‖offset V‖ := by
  have e : offset (U⁻¹*V*U) = op U⁻¹*offset V*op U := by
    rw [offset,offset,mul_sub,sub_mul,mul_one,← map_mul op U⁻¹ U,inv_mul_cancel,map_one,
      map_mul,map_mul]
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul (norm_mul_le _ _) (norm_op U) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_op _)

variable {D F : Finset (Rot E)} {m L r : ℕ}

omit [FiniteDimensional ℝ E] in
theorem slice_conj_charge (one : 1 ∈ D) (sym : D⁻¹ = D) (sub : F ⊆ D^r)
    (le : L ≤ m) (u : U ∈ F^L) (v : V ∈ F) :
    U⁻¹*V*U ∈ D^(r*(m+m+1)) := by
  have a : U ∈ D^(r*m) := by
    rw [pow_mul]
    exact pow_subset_pow_right (one_mem_pow one) le (pow_subset_pow_left sub u)
  rw [show r*(m+m+1) = r*m+r+r*m by ring,pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (word_inv sym a) (sub v)) a

omit [FiniteDimensional ℝ E] [Finite I] in
theorem slice_central (p : Central S R J)
    (sub : D ⊆ ((relatives S R)^L)^r) (u : U ∈ D^m) :
    Commute J (op U) := by
  have h := pow_subset_pow_left sub u
  rw [← pow_mul (relatives S R),← pow_mul] at h
  exact word_central p h

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A common test vector fixes the scalar on all rotations in a conjugacy orbit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem line_of_scale (J K : E →L[ℝ] E) (u : ℂ) : LineScalar J K (scaleMatrix J u) :=
  ⟨u.re,u.im,0,0,by simp [scaleMatrix]⟩

omit [Nontrivial E] in
theorem NearOn.compare_scale (p : NearOn U (scaleMatrix J u) s w)
    (f : SliceNorm Qᗮ (op U-scaleMatrix J v) w)
    (a : ScalarList J K) (dim : s + finrank ℝ Q < finrank ℝ E) :
    ‖scaleMatrix J v-scaleMatrix J u‖ ≤ 2*w := by
  obtain ⟨P,b,y⟩ := p
  obtain ⟨x,e,n⟩ := perp_unit ((add_rank_bound P Q).trans_lt
    ((Nat.add_le_add_right b _).trans_lt dim))
  have d := y x (orthogonal_le (show P ≤ P ⊔ Q from le_sup_left) e)
  have t := f.unit (orthogonal_le (show Q ≤ P ⊔ Q from le_sup_right) e) n
  refine (LineScalar.norm_at a ((line_of_scale J K v).sub (line_of_scale J K u)) n).trans ?_
  rw [sub_apply,op_apply,norm_sub_rev] at t
  rw [n,mul_one] at d
  rw [sub_apply,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U x) _).trans (add_le_add t d)

omit [Nontrivial E] in
theorem NearOn.align_scale (p : NearOn U (scaleMatrix J u) s w)
    (f : SliceNorm Qᗮ (op U-scaleMatrix J v) w)
    (a : ScalarList J K) (dim : s + finrank ℝ Q < finrank ℝ E) :
    SliceNorm Qᗮ (op U-scaleMatrix J u) (3*w) := by
  have e := f.add (SliceNorm.bound Qᗮ (p.compare_scale f a dim))
  rwa [sub_add_sub_cancel,show w+2*w=3*w by ring] at e

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem SliceFit.shift (p : SliceFit P J U u h w) :
    SliceNorm P (op U-scaleMatrix J (1+u)) w := by
  have e : scaleMatrix J (1+u) = 1+scaleMatrix J u := by
    simp [scaleMatrix,add_smul,add_assoc]
  rw [e,← sub_sub]
  exact p.action

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Simultaneous descent for a family of errors, including errors from scalar rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C : Set (E →L[ℝ] E)} {D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
def ActiveFamily (C : Set (E →L[ℝ] E)) (D : Finset (Rot E)) (m : ℕ) (ε : ℝ) (A : E →L[ℝ] E) :=
  ∀ j ≤ m, ∀ U ∈ D^j, ∀ W ∈ C, ‖W*op U*A‖ ≤ ε

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem ActiveFamily.blend (active : ActiveFamily C D (j+1) ε A) (v : V ∈ D) :
    ActiveFamily C D j ε (blend (op V*A*op V⁻¹) A) := by
  intro i hi U u W w
  apply blend_restrict _ (active i (by omega) U u W w)
  rw [mul_assoc W,← map_mul]
  exact active (i+1) (by omega) (U*V) (by rw [pow_succ]; exact mul_mem_mul u v) W w

theorem ActiveFamily.smooth (active : ActiveFamily C D m ε A)
    (pos : 0 ≤ δ) (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (bound : ‖A‖ ≤ 1) (close : ‖vec (A-1)‖^2 ≤ a) :
    ∃ B : E →L[ℝ] E, ‖B‖ ≤ 1 ∧ ‖vec (B-1)‖^2 ≤ a ∧
      (∀ W ∈ C, ‖W*B‖ ≤ ε) ∧ ∀ U ∈ D, commError B U ≤ δ := by
  by_contra! bad
  have move (k : ℕ) (le : k ≤ m) : ∃ B : E →L[ℝ] E,
      ‖B‖ ≤ 1 ∧ ‖vec (B-1)‖^2 ≤ a ∧ ActiveFamily C D (m-k) ε B ∧
      ‖vec B‖^2 + k*δ^2/4 ≤ finrank ℝ E := by
    induction k with
    | zero =>
      refine ⟨A,bound,close,active,?_⟩
      simpa using (vec_bound A).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ (norm_nonneg _) bound))
    | succ k ih =>
      obtain ⟨B,b,g,z,f⟩ := ih (by omega)
      have eq (W : E →L[ℝ] E) (w : W ∈ C) : ‖W*B‖ ≤ ε := by
        have y := z 0 (Nat.zero_le _) 1 (by simp) W w
        rwa [map_one,mul_one] at y
      obtain ⟨U,u,d⟩ := bad B b g eq
      obtain ⟨j,t,h⟩ := conjugate_blend U B pos d
      rw [show m-k = m-(k+1)+1 by omega] at z
      refine ⟨_,j.trans b,t.trans g,z.blend u,?_⟩
      rw [Nat.cast_succ]
      linarith only [h,f]
  obtain ⟨B,_,_,_,p⟩ := move m le_rfl
  linarith only [p,many,sq_nonneg ‖vec B‖]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A single scalar error is small on every translate of the initial subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}

omit [Nontrivial E] in
theorem rotated_restriction (f : SliceNorm Qᗮ (op V-scaleMatrix J u) w)
    (s' : ScalarList J K) (dim : finrank ℝ Q + finrank ℝ Q < finrank ℝ E)
    (p : 0 ≤ w) (c : Commute J (op U))
    (d : SliceNorm Qᗮ (op (U⁻¹*V*U)-scaleMatrix J v) w) :
    ‖(op V-scaleMatrix J u)*op U*Qᗮ.starProjection‖ ≤ 3*w := by
  have a : NearOn V (scaleMatrix J u) (finrank ℝ Q) w := ⟨Q,le_rfl,f⟩
  have y := ((a.pull_phase U c.eq).align_scale d s' dim).restrict (by positivity)
  have e : scaleMatrix J u * op U = op U * scaleMatrix J u := by
    rw [scaleMatrix,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,c.eq,mul_add,
      mul_smul_comm,mul_smul_comm,mul_one]
  rw [← op_left U,← mul_assoc,mul_sub,← map_mul,← mul_assoc,
    mul_inv_cancel_left,map_mul,← e,← sub_mul] at y
  exact y

theorem good_displacement (Q : Submodule ℝ E) :
    ‖vec (Qᗮ.starProjection-1)‖^2 ≤ finrank ℝ Q := by
  have z := rows_bound Q 1
  rw [mul_one,norm_one,mul_one] at z
  rw [show Qᗮ.starProjection = 1-Q.starProjection from Q.starProjection_orthogonal,
    sub_right_comm,sub_self,vec_sub,norm_sub_rev,← vec_sub,sub_zero]
  exact (pow_le_pow_left₀ (norm_nonneg _) z 2).trans_eq (Real.sq_sqrt (by positivity))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Smoothing simultaneously for the scalar errors and the generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}
variable [DecidableEq (Rot E)] {S D : Finset (Rot E)} {m : ℕ}

theorem joint_scalar (a : ScalarList J K)
    (dim : finrank ℝ Q + finrank ℝ Q < finrank ℝ E)
    (fee : finrank ℝ Q ≤ 10*s) (p : 0 ≤ w) (z : 3*w ≤ δ)
    (c : ∀ j ≤ m, ∀ U ∈ D^j, Commute J (op U))
    (fit : ∀ j ≤ m, ∀ U ∈ D^j, ∀ V ∈ S,
      ∃ u, SliceNorm Qᗮ (op (U⁻¹*V*U)-scaleMatrix J u) w)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2) :
    ∃ A : E →L[ℝ] E, ‖A‖ ≤ 1 ∧ ‖vec (A-1)‖^2 ≤ 10*s ∧
      (∀ V ∈ S, ∃ u, ‖(op V-scaleMatrix J u)*A‖ ≤ δ) ∧
      ∀ U ∈ D, commError A U ≤ δ := by
  let T : Set (E →L[ℝ] E) := {M | ∃ V ∈ S, ∃ u : ℂ,
    M = op V-scaleMatrix J u ∧ SliceNorm Qᗮ M w}
  have t : ActiveFamily T D m δ Qᗮ.starProjection := by
    rintro j l U k M ⟨V,v,u,rfl,f⟩
    obtain ⟨x,y⟩ := fit j l U k V v
    exact (rotated_restriction f a dim p (c j l U k) y).trans z
  have h : ‖vec (Qᗮ.starProjection-1)‖^2 ≤ 10*s :=
    (good_displacement Q).trans (by exact_mod_cast fee)
  obtain ⟨A,b,d,y,e⟩ := t.smooth (le_trans (by positivity) z) many
    Qᗮ.starProjection_norm_le h
  refine ⟨A,b,d,?_,e⟩
  intro V v
  obtain ⟨u,f⟩ := fit 0 (Nat.zero_le _) 1 (by simp) V v
  simp only [inv_one,one_mul,mul_one] at f
  exact ⟨u,y _ ⟨V,v,u,rfl,f⟩⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Cutting the averaged operator gives a common plane of small codimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

variable [Nontrivial E] {u v : ℂ} {s : ℕ} {δ ε g a : ℝ}
variable [DecidableEq (Rot E)] {S D : Finset (Rot E)} {m : ℕ}

set_option maxHeartbeats 80000 in
theorem scalar_plane (a : ScalarList J K)
    (dim : finrank ℝ Q + finrank ℝ Q < finrank ℝ E)
    (fee : finrank ℝ Q ≤ 10*s) (p : 0 ≤ w) (z : 3*w ≤ δ)
    (c : ∀ j ≤ m, ∀ U ∈ D^j, Commute J (op U))
    (fit : ∀ j ≤ m, ∀ U ∈ D^j, ∀ V ∈ S,
      ∃ u, SliceNorm Qᗮ (op (U⁻¹*V*U)-scaleMatrix J u) w)
    (many : 4*(finrank ℝ E : ℝ) < m*δ^2)
    (pos : 0 < g) (small : g ≤ 1) (low : (finrank ℝ E:ℝ)*g ≤ 1/4)
    (cut : cutError (finrank ℝ E) g δ ≤ ε) (scale : δ*g⁻¹*g⁻¹ ≤ ε) :
    ∃ P : Submodule ℝ E, ScalarPlane D S J P s ε := by
  obtain ⟨A,b,f,w,t⟩ := joint_scalar (s := s) (Q := Q) (D := D) (S := S)
    (m := m) (w := w) (δ := δ) a dim fee p z c fit many
  exact cut_joint (s := s) (J := J) (D := D) (S := S) (δ := δ) (ε := ε) (A := A) (g := g)
    b f w t pos small low cut scale

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Accuracy budgets for one common subspace of small codimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem slice_smoothing_charge (big : 6000001 ≤ t) {d : ℕ} (dim : d ≤ t^3000001) :
    3*(13*(tower t 493710)⁻¹) ≤ (tower t 492745)⁻¹ ∧
    4*(d:ℝ) < (↑(2^(t^492755):ℕ):ℝ)*((tower t 492745)⁻¹)^2 ∧
    (d:ℝ)*(tower t 12)⁻¹ ≤ 1/4 ∧
    cutError d (tower t 12)⁻¹ (tower t 492745)⁻¹ ≤ (tower t 492740)⁻¹ ∧
    (tower t 492745)⁻¹*((tower t 12)⁻¹)⁻¹*((tower t 12)⁻¹)⁻¹ ≤ (tower t 492740)⁻¹ := by
  have a := strong_dim big dim 6 (by decide)
  have p : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have b : 5*(d:ℝ) ≤ tower t 8 := tower_times big (tower_up big 6 (by decide)
    (by norm_num)) a (by decide) (by decide) p
  have e : (4:ℝ)*d ≤ tower t 8 := by linarith only [b,p]
  have g : (d:ℝ)^2*2 ≤ tower t 10 :=
    tower_times big (tower_steps big a (by decide : 6 < 8) (by omega) p)
      (tower_up big 6 (by decide) (by norm_num)) (by decide) (by decide) (by norm_num)
  unfold cutError
  rw [Nat.cast_pow,Nat.cast_ofNat,inv_inv]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [← mul_assoc,pow_one,mul_one] using
      slice_tower (f:=492745) (g:=493710) (k:=1) big
        (tower_up big _ (by decide) (by norm_num : (3:ℝ)*13 ≤ 80000))
        (tower_one _ _) zero_le_one (by decide) (by decide) (by omega)
  · rw [inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
    refine lt_of_le_of_lt (tower_times big e
      (tower_raise big (by decide : 492745 < 492746) (by omega))
      (by decide : 8 < 492747) (by decide) (pow_nonneg (tower_pos _ _).le _)) ?_
    exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
      (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 492747 < 492755))
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num : (0:ℝ) < 4),
      one_mul,mul_comm]
    exact e.trans (tower_mono big (by decide))
  · have c := slice_tower (g:=492745) (f:=492740) (k:=1) big
      (g.trans (tower_mono big (by decide : 10 ≤ 12))) (le_refl (tower t 12))
      (tower_pos _ _).le (by decide) (by decide) (by omega)
    rw [pow_one] at c
    convert c using 1
    ring
  rw [mul_comm ((tower t 492745)⁻¹)]
  simpa only [pow_one] using
    slice_tower (g:=492745) (f:=492740) (k:=1) big
      (le_refl (tower t 12)) (le_refl (tower t 12)) (tower_pos _ _).le
      (by decide) (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A common almost invariant subspace on which small words act nearly as scalars. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

theorem Design.slice_common (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 5095015 ≤ 2*e) (step : j ≤ t^493650)
    {r : ℕ} (rr : r ≤ 32)
    (words : D ⊆ ((relatives S R)^orbitLength t q j)^r) (sub : F ⊆ D)
    (limit : ∀ V ∈ F, ‖offset V‖*(power t 18000000)^4 ≤ 1) :
    ∃ P : Submodule ℝ E, ScalarPlane D F J P (finrank ℝ Q) (tower t 492740)⁻¹ := by
  let := Ready.nontrivial p
  obtain ⟨a,b,c,u,v⟩ := slice_smoothing_charge big p.dim
  have rk := forbidden_rank J K Q
  have m := (d.slice_data scale p).dim
  refine scalar_plane (Q:=forbidden J K Q) p.units (by omega) (by omega)
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) a ?_ ?_ b
    (inv_pos.mpr (tower_pos _ _)) (inv_le_one_of_one_le₀ (tower_one _ _)) c u v
  · intro k _ U hu
    exact slice_central p.left words hu
  intro k km U hu V hv
  have w := slice_conj_charge (D:=(relatives S R)^orbitLength t q j) (F:=D)
    (r:=r) (m:=2^(t^492755)) (U:=U) (V:=V) (L:=k) (one_mem_pow (Ready.has_one p))
    (by rw [← inv_pow,relatives_inv]) words km hu (sub hv)
  have t' := (mul_le_mul_of_nonneg_right (slice_offset_shift U V)
    (pow_nonneg (power_pos big _).le 4)).trans (limit V hv)
  have size := (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right (2^(t^492755)+2^(t^492755)+1) rr) (4*t^493710)) 2)
  exact d.slice_word scale p high step (size.trans (slice_span_bound big)) w t'

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Enlarge the window for the outstanding word transfers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} 
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

omit [FiniteDimensional ℝ E] in
theorem terminal_shift (one : 1 ∈ D) :
    (((D^orbitLength t q j)^8)^(lastHorizon t)) ⊆
      (D^orbitLength t q (j+t^492662))^8 := by
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply pow_subset_pow_right one
  unfold orbitLength lastHorizon
  rw [← Nat.mul_assoc _ 8,Nat.mul_right_comm _ 8,Nat.mul_right_comm _ (q+1),← pow_add]
  exact Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right (q+1)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A uniform terminal orbit estimate from a single light word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

set_option maxHeartbeats 120000 in
theorem Design.boundary_plane
    (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i z S R J K) (d : Design law Q q t i z S R J K)
    (high : 5095015 ≤ 2*e)
    (step : j+t^492662 ≤ t^493650) :
    let T := (relatives S R)^orbitLength t q j
    let L := (T^8)^(lastHorizon t)
    ∃ P : Submodule ℝ E, ScalarPlane L (termSmall L t) J P (finrank ℝ Q) (termE t 492740) := by
  intro T L
  have w : L ⊆ ((relatives S R)^orbitLength t q (j+t^492662))^8 :=
    terminal_shift (t:=t) (q:=q) (j:=j) (Ready.has_one p)
  exact d.slice_common (j:=j+t^492662) (D:=L) (F:=termSmall L t) scale p high step
    (by decide : 8 ≤ 32) w (filter_subset _ _) (termSmall_fit (D:=L) (u:=t) big)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A uniform terminal orbit estimate from a single light word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

variable {r h : ℕ}
set_option maxHeartbeats 160000 in
theorem terminal_orbit_count [Nontrivial E]
    (size : TerminalSize t (finrank ℝ E) e h)
    (pilot : FastPilot t) (base : divisorBase ≤ t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (seed : W ∈ D)
    (light : Disc.AtLevel t 493000 W)
    (s : ScalarList J K)
    (centr : ∀ Y ∈ (D^8)^(lastHorizon t), J*op Y = op Y*J)
    (pl : ScalarPlane ((D^8)^(lastHorizon t)) (termSmall ((D^8)^(lastHorizon t)) t)
      J P r (termE t 492740))
    (small : r ≤ t^h)
    (sub : b ⊆ D)
    (apart : Apart b (fixedR t)) (net : Net (b.image (turn W)) (fixedS t) c) :
    b.card ≤ 2^(finrank ℝ E*t^2092999)*c.card := by
  classical
  obtain ⟨f,hf⟩ := net.assign
  refine card_le_mul_card_image_of_maps_to (f := fun V => f (turn W V))
    (fun V hv => (hf _ (mem_image_of_mem _ hv)).1) _ ?_
  intro Z hz
  obtain ⟨U,_,rfl⟩ := mem_image.mp (net.subset hz)
  apply terminal_cell (u:=t) (C:=b.filter (fun V => f (turn W V) = turn W U)) (T:=D) (W:=W) (U:=U) (J:=J) (r:=r) (P:=P) size pilot base one sym seed light s centr pl small
    ((filter_subset _ _).trans sub) (apart.restrict (filter_subset _ _))
  intro V hv
  obtain ⟨v,u⟩ := mem_filter.mp hv
  have w := (hf (turn W V) (mem_image_of_mem _ v)).2
  rw [u,separation_symm] at w
  exact w

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
