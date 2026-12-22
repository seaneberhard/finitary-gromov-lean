/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotRotationMean
public import PowerGap.PilotPrelude

/-! The exact twisted pair test on two independent uniform letters. The middle rotation is chosen using the degree-two comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

def shifted (D : E →L[ℝ] E) (U Z : Rot E) := op Z * D * op U⁻¹

def squaredMean (a : Finset (Rot E)) := adjoint (rotMean a) * rotMean a

theorem shifted_dot (D : E →L[ℝ] E) (X Y U : Rot E) :
    ⟪point X, frame (shifted D U (X*U*Y⁻¹))⟫ = ⟪point Y,frame D⟫ := by
  rw [point,point,frame_inner,frame_inner,shifted,adj_op_inv,adj_op_inv,← mul_assoc,
    ← mul_assoc,← map_mul op,← mul_assoc,inv_mul_cancel_left,tau_comm,← mul_assoc,
    ← map_mul op,inv_mul_cancel_left]

theorem shifted_norm (D : E →L[ℝ] E) (U Z : Rot E) :
    ‖frame (shifted D U Z)‖ = ‖frame D‖ := by
  rw [shifted,frame_right,frame_left]

theorem mean_cross (a : Finset (Rot E)) (U : Rot E) :
    (𝔼 X ∈ a, 𝔼 Y ∈ a, ⟪frame (rotMean a),frame (shifted (rotMean a) U (X*U*Y⁻¹))⟫) =
      tau (squaredMean a * spun (squaredMean a) U) := by
  let D := rotMean a
  let L := D * op U⁻¹
  have w (X : Rot E) : (𝔼 Y ∈ a, ⟪frame D,frame (shifted D U (X*U*Y⁻¹))⟫) =
      tau (adjoint D * op X * (op U * adjoint D * L)) := by
    rw [← show (𝔼 Y ∈ a, tau ((adjoint D * op X * op U) * op Y⁻¹ * L)) =
      tau (adjoint D * op X * (op U * adjoint D * L)) by
        rw [mean_adjoint]; simp only [D,mul_assoc]]
    apply expect_congr rfl
    intro Y _
    simp only [shifted,frame_inner,map_mul op,mul_assoc,L]
  change (𝔼 X ∈ a, 𝔼 Y ∈ a, ⟪frame D,frame (shifted D U (X*U*Y⁻¹))⟫) = _
  simp_rw [w]
  rw [mean_linear]
  simp only [squaredMean,spun,adj_op_inv,D,L,mul_assoc]

def pairTest (a : Finset (Rot E)) (U : Rot E) (p : Rot E × Rot E) :=
  2*(1+meanScore a)*(⟪point p.1,frame (rotMean a)⟫ + ⟪point p.2,frame (rotMean a)⟫) -
    2*meanScore a - 2*⟪frame (rotMean a),frame (shifted (rotMean a) U (p.1*U*p.2⁻¹))⟫

theorem mean_test (h : a.Nonempty) (U : Rot E) :
    (𝔼 p ∈ a ×ˢ a, pairTest a U p) = 4*(1+meanScore a)*meanScore a - 2*meanScore a -
      2*tau (squaredMean a * spun (squaredMean a) U) := by
  rw [expect_product]
  simp only [pairTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,mean_id,
    mean_cross]
  ring

theorem small_square (h : a.Nonempty) : ‖squaredMean a‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (small_rotMean h)).trans (small_rotMean h)

theorem square_adj (a : Finset (Rot E)) : adjoint (squaredMean a) = squaredMean a := by
  rw [squaredMean,transpose_mul,adjoint_adjoint]

theorem shifted_close (h : ‖D‖ ≤ 1) (U : Rot E) (p : ‖op X - op Z‖ ≤ ε) :
    ‖frame (shifted D U X) - frame (shifted D U Z)‖ ≤ ε := by
  rw [← frame_sub,shifted,shifted,← sub_mul,← sub_mul,frame_right]
  exact (frame_small _).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h).trans p))

theorem shifted_error (h : ‖D‖ ≤ 1) (U : Rot E) (p : ‖op X - op Z‖ ≤ ε)
    (k : ‖T‖ ≤ 1) :
    |⟪frame T, frame (shifted D U X)⟫ - ⟪frame T, frame (shifted D U Z)⟫| ≤ ε := by
  erw [← inner_sub_right (𝕜 := ℝ) (frame T) (frame (shifted D U X)) (frame (shifted D U Z)),
    real_inner_comm]
  exact (inner_estimate _ ((frame_small T).trans k)).trans (shifted_close h U p)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Control of the rounded pair test by a square completion on each fibre. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

def flatTest (a : Finset (Rot E)) (U Z X : Rot E) :=
  2*(1+meanScore a)*
    (⟪point X,frame (rotMean a)⟫ + ⟪point X,frame (shifted (rotMean a) U Z)⟫) -
    2*meanScore a - 2*⟪frame (rotMean a),frame (shifted (rotMean a) U Z)⟫

theorem round_pair (h : a.Nonempty) (p : 0 ≤ ε)
    (z : ‖op (X*U*Y⁻¹) - op Z‖ ≤ ε) :
    pairTest a U (X,Y) ≤ flatTest a U Z X + 6*ε := by
  have α := shifted_error (small_rotMean h) U z (norm_op X)
  change |⟪point X,_⟫ - ⟪point X,_⟫| ≤ ε at α
  rw [shifted_dot] at α
  have β := shifted_error (small_rotMean h) U z (small_rotMean h)
  simp only [pairTest,flatTest]
  linarith only [(abs_le.mp β).1,mul_le_mul_of_nonneg_left (abs_le.mp α).2
    (show 0 ≤ 2*(1+meanScore a) by linarith only [meanScore_nonneg a]),
    mul_le_mul_of_nonneg_right (meanScore_le h) p]

theorem test_complete {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X Y Z : H) (r : ℝ) (n : ‖Y‖ = ‖Z‖) :
    2*r*(⟪X,Y⟫ + ⟪X,Z⟫) - 2*‖Y‖^2 - 2*⟪Y,Z⟫ ≤ r^2*‖X‖^2 := by
  have p := sq_nonneg ‖r • X - (Y+Z)‖
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_right,real_inner_smul_left,
    real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← n] at p
  linarith only [p]

theorem flat_bound (a : Finset (Rot E)) (U Z : Rot E) (h : b.Nonempty) :
    (𝔼 X ∈ b, flatTest a U Z X) ≤ (1+meanScore a)^2*meanScore b := by
  simp only [flatTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,mean_dot]
  exact test_complete _ _ _ _ (shifted_norm (rotMean a) U Z).symm

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A large fibre of a finite map retains essentially the mean of a bounded score. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I J : Type} [DecidableEq J] {s : Finset I} {c : Finset J} {f : I → ℝ}
  {N G K : ℕ} {u : ℝ}

theorem small_fibre_bound (p : 0 ≤ u) (k : 0 < K)
    (bound : s.Nonempty → (𝔼 i ∈ s, f i) ≤ 10)
    (low : s.Nonempty → N ≤ K*s.card → (𝔼 i ∈ s, f i) ≤ u) :
    (∑ i ∈ s, f i) ≤ s.card*u + 10*N/K := by
  rw [← card_mul_expect]
  rcases s.eq_empty_or_nonempty with h|h
  · simp only [h,card_empty,Nat.cast_zero,zero_mul,zero_add]
    positivity
  by_cases t : N ≤ K*s.card
  · exact (mul_le_mul_of_nonneg_left (low h t) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  refine (mul_le_mul_of_nonneg_left (bound h) (by positivity)).trans
    (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [le_div_iff₀ (by exact_mod_cast k)]
  have x : (K:ℝ)*s.card ≤ N := by exact_mod_cast (not_le.mp t).le
  linarith only [x]

theorem heavy_fibre {g : I → J} (h : s.Nonempty) (into : ∀ x ∈ s, g x ∈ c)
    (k : 0 < K) (budget : c.card^2 ≤ G*s.card) (p : 0 ≤ u)
    (bound : ∀ y ∈ c, (s.filter (fun i => g i = y)).Nonempty →
      (𝔼 i ∈ s with g i = y, f i) ≤ 10)
    (hi : u+10*G/K < 𝔼 i ∈ s, f i) :
    ∃ y ∈ c, (s.filter (fun i => g i = y)).Nonempty ∧
      c.card ≤ K*(s.filter (fun i => g i = y)).card ∧
      u < 𝔼 i ∈ s with g i = y, f i := by
  by_contra! z
  have w := sum_le_sum (s := c) fun j hj => small_fibre_bound p k (bound j hj) (z j hj)
  rw [sum_fiberwise_of_maps_to into,sum_add_distrib,← Finset.sum_mul,sum_const,nsmul_eq_mul,
    ← Nat.cast_sum,card_eq_sum_card_fiberwise into |>.symm,← card_mul_expect] at w
  have b : (c.card:ℝ)^2 ≤ G*s.card := by exact_mod_cast budget
  have r : (c.card:ℝ)*(10*c.card/K) ≤ s.card*(10*G/K) := by
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [b]) (by positivity)
  apply (not_lt_of_ge _ hi)
  exact le_of_mul_le_mul_left (w.trans (by rw [mul_add]; gcongr))
    (by exact_mod_cast h.card_pos : 0 < (s.card:ℝ))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! On a rounded product fibre the first coordinate is injective. Its exact cardinality enters the cost recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

omit [DecidableEq (Rot E)] in
theorem inverse_distance (X Y : Rot E) : separation X⁻¹ Y⁻¹ = separation X Y := by
  rw [← separation_left X,← separation_right Y,mul_inv_cancel,one_mul,mul_assoc,
    inv_mul_cancel,mul_one,separation_symm]

omit [DecidableEq (Rot E)] in
theorem round_injective (far : Apart a r) (fine : 2*δ ≤ r) (U Z : Rot E)
    (sub : s ⊆ a ×ˢ a) (close : ∀ p ∈ s, separation (p.1*U*p.2⁻¹) Z ≤ δ) :
    Set.InjOn Prod.fst (↑s : Set (Rot E × Rot E)) := by
  rintro ⟨X,Y⟩ p ⟨X',Y'⟩ q e
  change X = X' at e
  subst X'
  have l := close _ p
  have m := close _ q
  rw [separation_symm] at m
  have d := (separation_tri _ _ _).trans (add_le_add l m)
  change separation (X*U*Y⁻¹) (X*U*Y'⁻¹) ≤ δ+δ at d
  rw [separation_left,inverse_distance,← two_mul] at d
  have h := (mem_product.mp (sub p)).2
  have k := (mem_product.mp (sub q)).2
  exact Prod.ext rfl (by_contra fun ne => (far _ h _ k ne).not_ge (d.trans fine))

theorem fibre_mean (h : a.Nonempty) (p : 0 ≤ ε)
    (ne : s.Nonempty) (inj : Set.InjOn Prod.fst (↑s : Set (Rot E × Rot E)))
    (close : ∀ x ∈ s, ‖op (x.1*U*x.2⁻¹)-op Z‖ ≤ ε) :
    (𝔼 x ∈ s, pairTest a U x) ≤ (1+meanScore a)^2*meanScore (s.image Prod.fst)+6*ε := by
  have q := flat_bound a U Z (ne.image Prod.fst)
  rw [expect_image inj] at q
  refine (expect_le_expect (s := s) (g := fun x => flatTest a U Z x.1+6*ε)
    (fun x e => round_pair h p (close x e))).trans ?_
  rw [expect_add_distrib,expect_const ne]
  exact add_le_add_left q _

def bucket (a : Finset (Rot E)) (g : Rot E × Rot E → Rot E) (Z : Rot E) :=
  (a ×ˢ a).filter fun z => g z = Z

theorem bucket_data [Nontrivial E] (far : Apart a r) (fine : 2*δ ≤ r) (p : √(dR E)*δ ≤ ε)
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ) (Z : Rot E) :
    (bucket a g Z).image Prod.fst ⊆ a ∧
    ((bucket a g Z).image Prod.fst).card = (bucket a g Z).card ∧
    ((bucket a g Z).Nonempty → (𝔼 x ∈ bucket a g Z, pairTest a U x) ≤
      (1+meanScore a)^2*meanScore ((bucket a g Z).image Prod.fst) + 6*ε) := by
  have sub : bucket a g Z ⊆ a ×ˢ a := filter_subset _ _
  have z : ∀ x ∈ bucket a g Z, separation (x.1*U*x.2⁻¹) Z ≤ δ := by
    intro x e
    rw [← (mem_filter.mp e).2]
    exact cl x (sub e)
  have inj := round_injective far fine U Z sub z
  have e : (bucket a g Z).image Prod.fst ⊆ a := by
    intro X h
    obtain ⟨w,f,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (sub f)).1
  refine ⟨e,card_image_of_injOn inj,?_⟩
  intro ne
  obtain ⟨x,w⟩ := ne
  have h := z x w
  have ep := (mul_nonneg (Real.sqrt_nonneg (dR E))
    ((norm_nonneg _).trans h)).trans p
  exact fibre_mean ⟨x.1,(mem_product.mp (sub w)).1⟩ ep ⟨x,w⟩ inj
    (fun i y => (op_le_separation _ _).trans
      ((mul_le_mul_of_nonneg_left (z i y) (Real.sqrt_nonneg _)).trans p))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! On a rich separated family one can increase the squared norm of the mean. Each step squares the loss in cardinality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable [Nontrivial E] {G K : ℕ}

theorem bounded_bucket (h : a.Nonempty) (far : Apart a r) (fine : 2*δ ≤ r)
    (p : √(dR E)*δ ≤ ε) (e : ε ≤ 1)
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ) (Z : Rot E)
    (ne : (bucket a g Z).Nonempty) :
    (𝔼 x ∈ bucket a g Z, pairTest a U x) ≤ 10 := by
  have w : (1+meanScore a)^2 ≤ 4 := by
    apply (pow_le_pow_left₀ (by linarith [meanScore_nonneg a])
      (show 1+meanScore a ≤ 2 by linarith only [meanScore_le h]) 2).trans
    norm_num
  have n := meanScore_le (ne.image (Prod.fst : Rot E × Rot E → Rot E))
  exact ((bucket_data far fine p cl Z).2.2 ne).trans (by
    linarith only [w,mul_le_mul_of_nonneg_left n (sq_nonneg (1+meanScore a)),e])

theorem mean_ascent (h : a.Nonempty) (far : Apart a r) (fine : 2*δ ≤ r)
    (p : √(dR E)*δ ≤ ε) (e : ε ≤ 1) (ep : 0 < ε) (start : 10*ε ≤ meanScore a)
    (cl : ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ δ)
    (into : ∀ x ∈ a ×ˢ a, g x ∈ c) (k : 0 < K)
    (budget : c.card^2 ≤ G*(a ×ˢ a).card) (pay : 10*G/K ≤ 10*ε)
    (mix : tau (squaredMean a * spun (squaredMean a) U) ≤ (meanScore a)^2+ε) :
    ∃ b ⊆ a, b.Nonempty ∧ c.card ≤ K*b.card ∧
      2*meanScore a*(1+meanScore a)-19*ε < (1+meanScore a)^2*meanScore b := by
  let y := 2*meanScore a*(1+meanScore a)-13*ε
  have yp : 0 ≤ y := by unfold y; nlinarith only [ep,start,sq_nonneg (meanScore a)]
  have m : y + 10*G/K < 𝔼 x ∈ a ×ˢ a, pairTest a U x := by
    rw [mean_test h]
    unfold y
    linarith only [pay,mix,ep]
  obtain ⟨Z,_,ne,sz,hi⟩ := heavy_fibre (h.product h) into k budget yp
    (fun Z _ => bounded_bucket h far fine p e cl Z) m
  obtain ⟨sub,card,ub⟩ := bucket_data far fine p cl Z
  refine ⟨(bucket a g Z).image Prod.fst,sub,ne.image _,by rw [card]; exact sz,?_⟩
  have cmp := hi.trans_le (ub ne)
  unfold y at cmp
  linarith only [cmp]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Choose a short middle word by testing the linear average on the Gram matrix of the mean. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem Design.middle (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (h : a.Nonempty) :
    ∃ U ∈ (relatives S R)^(2*q),
      tau (squaredMean a * spun (squaredMean a) U) ≤
        (meanScore a)^2+64*(dR Q+1)*(dR E)⁻¹ := by
  let := Ready.nontrivial p
  have y := (abs_le.mp (d.linear p (small_square h) (square_adj a) (small_square h))).2
  have f : tau (squaredMean a) = meanScore a := (frame_square _).symm
  rw [f,← sq,sub_le_iff_le_add',add_comm] at y
  obtain ⟨x,w,l⟩ := atom_witness y
  exact ⟨x.2,atom_word p d w,by simpa only [add_comm] using l⟩

theorem orbit_round (big : 6000001 ≤ t) {D : Finset (Rot E)}
    (one : 1 ∈ D) (sym : D⁻¹ = D) (v : LargeOrbit D t q j b c)
    (u : U ∈ D^(2*q)) (sub : a ⊆ b) :
    ∃ g : Rot E × Rot E → Rot E, (∀ x ∈ a ×ˢ a, g x ∈ c) ∧
      ∀ x ∈ a ×ˢ a, separation (x.1*U*x.2⁻¹) (g x) ≤ fixedFine t := by
  have i : q+1 ≤ orbitLength t q j := by simpa using orbit_poly big q j 0 (by decide)
  have w (x : Rot E × Rot E) (e : x ∈ a ×ˢ a) :
      ∃ V ∈ c, separation (x.1*U*x.2⁻¹) V ≤ fixedFine t := by
    obtain ⟨l,r⟩ := mem_product.mp e
    apply v.net.covers
    refine pow_subset_pow_right one
      (show 3*orbitLength t q j+2*q+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add,pow_add]
    exact mul_mem_mul (mul_mem_mul (v.words (sub l)) u) (word_inv sym (v.words (sub r)))
  choose! g m z using w
  exact ⟨g,m,z⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A common polynomial tolerance absorbs the design error, the rounding error and the negligible fibres. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem score_precision_at {e z u : ℕ} (fit : u+z < e) (big : 6000001 ≤ t) {d r : ℝ}
    (h : power t e ≤ d) (w : r ≤ power t u) :
    64*(r+1)*d⁻¹ ≤ invPower t z := by
  have p : 0 < d := (power_pos big _).trans_le h
  rw [invPower,← div_eq_mul_inv,← one_div,div_le_div_iff₀ p (power_pos big _),one_mul]
  have a : 64*(r+1) ≤ 128*power t u := by linarith only [w,power_one big u]
  refine (mul_le_mul_of_nonneg_right a (power_pos big _).le).trans ?_
  rw [mul_assoc,power_mul]
  exact (power_gain big fit (by norm_num)).trans h

theorem resolution_cost (big : 6000001 ≤ t) (j : ℕ) :
    power t 300001*resolution t (j+1) ≤ invPower t 286199 := by
  have a : resolution t (j+1) ≤ (tower t 4)⁻¹ :=
    (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (tower_pos _ _)).mpr
      (le_self_pow₀ (tower_one _ _) (by omega))
  refine (mul_le_mul_of_nonneg_left a (power_pos big _).le).trans ?_
  rw [invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul,power_mul]
  exact polynomial_le_tower big (by decide) _ (by decide)

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem score_resolution (big : 6000001 ≤ t) (j : ℕ) (dim : finrank ℝ E ≤ t^300001) :
    √(dR E)*resolution t (j+1) ≤ invPower t 286199 := by
  have h : dR E ≤ power t 300001 := by unfold dR power; exact_mod_cast dim
  have l : √(dR E) ≤ power t 300001 := by
    apply le_of_sq_le_sq _ (power_pos big _).le
    rw [Real.sq_sqrt (dR_nonneg _)]
    exact h.trans (le_self_pow₀ (power_one big _) (by decide))
  exact (mul_le_mul_of_nonneg_right l (dyadic_pos _ _).le).trans (resolution_cost big j)

theorem ascent_pay (big : 6000001 ≤ t) (k : ℕ) :
    10*((2^(2*k) : ℕ):ℝ)/((2^(2*k+t^4) : ℕ):ℝ) ≤ 10*invPower t 286199 := by
  rw [pow_add,Nat.cast_mul,div_mul_eq_div_div, mul_div_cancel_right₀ _
    (by positivity : ((2^(2*k) : ℕ):ℝ) ≠ 0),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (inv_le_inv₀ (tower_pos t 4) (power_pos big _)).mpr
    (polynomial_le_tower big (by decide) 4 (by decide))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The odds for the squared norm increase by a factor of at least 1.999 in each step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

theorem odds_gain {x y : ℝ} (h : 0 ≤ x) (p : 0 ≤ ε)
    (room : 40000*ε ≤ x*(1-x))
    (gain : 2*x*(1+x)-19*ε < (1+x)^2*y) :
    1999*x < (1000+999*x)*y := by
  by_contra! bad
  have q := mul_le_mul_of_nonneg_left bad (sq_nonneg (1+x))
  have r := mul_lt_mul_of_pos_left gain (show 0 < 1000+999*x by linarith only [h])
  have w := mul_le_mul_of_nonneg_right room (show 0 ≤ 1+x by linarith only [h])
  linarith only [q,r,w,p,mul_nonneg h p ]

theorem odds_step {x y : ℝ} (h : 0 ≤ x) (k : x < 1) (p : y ≤ 1)
    (g : 1999*x < (1000+999*x)*y) (o : l*(1-x) ≤ x) :
    x ≤ y ∧ (1999/1000)*l*(1-y) ≤ y := by
  have yp : 0 < 1000+999*x := by linarith only [h]
  constructor
  · apply le_of_mul_le_mul_left _ yp
    linarith only [g,mul_le_mul_of_nonneg_left k.le h]
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr k)
    linarith only [g,mul_le_mul_of_nonneg_right o (sub_nonneg.mpr p)]

theorem score_odds {x y : ℝ} (h : 0 ≤ x) (k : v < 1-x) (p : y ≤ 1)
    (e : 0 ≤ ε) (a : u ≤ x) (b : 0 ≤ v) (c : 40000*ε ≤ u*v)
    (gain : 2*x*(1+x)-19*ε < (1+x)^2*y) (o : l*(1-x) ≤ x) :
    u ≤ y ∧ (1999/1000)*l*(1-y) ≤ y := by
  have i := odds_gain h e
    (c.trans (mul_le_mul a k.le b h)) gain
  have z := odds_step h (by linarith only [k,b]) p i o
  exact ⟨a.trans z.1,z.2⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A normalized Hilbert–Schmidt packing from the entropy price by the near-scalar estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem close_bias [Nontrivial E] (J : E →L[ℝ] E) (X Y : Rot E)
    (h : separation X Y ≤ ε+ε) :
    1 - bias J (X⁻¹*Y) ≤ 2*ε^2 := by
  have y := pow_le_pow_left₀ (show 0 ≤ separation X Y from norm_nonneg _) h 2
  rw [separation,norm_sub_sq_real,point_unit,point_unit,point,point,frame_pair] at y
  linarith only [y,real_le_bias J (X⁻¹*Y)]

theorem Ready.scaled_packing [DecidableEq (Rot E)] {u : ℕ} (dim : finrank ℝ E ≤ t^(287389+u)) (p : Ready big i h S R J K) (l : 0 < ε)
    (v : 2*ε^2 ≤ invPower t u) :
    ∃ s ⊆ S, 2^(finrank ℝ E*t^287395) < s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < separation (R x) (R y) := by
  let := Ready.nontrivial p
  have ne := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^574794)).trans_le
    (p.size.trans (cost_le_card _ _ _)))
  obtain ⟨s,sub,ap,net⟩ := net_exists S (fun x => point (R x)) l.le
  refine ⟨s,sub,?_,ap⟩
  by_contra! small
  have f := net_to_cells S (fun x => point (R x)) le_rfl net
  obtain ⟨a,_,ha,z,w⟩ := select_data ne (add_nonneg l.le l.le) (f.trans small)
    (fun x => op (R x)) ((weak big).ρ 0)
  obtain ⟨x,hx⟩ := ha
  have g := near_scalar_price (u := u) big dim p.units (R x) (R := R) (a := a)
    (fun y hy => (close_bias J (R x) (R y) (w x hx y hy)).trans v)
  have r := (p.bits.trans z).trans (Nat.mul_le_mul_left _ g)
  rw [← pow_add] at r
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (scalar_price_loss big finrank_pos)).not_ge r

theorem Ready.letter_packing [DecidableEq (Rot E)] (p : Ready big i h S R J K) (l : 0 < ε)
    (v : 2*ε^2 ≤ invPower t 12612) :
    ∃ s ⊆ S, 2^(finrank ℝ E*t^287395) < s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε < separation (R x) (R y) :=
  Ready.scaled_packing (u := 12612) p.dim p l v

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Variance around the mean and the number of letters in a ball with small diameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

theorem mean_variance [Nontrivial E] (h : a.Nonempty) :
    (𝔼 X ∈ a, ‖point X-frame (rotMean a)‖^2) = 1-meanScore a := by
  simp only [norm_sub_sq_real,point_unit,expect_sub_distrib,← mul_expect,mean_id,expect_const h,
    expect_add_distrib]
  rw [meanScore]
  ring

theorem half_small {I : Type} {s : Finset I}
    {f : I → ℝ} (n : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (p : 0 < r)
    (low : 𝔼 i ∈ s, f i ≤ r/2) :
    ∃ b ⊆ s, s.card ≤ 2*b.card ∧ ∀ i ∈ b, f i ≤ r := by
  classical
  let b := s.filter fun i => f i ≤ r
  refine ⟨b,filter_subset _ _,?_,fun _ x => (mem_filter.mp x).2⟩
  have t := sum_le_sum (s := s) (g := f) (f :=
    fun i => r - (if f i ≤ r then r else 0)) (by
      intro i w
      split_ifs with k
      · rw [sub_self]; exact n i w
      · rw [sub_zero]; exact (not_le.mp k).le)
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← card_mul_expect] at t
  have z : (s.card:ℝ)*r ≤ (2*b.card)*r := by
    change (s.card:ℝ)*r - b.card*r ≤ _ at t
    linarith only [t,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) s.card)]
  exact_mod_cast le_of_mul_le_mul_right z p

theorem half_diameter [Nontrivial E] (h : a.Nonempty) (p : 0 < ε)
    (high : 1-meanScore a ≤ ε^2/32) :
    ∃ b ⊆ a, a.card ≤ 2*b.card ∧ ∀ X ∈ b, ∀ Y ∈ b, separation X Y ≤ ε/2 := by
  have k : (𝔼 X ∈ a, ‖point X-frame (rotMean a)‖^2) ≤ (ε/4)^2/2 := by
    rw [mean_variance h]
    linarith only [high]
  obtain ⟨b,sub,n,g⟩ := half_small (fun _ _ => sq_nonneg _) (by positivity) k
  have y (X : Rot E) (w : X ∈ b) : ‖point X-frame (rotMean a)‖ ≤ ε/4 :=
    le_of_sq_le_sq (g X w) (by positivity)
  refine ⟨b,sub,n,?_⟩
  intro X x Y z
  exact (norm_sub_le_norm_sub_add_norm_sub _ (frame (rotMean a)) _).trans (by
    rw [norm_sub_rev _ (point Y)]
    linarith only [y X x,y Y z])

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Distinguish translates of a concentrated cluster after rounding to a polynomially finer net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1200000

variable {I : Type} {s : Finset I} {A : I → Rot E} {r : ℝ}

theorem product_apart (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ε < separation (A i) (A j))
    (ap : Apart a r) (diam : ∀ X ∈ a, ∀ Y ∈ a, separation X Y ≤ ε/2)
    (fine : 2*δ ≤ r) (gap : 4*δ ≤ ε)
    {i j : I} (x : i ∈ s) (y : j ∈ s) (w : X ∈ a) (v : Y ∈ a)
    (h : separation (A i*X) (A j*Y) ≤ δ+δ) : i = j ∧ X = Y := by
  have k : i = j := by
    by_contra ne
    have q := separation_tri (A i*X) (A j*Y) (A j*X)
    rw [separation_right,separation_left] at q
    linarith only [h,q,gap,diam Y v X w,sep i x j y ne]
  subst j
  rw [separation_left] at h
  exact ⟨rfl,by_contra fun ne => (ap X w Y v ne).not_ge (by linarith only [fine,h])⟩

theorem translate_count (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ε < separation (A i) (A j))
    (ap : Apart a r) (diam : ∀ X ∈ a, ∀ Y ∈ a, separation X Y ≤ ε/2)
    (fine : 2*δ ≤ r) (gap : 4*δ ≤ ε)
    (cl : ∀ i ∈ s, ∀ X ∈ a, ∃ Z ∈ c, separation (A i*X) Z ≤ δ) :
    s.card*a.card ≤ c.card := by
  have ex : ∀ z ∈ s ×ˢ a, ∃ Z ∈ c, separation (A z.1*z.2) Z ≤ δ :=
    fun z w => cl z.1 (mem_product.mp w).1 z.2 (mem_product.mp w).2
  choose! g f u using ex
  rw [← card_product]
  refine card_le_card_of_injOn g f ?_
  intro x hx y hy h
  have q := u x hx
  rw [h] at q
  have m := u y hy
  rw [separation_symm] at m
  have z := product_apart sep ap diam fine gap (mem_product.mp hx).1 (mem_product.mp hy).1
    (mem_product.mp hx).2 (mem_product.mp hy).2
    ((separation_tri _ _ _).trans (add_le_add q m))
  exact Prod.ext z.1 z.2

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Every sufficiently large subfamily of the orbit has its mean bounded away from the unit sphere. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem mean_ceiling (p : Ready big i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (ep : 0 < ε) (tiny : 2*ε^2 ≤ invPower t 12612)
    (fine : 2*fixedFine t ≤ fixedS t) (gap : 4*fixedFine t ≤ ε)
    (size : c.card ≤ 2^k*a.card) (budget : k+1 ≤ finrank ℝ E*t^287395) :
    ε^2/32 < 1-meanScore a := by
  let := Ready.nontrivial p
  by_contra! high
  obtain ⟨f,sf,large,diam⟩ := half_diameter ne ep high
  obtain ⟨s,ss,more,ap⟩ := Ready.letter_packing p ep tiny
  obtain ⟨x,w⟩ := card_pos.mp ((by positivity : 0 < (2:ℕ)^(finrank ℝ E*t^287395)).trans more)
  let T (y : A) := (R x)⁻¹ * R y
  have sep : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → ε < separation (T y) (T z) := by
    intro y hy z hz d
    rw [show separation (T y) (T z) = separation (R y) (R z) from separation_left _ _ _]
    exact ap y hy z hz d
  have far : Apart f (fixedS t) :=
    fun _ e _ g d => o.apart _ (sub (sf e)) _ (sub (sf g)) d
  have len : 1 ≤ orbitLength t q j :=
    (show 1 ≤ q+1 by omega).trans (by simpa using orbit_poly big q j 0 (by decide))
  have cost : s.card*f.card ≤ c.card := by
    refine translate_count sep far diam fine gap ?_
    intro y hy X hx
    apply o.net.covers
    have u : T y ∈ relatives S R :=
      mem_image.mpr ⟨(x,y),mem_product.mpr ⟨ss w,ss hy⟩,rfl⟩
    refine pow_subset_pow_right (Ready.has_one p)
      (show 1+3*orbitLength t q j ≤ 32*orbitLength t q j by omega) ?_
    rw [pow_add,pow_one]
    exact mul_mem_mul u (o.words (sub (sf hx)))
  have b := (cost.trans size).trans (Nat.mul_le_mul_left _ large)
  rw [← mul_assoc,← pow_succ] at b
  have fp : 0 < f.card := Nat.pos_of_mul_pos_left (ne.card_pos.trans_le large)
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right (by decide : 0 < 2) budget).trans_lt more) fp).not_ge b

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One quantitative step on a separated subfamily using the same conjugation law and the same net in every round. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

set_option exponentiation.threshold 1500000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 6000001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem Design.ascend_at (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    {r₀ : ℕ} (low : 1 ≤ r₀) (top : r₀ ≤ 286199)
    (prec : 64*(dR Q+1)*(dR E)⁻¹ ≤ invPower t r₀)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card) (start : 10*invPower t r₀ ≤ meanScore a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      2*meanScore a*(1+meanScore a)-19*invPower t r₀ <
        (1+meanScore a)^2*meanScore f := by
  let := Ready.nontrivial p
  obtain ⟨U,hu,m⟩ := Design.middle p d ne
  obtain ⟨g,into,cl⟩ := orbit_round big (Ready.has_one p) (relatives_inv _ _) o hu sub
  have ep := invPower_pos big r₀
  have h' : invPower t r₀ ≤ 1 :=
    (invPower_tiny big low).trans (by norm_num)
  have b' : c.card^2 ≤ 2^(2*k)*(a ×ˢ a).card := by
    rw [card_product, two_mul,pow_add,← mul_mul_mul_comm]
    exact (sq c.card).le.trans (Nat.mul_le_mul size size)
  exact mean_ascent ne (fun _ hx _ hy l => o.apart _ (sub hx) _ (sub hy) l)
    (last_room big (t^32)) ((score_resolution big (t^32) p.dim).trans (invPower_mono big top)) h' ep start cl into
    (by positivity) b'
    ((ascent_pay big k).trans (mul_le_mul_of_nonneg_left (invPower_mono big top) (by norm_num)))
    (m.trans (add_le_add_right prec _))

theorem Design.accurate (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K) :
    64*(dR Q+1)*(dR E)⁻¹ ≤ invPower t 2000 := by
  have dim : power t ((splitSize t (finrank ℝ E))+2047) ≤ dR E :=
    Nat.cast_le.mpr (split_power big p.rank le_rfl)
  have rank : dR Q ≤ power t (splitSize t (finrank ℝ E)) := Nat.cast_le.mpr d.rank
  exact score_precision_at (by omega) big dim rank

theorem Design.ascend (p : Ready big i h S R J K) (d : Design law Q q t i h S R J K)
    (o : LargeOrbit (relatives S R) t q j b c) (sub : a ⊆ b)
    (ne : a.Nonempty) (size : c.card ≤ 2^k*a.card) (start : 10*invPower t 2000 ≤ meanScore a) :
    ∃ f ⊆ a, f.Nonempty ∧ c.card ≤ 2^(2*k+t^4)*f.card ∧
      2*meanScore a*(1+meanScore a)-19*invPower t 2000 <
        (1+meanScore a)^2*meanScore f :=
  Design.ascend_at p d (by decide) (by decide) (Design.accurate p d) o sub ne size start

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
