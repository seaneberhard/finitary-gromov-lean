/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotFlatPair
public import PowerGap.PilotPrelude

/-! Finite product means and the elementary contractions for independent signs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped BigOperators

variable {I Ω : Type} [Fintype I] [DecidableEq I]

theorem mean_prod [Fintype Ω] (f : I → Ω → ℝ) :
    (univ.expect fun u : I → Ω => ∏ i, f i (u i)) =
      ∏ i, univ.expect (f i) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.prod_sum f]

omit [DecidableEq I] in
theorem mean_witness [Nonempty I] (f : I → ℝ) :
    ∃ i, f i ≤ univ.expect f := by
  have p : ∑ i, f i ≤ ∑ _i : I, univ.expect f := by
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_mul_expect]
  obtain ⟨i,_,a⟩ := exists_le_of_sum_le univ_nonempty p
  exact ⟨i,a⟩

def signAt (u : I → Bool) (i : I) : ℝ := if u i then 1 else -1

omit [DecidableEq I] [Fintype I] in
@[simp] theorem sign_sq (u : I → Bool) (i : I) : signAt u i * signAt u i = 1 := by
  unfold signAt
  split <;> simp

def flipAt (i : I) : (I → Bool) ≃ (I → Bool) :=
  let f := fun u : I → Bool => fun j => if i = j then !(u j) else u j
  have h : Function.Involutive f := by
    intro u
    funext j
    simp only [f]
    split <;> simp
  ⟨f,f,h,h⟩

omit [Fintype I] in
theorem flipAt_apply (u : I → Bool) (i j : I) :
    flipAt i u j = if i = j then !(u j) else u j := rfl

omit [Fintype I] in
@[simp] theorem sign_flip (u : I → Bool) (i : I) :
    signAt (flipAt i u) i = -signAt u i := by
  cases e : u i <;> simp [signAt,flipAt_apply,e]

omit [Fintype I] in
theorem sign_stay (u : I → Bool) {i j : I} (h : i ≠ j) :
    signAt (flipAt i u) j = signAt u j := by simp [signAt,flipAt_apply,h]

theorem mean_odd (i : I) (f : (I → Bool) → ℝ)
    (odd : ∀ u, f (flipAt i u) = -f u) : univ.expect f = 0 := by
  have p := Fintype.expect_equiv (flipAt i) (fun u => -f u) f (fun u => (odd u).symm)
  rw [expect_neg_distrib] at p
  linarith only [p]

theorem mean_sign {i j : I} (h : i ≠ j) :
    (univ.expect fun u : I → Bool => signAt u i * signAt u j) = 0 := by
  apply mean_odd i
  intro u
  rw [sign_flip,sign_stay _ h,neg_mul]

theorem fourth {i j k l : I} (ij : i ≠ j) (kl : k ≠ l) :
    (univ.expect fun u : I → Bool =>
      signAt u i * signAt u j * (signAt u k * signAt u l)) =
      (if i = k ∧ j = l then (1:ℝ) else 0)+(if i = l ∧ j = k then 1 else 0) := by
  by_cases a : i = k
  · subst k
    simp only [kl,true_and,false_and,
      ite_false,add_zero, mul_mul_mul_comm (signAt _ i) _ (signAt _ i),sign_sq,one_mul]
    by_cases b : j = l
    · subst l
      simp
    rw [ite_eq_right b,mean_sign b]
  by_cases b : i = l
  · subst l
    simp only [a,true_and,false_and,
      ite_false,zero_add, mul_comm (signAt _ k) (signAt _ i),
      mul_mul_mul_comm (signAt _ i) _ (signAt _ i),sign_sq,one_mul]
    by_cases c : j = k
    · subst k
      simp
    rw [ite_eq_right c,mean_sign c]
  simp only [a,b,false_and,ite_false,add_zero]
  apply mean_odd i
  intro u
  rw [sign_flip,sign_stay _ ij,sign_stay _ a,sign_stay _ b,neg_mul,neg_mul]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The Gram matrix of a list of independent sign vectors, scaled by the square root of the list size. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {D M : Type} [Fintype M] [Nonempty M] [DecidableEq D]

abbrev Table (M D : Type) := M × D → Bool

def diag (a b : D) : ℝ := if a = b then 1 else 0

def gram (u : Table M D) (a b : D) : ℝ :=
  (∑ j, signAt u (j,a) * signAt u (j,b)) / Fintype.card M

@[simp] theorem diag_self (a : D) : diag a a = 1 := by simp [diag]

omit [DecidableEq D] in
@[simp] theorem gram_self (u : Table M D) (a : D) : gram u a a = 1 := by
  simp [gram]

variable [DecidableEq M] [Fintype D]

theorem mean_gram (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (a b : D) :
    (univ.expect fun u : Table M D => gram u a b) = diag a b := by
  by_cases e : a = b
  · subst b
    simp
  unfold gram
  rw [← expect_div,expect_sum_comm]
  have h (j : M) : (j,a) ≠ (j,b) := by simp [e]
  simp [mean_sign (h _),diag,e]

def cov (M : Type) [Fintype M] [DecidableEq M] (a b c d : D) : ℝ :=
  (univ.expect fun u : Table M D => gram u a b * gram u c d) - diag a b * diag c d

theorem cov_symm (M : Type) [Fintype M] [DecidableEq M] (a b c d : D) :
    cov M a b c d = cov M c d a b := by
  simp only [cov,mul_comm (gram _ a b),mul_comm (diag a b)]

theorem cov_diag (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (a b c : D) :
    cov M a a b c = 0 := by simp [cov,mean_gram]

theorem cov_off (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] {a b c d : D}
    (ab : a ≠ b) (cd : c ≠ d) :
    cov M a b c d = (diag (a,b) (c,d) + diag (a,b) (d,c)) / (Fintype.card M : ℝ) := by
  have h (j k : M) :
      (univ.expect fun u : Table M D =>
        signAt u (j,a)*signAt u (j,b)*(signAt u (k,c)*signAt u (k,d))) =
      if j = k then diag (a,b) (c,d) + diag (a,b) (d,c) else 0 := by
    rw [fourth (by simp [ab]) (by simp [cd])]
    by_cases e : j = k <;> simp [e,diag]
  unfold cov gram
  rw [show diag a b = 0 by simp [diag,ab],zero_mul,sub_zero]
  simp only [div_mul_div_comm,← expect_div,sum_mul,mul_sum,expect_sum_comm,h]
  simp [nsmul_eq_mul]
  field_simp

theorem cov_row (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] {a b : D}
    (ab : a ≠ b) (c d : D) :
    cov M a b c d = (diag (a,b) (c,d) + diag (b,a) (c,d)) / (Fintype.card M : ℝ) := by
  by_cases cd : c = d
  · subst c
    rw [cov_symm,cov_diag]
    by_cases e : a = d
    · subst d
      simp [diag,ab.symm]
    simp [diag,e]
  rw [cov_off M ab cd]
  simp only [diag,Prod.mk.injEq,and_comm]

theorem cov_nonneg (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (a b c d : D) :
    0 ≤ cov M a b c d := by
  by_cases h : a = b
  · subst b
    rw [cov_diag]
  rw [cov_row M h]
  unfold diag
  split_ifs <;> positivity

theorem cov_sum (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (a b : D) :
    ∑ c, ∑ d, cov M a b c d ≤ 2 / (Fintype.card M : ℝ) := by
  by_cases h : a = b
  · subst b
    simp [cov_diag]
    positivity
  simp only [cov_row M h, ← sum_div, sum_add_distrib, ← Fintype.sum_prod_type (diag (a,b)),
    ← Fintype.sum_prod_type (diag (b,a))]
  simp [diag,one_add_one_eq_two]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Variance of an arbitrary finite linear combination. A nonnegative symmetric kernel is bounded by its maximum row sum. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {Ω X Y E : Type} [Fintype X] [Fintype Y] [Fintype Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def quad (K : X → X → ℝ) (v : X → E) :=
  ∑ x, ∑ y, K x y * ⟪v x,v y⟫

def mix (g : X → ℝ) (v : X → E) := ∑ x, g x • v x

theorem mix_sq (g : X → ℝ) (v : X → E) :
    ‖mix g v‖^2 = quad (fun x y => g x*g y) v := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [mix,quad,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [real_inner_comm (v y)]

theorem mix_sub (g h : X → ℝ) (v : X → E) :
    mix g v - mix h v = mix (fun x => g x-h x) v := by
  simp only [mix,sub_smul,sum_sub_distrib]

theorem mix_variance [Nonempty Ω] (g : Ω → X → ℝ) (h : X → ℝ) (v : X → E)
    (mean : ∀ x, (univ.expect fun u => g u x) = h x) :
    (univ.expect fun u => ‖mix (g u) v - mix h v‖^2) =
      quad (fun x y => (univ.expect fun u => g u x*g u y) - h x*h y) v := by
  simp only [mix_sub,mix_sq,quad,expect_sum_comm,← expect_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [sub_mul,mul_sub,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,mean]
  ring

structure KernelBound (K : X → X → ℝ) (b : ℝ) : Prop where
  symm : ∀ x y, K x y = K y x
  pos : ∀ x y, 0 ≤ K x y
  total : ∀ x, ∑ y, K x y ≤ b

theorem KernelBound.control {K : X → X → ℝ} {b : ℝ} (p : KernelBound K b)
    (v : X → E) : quad K v ≤ b * ∑ x, ‖v x‖^2 := by
  let R := fun x y => K x y * ‖v x‖^2
  have one : ∑ x, ∑ y, R x y ≤ b * ∑ x, ‖v x‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold R
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (p.total x) (sq_nonneg _)
  have both : 2*quad K v ≤ ∑ x, ∑ y, (R x y+R y x) := by
    simp only [quad,mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    unfold R
    rw [p.symm y x,← mul_add,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (p.pos x y)
    linarith only [norm_sub_sq_real (v x) (v y),sq_nonneg ‖v x-v y‖]
  simp only [sum_add_distrib] at both
  rw [sum_comm (f := fun x y => R y x)] at both
  linarith only [one,both]

theorem quad_sum {J : Type} (s : Finset J) (f : J → X → X → ℝ) (v : X → E) :
    quad (fun x y => ∑ i ∈ s, f i x y) v = ∑ i ∈ s, quad (f i) v := by
  simp only [quad,sum_mul]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun x _ => sum_comm

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Condition on identical unobserved coordinates, leaving just the row covariance on a chosen subset of slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

variable {X A B E : Type} [Fintype X] [Fintype A] [Fintype B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def front (e : X ≃ A × B) (p : X × X) := ((e p.1).1,(e p.2).1)

def same [DecidableEq B] (e : X ≃ A × B) (p : X × X) : ℝ :=
  diag (e p.1).2 (e p.2).2

def join (e : X ≃ A × B) (p : A × A) (z : B) :=
  (e.symm (p.1,z),e.symm (p.2,z))

omit [Fintype X] [Fintype A] [Fintype B] in
@[simp] theorem front_join (e : X ≃ A × B) (p : A × A) (z : B) :
    front e (join e p z) = p := by simp [front,join]

theorem sum_same [DecidableEq B] (e : X ≃ A × B) (f : X × X → ℝ) :
    ∑ p, same e p * f p = ∑ a : A × A, ∑ b, f (join e a b) := by
  let g := fun p : (A × A) × (B × B) =>
    diag p.2.1 p.2.2 * f (e.symm (p.1.1,p.2.1),e.symm (p.1.2,p.2.2))
  let t : X × X ≃ (A × A) × (B × B) :=
    (Equiv.prodCongr e e).trans (Equiv.prodProdProdComm A B A B)
  have h (p) : same e p * f p = g (t p) := by
    change _ = diag (e p.1).2 (e p.2).2 *
      f (e.symm ((e p.1).1,(e p.1).2),e.symm ((e p.2).1,(e p.2).2))
    simp [same]
  rw [Fintype.sum_equiv t _ g h,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp [g,diag,join]

def part (e : X ≃ A × B) (v : X × X → E) (p : A × A) :=
  ∑ b, v (join e p b)

def restrictK [DecidableEq B] (e : X ≃ A × B) (K : A × A → A × A → ℝ)
    (p q : X × X) :=
  same e p * same e q * K (front e p) (front e q)

theorem contract_quad [DecidableEq B] (e : X ≃ A × B) (K : A × A → A × A → ℝ)
    (v : X × X → E) :
    quad (restrictK e K) v = quad K (part e v) := by
  simp only [quad,restrictK,mul_assoc]
  simp_rw [← mul_sum, sum_same e, front_join]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp only [part,sum_inner,inner_sum,mul_sum]
  rw [sum_comm]

def pairs (v : X → E) (p : X × X) := v p.1 ⊗ₜ[ℝ] v p.2

def purity (e : X ≃ A × B) (v : X → E) : ℝ :=
  ∑ a, ‖part e (pairs v) a‖^2

theorem purity_le (e : X ≃ A × B) (v : X → E) :
    purity e v ≤ (∑ x, ‖v x‖^2)^2 := by
  let r := fun a : A => ∑ b : B, ‖v (e.symm (a,b))‖^2
  have total : ∑ x, ‖v x‖^2 = ∑ a, r a := by
    rw [← Equiv.sum_comp e.symm (fun x => ‖v x‖^2),Fintype.sum_prod_type]
  unfold purity
  rw [total,sq (∑ a, r a),sum_mul_sum,Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
  have q : ‖part e (pairs v) (a,c)‖ ≤
      ∑ b : B, ‖v (e.symm (a,b))‖ * ‖v (e.symm (c,b))‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [join,pairs,norm_tmul,le_refl]
  exact (pow_le_pow_left₀ (norm_nonneg _) q 2).trans
    (sum_mul_sq_le_sq_mul_sq univ _ _)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Factor the variance kernel for independent sign tables over the subsets of slots that contribute a centered fluctuation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D M E : Type} [Fintype I] [DecidableEq I] [DecidableEq D]
  [Fintype M] [DecidableEq M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def weight (u : I → Table M D) (p : (I → D) × (I → D)) :=
  ∏ i, gram (u i) (p.1 i) (p.2 i)

def kprod [Fintype D] (M : Type) [Fintype M] [DecidableEq M]
    (p q : (I → D) × (I → D)) :=
  ∏ i, cov M (p.1 i) (p.2 i) (q.1 i) (q.2 i)

omit [DecidableEq I] in
theorem diag_prod (a b : I → D) :
    ∏ i, diag (a i) (b i) = diag a b := by
  by_cases e : a = b
  · subst b
    simp
  obtain ⟨i,ne⟩ := Function.ne_iff.mp e
  rw [prod_eq_zero (mem_univ i) (by simp [diag,ne])]
  simp [diag,e]

variable [Fintype D]

theorem mean_weight (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (p : (I → D) × (I → D)) :
    (univ.expect fun u : I → Table M D => weight u p) = diag p.1 p.2 := by
  unfold weight
  rw [mean_prod (fun i v => gram v (p.1 i) (p.2 i))]
  simp only [mean_gram,diag_prod]

theorem kprod_total (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (p : (I → D) × (I → D)) :
    ∑ q, kprod M p q ≤ (2 / (Fintype.card M : ℝ)) ^ Fintype.card I := by
  let f := fun (i : I) a b => cov M (p.1 i) (p.2 i) a b
  have r (a : I → D) : ∑ b : I → D, kprod M p (a,b) = ∏ i, ∑ x, f i (a i) x :=
    (Fintype.prod_sum (fun i x => f i (a i) x)).symm
  rw [Fintype.sum_prod_type]
  simp_rw [r]
  rw [← Fintype.prod_sum (fun i y => ∑ x, f i y x)]
  rw [show Fintype.card I = #(univ : Finset I) from card_univ.symm,← prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun y _ => sum_nonneg fun x _ =>
    cov_nonneg _ _ _ _ _) (fun i _ => cov_sum M (p.1 i) (p.2 i))

theorem kprod_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] :
    KernelBound (kprod (I := I) (D := D) M) ((2 / (Fintype.card M : ℝ)) ^ Fintype.card I) := by
  exact ⟨fun p q => prod_congr rfl fun i _ => cov_symm _ _ _ _ _,
    fun p q => prod_nonneg fun i _ => cov_nonneg _ _ _ _ _,kprod_total M⟩

def piece (M : Type) [Fintype M] [DecidableEq M] (s : Finset I)
    (p q : (I → D) × (I → D)) : ℝ :=
  (∏ i ∈ s, cov M (p.1 i) (p.2 i) (q.1 i) (q.2 i)) *
    ∏ i ∈ univ \ s, (diag (p.1 i) (p.2 i)*diag (q.1 i) (q.2 i))

theorem piece_empty (M : Type) [Fintype M] [DecidableEq M] (p q : (I → D) × (I → D)) :
    piece M ∅ p q = diag p.1 p.2 * diag q.1 q.2 := by
  simp [piece,prod_mul_distrib,diag_prod]

theorem weight_cov (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    (p q : (I → D) × (I → D)) :
    (univ.expect fun u : I → Table M D => weight u p * weight u q)
      - diag p.1 p.2 * diag q.1 q.2 =
        ∑ s ∈ univ.powerset.erase ∅, piece M s p q := by
  let f := fun i => cov M (p.1 i) (p.2 i) (q.1 i) (q.2 i)
  let g := fun i => diag (p.1 i) (p.2 i)*diag (q.1 i) (q.2 i)
  have fg (i) : (univ.expect fun v : Table M D =>
      gram v (p.1 i) (p.2 i) * gram v (q.1 i) (q.2 i)) = f i+g i := by
    simp only [f,g,cov,sub_add_cancel]
  simp only [weight,← prod_mul_distrib]
  rw [mean_prod (fun i (v : Table M D) =>
    gram v (p.1 i) (p.2 i) * gram v (q.1 i) (q.2 i))]
  simp_rw [fg]
  rw [prod_add, sum_erase_eq_sub (by simp), piece_empty]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! At a set of marked slots the only remaining cost is the squared Hilbert–Schmidt norm of the corresponding row covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def splitSet (s : Finset I) (D : Type) :
    (I → D) ≃ (s → D) × ({i // i ∉ s} → D) :=
  Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => D)

def splitAt (i : I) (D : Type) :
    (I → D) ≃ D × ({j // j ≠ i} → D) := Equiv.piSplitAt i (fun _ => D)

omit [Fintype D] in
theorem same_slots (s : Finset I) (p : (I → D) × (I → D)) :
    ∏ i ∈ univ \ s, diag (p.1 i) (p.2 i) = same (splitSet s D) p := by
  rw [prod_subtype _ (p := fun i => i ∉ s) (by simp)]
  exact diag_prod (fun i : {i // i ∉ s} => p.1 i) (fun i : {i // i ∉ s} => p.2 i)

theorem piece_cut (M : Type) [Fintype M] [DecidableEq M] (s : Finset I) :
    piece (D := D) M s = restrictK (splitSet s D) (kprod M) := by
  funext p q
  rw [piece,prod_mul_distrib,same_slots,same_slots,mul_comm]
  congr 1
  rw [prod_subtype _ (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  rfl

omit [Fintype D] in
theorem same_single (i : I) (p : (I → D) × (I → D)) :
    ∏ j ∈ univ \ ({i} : Finset I), diag (p.1 j) (p.2 j) = same (splitAt i D) p := by
  rw [prod_subtype _ (p := fun j => j ≠ i) (by simp)]
  exact diag_prod (fun j : {j // j ≠ i} => p.1 j) (fun j : {j // j ≠ i} => p.2 j)

def oneK (M : Type) [Fintype M] [DecidableEq M] (p q : D × D) :=
  cov M p.1 p.2 q.1 q.2

theorem oneK_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] :
    KernelBound (oneK (D := D) M) (2 / (Fintype.card M : ℝ)) := by
  refine ⟨fun p q => cov_symm _ _ _ _ _,fun p q => cov_nonneg _ _ _ _ _,fun p => ?_⟩
  rw [Fintype.sum_prod_type]
  exact cov_sum M p.1 p.2

theorem piece_one (M : Type) [Fintype M] [DecidableEq M] (i : I) :
    piece (D := D) M {i} = restrictK (splitAt i D) (oneK M) := by
  funext p q
  rw [piece,prod_singleton,prod_mul_distrib,same_single,same_single,mul_comm]
  rfl

def due (β θ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then β*θ else β^k

theorem piece_bound (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} {θ : ℝ} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (small : ∀ i : I, purity (splitAt i D) v ≤ θ)
    (s : Finset I) (ne : s ≠ ∅) :
    quad (piece M s) (pairs v) ≤ due (2 / (Fintype.card M : ℝ)) θ s.card := by
  rw [due,ite_eq_right (card_eq_zero.not.mpr ne)]
  split
  next e =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp e
    rw [piece_one,contract_quad]
    exact ((oneK_bound M).control _).trans (mul_le_mul_of_nonneg_left (small i) (by positivity))
  rw [piece_cut,contract_quad]
  refine ((kprod_bound M).control _).trans ?_
  rw [Fintype.card_coe]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (purity_le (splitSet s D) v).trans ((pow_le_pow_left₀
    (sum_nonneg fun _ _ => sq_nonneg _) norm 2).trans_eq (one_pow 2))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A deterministic choice of sign lists with a dimension-independent variance bound when all the two-slot reductions have low purity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β θ : ℝ}

theorem partial_bound (n : ℕ) (p : 0 ≤ β) (s : β ≤ 1/2) :
    ∑ k ∈ range n, β^k ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,← sum_mul,pow_zero]
    linarith only [mul_le_mul_of_nonneg_right ih p,s]

theorem due_total (n : ℕ) (p : 0 ≤ β) (s : (n : ℝ)*β ≤ 1/2) (θ : ℝ) :
    ∑ k ∈ range (n+1), n.choose k • due β θ k ≤
      (n:ℝ)*β*θ + 2*((n:ℝ)*β)^2 := by
  cases n with
  | zero => simp [due]
  | succ m =>
    let n := m+1
    have q (k : ℕ) (_ : k ∈ range m) :
        n.choose (k+1+1) • due β θ (k+1+1) ≤ ((n:ℝ)*β)^2*((n:ℝ)*β)^k := by
      rw [nsmul_eq_mul,show due β θ (k+1+1) = β^(k+1+1) from by simp [due],
        ← pow_add,show 2+k = k+1+1 by omega,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
    have a := sum_le_sum q
    rw [← mul_sum] at a
    have b := a.trans (mul_le_mul_of_nonneg_left (partial_bound m (by positivity) s) (sq_nonneg _))
    rw [sum_range_succ',sum_range_succ']
    rw [show due β θ 0 = 0 by simp [due],smul_zero,add_zero,
      show due β θ (0+1) = β*θ by simp [due],nsmul_eq_mul,
      show (m+1).choose (0+1) = m+1 by simp]
    unfold n at b
    linarith only [b]

def sampled {M : Type} [Fintype M] (u : I → Table M D) (v : (I → D) → E) :=
  mix (weight u) (pairs v)

def raw {X : Type} [Fintype X] (v : X → E) := ∑ x, TensorProduct.tmul ℝ (v x) (v x)

theorem raw_mix {X : Type} [Fintype X] [DecidableEq X] (v : X → E) :
    raw v = mix (fun p : X × X => diag p.1 p.2) (pairs v) := by
  simp [raw,mix,Fintype.sum_prod_type,pairs,diag,ite_smul]

theorem sampled_mean (M : Type) [Fintype M] [Nonempty M] [DecidableEq M]
    {v : (I → D) → E} (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (small : ∀ i : I, purity (splitAt i D) v ≤ θ)
    (fit : (Fintype.card I : ℝ)*(2 / Fintype.card M) ≤ 1/2) :
    ∃ u : I → Table M D, ‖sampled u v - raw v‖^2 ≤
      ↑(Fintype.card I)*(2 / Fintype.card M)*θ + 2*(↑(Fintype.card I)*(2 / Fintype.card M : ℝ))^2 := by
  obtain ⟨u,a⟩ := mean_witness fun u : I → Table M D => ‖sampled u v - raw v‖^2
  refine ⟨u,a.trans ?_⟩
  simp only [sampled,raw_mix]
  rw [mix_variance _ _ _ (mean_weight M)]
  simp_rw [weight_cov]
  rw [quad_sum _ (fun s => piece M s)]
  let f := due (2 / Fintype.card M : ℝ) θ
  have b (s : Finset I) (h : s ∈ univ.powerset.erase ∅) :
      quad (piece M s) (pairs v) ≤ f s.card :=
    piece_bound _ norm small s (mem_erase.mp h).1
  refine (sum_le_sum b).trans ?_
  rw [sum_erase_eq_sub (by simp),card_empty,show f 0 = 0 by simp [f,due],sub_zero,
    sum_powerset_apply_card f,card_univ]
  exact due_total _ (by positivity) fit θ

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Turning vector-valued coordinates into tensors, and their row covariances into positive operators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct

variable {X E F : Type} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def pack (b : OrthonormalBasis X ℝ F) (v : X → E) := ∑ x, v x ⊗ₜ[ℝ] b x

theorem pack_at (b : OrthonormalBasis X ℝ F) (v : X → E) (x : X) :
    mat (pack b v) (b x) = v x := by
  classical
  rw [pack,map_sum,_root_.sum_apply]
  simp only [mat_pure,InnerProductSpace.rankOne_apply]
  rw [sum_eq_single_of_mem x (mem_univ x)]
  · rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,one_smul]
  exact fun y _ h => by rw [b.orthonormal.2 h,zero_smul]

theorem pack_inner (b : OrthonormalBasis X ℝ F) (v w : X → E) :
    ⟪pack b v,pack b w⟫ = ∑ x, ⟪v x,w x⟫ := by
  rw [pair_inner b]
  simp only [pack_at]

theorem pack_norm (b : OrthonormalBasis X ℝ F) (v : X → E) :
    ‖pack b v‖^2 = ∑ x, ‖v x‖^2 := by
  rw [pair_norm b]
  simp only [pack_at]

theorem pack_cov (b : OrthonormalBasis X ℝ F) (v : X → E) :
    marginal (pack b v) = mat (raw v) := by
  ext x
  change mat (pack b v) (adjoint (mat (pack b v)) x) = _
  rw [← b.sum_repr' (adjoint (mat (pack b v)) x)]
  rw [map_sum,raw,map_sum,_root_.sum_apply]
  simp only [map_smul,adjoint_inner_right,pack_at,mat_pure,InnerProductSpace.rankOne_apply]

theorem raw_inner (v : X → E) (T : E ⊗[ℝ] E) :
    ⟪T,raw v⟫ = ∑ x, ⟪mat T (v x),v x⟫ := by
  simp only [raw,inner_sum,mat_inner]

theorem raw_symm (v : X → E) : (mat (raw v)).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪mat (raw v) x,y⟫ = ⟪x,mat (raw v) y⟫
  rw [real_inner_comm _ x,mat_inner,mat_inner]
  simp only [raw,sum_inner,inner_tmul,mul_comm]

theorem raw_trace (v : X → E) :
    ⟪vec (1 : E →L[ℝ] E),raw v⟫ = ∑ x, ‖v x‖^2 := by
  rw [raw_inner,mat_vec]
  simp

theorem raw_sq (v : X → E) :
    ‖raw v‖^2 ≤ ‖mat (raw v)‖ * ∑ x, ‖v x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,raw_inner,mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((mat _).le_opNorm _) (norm_nonneg _))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The purity sum indexed by a single coordinate is exactly the Hilbert–Schmidt square of the corresponding two-slot reduction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap

variable {A B X E F : Type} [Fintype A] [Fintype B] [Fintype X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def reframe (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E) (v : X → E) (y : B) :=
  pack b (fun a => v (e.symm (a,y)))

omit [Fintype X] [Fintype B] in
theorem reframe_mass (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E)
    (v : X → E) (y : B) :
    ‖reframe e b v y‖^2 = ∑ a, ‖v (e.symm (a,y))‖^2 := pack_norm _ _

theorem reframe_total (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E)
    (v : X → E) :
    ∑ y, ‖reframe e b v y‖^2 = ∑ x, ‖v x‖^2 := by
  simp only [reframe_mass]
  rw [← e.symm.sum_comp (fun x => ‖v x‖^2),Fintype.sum_prod_type,sum_comm]

theorem swap_sums (f : A → A → B → B → ℝ) :
    ∑ a, ∑ c, ∑ y, ∑ z, f a c y z = ∑ y, ∑ z, ∑ a, ∑ c, f a c y z := by
  let g := fun p : A × A => fun q : B × B => f p.1 p.2 q.1 q.2
  simpa only [g,Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ) (f := g))

omit [Fintype X] in
theorem purity_eq (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E)
    (v : X → E) : purity e v = ‖raw (reframe e b v)‖^2 := by
  rw [purity,Fintype.sum_prod_type]
  simp only [← real_inner_self_eq_norm_sq,part,raw,sum_inner,inner_sum,pairs,join,
    inner_tmul,reframe,pack_inner,sum_mul_sum]
  exact swap_sums (fun a c z y =>
    ⟪v (e.symm (a,y)),v (e.symm (a,z))⟫ * ⟪v (e.symm (c,y)),v (e.symm (c,z))⟫)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bundle all slots apart from a chosen pair into one coefficient space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap

variable {A B X E F : Type} [Fintype A] [Fintype B] [Fintype X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E) (c : OrthonormalBasis B ℝ F) (v : X → E)

def slice (e : X ≃ A × B) (b : OrthonormalBasis A ℝ E)
    (c : OrthonormalBasis B ℝ F) (v : X → E) := pack c (reframe e b v)

theorem slice_mass :
    ‖slice e b c v‖^2 = ∑ x, ‖v x‖^2 := by
  rw [slice,pack_norm,reframe_total]

omit [Fintype X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem slice_assoc :
    assocIsometry ℝ E E F (slice e b c v) =
      pack (b.tensorProduct c) (fun p => v (e.symm p)) := by
  simp only [slice,reframe,pack,Fintype.sum_prod_type,TensorProduct.sum_tmul,
    map_sum,OrthonormalBasis.tensorProduct_apply]
  rw [sum_comm]
  rfl

theorem slice_cov :
    marginal (assocIsometry ℝ E E F (slice e b c v)) = mat (raw v) := by
  rw [slice_assoc,pack_cov]
  unfold raw
  rw [e.symm.sum_comp (fun x => v x ⊗ₜ[ℝ] v x)]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A list of signed probes controls the motion of every column of its Gram matrix. The loss is linear in the input dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {M D E : Type} [Fintype M] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Rot E} {δ : ℝ}

theorem sign_norm {X : Type} (u : X → Bool) (x : X) :
    ‖signAt u x‖ = 1 := by unfold signAt; split <;> simp

def signedRow (b : OrthonormalBasis D ℝ E) (u : Table M D) (j : M) : E :=
  ∑ x, signAt u (j,x) • b x

def probe (b : OrthonormalBasis D ℝ E) (u : Table M D) (j : M) : E :=
  (Fintype.card D : ℝ)⁻¹ • signedRow b u j

def column (b : OrthonormalBasis D ℝ E) (u : Table M D) (y : D) : E :=
  (Fintype.card M : ℝ)⁻¹ • ∑ j, signAt u (j,y) • signedRow b u j

omit [Fintype M] in
theorem row_norm (b : OrthonormalBasis D ℝ E) (u : Table M D) (j : M) :
    ‖signedRow b u j‖ ≤ Fintype.card D := by
  unfold signedRow
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul,sign_norm,b.orthonormal.norm_eq_one,sum_const,card_univ,
    nsmul_eq_mul,mul_one]

omit [Fintype M] in
theorem probe_norm [Nonempty D] (b : OrthonormalBasis D ℝ E) (u : Table M D) (j : M) :
    ‖probe b u j‖ ≤ 1 := by
  rw [probe,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
  exact row_norm b u j

omit [Fintype M] in
theorem row_inner (b : OrthonormalBasis D ℝ E) (u : Table M D) (j : M) (x : D) :
    ⟪signedRow b u j,b x⟫ = signAt u (j,x) := by
  classical
  simp [signedRow,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

theorem column_inner (b : OrthonormalBasis D ℝ E) (u : Table M D) (y x : D) :
    ⟪column b u y,b x⟫ = gram u x y := by
  simp only [column,real_inner_smul_left,sum_inner,row_inner,gram,div_eq_inv_mul]
  simp only [mul_comm (signAt u (_,y))]

omit [Fintype D] in
theorem avg_row [Nonempty M] (u : Table M D) (y : D) (f : M → E)
    (small : ∀ j, ‖f j‖ ≤ δ) :
    ‖(Fintype.card M : ℝ)⁻¹ • ∑ j, signAt u (j,y) • f j‖ ≤ δ := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_smul,sign_norm,one_mul,sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun j _ => small j))

theorem column_norm [Nonempty M] (b : OrthonormalBasis D ℝ E) (u : Table M D) (y : D) :
    ‖column b u y‖ ≤ Fintype.card D := avg_row u y _ (row_norm b u)

theorem column_change [Nonempty M] [Nonempty D]
    (b : OrthonormalBasis D ℝ E) (u : Table M D) (y : D)
    (fix : ∀ j, ‖V (probe b u j)-probe b u j‖ ≤ δ) :
    ‖V (column b u y)-column b u y‖ ≤ Fintype.card D * δ := by
  simp only [column,map_smul,map_sum,← smul_sub,← sum_sub_distrib]
  apply avg_row
  intro j
  have k := fix j
  rw [probe,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)] at k
  exact k

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A coordinate description of tensor testing and its continuity on tuples of bounded vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ε δ C : ℝ}

theorem product_change (s : Finset I) (f g : I → ℝ)
    (dp : 0 ≤ δ) (cp : 0 ≤ C)
    (left : ∀ i, |f i| ≤ C) (right : ∀ i, |g i| ≤ C)
    (change : ∀ i, |f i-g i| ≤ C*δ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ s.card * δ * C^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ne ih =>
    rw [prod_insert ne,prod_insert ne,card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one,pow_succ]
    have a : |∏ j ∈ s, f j| ≤ C^s.card := by
      rw [abs_prod]
      exact (Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => left j).trans_eq
        (prod_const _)
    have e : f i*(∏ j ∈ s, f j) - g i*(∏ j ∈ s, g j) =
        (f i-g i)*(∏ j ∈ s, f j)+g i*((∏ j ∈ s, f j)-(∏ j ∈ s, g j)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (change i) a (abs_nonneg _) (by positivity))
      (mul_le_mul (right i) ih (abs_nonneg _) cp)).trans_eq (by ring)

variable [Fintype I] [DecidableEq I] [Fintype D]

def test (b : OrthonormalBasis D ℝ E) (v : (I → D) → E) (z : I → E) :=
  ∑ x, (∏ i, ⟪z i,b (x i)⟫) • v x

theorem test_change (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (norm : ∑ x, ‖v x‖^2 ≤ 1) {z w : I → E}
    (dp : 0 ≤ δ) (cp : 0 ≤ C)
    (left : ∀ i, ‖z i‖ ≤ C) (right : ∀ i, ‖w i‖ ≤ C)
    (change : ∀ i, ‖z i-w i‖ ≤ C*δ) :
    ‖test b v z - test b v w‖ ≤
      Fintype.card (I → D) * (Fintype.card I * δ * C^Fintype.card I) := by
  unfold test
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← card_univ (α := I → D),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => ?_
  have h : ‖v x‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact (single_le_sum (f := fun y => ‖v y‖^2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans norm
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) h).trans ?_
  have small (y : E) (i : I) : |⟪y,b (x i)⟫| ≤ ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.norm_eq_one,mul_one])
  have p := product_change univ (fun i => ⟪z i,b (x i)⟫) (fun i => ⟪w i,b (x i)⟫)
    dp cp (fun i => (small _ _).trans (left i)) (fun i => (small _ _).trans (right i))
    (fun i => by rw [← inner_sub_left]; exact (small _ _).trans (change i))
  rwa [card_univ] at p

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
