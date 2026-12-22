/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalSignedNoise
public import PowerGap.PilotPrelude

/-! Drift and noise estimates for a product of independent signed conjugates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def leftAction (Y : Rot E) : Rot (E ⊗[ℝ] E) := congrIsometry Y (1 : Rot E)

theorem left_vec (Y : Rot E) (M : E →L[ℝ] E) :
    leftAction Y (vec M) = vec (op Y*M) := by
  apply mat_injective
  ext y
  rw [mat_vec]
  have e := mat_action Y (1 : Rot E) (vec M) y
  rw [mat_vec] at e
  exact e

theorem left_vector (Y Z : Rot E) :
    vector (Y*Z)-vector Y = leftAction Y (vector Z) := by
  rw [vector_eq,vector_eq,vector_eq,← frame_sub,map_mul op,sub_sub_sub_cancel_right,
    frame,frame,map_smul,left_vec,mul_sub,mul_one]

abbrev data (law : Law E) := subtractMean (sample law) action

theorem signed_drift (law : Law E) (X Y : Rot E) :
    (sample law).avg (increment vector (signed X) (data law) (vector X) Y) =
      leftAction Y (((sample law).avg action) (vector X)) := by
  have a := (action_iso law).center.on_vec (vector X)
  unfold increment data
  simp only [left_vector,← action_vector]
  rw [Pool.sub,a,sub_zero]
  exact ((sample law).lin (leftAction Y).toLinearEquiv.toLinearMap
    (fun a => action a (vector X))).trans (congrArg (leftAction Y)
      ((sample law).apply action (vector X)))

theorem signed_error (law : Law E) (X Y : Rot E) (a : Draw E) :
    ‖increment vector (signed X) (data law) (vector X) Y a‖^2 ≤
      2*‖vector (Y*signed X a)-vector Y-action a (vector X)‖^2 +
      2*‖((sample law).avg action) (vector X)‖^2 := by
  rw [increment,data,subtractMean,sub_apply,sub_sub_eq_add_sub,add_sub_right_comm,norm_add_sq_real]
  linarith only [twice_dot (vector (Y*signed X a)-vector Y-action a (vector X))
    (((sample law).avg action) (vector X))]

theorem StepMix.localError (h : StepMix law r X) (size : ‖vector X‖^2 ≤ 4*r) :
    LocalError (sample law) (data law) (vector X) vector (signed X) r where
  start := sub_self _
  size := size
  drift Y := by
    rw [signed_drift,(leftAction Y).norm_map]
    exact h.drift size
  noise Y := by
    have b := (sample law).mono (fun a _ => signed_error law X Y a)
    rw [Pool.add,Pool.mul,Pool.const] at b
    linarith only [b,h.noise Y,h.drift size]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Every signed product is short. The bit cost comes entirely from a single net for the full word ball. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem batch_mem {A G : Type} [Monoid G] [DecidableEq G] {u : A → G} {p : Pool A}
    {d : Finset G} (short : ∀ a ∈ p.supp, u a ∈ d^m) (n : ℕ)
    {b : Batch A n} (hb : b ∈ (p.batch n).supp) : product u n b ∈ d^(n*m) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product,Nat.succ_mul,pow_add]
    have b₀ : b ∈ (p.batch n).supp ×ˢ p.supp := hb
    exact mul_mem_mul (ih (mem_product.mp b₀).1) (short b.2 (mem_product.mp b₀).2)

omit [FiniteDimensional ℝ E] in
theorem signed_mem (sym : D⁻¹ = D) (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (x : X ∈ D)
    (a : Draw E) (ha : a ∈ (sample law).supp) : signed X a ∈ D^(4*q+1) := by
  have a₀ : a ∈ law.atoms ×ˢ fair.supp := ha
  have y : flip a X ∈ D^1 := by
    have w := word_inv sym (show X ∈ D^1 by simpa)
    unfold flip
    split
    · exact w
    · simpa
  rw [show 4*q+1 = 2*q+1+2*q by omega]
  exact turn_word sym y (short _ (mem_product.mp a₀).1)

def readout (f : Rot E → Rot E) (R : I → Rot E) (n : ℕ)
    (b : Batch (Draw E) n) (i : I) := f (product (signed (R i)) n b)

theorem record_net (one : 1 ∈ D) (sym : D⁻¹ = D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q)) (letters : ∀ i ∈ s, R i ∈ D)
    (space : n*(4*q+1) ≤ m) (net : Net (D^m) ε c) :
    ∃ f : Rot E → Rot E, ∀ b ∈ ((sample law).batch n).supp, ∀ i ∈ s,
      readout f R n b i ∈ c ∧
      ‖vector (product (signed (R i)) n b)-vector (readout f R n b i)‖^2 ≤ ε^2 := by
  obtain ⟨f,h⟩ := net.assign
  refine ⟨f,fun b hb i hi => ?_⟩
  have z := h _ (pow_subset_pow_right one space
    (batch_mem (signed_mem sym short (letters _ hi)) n hb))
  refine ⟨z.1,?_⟩
  rw [vector_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) z.2 2

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A small coarse net for a word ball bounds the number of separated rotations in every fine shell. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def multiplicity (b : ℕ) := 3*(100000000*b)^16000001

theorem inside_shell (hr : 0 < ρ) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (mix : ∀ i ∈ s, ‖vector (R i)‖^2 ≤ 4*ρ^2 → StepMix law r (R i)) (fine : ρ^2 ≤ r)
    (n₀ : 0 < n) (small : 1000000*(n:ℝ)*r ≤ 1)
    (slack : 1000000*(n:ℝ)*r^2 ≤ ρ^2) (room : 1000000*ε^2 ≤ n*ρ^2)
    (space : n*(4*q+1) ≤ m) (net : Net (D^m) ε c)
    (letters : ∀ i ∈ s, R i ∈ D) (ball : ∀ i ∈ s, separation (R i) 1 ≤ 2*ρ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ < separation (R i) (R j)) :
    s.card < multiplicity c.card := by
  have a : ∀ i ∈ s, ‖vector (R i)‖^2 ≤ 4*ρ^2 := by
    intro i hi
    refine (pow_le_pow_left₀ (norm_nonneg _) (ball _ hi) 2).trans ?_
    exact le_of_eq (by ring)
  have u : 1 ≤ (n:ℝ) := by exact_mod_cast n₀
  have nr : 0 ≤ r := (sq_nonneg ρ).trans fine
  have a' (i : I) (hi : i ∈ s) : ‖vector (R i)‖^2 ≤ 4*r :=
    (a i hi).trans (mul_le_mul_of_nonneg_left fine (by norm_num))
  have e : 2048*ρ^2 ≤ 1 := by
    linarith only [small,mul_le_mul_of_nonneg_right u nr,fine,nr]
  have v : 16*r^2 ≤ ρ^2/128 := by
    linarith only [slack,mul_le_mul_of_nonneg_right u (sq_nonneg r),sq_nonneg r]
  obtain ⟨f,hf⟩ := record_net one sym short letters space net
  have w : Records (sample law) action (fun i => vector (R i)) (readout f R n)
      vector (ρ^2) c s := by
    refine ⟨action_iso law,by positivity,e,n₀,a,fun i hi => ((mix i hi (a i hi)).drift (a' _ hi)).trans v,?_,?_,
      fun b hb i hi => (hf b hb i hi).1⟩
    · intro i hi j hj ne
      rw [vector_sub]
      exact pow_lt_pow_left₀ (sep _ hi _ hj ne) hr.le (by decide)
    intro i hi
    exact ((mix i hi (a i hi)).localError (a' i hi)).fit (action_iso law).center nr
      small slack room (fun b hb => (hf b hb i hi).2)
  exact w.count (net.nonempty ⟨1,one_mem_pow one⟩)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Pass from a fine packing of letters to a coarse packing of words by induction on the number of doublings of the radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def Separated (R : I → Rot E) (s : Finset I) (ρ : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ < separation (R i) (R j)

omit [DecidableEq (Rot E)] in
theorem partition_step (hr : 0 < ρ)
    (bound : ∀ a ⊆ s, ∀ x ∈ s, (∀ i ∈ a, separation (R i) (R x) ≤ 2*ρ) → a.card ≤ N) :
    ∃ b ⊆ s, Separated R b (2*ρ) ∧ s.card ≤ b.card*N := by
  classical
  obtain ⟨b,sub,ap,cl⟩ := net_exists s (fun i => point (R i)) (show 0 ≤ 2*ρ by positivity)
  refine ⟨b,sub,ap,?_⟩
  rcases s.eq_empty_or_nonempty with e|hs
  · simp [e]
  let : Nonempty I := ⟨hs.choose⟩
  choose! f into near using cl
  rw [card_eq_sum_card_fiberwise into]
  have a : ∀ x ∈ b, (s.filter (fun i => f i = x)).card ≤ N := by
    intro x hx
    refine bound _ (filter_subset _ _) _ (sub hx) ?_
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact near _ (mem_filter.mp hi).1
  simpa only [sum_const,smul_eq_mul] using sum_le_sum a

theorem letter_top (hr : 0 < ρ) (coarse : ε ≤ ρ) (sep : Separated R s ρ)
    (inc : s ⊆ S) (one : 1 ∈ D) (le : 1 ≤ m) (diff : relatives S R ⊆ D)
    (top : ∀ b ⊆ D^m, Apart b ε → b.card ≤ N) : s.card ≤ N := by
  rcases s.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  let f (x : I) := (R i)⁻¹ * R x
  have far : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ρ < separation (f x) (f y) :=
    fun x hx y hy ne => (sep x hx y hy ne).trans_eq (separation_left _ _ _).symm
  rw [← Apart.card_image hr.le far]
  apply top _ _ ((Apart.image far).mono coarse)
  intro V hV
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hV
  apply pow_subset_pow_right one le
  rw [pow_one]
  exact diff (mem_image.mpr ⟨(i,x),mem_product.mpr ⟨inc hi,inc hx⟩,rfl⟩)

theorem ladder (hr : 0 < ρ) (first : δ ≤ ρ) (last : ε ≤ 2^j*ρ)
    (sep : Separated R s ρ) (inc : s ⊆ S) (one : 1 ∈ D) (le : 1 ≤ m)
    (diff : relatives S R ⊆ D) (top : ∀ b ⊆ D^m, Apart b ε → b.card ≤ N)
    (shell : ∀ u, δ ≤ u → u < ε → ∀ a ⊆ S, ∀ x ∈ S, Separated R a u →
      (∀ i ∈ a, separation (R i) (R x) ≤ 2*u) → a.card ≤ multiplicity N) :
    s.card ≤ N*multiplicity N^j := by
  induction j generalizing s ρ with
  | zero =>
    rw [pow_zero,one_mul] at last
    rw [pow_zero,mul_one]
    exact letter_top hr last sep inc one le diff top
  | succ j ih =>
    by_cases a : ε ≤ ρ
    · refine (letter_top hr a sep inc one le diff top).trans (Nat.le_mul_of_pos_right _ ?_)
      have np := top {1} (singleton_subset_iff.mpr (one_mem_pow one))
        (fun _ hi _ hj ne => (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim)
      rw [card_singleton] at np
      unfold multiplicity
      positivity
    obtain ⟨b,sub,hb,k⟩ := partition_step hr
      (fun f sf i hi u => shell ρ first (lt_of_not_ge a) f (sf.trans inc) i (inc hi)
        (fun x hx y hy => sep x (sf hx) y (sf hy)) u)
    rw [pow_succ,mul_assoc] at last
    rw [pow_succ,← mul_assoc]
    exact k.trans (Nat.mul_le_mul_right _
      (ih (by positivity) (by linarith only [first,hr]) last hb (sub.trans inc)))

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Amplifying a packing of letters to a packing of short words at a prescribed coarser scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

structure Feasible (law : Law E) (q m : ℕ) (ρ ε : ℝ) : Prop where
  length : ∃ (r : ℝ) (n : ℕ), Mixes law r ∧ ρ^2 ≤ r ∧ 0 < n ∧
    1000000*(n:ℝ)*r ≤ 1 ∧ 1000000*(n:ℝ)*r^2 ≤ ρ^2 ∧ 1000000*ε^2 ≤ n*ρ^2 ∧ n*(4*q+1) ≤ m

structure FeasibleOn (law : Law E) (D : Finset (Rot E)) (q m : ℕ) (ρ ε : ℝ) : Prop where
  length : ∃ (r : ℝ) (n : ℕ), (∀ X ∈ D, ‖vector X‖^2 ≤ 4*ρ^2 → StepMix law r X) ∧
    ρ^2 ≤ r ∧ 0 < n ∧
    1000000*(n:ℝ)*r ≤ 1 ∧ 1000000*(n:ℝ)*r^2 ≤ ρ^2 ∧ 1000000*ε^2 ≤ n*ρ^2 ∧ n*(4*q+1) ≤ m

omit [DecidableEq (Rot E)] in
theorem Feasible.expand (u : Feasible law q m ρ ε) (D : Finset (Rot E)) :
    FeasibleOn law D q m ρ ε := by
  obtain ⟨r,n,mix,fine,h,a,b,c,e⟩ := u.length
  exact ⟨r,n,fun _ _ z => mix.step (z.trans (mul_le_mul_of_nonneg_left fine (by norm_num))),
    fine,h,a,b,c,e⟩

theorem multiplicity_mono {b : ℕ} (h : b ≤ N) : multiplicity b ≤ multiplicity N := by
  unfold multiplicity
  have a (j : ℕ) : 3*(100000000*b)^j ≤ 3*(100000000*N)^j := by gcongr
  exact a 16000001

theorem shell_count (hr : 0 < ρ) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (diff : relatives S R ⊆ D) (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (ready : FeasibleOn law (relatives S R) q m ρ ε) (net : Net (D^m) ε c)
    (sub : s ⊆ S) {x : I} (hx : x ∈ S) (sep : Separated R s ρ)
    (close : ∀ i ∈ s, separation (R i) (R x) ≤ 2*ρ) :
    s.card ≤ multiplicity c.card := by
  obtain ⟨r,n,mix,fine,h,a,slack,b,l⟩ := ready.length
  let f := fun i => (R x)⁻¹ * R i
  have u : ∀ i ∈ s, f i ∈ D := fun i hi =>
    diff (mem_image.mpr ⟨(x,i),mem_product.mpr ⟨hx,sub hi⟩,rfl⟩)
  refine (inside_shell hr one sym short
    (fun i hi => mix (f i) (mem_image.mpr ⟨(x,i),mem_product.mpr ⟨hx,sub hi⟩,rfl⟩))
    fine h a slack b l net u ?_ ?_).le
  · intro i hi
    have e := separation_left (R x)⁻¹ (R i) (R x)
    rw [inv_mul_cancel] at e
    exact e.trans_le (close _ hi)
  intro i hi k hk w
  exact (sep _ hi _ hk w).trans_eq (separation_left _ _ _).symm

theorem amplify_on (ep : 0 < ε) (dp : 0 < δ) (last : ε ≤ 2^j*δ)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (le : 1 ≤ m) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (ready : ∀ ρ, δ ≤ ρ → ρ < ε → FeasibleOn law (relatives S R) q m ρ ε)
    (sub : s ⊆ S) (sep : Separated R s δ) (many : N*multiplicity N^j < s.card) :
    ∃ b ⊆ D^m, Apart b ε ∧ N < b.card := by
  by_contra! top
  obtain ⟨c,net⟩ := rot_net (D^m) ep.le
  apply many.not_ge
  refine ladder dp le_rfl last sep sub one le diff top ?_
  intro u du ue a sa x hx far near
  exact (shell_count (dp.trans_le du) one sym diff short (ready u du ue) net sa hx far near).trans
    (multiplicity_mono (top c net.subset net.apart))

theorem amplify (ep : 0 < ε) (dp : 0 < δ) (last : ε ≤ 2^j*δ)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (le : 1 ≤ m) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (ready : ∀ ρ, δ ≤ ρ → ρ < ε → Feasible law q m ρ ε)
    (sub : s ⊆ S) (sep : Separated R s δ) (many : N*multiplicity N^j < s.card) :
    ∃ b ⊆ D^m, Apart b ε ∧ N < b.card := by
  exact amplify_on ep dp last one sym le diff short (fun _ u v => (ready _ u v).expand _) sub sep many

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Choose the product length by rounding up the coarse radius divided by the squared fine radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem choose_steps (hp : 0 < ρ) (ep : 0 < ε) (small : 2000000*ε ≤ 1) (near : ρ < ε) :
    ∃ n : ℕ, 0 < n ∧ 1000000*(n:ℝ)*ρ^2 ≤ 1 ∧ 1000000*ε^2 ≤ n*ρ^2 := by
  let n := ⌈ε/ρ^2⌉₊
  have y : 0 < ε/ρ^2 := by positivity
  have p : 0 < n := Nat.ceil_pos.mpr y
  have a := (div_le_iff₀ (by positivity : 0 < ρ^2)).mp (Nat.le_ceil (ε/ρ^2))
  have b : (n:ℝ)-1 < ε/ρ^2 := by linarith only [Nat.ceil_lt_add_one y.le]
  rw [lt_div_iff₀ (by positivity)] at b
  have l := pow_le_pow_left₀ hp.le near.le 2
  have c := mul_le_mul_of_nonneg_right small ep.le
  refine ⟨n,p,?_,?_⟩
  · unfold n at *
    linarith only [b,l,small,c,ep]
  unfold n
  linarith only [a,c,ep]

theorem scale_small (big : 6000001 ≤ t) : 2000000*invPower t 100 ≤ 1 := by
  have a := invPower_gain big (by decide : 1 < 100) (by norm_num : (4:ℝ) ≤ 6000001)
  linarith only [a,invPower_tiny big (by decide : 1 ≤ 1)]

theorem steps_fit (big : 6000001 ≤ t) (low : invPower t 371000 ≤ ρ)
    (small : 1000000*(n:ℝ)*ρ^2 ≤ 1) :
    n*(4*1+1) ≤ t^742001 := by
  have a := pow_le_pow_left₀ (invPower_pos big _).le low 2
  rw [sq,invPower_mul,show 371000+371000 = 742000 by decide] at a
  have b : (n:ℝ)*invPower t 742000 ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) n),
      small,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ρ)]
  rw [invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),one_mul] at b
  have d : n ≤ t^742000 := by unfold power at b; exact_mod_cast b
  rw [show 742001 = 742000+1 by decide,pow_succ]
  exact Nat.mul_le_mul d (by omega)

theorem scale_span {a b : ℕ} (big : 6000001 ≤ t) (ha : 1 ≤ a) (hb : b ≤ t) :
    invPower t a ≤ 2^(t^2)*invPower t b := by
  have b' : t^b ≤ (2:ℕ)^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le b).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hb)
  refine (invPower_tiny big ha).trans ((by norm_num : (1:ℝ)/6000001 ≤ 1).trans ?_)
  rw [invPower,← div_eq_mul_inv,one_le_div (power_pos big _)]
  unfold power
  exact_mod_cast b'

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A constant loss in log packing on each doubling, summed over at most t squared doublings. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem shell_factor (big : 6000001 ≤ t) {k : ℕ} (p : 1 ≤ k) :
    multiplicity (2^k) ≤ 2^(k*t^2) := by
  have e (j : ℕ) : 3*(100000000*2^k)^j ≤ 2^(2+(27+k)*j) := by
    rw [pow_add, pow_mul, pow_add]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) _)
  refine (e 16000001).trans (Nat.pow_le_pow_right (by decide) ?_)
  have a := Nat.mul_le_mul_left k (Nat.pow_le_pow_left big 2)
  exact le_trans (by norm_num; omega) a

theorem full_cost (big : 6000001 ≤ t) {k : ℕ} (p : 1 ≤ k) :
    2^k * multiplicity (2^k)^(t^2) ≤ 2^(k*t^5) := by
  refine (Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left (shell_factor big p) (t^2))).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a : k ≤ k*t^4 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have b := Nat.mul_le_mul_left (k*t^4) (by omega : 2 ≤ t)
  rw [mul_assoc k (t^4) t,← pow_succ] at b
  have h : k*t^2*t^2 = k*t^4 := by ring
  rw [h]
  change k*t^4*2 ≤ k*t^5 at b
  omega

theorem pack_cost (big : 6000001 ≤ t) {d j k : ℕ} (d₀ : 0 < d) (l : j+5 ≤ k) :
    2^(d*t^j) * multiplicity (2^(d*t^j))^(t^2) ≤ 2^(d*t^k) := by
  have tp : 0 < t := by omega
  refine (full_cost big (by positivity : 0 < d*t^j)).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_assoc,← pow_add]
  exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp l)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A shorter product controls the first amplification even when the mixing tolerance is larger than the squared separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem million_shift {a b : ℕ} (big : 6000001 ≤ t) (l : a+2 ≤ b) :
    1000000*invPower t b ≤ invPower t a := by
  have u := invPower_gain big (show a+1 < b by omega) (by norm_num : (1000:ℝ) ≤ 6000001)
  have v := invPower_gain big (show a < a+1 by omega) (by norm_num : (1000:ℝ) ≤ 6000001)
  linarith only [u,v]

theorem scale_move (big : 6000001 ≤ t) (a b : ℕ) :
    power t a * invPower t (a+b) = invPower t b := by
  rw [invPower,← power_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]

omit [DecidableEq (Rot E)] in
theorem wide_shell {x h y : ℕ} (big : 6000001 ≤ t) (small : 200 ≤ x)
    (large : x ≤ 450000) (heq : h = (x+x)/3) (yeq : y = h+20)
    (low : invPower t x ≤ ρ) (high : ρ < invPower t y)
    (mix : Mixes law (invPower t (y+y))) (q : ℕ) :
    Feasible law q (t^371000*(4*q+1)) ρ (invPower t y) := by
  have tp : 0 < t := by omega
  have u := pow_le_pow_left₀ (invPower_pos big _).le low 2
  have v := pow_le_pow_left₀ ((invPower_pos big _).le.trans low) high.le 2
  rw [sq (invPower _ _),invPower_mul] at u v
  have mv (z : ℕ) (p : h ≤ z) : (↑(t^h:ℕ):ℝ)*invPower t z = invPower t (z-h) := by
    have a := scale_move big h (z-h)
    rwa [Nat.add_sub_of_le p] at a
  refine ⟨invPower t (y+y),t^h,mix,v,by positivity,?_,?_,?_,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right tp (by omega))⟩
  · rw [mul_assoc,mv _ (by omega)]
    exact (million_shift big (by omega : 0+2 ≤ y+y-h)).trans (by simp [invPower,power])
  · rw [mul_assoc,sq (invPower _ _),invPower_mul,mv _ (by omega)]
    exact (million_shift big (by omega : x+x+2 ≤ (y+y+(y+y))-h)).trans u
  rw [sq (invPower _ _),invPower_mul]
  have a := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (t^h))
  rw [mv _ (by omega)] at a
  exact (million_shift big (by omega : x+x-h+2 ≤ y+y)).trans a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! An amplified family serves as the next alphabet. All original random conjugators are then single words in the enlarged symmetric set. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

def coarseBlock (t q : ℕ) := t^371000*(4*q+1)

theorem block_short (big : 6000001 ≤ t) (q : ℕ) : 2*q+1 ≤ coarseBlock t q := by
  unfold coarseBlock
  have tp : 0 < t := by omega
  exact (show 2*q+1 ≤ 4*q+1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos tp _))

theorem block_length (big : 6000001 ≤ t) (q j : ℕ) :
    (coarseBlock t q+coarseBlock t q)*t^742001 ≤ orbitLength t q j := by
  refine le_trans ?_ (orbit_poly big q j 1113002 (by decide))
  rw [show 1113002=371000+742001+1 by decide,pow_succ t (371000+742001),pow_add t 371000 742001]
  have b : (4*q+1)+(4*q+1) ≤ t*(q+1) := by
    have f := Nat.mul_le_mul_right (q+1) (by omega : 8 ≤ t)
    omega
  unfold coarseBlock
  calc
    _ = (t^371000*t^742001)*((4*q+1)+(4*q+1)) := by ring
    _ ≤ _ := by rw [mul_assoc (t^371000*t^742001) t]; exact Nat.mul_le_mul_left _ b

omit [FiniteDimensional ℝ E] in
theorem relatives_block {a : Finset (Rot E)} (sym : D⁻¹ = D) (sub : a ⊆ D^m) :
    relatives a id ⊆ D^(m+m) := by
  rw [pow_add]
  intro V hv
  obtain ⟨⟨X,Y⟩,w,rfl⟩ := mem_image.mp hv
  obtain ⟨x,y⟩ := mem_product.mp w
  have u : X⁻¹ ∈ (D^m)⁻¹ := mem_inv.mpr ⟨X,sub x,rfl⟩
  rw [← inv_pow,sym] at u
  exact mul_mem_mul u (sub y)

omit [DecidableEq (Rot E)] in
theorem regular_shell {u : ℕ} (big : 6000001 ≤ t) (small : u ≤ 371000) (low : invPower t u ≤ ρ)
    (high : ρ < invPower t 100) (mix : Mixes law (invPower t (u+u))) :
    Feasible law 1 (t^742001) ρ (invPower t 100) := by
  have a := pow_le_pow_left₀ (invPower_pos big _).le low 2
  rw [sq (invPower _ _),invPower_mul] at a
  have w : Mixes law (ρ^2) := by
    intro B M b m s
    exact (mix _ _ b m s).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (invPower_pos big _).le a 2) (by norm_num)))
  obtain ⟨n,h,y,z⟩ := choose_steps ((invPower_pos big _).trans_le low)
    (invPower_pos big 100) (scale_small big) high
  refine ⟨ρ^2,n,w,le_rfl,h,y,?_,z,steps_fit big ((invPower_mono big small).trans low) y⟩
  linarith only [mul_le_mul_of_nonneg_right y (sq_nonneg ρ)]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A fixed decrement in the separation exponent. The mixing parameter is independent of the target separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

omit [DecidableEq (Rot E)] in
theorem mixes_relax {a w : ℕ} (big : 6000001 ≤ t)
    (mix : Mixes law (invPower t w)) (fit : a ≤ w) : Mixes law (invPower t a) := by
  intro B M b m s
  exact (mix _ _ b m s).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (invPower_pos big _).le
      (invPower_mono big fit) 2) (by norm_num)))

omit [DecidableEq (Rot E)] in
theorem stair_shell {x h y w d : ℕ} (big : 6000001 ≤ t) (small : 3*d+10 ≤ x)
    (large : d ≤ 59000) (heq : h = 2*d+10) (yeq : x = y+d)
    (fit : x+d+10 ≤ w) (low : invPower t x ≤ ρ) (high : ρ < invPower t y)
    (mix : Mixes law (invPower t w)) (q : ℕ) :
    Feasible law q (coarseBlock t q) ρ (invPower t y) := by
  have tp : 0 < t := by omega
  have u := pow_le_pow_left₀ (invPower_pos big _).le low 2
  have v := pow_le_pow_left₀ ((invPower_pos big _).le.trans low) high.le 2
  rw [sq (invPower _ _),invPower_mul] at u v
  have mv (z : ℕ) (p : h ≤ z) : (↑(t^h:ℕ):ℝ)*invPower t z = invPower t (z-h) := by
    have a := scale_move big h (z-h)
    rwa [Nat.add_sub_of_le p] at a
  have v' := v.trans (invPower_mono big (by omega : x+d+10 ≤ y+y))
  have mix' := mixes_relax big mix (by omega : x+d+10 ≤ w)
  refine ⟨invPower t (x+d+10),t^h,mix',v',by positivity,?_,?_,?_,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right tp (by omega))⟩
  · rw [mul_assoc,mv _ (by omega)]
    exact (million_shift big (by omega : 0+2 ≤ x+d+10-h)).trans (by simp [invPower,power])
  · rw [mul_assoc,sq (invPower _ _),invPower_mul,mv _ (by omega)]
    exact (million_shift big (by omega : x+x+2 ≤ (x+d+10+(x+d+10))-h)).trans u
  rw [sq (invPower _ _),invPower_mul]
  have a := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (t^h))
  rw [mv _ (by omega)] at a
  exact (million_shift big (by omega : x+x-h+2 ≤ y+y)).trans a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! The first increase can save one quarter of the separation exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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
    (large : d ≤ 184000) (heq : H = 2*d+10) (yeq : x = y+d)
    (low : invPower t x ≤ ρ) (high : ρ < invPower t y)
    (p : Ready big i h S R J K) (lawful : Design law Q q t i h S R J K)
    (frozen : ∀ X ∈ D, ∀ v ∈ forbidden J K Q, ‖X v-v‖ ≤ (tower t 9)⁻¹*‖v‖)
    (fit : x+d+10 ≤ 3000001) :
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
    refine le_trans ?_ (polynomial_le_tower (k := 6000002) big (by decide) _ (by decide))
    have e := Nat.mul_le_mul p.dim (le_refl (t^3000001))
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
end BGT.Gap.Power.Rotations.Interval
end

/-! Separation by signed products with a uniform law on one compression fibre. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling
open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U W X Y Z : Rot E}
  {B M A C J K : E →L[ℝ] E} {law μ ν : Law E} {r a b c δ θ ε z : ℝ}
  {P Q : Submodule ℝ E} {x y : E} {q n m t : ℕ}
  [DecidableEq (Rot E)] {H S : Finset (Rot E)}

set_option exponentiation.threshold 25000000

variable [FiniteDimensional ℝ E]

omit [DecidableEq (Rot E)] in
theorem spread_rise {x H y d : ℕ} {ρ : ℝ} {D : Finset (Rot E)} (big : 6000001 ≤ t) (small : 3*d+12 ≤ x)
    (large : d ≤ 184000) (heq : H = 2*d+10) (yeq : x = y+d)
    (low : invPower t x ≤ ρ) (high : ρ < invPower t y)
    (mixer : ∀ X ∈ D, ∀ r, ‖vector X‖^2+4*(tower t 3)⁻¹ ≤ r → StepMix law r X)
    (fit : x+d+10 ≤ 3000001) :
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
    apply mixer X hx
    have tiny : (tower t 3)⁻¹ ≤ invPower t (y+y) := by
      exact inv_anti₀ (power_pos big _) (polynomial_le_tower big (by omega) _ (by decide))
    have gain := invPower_gain big (by omega : x+d+10 < y+y) (by norm_num : (8:ℝ) ≤ 6000001)
    linarith only [v,size,tiny,gain]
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
end BGT.Gap.Power.Rotations.Interval
end
