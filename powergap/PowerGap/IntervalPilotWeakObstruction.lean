/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import PowerGap.IntervalPilotPartOrbit
public import PowerGap.PilotPrelude

/-! Remaining obstruction after the trace construction. The strong scalar list and all hypotheses on the moment design have disappeared. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m N : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 1200000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

variable {H : Submodule ℝ (E ⊗[ℝ] E)}

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {Q : Submodule ℝ E}

variable [DecidableEq (Rot E)] {i h j : ℕ} {big : 6000001 ≤ t}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (L : F →ₗᵢ[ℝ] E)

variable [DecidableEq (Rot F)] {u : Finset I} {B : I → Rot F}

structure Counting (big : 6000001 ≤ t) (L : F →ₗᵢ[ℝ] E) (D : Finset (Rot E))
    (u : Finset I) (B : I → Rot F) (k q j : ℕ) (a c : Finset (Rot E)) : Prop where
  dim : finrank ℝ E ≤ t^300000
  one : 1 ∈ D
  sym : D⁻¹ = D
  orbit : PartOrbit L D t q j a c
  block : Weak big k u B
  lift : ∀ m : ℕ, ∀ V ∈ (relatives u B)^m, ∃ W ∈ D^m, Shadows L W V (2*(m:ℝ)*(weak big).δ k)

def CountingBlock (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (I E F : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E) (_ : DecidableEq (Rot E))
    (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (_ : FiniteDimensional ℝ F)
    (_ : DecidableEq (Rot F)) (L : F →ₗᵢ[ℝ] E) (D : Finset (Rot E)) (u : Finset I)
    (B : I → Rot F) (k q j : ℕ) (a c : Finset (Rot E)), Counting big L D u B k q j a c

/-- Additional entropy and orbit hypotheses for the separate proof
using Gaussian tests. The growth theorem uses neither. -/
def RichDesignBlock (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (I E : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : DecidableEq (Rot E)) (s : Finset I)
    (B : I → Rot E), finrank ℝ E ≤ t^300000 ∧
      2^(finrank ℝ E*t^293599) ≤ price s B ((weak big).ρ 0) ∧
      ∃ Q ν q, PlaneTest ν (relatives s B) Q t q ∧
        ∃ j b c, RichOrbit (relatives s B) t q j b c

theorem counting_block (p : RichDesignBlock t) : CountingBlock t := by
  classical
  obtain ⟨big,I,E,f,e₁,e₂,e₃,d,s,R,r,l,Q,ν,q,m,e⟩ := p
  let := m.nontrivial
  obtain ⟨k,F,f₁,f₂,f₃,u,B,L,T,sub,g,w⟩ := select_weak big r finrank_pos l
  obtain ⟨j,a,c,v⟩ := m.part_orbit L big e w.rank
  exact ⟨big,I,E,F,f,e₁,e₂,e₃,d,f₁,f₂,f₃,inferInstance,L,relatives s R,u,B,k,q,j,a,c,
    r,m.one,relatives_inv _ _,v,w,fun _ _ z => g.lift_relative sub z⟩

theorem from_counting (h : ∀ᶠ t : ℕ in atTop, ¬ CountingBlock t) :
    ∀ᶠ t : ℕ in atTop, ¬ RichDesignBlock t :=
  h.mono fun _ v r => v (counting_block r)

theorem counting_obstruction
    (bad : ∃ᶠ t : ℕ in atTop, RichDesignBlock t) :
    ∃ᶠ t : ℕ in atTop, CountingBlock t :=
  fun h => bad (from_counting h)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Numerical margins for adaptive testing. Every test allows a polynomial number of small errors and a full weak-block word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

def testCount (t : ℕ) := t^254700
def testLength (t : ℕ) := 2^(t^19700)
def testFactor (t : ℕ) := 2^(t^280730)
def testError (t : ℕ) := invPower t 300000
def testBias (t : ℕ) := invPower t 6425

theorem testFactor_pos (t : ℕ) : 0 < testFactor t := by unfold testFactor; positivity

theorem tests_gain (big : 6000001 ≤ t) :
    2^(3*t^535060) < testFactor t ^ testCount t := by
  rw [testCount,testFactor,← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have h : 3*t^535060 < t^(535060+1) := by
    rw [pow_succ' t 535060]
    exact Nat.mul_lt_mul_of_pos_right (by omega : 3 < t) (pow_pos (by omega : 0 < t) 535060)
  exact h.trans_le (Nat.pow_le_pow_right (by omega) (by decide))

theorem tests_length (big : 6000001 ≤ t) (q j : ℕ) :
    testCount t * testLength t ≤ orbitLength t q j := by
  refine le_trans ?_ (orbit_floor t q j)
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))
  have e := polynomial_le_tower big (by decide : 254700 ≤ 10000000) 19700 (by decide)
  unfold tower at e
  have w : testCount t ≤ 2^(t^19700) := by unfold testCount; exact_mod_cast e
  refine (Nat.mul_le_mul_right _ w).trans ?_
  rw [testLength,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (power_add (by omega) (by decide) (by decide))

theorem test_error_pos (big : 6000001 ≤ t) : 0 < testError t := invPower_pos big _

theorem test_bias_pos (big : 6000001 ≤ t) : 0 < testBias t := invPower_pos big _

theorem tests_move (big : 6000001 ≤ t) (small : m ≤ testCount t) :
    m*testError t ≤ testBias t / 24 := by
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (test_error_pos big).le).trans ?_
  change power t 254700 * invPower t 300000 ≤ invPower t 6425 / 24
  have e : power t 254700 * invPower t 300000 = invPower t 45300 := by
    rw [invPower,invPower,← div_eq_mul_inv,← one_div,
      div_eq_div_iff (power_pos big _).ne' (power_pos big _).ne',power_mul,one_mul]
  rw [e,le_div_iff₀ (by norm_num : (0:ℝ) < 24),mul_comm]
  exact invPower_gain big (by decide) (by norm_num)

theorem tests_net (big : 6000001 ≤ t) {d : ℝ} (p : 0 ≤ d) (le : d ≤ power t 300000)
    (j : ℕ) : √d*resolution t (j+1) ≤ testBias t / 24 := by
  have w : √d ≤ power t 300000 := by
    apply le_of_sq_le_sq _ (power_pos big _).le
    rw [Real.sq_sqrt p]
    exact le.trans (le_self_pow₀ (power_one big _) (by decide))
  have y : 24*power t 300000*power t 6425 ≤ tower t 4 := by
    rw [mul_assoc,power_mul]
    simpa only [Nat.cast_ofNat] using dyadic_fits big (300000+6425) 24 (by decide) (by decide)
  have v := (mul_le_mul_of_nonneg_right y (show 0 ≤ resolution t (j+1) from
    (dyadic_pos _ _).le)).trans_eq (resolution_step t j)
  have z : intermediate t j ≤ 1 := dyadic_small _ _
  refine (mul_le_mul_of_nonneg_right w (dyadic_pos _ _).le).trans ?_
  rw [testBias,le_div_iff₀ (by norm_num : (0:ℝ) < 24),invPower,← one_div,
    le_div_iff₀ (power_pos big _)]
  unfold resolution at v
  linarith only [v,z]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A test survives any future rotation moving its direction by the remaining budget. The final net can therefore be fixed at the outset. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

def Pass (t : ℕ) (L : F →ₗᵢ[ℝ] E) (x : F) (H Z : Rot E) :=
  testBias t / 4 ≤ ⟪(Z*H) (L x),L x⟫

def Kept (t : ℕ) (L : F →ₗᵢ[ℝ] E) (x : F) (V : Rot E) :=
  testBias t / 3 ≤ ⟪V (L x),L x⟫

def Respects (t : ℕ) (L : F →ₗᵢ[ℝ] E) (v : Fin m → F) (Y : Rot E) :=
  ∀ i, ‖Y (L (v i))-L (v i)‖ ≤ ((testCount t - m:ℕ):ℝ)*testError t

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Respects.prev (p : m < testCount t) (v : Fin m → F)
    (e : ∀ i, ‖U (L (v i))-L (v i)‖ ≤ testError t)
    (h : Respects t L (Fin.cons x v) Y) : Respects t L v (Y*U⁻¹) := by
  intro i
  have z := h i.succ
  rw [Fin.cons_succ] at z
  change ‖Y ((U⁻¹ : Rot E) (L (v i))) - L (v i)‖ ≤ _
  rw [show testCount t-m = 1+(testCount t-(m+1)) by omega,Nat.cast_add,
    Nat.cast_one,add_mul,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y (L (v i))) _).trans (add_le_add ?_ z)
  rw [← map_sub,Y.norm_map,← U.norm_map,map_sub]
  change ‖U (U.symm (L (v i)))-U (L (v i))‖ ≤ _
  rw [U.apply_symm_apply,norm_sub_rev]
  exact e i

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem kept_near (e : Kept t L x V) (p : ‖x‖ = 1)
    (h : ‖(Z*H) (L x)-V (L x)‖ ≤ testBias t/12) : Pass t L x H Z := by
  have a := norm_inner_le_norm (𝕜 := ℝ) ((Z*H) (L x)-V (L x)) (L x)
  rw [L.norm_map,p,mul_one,inner_sub_left,Real.norm_eq_abs] at a
  unfold Kept at e
  unfold Pass
  linarith only [e,(abs_le.mp (a.trans h)).1]

omit [FiniteDimensional ℝ F] in
theorem survives [Nontrivial E] (big : 6000001 ≤ t) (d : finrank ℝ E ≤ t^300000)
    (e : Kept t L x V) (p : ‖x‖ = 1)
    (h : ‖Y (L x)-L x‖ ≤ testBias t/24)
    (near : separation (V*Y*H⁻¹) Z ≤ resolution t (j+1)) : Pass t L x H Z := by
  apply kept_near e p
  have dim : dR E ≤ power t 300000 := by unfold dR power; exact_mod_cast d
  have b := (op_le_separation _ _).trans
    ((mul_le_mul_of_nonneg_left near (Real.sqrt_nonneg _)).trans
      (tests_net big (dR_nonneg E) dim j))
  have g := (op (V*Y*H⁻¹)-op Z).le_opNorm (H (L x))
  rw [H.norm_map,L.norm_map,p,mul_one,sub_apply] at g
  change ‖(V*Y*H⁻¹) (H (L x)) - (Z*H) (L x)‖ ≤ _ at g
  have w : (V*Y*H⁻¹) (H (L x)) = V (Y (L x)) := by
    change ((V*Y*H⁻¹)*H) (L x) = _
    rw [inv_mul_cancel_right]
    rfl
  rw [w,norm_sub_rev] at g
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V (Y (L x))) _).trans ?_
  rw [← map_sub V,V.norm_map]
  linarith only [g,b,h]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An invariant for an adaptive sequence of tests. The surviving centers need to cover only those products that can still occur after the unused steps. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable [DecidableEq (Rot E)] {a' d' : Finset (Rot E)} {v : Fin m → F}

def TestChoice (t : ℕ) (D : Finset (Rot E)) (L : F →ₗᵢ[ℝ] E) : Prop :=
  ∀ m < testCount t, ∀ v : Fin m → F, (∀ i, ‖v i‖ = 1) →
    ∀ b : Finset (Rot E), b.Nonempty → (∀ V ∈ b, testBias t/2 ≤ partTrace L V) →
      ∀ (d : Finset (Rot E)) (H : Rot E),
      ∃ x : F, ‖x‖ = 1 ∧ ∃ U ∈ D^testLength t,
        (∀ i, ‖U (L (v i))-L (v i)‖ ≤ testError t) ∧
        (∃ b' ⊆ b, b.card ≤ testFactor t*b'.card ∧ ∀ V ∈ b', Kept t L x V) ∧
        ∃ d' : Finset (Rot E), testFactor t^2*d'.card ≤ d.card ∧
          ∀ Z ∈ d, Pass t L x (H*U) Z → Z ∈ d'

structure Surviving (t j : ℕ) (D : Finset (Rot E)) (L : F →ₗᵢ[ℝ] E)
    (a c b d : Finset (Rot E)) (H : Rot E) (v : Fin m → F) : Prop where
  unit : ∀ i, ‖v i‖ = 1
  words : b ⊆ a
  ne : b.Nonempty
  cost : testFactor t^m*d.card ≤ 2^(3*t^535060)*b.card
  length : H ∈ D^(m*testLength t)
  holds : ∀ V ∈ b, ∀ Z ∈ c, ∀ Y : Rot E, Respects t L v Y →
    separation (V*Y*H⁻¹) Z ≤ resolution t (j+1) → Z ∈ d

theorem step_card {G m a b c d K : ℕ} (p : 0 < G) (before : G^m*c ≤ K*a)
    (x : a ≤ G*b) (y : G^2*d ≤ c) : G^(m+1)*d ≤ K*b := by
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = G^m*(G^2*d) := by ring
    _ ≤ G^m*c := Nat.mul_le_mul_left _ y
    _ ≤ K*a := before
    _ ≤ K*(G*b) := Nat.mul_le_mul_left _ x
    _ = _ := by ring

omit [FiniteDimensional ℝ F] in
theorem Surviving.advance [Nontrivial E] (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300000)
    (h : Surviving t j D L a c b d H v) (room : m < testCount t) (r : ‖x‖ = 1)
    (u : U ∈ D^testLength t) (e : ∀ i, ‖U (L (v i))-L (v i)‖ ≤ testError t)
    (sub : a' ⊆ b) (k : b.card ≤ testFactor t*a'.card) (hold : ∀ V ∈ a', Kept t L x V)
    (y : testFactor t^2*d'.card ≤ d.card) (z : ∀ Z ∈ d, Pass t L x (H*U) Z → Z ∈ d') :
    Surviving t j D L a c a' d' (H*U) (Fin.cons x v) := by
  refine ⟨?_,Subset.trans sub h.words,?_,step_card (testFactor_pos _) h.cost k y,?_,?_⟩
  · intro i
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using r
    simpa only [Fin.cons_succ] using h.unit _
  · have p := (card_pos.mpr h.ne).trans_le k
    exact card_pos.mp (Nat.pos_of_mul_pos_left p)
  · rw [Nat.succ_mul,pow_add]
    exact mul_mem_mul h.length u
  intro V hv Z hz Y future near
  refine z Z (h.holds V (sub hv) Z hz (Y*U⁻¹) (future.prev room v e) ?_) ?_
  · rw [mul_inv_rev] at near
    simpa only [mul_assoc] using near
  have s := future 0
  rw [Fin.cons_zero] at s
  exact survives big dim (hold V hv) r (s.trans (tests_move big (Nat.sub_le _ _))) near

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The last step is an injection into the surviving centers of the original fine net. A common translation preserves all separation, even when the word was selected adaptively. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable [DecidableEq (Rot E)] {a' d' : Finset (Rot E)} {v : Fin m → F}

theorem PartOrbit.run [Nontrivial E] (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300000)
    (h : PartOrbit L D t q j a c) (one : 1 ∈ D) (tests : TestChoice t D L)
    (l : m ≤ testCount t) :
    ∃ b d H, ∃ v : Fin m → F, Surviving t j D L a c b d H v := by
  induction m with
  | zero =>
    refine ⟨a,c,1,Fin.elim0,fun i => Fin.elim0 i,Subset.rfl,h.nonempty one,
      by simpa using h.cost,by simp,fun _ _ _ hz _ _ _ => hz⟩
  | succ m ih =>
    obtain ⟨b,d,H,v,p⟩ := ih (by omega)
    obtain ⟨x,r,U,u,e,⟨b',sub,y,w⟩,d',a',z⟩ := tests m l v p.unit b p.ne
      (fun V hv => h.trace V (p.words hv)) d H
    exact ⟨_,_,_,_,p.advance big dim l r u e sub y w a' z⟩

theorem PartOrbit.covers_product (big : 6000001 ≤ t) (h : PartOrbit L D t q j a c)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (p : Surviving t j D L a c b d H v)
    (l : m ≤ testCount t) :
    ∃ f : Rot E → Rot E, ∀ V ∈ b, f V ∈ d ∧ separation (V*H⁻¹) (f V) ≤ resolution t (j+1) := by
  obtain ⟨f,g⟩ := h.net.assign
  have z : Respects t L v 1 := by
    intro i
    change ‖L (v i)-L (v i)‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg (by positivity) (test_error_pos big).le
  refine ⟨fun V => f (V*H⁻¹),?_⟩
  intro V hv
  have k : m*testLength t ≤ orbitLength t q j :=
    (Nat.mul_le_mul_right _ l).trans (tests_length big q j)
  have a : V*H⁻¹ ∈ D^(8*orbitLength t q j + m*testLength t) := by
    rw [pow_add]
    exact mul_mem_mul (h.words (p.words hv)) (word_inv sym p.length)
  obtain ⟨b',e⟩ := g _ (pow_subset_pow_right one (by omega) a)
  exact ⟨p.holds V hv _ b' 1 z (by rw [mul_one]; exact e),e⟩

theorem PartOrbit.lower (big : 6000001 ≤ t) (h : PartOrbit L D t q j a c)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (p : Surviving t j D L a c b d H v)
    (l : m ≤ testCount t) : b.card ≤ d.card := by
  obtain ⟨f,g⟩ := h.covers_product big one sym p l
  refine card_le_card_of_injOn f (fun V hv => (g V hv).1) ?_
  intro U hu V hv e
  by_contra ne
  have x := h.apart U (p.words hu) V (p.words hv) ne
  have w := (g U hu).2
  rw [e] at w
  have y := (g V hv).2
  rw [separation_symm] at y
  rw [← separation_right H⁻¹] at x
  exact x.not_ge ((separation_tri _ _ _).trans
    ((add_le_add w y).trans ((two_mul _).symm.le.trans (last_room big j))))

theorem PartOrbit.no_tests [Nontrivial E] (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300000)
    (h : PartOrbit L D t q j a c) (one : 1 ∈ D) (sym : D⁻¹ = D) :
    ¬ TestChoice t D L := by
  intro tests
  obtain ⟨b,d,H,v,p⟩ := h.run big dim one tests le_rfl
  have low := h.lower big one sym p le_rfl
  exact (Nat.mul_lt_mul_of_pos_right (tests_gain big) (card_pos.mpr p.ne)).not_ge
    ((Nat.mul_le_mul_left _ low).trans p.cost)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A basis average suffices on the input side. Discarding at most b/16 of its directions leaves one retaining b/24 of the current family. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable {I : Type} [Fintype I] {M : Finset I}

theorem avoid_exception {f : I → ℝ} {A : ℝ} (p : 0 < ε) (a : 0 < A) (n : 0 < Fintype.card I)
    (small : (M.card:ℝ) ≤ (Fintype.card I:ℝ)*(ε/16)) (top : ∀ i, f i ≤ A)
    (high : (Fintype.card I:ℝ)*(ε/2)*A ≤ ∑ i, f i) :
    ∃ i ∉ M, A*(3*ε/8) ≤ f i := by
  classical
  by_contra! h
  have y : ∑ i, f i ≤ ∑ i, (A*(3*ε/8)+(if i ∈ M then (1:ℝ) else 0)*A) := by
    apply sum_le_sum
    intro i _
    split
    · rw [one_mul]
      exact (top i).trans (le_add_of_nonneg_left (by positivity))
    next r => rw [zero_mul,add_zero]; exact (h i r).le
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_mul,sum_boole,
    filter_mem_eq_inter,univ_inter] at y
  have g : (0:ℝ) < Fintype.card I := by exact_mod_cast n
  linarith only [high,y,mul_le_mul_of_nonneg_right small a.le,mul_pos (mul_pos g p) a]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem basis_test_le (L : F →ₗᵢ[ℝ] E) (x : F) (p : ‖x‖ = 1) (V : Rot E) :
    ⟪V (L x),L x⟫ ≤ 1 := by
  have a := norm_inner_le_norm (𝕜 := ℝ) (V (L x)) (L x)
  rw [Real.norm_eq_abs,V.norm_map,L.norm_map,p,one_mul] at a
  exact (le_abs_self _).trans a

theorem basis_total [Nontrivial F] (c : OrthonormalBasis I ℝ F)
    (high : ∀ V ∈ a, ε/2 ≤ partTrace L V) :
    (Fintype.card I:ℝ)*(ε/2)*(a.card:ℝ) ≤ ∑ i, ∑ V ∈ a, ⟪V (L (c i)),L (c i)⟫ := by
  rw [sum_comm,mul_comm _ (a.card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro V hv
  have h := high V hv
  rw [partTrace,tau_eq,le_inv_mul_iff₀ dR_pos,realTr_basis c,dR,finrank_eq_card_basis c.toBasis] at h
  simpa only [restrictOp_inner] using h

theorem basis_pick [Nontrivial F] (p : 0 < ε) (c : OrthonormalBasis I ℝ F)
    (small : (M.card:ℝ) ≤ dR F*(ε/16)) (ne : a.Nonempty)
    (high : ∀ V ∈ a, ε/2 ≤ partTrace L V) :
    ∃ i ∉ M, (a.card:ℝ)*(3*ε/8) ≤ ∑ V ∈ a, ⟪V (L (c i)),L (c i)⟫ := by
  have n : 0 < Fintype.card I := by
    rw [← finrank_eq_card_basis c.toBasis]
    exact finrank_pos
  rw [dR,finrank_eq_card_basis c.toBasis] at small
  refine avoid_exception p (by exact_mod_cast card_pos.mpr ne) n small ?_ (basis_total c high)
  intro i
  exact (sum_le_sum (s := a) (fun V _ =>
    basis_test_le L (c i) (c.orthonormal.norm_eq_one i) V)).trans_eq (by simp)

theorem basis_price (big : 6000001 ≤ t) {m n : ℕ}
    (a : (m:ℝ)*(3*testBias t/8-testBias t/3) ≤ n) : m ≤ testFactor t*n := by
  have h : (m:ℝ)*(testBias t/24) ≤ n := by linarith only [a]
  rw [testBias,invPower,← mul_div_assoc,← div_eq_mul_inv,div_le_iff₀ (by norm_num : (0:ℝ) < 24),
    div_le_iff₀ (power_pos big _)] at h
  have w : 24*power t 6425 ≤ tower t 280730 :=
    (power_gain big (by decide : 6425 < 6426) (by norm_num : (24:ℝ) ≤ 6000001)).trans
      (polynomial_le_tower big (by decide) _ (by decide))
  have b : (m:ℝ) ≤ tower t 280730*n := by
    linarith only [h,mul_le_mul_of_nonneg_right w (Nat.cast_nonneg n)]
  unfold tower at b
  unfold testFactor
  exact_mod_cast b

theorem basis_success [Nontrivial F] (big : 6000001 ≤ t) (c : OrthonormalBasis I ℝ F)
    (small : (M.card:ℝ) ≤ dR F*(testBias t/16)) (ne : a.Nonempty)
    (high : ∀ V ∈ a, testBias t/2 ≤ partTrace L V) :
    ∃ i ∉ M, ∃ b ⊆ a, a.card ≤ testFactor t*b.card ∧ ∀ V ∈ b, Kept t L (c i) V := by
  have p := test_bias_pos big
  obtain ⟨i,m,s⟩ := basis_pick p c small ne high
  obtain ⟨b,k,r,h⟩ := many_above (s := a)
    (fun V _ => basis_test_le L (c i) (c.orthonormal.norm_eq_one i) V)
    (show 0 ≤ testBias t/3 by positivity) s
  exact ⟨i,m,b,k,basis_price big r,h⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A single-input test on the small space. The cap directions can be specified by an arbitrary finite list. Both the input basis and its exceptional indices must be chosen before this list. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable {I : Type} {s u : Finset I} {B : I → Rot F} {P : Finset (Rot F)} {S : Rot F}

def Allowed (big : 6000001 ≤ t) (k n : ℕ) : Prop :=
  n ≤ testLength t ∧ 2*(n:ℝ)*(weak big).δ k ≤ testError t/2 ∧
    (n:ℝ)*(tower t 19525)⁻¹ ≤ testError t/2

variable [DecidableEq (Rot F)]

def Disperses (big : 6000001 ≤ t) (k : ℕ) (P : Finset (Rot F)) (x : F) : Prop :=
  ∀ (A : Type) (c : Finset A) (z : A → F), (∀ i ∈ c, ‖z i‖ ≤ 1) →
    ∃ n : ℕ, Allowed big k n ∧ ∃ S ∈ P^n,
      ∃ d : Finset A, testFactor t^2*d.card ≤ c.card ∧
        ∀ i ∈ c, testBias t/8 ≤ ⟪S x,z i⟫ → i ∈ d

def BasisDisperses (big : 6000001 ≤ t) (k : ℕ) (P : Finset (Rot F)) : Prop :=
  ∀ b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F, ∃ (M : Finset (Fin (finrank ℝ F))),
    (M.card:ℝ) ≤ dR F*(1/16) ∧ ∀ i ∉ M, Disperses big k P (b i)

def capAxis (L : F →ₗᵢ[ℝ] E) (x : F) (V : Rot E) : F :=
  adjoint (restrictOp L V) x

omit [DecidableEq (Rot F)] in
theorem capAxis_bound (L : F →ₗᵢ[ℝ] E) (p : ‖x‖ = 1) (V : Rot E) :
    ‖capAxis L x V‖ ≤ 1 := by
  refine ((adjoint (restrictOp L V)).le_opNorm x).trans ?_
  rw [adjoint.norm_map,p,mul_one]
  exact restrictOp_small _ _

omit [DecidableEq (Rot F)] in
theorem pass_axis (big : 6000001 ≤ t) (h : Pass t L x (H*U) Z) (p : ‖x‖ = 1)
    (e : ‖U (L x)-L (S x)‖ ≤ testError t/2) :
    testBias t/8 ≤ ⟪S x,capAxis L x (Z*H)⟫ := by
  rw [capAxis,adjoint_inner_right,restrictOp_inner]
  unfold Pass at h
  rw [← mul_assoc] at h
  change testBias t/4 ≤ ⟪(Z*H) (U (L x)),L x⟫ at h
  have a := norm_inner_le_norm (𝕜 := ℝ)
    ((Z*H) (U (L x))-(Z*H) (L (S x))) (L x)
  rw [L.norm_map,p,mul_one,← map_sub (Z*H),LinearIsometryEquiv.norm_map,
    map_sub,inner_sub_left,Real.norm_eq_abs] at a
  have b : 4*testError t ≤ testBias t :=
    invPower_gain big (by decide) (by norm_num)
  linarith only [h,(abs_le.mp (a.trans e)).2,b]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Pass from a single cap test on the weak space to one short word in the original alphabet. The same lift preserves all earlier input directions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable {I : Type} {s u : Finset I} {B : I → Rot F} {P : Finset (Rot F)} {S : Rot F}

variable [DecidableEq (Rot F)] [DecidableEq (Rot E)] {v : Fin m → F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq (Rot E)] in
theorem relative_mono (B : I → Rot F) (sub : u ⊆ s) :
    (relatives u B)^n ⊆ (relatives s B)^n := by
  apply pow_subset_pow_left
  intro X h
  obtain ⟨i,hi,j,hj,rfl⟩ := unpack h
  exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨sub hi,sub hj⟩,rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq (Rot E)]
    [DecidableEq (Rot F)] in
theorem Allowed.motion (a : Allowed big k n)
    (g : Shadows L U S (2*(n:ℝ)*(weak big).δ k)) (p : ‖x‖ = 1)
    (z : ‖S x-x‖ ≤ n*(tower t 19525)⁻¹) : ‖U (L x)-L x‖ ≤ testError t := by
  have e := g x
  rw [p,mul_one] at e
  refine (norm_sub_le_norm_sub_add_norm_sub _ (L (S x)) _).trans ?_
  rw [← map_sub L,L.norm_map]
  linarith only [e,z,a.2.1,a.2.2]

theorem Counting.one_test [Finite I] (h : Counting big L D s B k q j a c) (sub : u ⊆ s)
    (spread : Disperses big k (relatives u B) x) (p : ‖x‖ = 1)
    (old : ∀ i, ‖v i‖ = 1)
    (slow : ∀ n : ℕ, ∀ U ∈ (relatives u B)^n, ∀ i, ‖U (v i)-v i‖ ≤ n*(tower t 19525)⁻¹)
    (d : Finset (Rot E)) (H : Rot E) :
    ∃ U ∈ D^testLength t, (∀ i, ‖U (L (v i))-L (v i)‖ ≤ testError t) ∧
      ∃ d' : Finset (Rot E), testFactor t^2*d'.card ≤ d.card ∧
        ∀ Z ∈ d, Pass t L x (H*U) Z → Z ∈ d' := by
  obtain ⟨n,room,S,r,d',cost,w⟩ :=
    spread (Rot E) d (fun Z => capAxis L x (Z*H)) (fun Z _ => capAxis_bound _ p _)
  obtain ⟨U,y,g⟩ := h.lift n S (relative_mono B sub r)
  refine ⟨U,pow_subset_pow_right h.one room.1 y,
    fun i => room.motion g (old i) (slow n S r i),d',cost,?_⟩
  intro Z hz passed
  have e := g x
  rw [p,mul_one] at e
  exact w Z hz (pass_axis big passed p (e.trans room.2.1))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Choose an orthonormal basis adapted to an average before identifying the exceptional set. A two-dimensional rotation makes one diagonal zero while fixing all existing zeros. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {I : Type} [Fintype I] {f : F → ℝ} {i j : I}

theorem basis_zero_step (c : Continuous f) (e : OrthonormalBasis I ℝ F)
    (lo : f (e i) < 0) (hi : 0 < f (e j)) :
    ∃ b : OrthonormalBasis I ℝ F, f (b i) = 0 ∧ ∀ k, f (e k) = 0 → b k = e k := by
  classical
  have ne : i ≠ j := fun h => (lo.trans hi).ne (by rw [h])
  let x (t : ℝ) := (1-t) • e i + t • e j
  have u (t : ℝ) : x t ≠ 0 := by
    intro h
    have a := congrArg (fun w => ⟪w,e i⟫) h
    have b := congrArg (fun w => ⟪w,e j⟫) h
    simp [x,inner_add_left,real_inner_smul_left,e.inner_eq_ite,ne,ne.symm] at a b
    linarith
  let y (t : ℝ) := ‖x t‖⁻¹ • x t
  have cx : Continuous x := by unfold x; fun_prop
  have cy : Continuous y := (cx.norm.inv₀ fun t => norm_ne_zero_iff.mpr (u t)).smul cx
  have start : y 0 = e i := by simp [y,x,e.orthonormal.norm_eq_one]
  have stop : y 1 = e j := by simp [y,x,e.orthonormal.norm_eq_one]
  have mid : (0:ℝ) ∈ Set.Icc ((f ∘ y) 0) ((f ∘ y) 1) := by
    rw [Function.comp_apply,Function.comp_apply,start,stop]
    exact ⟨lo.le,hi.le⟩
  obtain ⟨t,_,zero⟩ := intermediate_value_Icc zero_le_one (c.comp cy).continuousOn mid
  let U := (ℝ ∙ (e i-y t))ᗮ.reflection
  refine ⟨e.map U,?_,?_⟩
  · have norm : ‖e i‖ = ‖y t‖ := by
      rw [e.orthonormal.norm_eq_one]
      unfold y
      rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (u t))]
    rw [OrthonormalBasis.map_apply,show U (e i) = y t from reflection_sub norm]
    exact zero
  intro k z
  have ik : i ≠ k := fun h => lo.ne (by rwa [h])
  have jk : j ≠ k := fun h => hi.ne' (by rwa [h])
  rw [OrthonormalBasis.map_apply]
  apply reflection_mem_subspace_eq_self
  rw [mem_orthogonal_singleton_iff_inner_right,inner_sub_left]
  simp [y,x,inner_add_left,real_inner_smul_left,e.inner_eq_ite,ik,jk]

theorem balanced_basis (c : Continuous f) (start : OrthonormalBasis I ℝ F)
    (total : ∀ b : OrthonormalBasis I ℝ F, 0 ≤ ∑ i, f (b i)) :
    ∃ b : OrthonormalBasis I ℝ F, ∀ i, 0 ≤ f (b i) := by
  classical
  let supp (b : OrthonormalBasis I ℝ F) := Finset.univ.filter (fun i => f (b i) ≠ 0)
  have ex : ∃ n, ∃ b : OrthonormalBasis I ℝ F, (supp b).card = n := ⟨_,start,rfl⟩
  obtain ⟨e,he⟩ := Nat.find_spec ex
  refine ⟨e,fun i => ?_⟩
  by_contra! lo
  have pos : ∃ j, 0 < f (e j) := by
    by_contra! h
    have a := sum_lt_sum (s := Finset.univ) (f := fun j => f (e j)) (g := fun _ => (0:ℝ))
      (fun j _ => h j) ⟨i,mem_univ _,lo⟩
    rw [sum_const_zero] at a
    exact a.not_ge (total e)
  obtain ⟨j,hi⟩ := pos
  obtain ⟨b,zero,keep⟩ := basis_zero_step c e lo hi
  have less : supp b ⊂ supp e := by
    constructor
    · intro k hk
      refine mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩
      exact (mem_filter.mp hk).2 (by rw [keep k z,z])
    · intro h
      exact (mem_filter.mp (h (show i ∈ supp e from mem_filter.mpr ⟨mem_univ _,lo.ne⟩))).2 zero
  exact (card_lt_card less).not_ge (he.le.trans (Nat.find_min' ex ⟨b,rfl⟩))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [Nontrivial F]
  {t : ℕ} {L : F →ₗᵢ[ℝ] E} {a : Finset (Rot E)}

theorem basis_balance (high : ∀ V ∈ a, testBias t/2 ≤ partTrace L V) :
    ∃ e : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F, ∀ i,
      (a.card:ℝ)*(testBias t/2) ≤ ∑ V ∈ a, ⟪V (L (e i)),L (e i)⟫ := by
  let f (x : F) := (∑ V ∈ a, ⟪V (L x),L x⟫) - (a.card:ℝ)*(testBias t/2)
  have c : Continuous f := by unfold f; fun_prop
  have h (b : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F) : 0 ≤ ∑ i, f (b i) := by
    simp only [f,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact sub_nonneg.mpr (le_trans (by apply le_of_eq; ring) (basis_total b high))
  obtain ⟨e,m⟩ := balanced_basis c (stdOrthonormalBasis ℝ F) h
  exact ⟨e,fun i => sub_nonneg.mp (m i)⟩

omit [FiniteDimensional ℝ E] in
theorem balanced_success (big : 6000001 ≤ t) (e : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F)
    (h : ∀ i, (a.card:ℝ)*(testBias t/2) ≤ ∑ V ∈ a, ⟪V (L (e i)),L (e i)⟫)
    {M : Finset (Fin (finrank ℝ F))} (small : (M.card:ℝ) ≤ dR F*(1/16)) :
    ∃ i ∉ M, ∃ b ⊆ a, a.card ≤ testFactor t*b.card ∧ ∀ V ∈ b, Kept t L (e i) V := by
  have p := test_bias_pos big
  have d : 0 < dR F := Nat.cast_pos.mpr finrank_pos
  have u : ∃ i, i ∉ M := by
    by_contra! all
    have eq := eq_univ_of_forall all
    rw [eq,card_univ,Fintype.card_fin] at small
    change dR F ≤ _ at small
    linarith
  obtain ⟨i,m⟩ := u
  have v := (mul_le_mul_of_nonneg_left (show 3*testBias t/8 ≤ testBias t/2 by linarith)
    (Nat.cast_nonneg a.card)).trans (h i)
  obtain ⟨b,k,r,ok⟩ := many_above (s := a)
    (fun V _ => basis_test_le L (e i) (e.orthonormal.norm_eq_one i) V)
    (show 0 ≤ testBias t/3 by positivity) v
  exact ⟨i,m,b,k,basis_price big r,ok⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The only additional input required by the adaptive count is a cap bound for one weak rotation alphabet at a time. No frame distribution or independence of the steps is assumed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 1200000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable {I : Type} {s u : Finset I} {B : I → Rot F} {P : Finset (Rot F)} {S : Rot F}

variable [DecidableEq (Rot F)] [DecidableEq (Rot E)] {v : Fin m → F}

variable [Finite I]

structure WeakFamily (big : 6000001 ≤ t) (k : ℕ) (u : Finset I) (B : I → Rot F) : Prop where
  rank : t^293598 ≤ finrank ℝ F
  room : finrank ℝ F + k*t^280668 ≤ t^300000
  size : 2^(finrank ℝ F*t^293598) ≤ price u B ((weak big).ρ k)
  rigid : NoSplitAfter u B (t^280668) (t^567857) ((weak big).ρ k) ((weak big).τ k)

def WeakObstruction (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (I F : Type) (_ : Finite I) (_ : NormedAddCommGroup F)
    (_ : InnerProductSpace ℝ F) (_ : FiniteDimensional ℝ F) (_ : DecidableEq (Rot F))
    (k : ℕ) (u : Finset I) (B : I → Rot F),
    WeakFamily big k u B ∧ ¬ BasisDisperses big k (relatives u B)

omit [DecidableEq (Rot F)] in
theorem weak_nontrivial (big : 6000001 ≤ t) (dim : t^293598 ≤ finrank ℝ F) : Nontrivial F :=
  finrank_pos_iff.mp ((pow_pos (by omega : 0 < t) _).trans_le dim)

theorem Counting.tests (h : Counting big L D s B k q j a c) (no : ¬ WeakObstruction t) :
    TestChoice t D L := by
  let := weak_nontrivial big h.block.rank
  intro m len v old b _ne high d H
  obtain ⟨u,sub,_,size,hard,slow⟩ := h.block.fix len.le v (fun i => (old i).le)
  have spread : BasisDisperses big k (relatives u B) := by
    by_contra bad
    exact no ⟨big,I,F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      k,u,B,⟨h.block.rank,h.block.room,size,hard⟩,bad⟩
  obtain ⟨basis,good⟩ := basis_balance high
  obtain ⟨M,small,ok⟩ := spread basis
  obtain ⟨i,hi,y⟩ := balanced_success big basis good small
  have p := basis.orthonormal.norm_eq_one i
  obtain ⟨U,e,z,w⟩ := h.one_test sub (ok i hi) p old slow d H
  exact ⟨basis i,p,U,e,z,y,w⟩

theorem weak_obstruction (p : CountingBlock t) : WeakObstruction t := by
  obtain ⟨big,I,E,F,f,e₁,e₂,e₃,d,f₁,f₂,f₃,g,L,D,s,B,k,q,j,a,c,h⟩ := p
  let := weak_nontrivial big h.block.rank
  let := L.injective.nontrivial
  by_contra no
  exact h.orbit.no_tests big h.dim h.one h.sym (h.tests no)

theorem from_weak (h : ∀ᶠ t : ℕ in atTop, ¬ WeakObstruction t) :
    ∀ᶠ t : ℕ in atTop, ¬ RichDesignBlock t :=
  from_counting (h.mono fun _ v r => v (weak_obstruction r))

theorem weak_necessary
    (bad : ∃ᶠ t : ℕ in atTop, RichDesignBlock t) :
    ∃ᶠ t : ℕ in atTop, WeakObstruction t :=
  fun h => bad (from_weak h)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
