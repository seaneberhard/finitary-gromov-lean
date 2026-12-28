/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhRotationTail

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Approximate left invariance at a prescribed order for one isometry. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

def StableTest (μ : Law E) (X : Rot E) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I], Fintype.card I ≤ k →
    ∀ z w : I → E, (∀ j, ‖z j‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) →
      |μ.mean (testProd z w) - μ.mean (fun U => testProd z w (X*U))| ≤ δ

omit [FiniteDimensional ℝ E]

theorem prod_test (a : ∀ i, ‖z i‖ ≤ 1) (b : ∀ i, ‖w₁ i‖ ≤ 1) (U : Rot E) :
    ‖testProd z w₁ U‖ ≤ 1 := by
  rw [testProd,Real.norm_eq_abs,abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => (inner_estimate _ (b i)).trans ((U.norm_map _).le.trans (a i)))).trans_eq (by simp)

theorem prod_move (a : ∀ i, ‖z i‖ ≤ 1) (b : ∀ i, ‖w₁ i‖ ≤ 1)
    (rp : 0 ≤ ρ) (ord : Fintype.card Ω ≤ k) (close : ‖op X-op Y‖ ≤ ρ) :
    ‖testProd z w₁ X-testProd z w₁ Y‖ ≤ (k:ℝ)*ρ := by
  have e := product_change univ
    (fun i => ⟪X (z i),w₁ i⟫) (fun i => ⟪Y (z i),w₁ i⟫)
    rp zero_le_one (fun i => (inner_estimate _ (b i)).trans ((X.norm_map _).le.trans (a i)))
      (fun i => (inner_estimate _ (b i)).trans ((Y.norm_map _).le.trans (a i))) fun i => by
        rw [← inner_sub_left,one_mul]
        exact (inner_estimate _ (b i)).trans (((op X-op Y).le_opNorm (z i)).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (a i)).trans close))
  rw [card_univ,one_pow,mul_one] at e
  rw [Real.norm_eq_abs]
  exact e.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ord) rp)

theorem stable_basic (a : μ.Compares D ρ ε β) (p : 0 ≤ ε) (r : 0 ≤ ρ)
    (x : X ∈ D) (k : ℕ) :
    StableTest μ X k (2*ε+(1+ε)*(k*ρ)+2*β) := by
  intro I _ ord z w l m
  rw [abs_sub_comm,← Real.norm_eq_abs]
  exact a.vector p x (prod_test l m) (fun _ _ => prod_move l m r ord) (by positivity)

end

/-! Transport of a product test through left and right composition. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E]

theorem prod_after (X Y : Rot E) (z w : Ω → E) :
    testProd z w (X*Y) = testProd z (fun i => X.symm (w i)) Y := by
  apply prod_congr rfl
  intro i _
  change ⟪X (Y (z i)),w i⟫ = _
  rw [← X.symm.inner_map_map,X.symm_apply_apply]

theorem StableTest.after (h : StableTest μ X k δ)
    (ord : Fintype.card Ω ≤ k) (l : ∀ j, ‖z j‖ ≤ 1) (r : ∀ j, ‖w₁ j‖ ≤ 1)
    (V : Rot E) :
    |μ.mean (fun U => testProd z w₁ (V*U)) -
      μ.mean (fun U => testProd z w₁ (V*(X*U)))| ≤ δ := by
  simp only [prod_after V]
  exact h ord z _ l fun i => (V.symm.norm_map _).le.trans (r i)

theorem StableTest.before (h : StableTest μ X k δ)
    (ord : Fintype.card Ω ≤ k) (l : ∀ j, ‖z j‖ ≤ 1) (r : ∀ j, ‖w₁ j‖ ≤ 1)
    (V : Rot E) :
    |μ.mean (fun U => testProd z w₁ (U*V)) -
      μ.mean (fun U => testProd z w₁ (X*(U*V)))| ≤ δ :=
  h ord (fun j => V (z j)) w₁ (fun j => (V.norm_map _).le.trans (l j)) r

theorem StableTest.mul (h : StableTest μ X k δ) (g : StableTest μ Y k η) :
    StableTest μ (X*Y) k (δ+η) := by
  intro I _ ord z w l r
  simp only [mul_assoc]
  exact (abs_sub_le _ _ _).trans (add_le_add (h ord z w l r) (g.after ord l r X))

theorem StableTest.weaken (h : StableTest μ X k δ) (o : l ≤ k) (e : δ ≤ η) :
    StableTest μ X l η :=
  by intro _ _ ord z w a b; exact (h (ord.trans o) z w a b).trans e

theorem StableTest.poly {F : Rot E → ℝ} (h : StableTest μ X k δ) (p : 0 ≤ δ)
    (o : l ≤ k) (u : PolyTest l a F) :
    |μ.mean F - μ.mean (fun U => F (X*U))| ≤ a*δ := by
  apply u (expect μ - (expect μ).comp (changeBy X)) _ p
  intro I _ m z w v n
  exact h (m.trans o) z w v n

end

/-! A comparison law that absorbs every atom inherits the approximate symmetries of the absorbed law. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E]

theorem mean_atoms (μ : Law E) (F G : Rot E → ℝ)
    (p : ∀ i ∈ μ.atoms, |F i.2-G i.2| ≤ δ) : |μ.mean F-μ.mean G| ≤ δ := by
  simp only [Law.mean,smul_eq_mul,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun i => μ.mass i*δ) ?_).trans_eq ?_
  · intro i hi
    rw [abs_mul,abs_of_nonneg (μ.pos _ hi)]
    exact mul_le_mul_of_nonneg_left (p i hi) (μ.pos _ hi)
  rw [← sum_mul,μ.total,one_mul]

theorem mixed_laws (μ ν : Law E) (F : Rot E → Rot E → ℝ) :
    μ.mean (fun U => ν.mean (fun V => F U V)) =
      ν.mean (fun V => μ.mean (fun U => F U V)) := by
  simp only [Law.mean,smul_eq_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem absorb_test (h : ∀ r ∈ ν.atoms, StableTest μ r.2 k δ)
    (ord : Fintype.card Ω ≤ k) (l : ∀ j, ‖z j‖ ≤ 1) (r : ∀ j, ‖w₁ j‖ ≤ 1) (Y : Rot E) :
    |μ.mean (fun U => testProd z w₁ (Y*U)) -
      μ.mean (fun U => ν.mean (fun V => testProd z w₁ (Y*(V*U))))| ≤ δ := by
  rw [mixed_laws μ ν]
  refine le_trans ?_ (mean_atoms ν (fun _ => μ.mean (fun U => testProd z w₁ (Y*U)))
    (fun V => μ.mean (fun U => testProd z w₁ (Y*(V*U))))
    fun i hi => StableTest.after (h i hi) ord l r Y)
  rw [Law.mean_const]

theorem StableTest.transfer (m : StableTest ν X k ε)
    (h : ∀ r ∈ ν.atoms, StableTest μ r.2 k δ) :
    StableTest μ X k (δ+ε+δ) := by
  intro I _ ord z w l r
  have a := absorb_test h ord l r 1
  simp only [one_mul] at a
  have b := mean_atoms μ (fun U => ν.mean (fun V => testProd z w (V*U)))
    (fun U => ν.mean (fun V => testProd z w (X*(V*U))))
    fun i _ => m.before ord l r i.2
  have c := absorb_test h ord l r X
  rw [abs_sub_comm] at c
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add a b)) c)

end

/-! Moment comparison for every allowed path, with linear accumulation of errors. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E]

structure TravelLaw (μ : Law E) (D : Finset (Rot E)) (Q : Submodule ℝ E)
    (J K : E →L[ℝ] E) (k : ℕ) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  left : ∀ X, Admissible Q J K X → StableTest μ X k δ
  localTest : ∀ V ∈ D, ∀ X, Admissible Q J K X → StableTest μ (V*X*V⁻¹) k δ

theorem travel_law (inv : ∀ U ∈ D, U⁻¹ ∈ D) (z : ∀ r ∈ ν.atoms, r.2 ∈ D)
    (h : LeftMoments ν Q J K k ε) (m : ∀ X ∈ D, StableTest μ X k δ)
    (p : 0 ≤ δ) (r : 0 ≤ ε) :
    TravelLaw μ D Q J K k (4*δ+ε) := by
  have a (X : Rot E) (v : Admissible Q J K X) : StableTest μ X k (δ+ε+δ) :=
    StableTest.transfer (ν:=ν) (h X v) fun i hi => m _ (z i hi)
  refine ⟨by positivity,fun X v => StableTest.weaken (a X v) le_rfl (by linarith),?_⟩
  intro V hv X v
  exact StableTest.weaken (StableTest.mul (StableTest.mul (m _ hv) (a X v)) (m _ (inv V hv)))
    le_rfl (by linarith)

theorem TravelLaw.path (m : TravelLaw μ D Q J K k δ) (v : RotationPath D Q J K n X) :
    StableTest μ X k ((n:ℝ)*δ) := by
  induction v with
  | start =>
    intro I _ ord z w l r
    simp only [one_mul,sub_self,abs_zero,Nat.cast_zero,zero_mul]
    exact le_rfl
  | @step V n U X a b _ ih =>
    refine StableTest.weaken (StableTest.mul (m.localTest V a X b) ih) le_rfl ?_
    push_cast
    linarith

end

/-! A common scale for the word lengths in the comparison argument. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def heightN (t h : ℕ) := 2^(t^h)
def windowN (t h : ℕ) (η : ℝ) := heightN t h * reachField η (tower t 26268770)

theorem height_cast (t h : ℕ) : (heightN t h : ℝ) = tower t h := by
  simp [heightN,tower]

theorem height_pos (t h : ℕ) : 0 < heightN t h := by unfold heightN; positivity

theorem height_le (big : 120000000 ≤ t) (h : j ≤ k) : heightN t j ≤ heightN t k := by
  rw [← Nat.cast_le (α:=ℝ),height_cast,height_cast]
  exact tower_mono (by omega) h

theorem height_raise (big : 120000000 ≤ t) (h : j < k) (c : m ≤ t) :
    heightN t j^m ≤ heightN t k := by
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,height_cast,height_cast]
  exact tower_raise (by omega) h c

theorem height_poly (big : 120000000 ≤ t) (bound : n ≤ t^k) (l : k ≤ t^2)
    (large : 3 ≤ j) : n ≤ heightN t j := by
  rw [← Nat.cast_le (α:=ℝ),height_cast]
  exact poly_under big bound l large

theorem window_mono (big : 120000000 ≤ t) (h : j ≤ k) (η : ℝ) :
    windowN t j η ≤ windowN t k η := Nat.mul_le_mul_right _ (height_le big h)

theorem window_mul (big : 120000000 ≤ t) (h : j < k) (u : n ≤ heightN t j) (η : ℝ) :
    n * windowN t j η ≤ windowN t k η := by
  rw [windowN,windowN,← mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_right _ u).trans ((sq _).symm.le.trans (height_raise big h (by omega)))

theorem window_base (t h : ℕ) (η : ℝ) :
    reachField η (tower t 26268770) ≤ windowN t h η :=
  Nat.le_mul_of_pos_left _ (height_pos _ _)

end

/-! Enough room to compare every product of up to t to the tenth power entries. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def travelCost (t : ℕ) :=
  let e := (tower t 26235937)⁻¹
  2*e+(1+e)*((t^10:ℕ)*e)+2*e

theorem travel_small {c : ℝ} (big : 80000 ≤ a) (low : a^3 ≤ b) (upper : b ≤ c)
    (small : (n:ℝ) ≤ a) :
    4*(2*b⁻¹+(1+b⁻¹)*((n:ℝ)*b⁻¹)+2*b⁻¹)+c⁻¹ ≤ a⁻¹ := by
  have ap : 1 ≤ a := by linarith only [big]
  have bp := (one_le_pow₀ ap).trans low
  have p : 0 < a := by linarith only [ap]
  have q : 0 < b := by linarith only [bp]
  have e := inv_le_one_of_one_le₀ bp
  have r := inv_anti₀ q upper
  calc
    _ ≤ (17+8*(n:ℝ))*b⁻¹ := by
      linarith only [r,mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (n:ℝ)*b⁻¹)]
    _ ≤ _ := by
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ q p,one_mul]
      refine le_trans ?_ low
      rw [pow_succ]
      apply mul_le_mul_of_nonneg_right _ p.le
      nlinarith only [big,small]

theorem travel_accuracy (big : 120000000 ≤ t) :
    4*travelCost t+(tower t 26258770)⁻¹ ≤ (tower t 26235603)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  exact travel_small (tower_big h _ (by decide))
    (tower_raise h (by decide) (by omega)) (tower_mono h (by decide))
    (poly_under big (le_refl (t^10)) ((by omega : 10 ≤ t).trans
      (Nat.le_self_pow (by decide) _)) (by decide))

end

/-! The auxiliary comparison law fits inside the word window. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def travelSteps (t d : ℕ) :=
  heightN t 26235937*(t^27187999*d^2+0+1)

theorem travel_span (big : 120000000 ≤ t) (dim : d ≤ t^71300000) (η : ℝ) :
    windowN t 26235270 η * travelSteps t d ≤ windowN t 26236603 η := by
  have h : 6000001 ≤ t := by omega
  have c : t^27187999*d^2+0+1 ≤ heightN t 26235937 := by
    rw [← Nat.cast_le (α:=ℝ),height_cast]
    obtain ⟨p,m,_⟩ := pair_room big
    have one : 2 ≤ pairScale t := by linarith
    have a := (show (d:ℝ) ≤ power t 71300000 from Nat.cast_le.mpr dim).trans m
    have c := ((power_mono h (by decide : 27187999 ≤ (71300000:ℕ)))).trans m
    have q : 1 ≤ pairScale t := by linarith
    rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow d]
    calc
      _ ≤ pairScale t*(pairScale t)^2+1 :=
        add_le_add (mul_le_mul c (pow_le_pow_left₀ (by positivity) a _) (by positivity)
          (zero_le_one.trans q)) le_rfl
      _ ≤ pairScale t ^ 4 := by
        rw [← pow_succ' _ 2,show (2:ℕ)+1=3 by decide,pow_succ' _ 3]
        linarith only [one_le_pow₀ q (n:=3),
          mul_le_mul_of_nonneg_right one (show 0 ≤ pairScale t^3 by positivity)]
      _ ≤ _ := tower_raise h (by decide) (by omega)
  have b : travelSteps t d ≤ heightN t 26236270 := by
    refine (Nat.mul_le_mul_left (heightN t 26235937) c).trans ?_
    rw [← sq]
    exact height_raise big (by decide) (by omega)
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (window_mono big (by decide : 26235270 ≤ 26236270) η)).trans
    (window_mul big (by decide) b η)

end

/-! A law supported on actual words with approximate invariance under every shorter word. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

def LawWords (μ : Law E) (D : Finset (Rot E)) (n : ℕ) : Prop :=
  ∀ r ∈ μ.atoms, r.2 ∈ D^n

theorem travel_atoms (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^71300000)
    (one : 1 ∈ D) (η : ℝ) :
    ∃ μ, LawWords μ D (windowN t 26236603 η) ∧
      ∀ X ∈ D^(windowN t 26235270 η), StableTest μ X (t^10) (travelCost t) := by
  have h : 6000001 ≤ t := by omega
  let c := tower t 26235937
  let e := c⁻¹
  have cp : 0 < c := tower_pos _ _
  have ep : 0 < e := inv_pos.mpr cp
  have le : e ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big h _ (by decide)))
  have a : (tower t 27187998)⁻¹ ≤ e := inv_anti₀ cp (tower_mono h (by decide))
  have b : 1 ≤ (heightN t 26235937:ℝ)*e := by
    rw [height_cast];exact (mul_inv_cancel₀ cp.ne').symm.le
  obtain ⟨μ,w,m⟩ := short_law (q:=travelSteps t (finrank ℝ E)) (a:=0)
    (D^(windowN t 26235270 η)) ep ep (orient_box big a le) b le_rfl
  rw [pow_zero,inv_one,mul_one] at m
  refine ⟨μ,?_,fun X x => stable_basic m ep.le ep.le x _⟩
  intro r hr
  obtain ⟨k,v⟩ := mem_marks.mp (w hr)
  rw [← pow_mul] at v
  exact pow_subset_pow_right one ((Nat.mul_le_mul_left _ k).trans (travel_span big dim η)) v

end

/-! A single short comparison law works for all path choices at once. -/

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

variable {μ ν : Law E} {ε β : ℝ} {Ω : Type} [Fintype Ω] {z w₁ : Ω → E}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem TravelLaw.weaken (r : TravelLaw μ D Q J K k δ) (b : δ ≤ ε) :
    TravelLaw μ D Q J K k ε :=
  ⟨r.pos.trans b,fun X v => StableTest.weaken (r.left X v) le_rfl b,
    fun V m X v => StableTest.weaken (r.localTest V m X v) le_rfl b⟩

theorem FieldDesign.travel (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) :
    ∃ μ, LawWords μ (relatives s B) (windowN t 26236603 η) ∧
      TravelLaw μ ((relatives s B)^windowN t 26235270 η) Q J K (t^10)
        (tower t 26235603)⁻¹ := by
  have a := z.big
  have one := rel_one (R:=B) z.ne
  obtain ⟨μ,w,h⟩ := travel_atoms z.big z.dim one η
  have o : t^10 ≤ t^12992000 := Nat.pow_le_pow_right (by omega) (by decide)
  have e : LeftMoments law Q J K (t^10) (tower t 26258770)⁻¹ := by
    intro V v I _ ord
    exact m.test V v (ord.trans o)
  have d : 0 ≤ travelCost t := by
    have := tower_pos t 26235937
    unfold travelCost
    positivity
  exact ⟨μ,w,(travel_law (fun _ x => word_inv (relatives_inv s B) x)
    (fun _ r => pow_subset_pow_right one (window_base t _ _) (m.atom one r))
    e h d (inv_nonneg.mpr (tower_pos _ _).le)).weaken (travel_accuracy a)⟩

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
