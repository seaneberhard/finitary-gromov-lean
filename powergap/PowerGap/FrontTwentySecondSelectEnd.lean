/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySecondDetectStart

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySecond

/-! A high projected mean gives a whole clique of pairs with high projected trace. -/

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

open scoped BigOperators
open TensorProduct
variable {A₂' A₃ : Finset (Rot E)} {a₀ b₁ δ₀ ε₀ : ℝ}

open Sketch.Spectrum

def allCost (d t i : ℕ) :=
  t^(i+1)*(t^(i+1)*(2^(d*t^10010104)*2^84+1)^(t^(i+1)))

theorem projected_clique [Nontrivial E] (big : 120000000 ≤ t) (ne : G₀.Nonempty)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (h : invPower t i₀ ≤ level P G₀)
    (l : allCost (finrank ℝ E) t i₀ ≤ G₀.card) :
    ∃ F ⊆ G₀, 2^(finrank ℝ E*t^10010104)*2^84 < F.card ∧ ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y →
        invPower t (i₀+1) ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  have p : 0 < tau P.starProjection := lt_of_lt_of_le (by norm_num) (projected_mass big r)
  have up := (le_abs_self _).trans ((tau_bound _).trans P.starProjection_norm_le)
  have v : 6000001 ≤ t := by omega
  have a := invPower_gain v (by omega : i₀ < i₀+1) (by norm_num : (9:ℝ) ≤ 6000001)
  have e : 8*(((t^(i₀+1):ℕ):ℝ))⁻¹ < ‖scaledPoint P (lead P G₀)‖^2 := by
    rw [scaled_square]
    change 8*invPower t (i₀+1) < _
    have c : level P G₀ ≤ (tau P.starProjection)⁻¹*level P G₀ :=
      le_mul_of_one_le_left (level_nn _ _) (one_le_inv₀ p |>.mpr up)
    linarith only [c,h,a,invPower_pos v (i₀+1)]
  obtain ⟨F,o,m,b⟩ := rich_clique ne (pow_pos (by omega : 0 < t) _)
    (fun X _ => scaled_unit p X) (scaled_mean P G₀) e l
  refine ⟨F,o,m,?_⟩
  intro X x Y y n
  have s := b _ x _ y n
  rw [scaled_square,scaled_pair,mul_div_assoc] at s
  have d := lt_of_mul_lt_mul_left s (inv_pos.mpr p).le
  exact le_trans (by linarith only [a,d,h,invPower_pos v (i₀+1)]) (le_abs_self _)

/-- The second test only has to separate thin families in the earlier window. -/
def CanRepeat (J : E →L[ℝ] E) (t : ℕ) (A : Finset (Rot E)) : Prop :=
  ∀ B ⊆ A, ReturnFamily J (heightN t 24544000) (t^3250000) (invPower t 31200) B id →
    ThinFamily B id J → 2^(finrank ℝ E*t^10010104) < B.card →
    ∃ X ∈ B, ∃ Y ∈ B, X ≠ Y ∧ ¬ Resonance J (t^12740000) (X⁻¹*Y)

theorem FamilyRules.short (h : FamilyRules J t A₁) (big : 120000000 ≤ t) :
    ReturnFamily J (heightN t 24544000) (t^3250000) (invPower t 31200) A₁ id := by
  intro X x Y y
  have a := h.safe X x Y y
  exact ⟨a.central,fun j hj => a.flat j (hj.trans (Nat.pow_le_pow_right (by omega) (by decide)))⟩

theorem FamilyRules.more [Nontrivial E] (h : FamilyRules J t A₁)
    (s : ScalarList J K) (e : HSSeparated A₁ (1/10^11))
    (big : 120000000 ≤ t) (rep : CanRepeat J t A₁)
    (r : finrank ℝ Pᗮ*t^70000 ≤ finrank ℝ E)
    (ne : A₁.Nonempty) (level₀ : invPower t i₀ ≤ level P A₁)
    (l : allCost (finrank ℝ E) t i₀ ≤ A₁.card) :
    ∃ X ∈ A₁, ∃ Y ∈ A₁, ¬ Resonance J (t^12740000) (X⁻¹*Y) ∧
      invPower t (i₀+1) ≤ |tau (P.starProjection*op (X⁻¹*Y))| := by
  obtain ⟨F,o,m,b⟩ := projected_clique big ne r level₀ l
  obtain ⟨B,u,v,w⟩ := (h.restrict o).thin s (fun _ x _ y => e _ (o x) _ (o y))
  obtain ⟨X,x,Y,y,n,f⟩ := rep B (u.trans o) ((h.restrict (u.trans o)).short big) v
    (Nat.lt_of_mul_lt_mul_right (m.trans_le w))
  exact ⟨X,o (u x),Y,o (u y),f,b _ (u x) _ (u y) n⟩

end

/-! The cost of the clique fits in half the initial entropy. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem clique_bill (d n : ℕ) :
    n*(n*(2^d*2^84+1)^n) ≤ 2^((d+87)*n) := by
  have a : 2^d*2^84+1 ≤ 2^(d+85) := by
    rw [← pow_add,show d+85=d+84+1 by omega,pow_succ 2 (d+84)]
    have e : 0 < 2^(d+84) := by positivity
    omega
  have e : n ≤ 2^n := Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul e (Nat.mul_le_mul e (Nat.pow_le_pow_left a _))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  exact le_of_eq (by congr 1;ring)

theorem clique_cost {i H : ℕ} (big : 120000000 ≤ t) (p : 0 < d)
    (s : d*t^27187900 ≤ H) (l : i ≤ 17169796) : allCost d t i ≤ 2^(H/2) := by
  have b : 0 < d*t^10010104 := Nat.mul_pos p (pow_pos (by omega) _)
  have u : d*t^10010104+87 ≤ d*t^(10010104+1) := by
    rw [pow_succ t 10010104,← mul_assoc]
    nlinarith only [big,b]
  refine (clique_bill _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ u) (show 2 ≤ t by omega)).trans ?_
  rw [mul_assoc d,← pow_add,mul_assoc d,← pow_succ]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))).trans s

end

/-! Short relative words with a nonzero projected signal and no early return. -/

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

open Sketch.Spectrum

def Signal (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E) (t n q j k o : ℕ) : Prop :=
  ∃ X ∈ normalRange D T q (heightN t j*n), ¬ Resonance J (t^(o+o)) X ∧
    invPower t k ≤ |tau (P.starProjection*op X)|

theorem Platform.signal (v : Platform (relatives s B) T t n
      (reachField η (tower t 26588770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26588770))) :
    Signal (relatives s B) T J P t n (reachField η (tower t 26588770)) 100 21158385 9763000 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  obtain ⟨C,u,e,w⟩ := m.initial z
  have a := (u.trans (range_letter o (m.words.trans (pow_subset_pow_right o z.short_to_law)))).trans
    (range_le o (Nat.mul_pos (height_pos t 50) v.1.pos))
  have r := v.rules m z h (a.trans (range_le o
    (Nat.mul_le_mul_right n (height_le z.big (by decide : 50 ≤ 140000)))))
  obtain ⟨X,x,Y,y,f,g⟩ := r.start z.units e z.big z.dim v.2.1.rk w
  exact ⟨_,range_pair z.big o (relatives_inv s B) (by decide) (by decide) (a x) (a y),f,g⟩

theorem Platform.repeat_signal (v : Platform (relatives s B) T t n
      (reachField η (tower t 26588770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26588770)))
    (rep : CanRepeat J t (normalRange (relatives s B) T (reachField η (tower t 26588770)) (heightN t 140000*n)))
    (u : G₀ ⊆ normalRange (relatives s B) T (reachField η (tower t 26588770))
      (heightN t j*n)) (e : HSSeparated G₀ (1/10^11))
    (b : 2^(Nat.log 2 A₁.card/2) ≤ G₀.card) (l : invPower t k ≤ level P G₀)
    (kp : k ≤ 17169796) (lo : 3 ≤ j) (hi : j ≤ 140000) :
    Signal (relatives s B) T J P t n (reachField η (tower t 26588770)) (j+1) (k+1) 6370000 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have o : 1 ∈ relatives s B := rel_one z.ne
  have r := v.rules m z h (u.trans (range_le o (Nat.mul_le_mul_right n (height_le z.big hi))))
  have rep₀ : CanRepeat J t G₀ := fun B l => rep B (l.trans (u.trans
    (range_le o (Nat.mul_le_mul_right n (height_le z.big hi)))))
  obtain ⟨X,x,Y,y,f,g⟩ := r.more z.units e z.big rep₀ v.2.1.rk
    (card_pos.mp (lt_of_lt_of_le (by positivity) b)) l
    ((clique_cost z.big finrank_pos v.1.bits kp).trans b)
  exact ⟨_,range_pair z.big o (relatives_inv s B) lo (by omega) (u x) (u y),f,g⟩

end

/-! Keeping the actual subset of the original conjugacy class. -/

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

def Retain (A : Finset (Rot E)) (X : Rot E) (P : Submodule ℝ E) (t H k w : ℕ) : Prop :=
  w < k+k+1+1000 ∧ ∀ j : ℕ, k+k+1 ≤ w+(j+2) →
    ∃ C ⊆ A.image (fun Y => Y*X*Y⁻¹), HSSeparated C (1/10^11) ∧
      2^(H/2) ≤ C.card ∧ invPower t (j+3) ≤ level P C

theorem Platform.retain [Nontrivial E] (v : Platform D T t n q Q P μ A₁ A₂)
    (big : 120000000 ≤ t) (g : ProbeSpace t)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (rate : Rate b₀ w e)
    (x : X ∈ normalRange D T q (heightN t 200000*n))
    (lo : k ≤ 40000000) (h : invPower t k ≤ |tau (P.starProjection*op X)|)
    (sub : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) (far : HSSeparated G₀ (1/10^11))
    (price : A₁.card ≤ G₀.card*2^(finrank ℝ E*t^b₀)) :
    Retain A₁ X P t (Nat.log 2 A₁.card) k w := by
  obtain ⟨pair,scr,supp,factor⟩ := v
  have tp : 6000001 ≤ t := by omega
  obtain ⟨pos,a,b⟩ := pair.cards one
  have ne : G₀.Nonempty := by
    by_contra! f
    rw [f,card_empty,zero_mul] at price
    omega
  have seed := scr.seed big one pair.small.sub sub ne lo h
  have l := (invPower_mono tp (by omega : k+k+1 ≤ 90000000)).trans seed
  have cost := net_recoup big pair.slow pos.ne' price
  have r := net_reserve big (show 0 < finrank ℝ E from finrank_pos) pair.bits
    (rounds_length tp rate.room) rate.length rate.fit
  have u := pair.conjugates big one sym x sub
  obtain ⟨C,z,d,y,_,f⟩ := projected_rounds big g one sym pair.large supp factor u far cost l
    (invPower_pos tp _).le seed (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))) r)
    (a.trans b) le_rfl
  have sep : HSSeparated C (1/10^11) := fun _ s _ t => far _ (z s) _ (z t)
  have gap := level_gap big d sep P
  refine ⟨lt_of_not_ge (fun q => odds_high tp q f gap (level_le P (card_pos.mp (by omega)))),?_⟩
  intro j p
  exact ⟨C,z.trans sub,sep,unpack_size r ((a.trans b).trans y),odds_lower tp p f⟩

end

/-! The retained set respects the shorter input scale. -/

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

omit [FiniteDimensional ℝ E] in
theorem RangePair.kept (v : RangePair D T q t n A₁ A₂)
    (big : 120000000 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D) (lo : 3 ≤ l)
    (x : X ∈ normalRange D T q (heightN t l*n))
    (c : G₀ ⊆ A₁.image (fun Y => Y*X*Y⁻¹)) :
    G₀ ⊆ normalRange D T q (heightN t (l+1)*n) := by
  intro Y y
  obtain ⟨U,u,rfl⟩ := mem_image.mp (c y)
  have e := range_act one sym x (in_range.mp (v.small.sub u)).1
  have h := Nat.mul_le_mul_right n (height_factor big (le_refl (heightN t l)) (by omega)
    (by omega : l < l+1) (by decide : 3 ≤ 80000))
  have p := Nat.le_mul_of_pos_left n (height_pos t l)
  rw [mul_assoc] at h
  exact range_le one (by omega) e

def Advance (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q j w : ℕ) : Prop :=
  ∀ l, 3 ≤ l → l ≤ 130000 → ∀ X ∈ normalRange D T q (heightN t l*n), LightAt X t j →
    ∀ k ≤ 40000000, invPower t k ≤ |tau (P.starProjection*op X)| →
    w < k+k+1+1000 ∧ ∀ i ≤ 17169793, k+k+1 ≤ w+(i+2) → Signal D T J P t n q (l+2) (i+4) 6370000

end

/-! Returning from a projected level increment to a short word. -/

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

theorem Platform.advance (v : Platform (relatives s B) T t n
      (reachField η (tower t 26588770)) Q P μ A₁ A₂)
    (m : FieldDesign t p (relatives s B) T J K Q law η) (z : FieldData t p s B J K η)
    (h : HighLaw (relatives s B) T J t n (reachField η (tower t 26588770)))
    (rep : CanRepeat J t (normalRange (relatives s B) T (reachField η (tower t 26588770)) (heightN t 140000*n)))
    (g : ProbeSpace t) (rate : Rate b₀ w e) (pay : CountAt (relatives s B) T η t j b₀) :
    Advance (relatives s B) T J P t n (reachField η (tower t 26588770)) j w := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  intro l lo hi X x light k low u
  have a := v.1
  have f := a.span.trans (height_le z.big (by decide : 26545774 ≤ 26551270))
  have r := Nat.mul_le_mul_right n (height_le z.big (by omega : l ≤ 240000))
  have d : n ≤ expandAt t*n := Nat.le_mul_of_pos_left _ (height_pos _ _)
  obtain ⟨C,sub,sep,p⟩ := pay X light (range_normal one x z.big (r.trans f)) A₁
    (fun _ b => range_normal one (a.small.sub b) z.big (d.trans f)) a.small.sep
  have y := range_le one (Nat.mul_le_mul_right n (height_le z.big (by omega : l ≤ 200000))) x
  obtain ⟨j₀,t₀⟩ := v.retain z.big g one sym rate y low u sub sep p
  refine ⟨j₀,?_⟩
  intro i b c
  obtain ⟨C₁,q₁,q₂,q₃,q₄⟩ := t₀ i c
  exact v.repeat_signal m z h rep (a.kept z.big one sym lo x q₁) q₂ q₃ q₄
    (by omega) (by omega) (by omega)

end

/-! Initial pair and three trace choices under the high-bias and renewal hypotheses. -/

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

def Selection (D T : Finset (Rot E)) (J : E →L[ℝ] E) (P : Submodule ℝ E)
    (t n q : ℕ) : Prop :=
  Signal D T J P t n q 100 21158385 9763000 ∧
  Advance D T J P t n q 19526000 26299200 ∧
  Advance D T J P t n q 12740000 17645700 ∧
  Advance D T J P t n q 9900000 13691900 ∧
  Advance D T J P t n q 8000000 11046800

theorem FieldData.selection [Finite I]
    (z : FieldData t p s B J K η) (g : ProbeSpace t)
    (old : Earlier u) (a : u ≤ t) (cp : Prior r 1176471 4176495) (b : r ≤ t) :
    ∃ T Q law n P μ A C,
      FieldDesign t p (relatives s B) T J K Q law η ∧
      Platform (relatives s B) T t n (reachField η (tower t 26588770)) Q P μ A C ∧
      TwoGains (relatives s B) T P t n (reachField η (tower t 26588770)) (Nat.log 2 A.card) ∧
      expandAt t*n ≤ heightN t 26545772 ∧
      (HighLaw (relatives s B) T J t n (reachField η (tower t 26588770)) →
        CanRepeat J t (normalRange (relatives s B) T (reachField η (tower t 26588770)) (heightN t 140000*n)) →
        Selection (relatives s B) T J P t n (reachField η (tower t 26588770))) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) z.high)
  obtain ⟨T,Q,law,m,l,h⟩ := z.counts g old a cp b
  obtain ⟨n,P,μ,A,C,small,v⟩ := m.platform z g
  have one : 1 ∈ relatives s B := rel_one z.ne
  have sym := relatives_inv s B
  exact ⟨T,Q,law,n,P,μ,A,C,m,v,⟨v.amplify z.big g one sym rate_peak (m.peak_count z g cp b),
    v.amplify z.big g one sym rate_middle h⟩,small,fun k rep => ⟨v.signal m z k,
    v.advance m z k rep g rate_first (m.first_count z g cp b),
    v.advance m z k rep g rate_long l,
    v.advance m z k rep g rate_peak (m.peak_count z g cp b),
    v.advance m z k rep g rate_middle h⟩⟩

end

end TwentySecond
end Front
end BGT.Gap.Power.Rotations
