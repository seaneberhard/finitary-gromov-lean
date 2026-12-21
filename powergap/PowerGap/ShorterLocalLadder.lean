/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterLocalQuadratic
public import PowerGap.ShorterSymLaw

/-! Displacement on a union of summands, including the empty union. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}

def Motion (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (X : Rot E) (δ : ℝ) :=
  ∀ i ∈ b, ud (P i X) 1 ≤ δ

theorem Motion.mono (v : Motion P b X δ) (a : δ ≤ ε) : Motion P b X ε :=
  fun _ i => (v _ i).trans a

theorem Actions.zero (act : Actions H P) (pos : 0 ≤ δ) : Motion P b 1 δ := by
  intro i _
  simpa [act.unit,ud] using pos

theorem Actions.sum (act : Actions H P) (x : X ∈ H) (y : Y ∈ H)
    (a : Motion P b X δ) (z : Motion P b Y ε) : Motion P b (X*Y) (δ+ε) := by
  intro i v
  rw [act.mul i x y]
  exact (ud.unit_mul _ _).trans (add_le_add (a i v) (z i v))

theorem Actions.invariant (act : Actions H P) (u : U ∈ H) (x : X ∈ H)
    (v : Motion P b X δ) : Motion P b (U*X*U⁻¹) δ := by
  intro i h
  rw [act.conj i u x,ud.unit_conj]
  exact v i h

theorem Actions.quad (act : Actions H P) (x : X ∈ H) (y : Y ∈ H)
    (a : Motion P b X δ) (z : Motion P b Y ε) : Motion P b ⁅X,Y⁆ (2*δ*ε) := by
  intro i v
  rw [act.bracket i x y]
  exact (ud.quad _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (a i v) (by norm_num))
    (z i v) (ud.nonneg _ _) (mul_nonneg (by norm_num) ((ud.nonneg _ _).trans (a i v))))

theorem Actions.short (act : Actions H P) (x : X ∈ H) (y : Y ∈ H)
    (z : Motion P b Y ε) : Motion P b ⁅X,Y⁆ (ε+ε) := by
  rw [commutatorElement_def]
  refine act.sum (H.mul_mem (H.mul_mem x y) (H.inv_mem x)) (H.inv_mem y)
    (act.invariant x y z) ?_
  intro i v
  rw [act.inv i y]
  simpa only [inv_one] using (ud.inv (P i Y) 1).trans_le (z i v)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Two commutator identities in the bi-invariant operator metric. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


theorem ce.move (U V : Rot E) : ud (U*V*U⁻¹) V = ce U V := by
  rw [← ud.right U,mul_assoc (U*V),inv_mul_cancel,mul_one,ce]

theorem ce.conj (U V W : Rot E) :
    ce (U*V*U⁻¹) W = ce V (U⁻¹*W*U) := by
  rw [ce,← ud.left U⁻¹,← ud.right U,
    show U⁻¹*(U*V*U⁻¹*W)*U = V*(U⁻¹*W*U) by group,
    show U⁻¹*(W*(U*V*U⁻¹))*U = U⁻¹*W*U*V by group,ce]

theorem ce.bracket_mul (U V W Z : Rot E) :
    ce ⁅U*V,W⁆ Z ≤ ce ⁅U,W⁆ Z + ce ⁅V,W⁆ (U⁻¹*Z*U) := by
  rw [show ⁅U*V,W⁆ = U*⁅V,W⁆*U⁻¹*⁅U,W⁆ by simp only [commutatorElement_def]; group,
    ← ce.conj,add_comm]
  apply ce.mul

theorem ud.bracket_shift (U X Y : Rot E) : ud ⁅U*X,Y⁆ ⁅X,Y⁆ = ce U (X*Y*X⁻¹) := by
  rw [← ud.right Y,← ce.move]
  congr 1 <;> simp only [commutatorElement_def] <;> group

theorem ce.nested (U X Y : Rot E) :
    ce U ⁅X,Y⁆ ≤ ce ⁅U,X⁆ (X*(U*Y*U⁻¹)*X⁻¹) + ce ⁅U,Y⁆ (Y*X*Y⁻¹) := by
  have k := ud.bracket_shift ⁅U,X⁆ X (U*Y*U⁻¹)
  rw [show ⁅⁅U,X⁆*X,U*Y*U⁻¹⁆ = U*⁅X,Y⁆*U⁻¹ by simp only [commutatorElement_def]; group] at k
  have l := ud.bracket_shift ⁅U,Y⁆ Y X
  rw [show ⁅⁅U,Y⁆*Y,X⁆ = ⁅X,U*Y*U⁻¹⁆⁻¹ by simp only [commutatorElement_def]; group,
    show ⁅Y,X⁆ = ⁅X,Y⁆⁻¹ by simp only [commutatorElement_def]; group,ud.inv] at l
  rw [← ce.move U ⁅X,Y⁆,← k,← l]
  apply ud.tri

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A bound on individual conjugated commutators extends linearly to a word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


theorem ce.swap (X Y Z : Rot E) : ce ⁅Y,X⁆ Z = ce ⁅X,Y⁆ Z := by
  rw [show ⁅Y,X⁆ = ⁅X,Y⁆⁻¹ by simp only [commutatorElement_def]; group,ce.inv]

theorem ce.bracket_word {K : Finset (Rot E)} [DecidableEq (Rot E)] (one : 1 ∈ K)
    (h : U ∈ K^n) (b : ∀ P ∈ K^n, ∀ W ∈ K, ce ⁅W,V⁆ (P⁻¹*Z*P) ≤ η) :
    ce ⁅U,V⁆ Z ≤ (n:ℝ)*η := by
  induction n generalizing U with
  | zero =>
    rw [pow_zero,Finset.mem_one] at h
    simp [h,ce,ud,commutatorElement_def]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨P,p,W,w,rfl⟩ := mem_mul.mp h
    have sub := pow_subset_pow_right one (Nat.le_succ n)
    refine (ce.bracket_mul _ _ _ _).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih p (fun A a => b A (sub a))) (b P (sub p) W w)

theorem ce.bracket_pair {K : Finset (Rot E)} [DecidableEq (Rot E)] (one : 1 ∈ K)
    (x : X ∈ K^n) (y : Y ∈ K^n)
    (b : ∀ P ∈ K^(n+n), ∀ U ∈ K, ∀ V ∈ K, ce ⁅U,V⁆ (P⁻¹*Z*P) ≤ η) :
    ce ⁅X,Y⁆ Z ≤ (n:ℝ)*((n:ℝ)*η) := by
  apply ce.bracket_word one x
  intro P p U u
  rw [ce.swap]
  apply ce.bracket_word one y
  intro Q q V v
  rw [ce.swap,show Q⁻¹*(P⁻¹*Z*P)*Q = (P*Q)⁻¹*Z*(P*Q) by group]
  exact b _ (by rw [pow_add];exact mul_mem_mul p q) U u V v

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Passing from central commutators with letters to commutation with brackets of words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable [DecidableEq (Rot E)] {D T : Finset (Rot E)}

theorem sym_word_inv (sym : D⁻¹ = D) (x : X ∈ D^n) : X⁻¹ ∈ D^n := by
  have h : X⁻¹ ∈ (D^n)⁻¹ := mem_inv.mpr ⟨X,x,rfl⟩
  rwa [← inv_pow,sym] at h

theorem sym_word_mul (x : X ∈ D^n) (y : Y ∈ D^m) : X*Y ∈ D^(n+m) := by
  rw [pow_add]
  exact mul_mem_mul x y

theorem sym_word_conj (sym : D⁻¹ = D) (one : 1 ∈ D) (x : X ∈ D^n) (y : Y ∈ D^m)
    (le : n+m+n ≤ l) : X*Y*X⁻¹ ∈ D^l :=
  pow_subset_pow_right one le (sym_word_mul (sym_word_mul x y) (sym_word_inv sym x))

theorem sym_word_pre (sym : D⁻¹ = D) (one : 1 ∈ D) (x : X ∈ D^n) (y : Y ∈ D^m)
    (le : n+m+n ≤ l) : X⁻¹*Y*X ∈ D^l := by
  simpa only [inv_inv] using sym_word_conj sym one (sym_word_inv sym x) y le

theorem ce.central (sym : D⁻¹ = D) (one : 1 ∈ D)
    (w : W ∈ D^r) (x : X ∈ D^m) (y : Y ∈ D^m)
    (fit : 5*m+2*r ≤ l)
    (small : ∀ U ∈ D, ∀ V ∈ D^l, ce ⁅W,U⁆ V ≤ η) :
    ce W ⁅X,Y⁆ ≤ 2*((m:ℝ)*η) := by
  rw [two_mul]
  refine (ce.nested W X Y).trans (add_le_add ?_ ?_)
  · rw [ce.swap]
    apply ce.bracket_word one x
    intro P p U u
    rw [ce.swap]
    exact small _ u _ (sym_word_pre sym one p (sym_word_conj sym one x
      (sym_word_conj sym one w y le_rfl) le_rfl) (by omega))
  rw [ce.swap]
  apply ce.bracket_word one y
  intro P p U u
  rw [ce.swap]
  exact small _ u _ (sym_word_pre sym one p (sym_word_conj sym one y x le_rfl) (by omega))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Commutators in a short alphabet commute to high accuracy if the next set of commutators is nearly central. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable [DecidableEq (Rot E)] {D T : Finset (Rot E)}

theorem word_charge (sub : T ⊆ D^r) (x : X ∈ T^n) : X ∈ D^(r*n) := by
  rw [pow_mul]
  exact pow_subset_pow_left sub x

theorem bracket_charge (sym : D⁻¹ = D) (x : X ∈ D^r) (y : Y ∈ D^r) : ⁅X,Y⁆ ∈ D^(4*r) := by
  rw [commutatorElement_def,show 4*r=r+r+r+r by omega]
  exact sym_word_mul (sym_word_mul (sym_word_mul x y) (sym_word_inv sym x)) (sym_word_inv sym y)

theorem ce.meta (sym : D⁻¹ = D) (one : 1 ∈ D) (e : 1 ∈ T) (sub : T ⊆ D^r)
    (x : X ∈ T^n) (y : Y ∈ T^n) (u : U ∈ T^n) (v : V ∈ T^n)
    (fit : 25*(r*n)+8*r ≤ l)
    (small : ∀ A ∈ T, ∀ B ∈ T, ∀ W ∈ D, ∀ Z ∈ D^l, ce ⁅⁅A,B⁆,W⁆ Z ≤ η) :
    ce ⁅X,Y⁆ ⁅U,V⁆ ≤ (n:ℝ)*((n:ℝ)*(2*((↑(5*(r*n):ℕ):ℝ)*η))) := by
  apply ce.bracket_pair e x y
  intro P p A a B b
  rw [show P⁻¹*⁅U,V⁆*P = ⁅P⁻¹*U*P,P⁻¹*V*P⁆ by simp only [commutatorElement_def];group]
  have hp := word_charge sub p
  have room : r*(n+n)+r*n+r*(n+n) ≤ 5*(r*n) := by ring_nf; exact le_rfl
  apply ce.central sym one (bracket_charge sym (sub a) (sub b))
    (sym_word_pre sym one hp (word_charge sub u) room)
    (sym_word_pre sym one hp (word_charge sub v) room)
    (l := l) (by omega)
  exact small _ a _ b

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A single cell of commutator records controls commutation of every difference with the whole test alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}

def Detects (P D : Finset (Rot E)) (ε δ : ℝ) : Prop :=
  ∀ U : Rot E, (∀ W ∈ P, ce W U ≤ ε) → ∀ W ∈ D, ce W U ≤ δ

def ProbeCost (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (Rot E)] (m j : ℕ) (ε δ : ℝ) : Prop :=
  ∀ D : Finset (Rot E), 1 ∈ D → ∃ P ⊆ D^m, P.card ≤ j ∧ Detects P D ε δ

def AbelCost (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η ρ : ℝ) (N : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}, s.Nonempty →
    NearComm s R η → ∃ b, Shrink s b N ∧ Tight b R ρ

theorem ud.probe (U V W : Rot E) : ud ⁅U,W⁆ ⁅V,W⁆ = ce W (U⁻¹*V) := by
  rw [← ud.left U⁻¹,← ud.right (W*V),ce]
  congr 1 <;> simp only [commutatorElement_def] <;> group

theorem ud.orbit (U V W : Rot E) :
    ud (U*W*U⁻¹) (V*W*V⁻¹) = ce W (U⁻¹*V) := by
  rw [← ud.probe,commutatorElement_def,commutatorElement_def,ud.right]

theorem Tight.shift {i : I} (h : Tight b (fun j => (R i)⁻¹*R j) ρ) : Tight b R ρ := by
  intro x hx y hy
  exact (ud.left _ _ _).symm.trans_le (h x hx y hy)

variable {P D : Finset (Rot E)}

theorem Detects.differences (test : Detects P D ε δ)
    (rec : ∀ W ∈ P, Tight b (fun i => ⁅R i,W⁆) ε)
    {i j : I} (hi : i ∈ b) (hj : j ∈ b) :
    ∀ W ∈ D, ce W ((R i)⁻¹*R j) ≤ δ :=
  test _ (fun W w => (ud.probe _ _ _).symm.trans_le (rec W w i hi j hj))

theorem Detects.translates (test : Detects P D ε δ)
    (rec : ∀ W ∈ P, Tight b (fun i => R i*W*(R i)⁻¹) ε)
    {i j : I} (hi : i ∈ b) (hj : j ∈ b) :
    ∀ W ∈ D, ce W ((R i)⁻¹*R j) ≤ δ :=
  test _ (fun W w => (ud.orbit _ _ _).symm.trans_le (rec W w i hi j hj))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Two-stage covering of an almost metabelian family by recording commutators, then one vector per rigid part. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}

variable [DecidableEq (Rot E)] {D : Finset (Rot E)} [Finite I]

omit [Finite I] in
theorem ProbeCost.shrink (pr : ProbeCost E m j ε δ)
    (one : 1 ∈ D) (h : s.Nonempty)
    (cut : ∀ W ∈ D^m, ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅R i,W⁆) ε)
    (pos : 0 < N) :
    ∃ b, Shrink s b (N^j) ∧
      ∀ i ∈ b, ∀ k ∈ b, ∀ W ∈ D, ce W ((R i)⁻¹*R k) ≤ δ := by
  obtain ⟨P,d,count,test⟩ := pr D one
  obtain ⟨b,u,r⟩ := shrink_many (t := P) h (fun W i => ⁅R i,W⁆)
    (fun W w => cut W (d w))
  exact ⟨b,⟨u.1,u.2.1,u.2.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos count))⟩,
    fun _ hi _ hk => test.differences r hi hk⟩

theorem ProbeCost.meta (pr : ProbeCost E m j ε δ) (one : 1 ∈ D) (h : s.Nonempty)
    (mem : ∀ i ∈ s, R i ∈ D)
    (small : ∀ W ∈ D^m, ∀ i ∈ s, ∀ k ∈ s, ce ⁅R i,W⁆ ⁅R k,W⁆ ≤ η)
    (first : AbelCost E η ε N) (second : AbelCost E (δ+δ) ρ M) (pos : 0 < N) :
    ∃ b, Shrink s b (N^j*M) ∧ Tight b R ρ := by
  have c (W) (w : W ∈ D^m) (v) (sub : v ⊆ s) (ne : v.Nonempty) :
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅R i,W⁆) ε := by
    apply first ne
    intro i hi k hk
    exact (ce.op_eq _ _).symm.trans_le (small W w i (sub hi) k (sub hk))
  obtain ⟨b,u,r⟩ := pr.shrink one h c pos
  obtain ⟨i,hi⟩ := u.2.1
  have comm : NearComm b (fun j => (R i)⁻¹*R j) (δ+δ) := by
    intro x hx y hy
    rw [← ce.op_eq]
    refine (ce.mul _ _ _).trans (add_le_add ?_ ?_)
    · rw [ce.inv]
      exact r i hi y hy _ (mem _ (u.1 hi))
    exact r i hi y hy _ (mem _ (u.1 hx))
  obtain ⟨a,sh,tight⟩ := second u.2.1 comm
  exact ⟨a,u.trans sh,tight.shift⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Relative alphabets shrink monotonically. Conjugating every letter suffices to handle every word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}

theorem rel_pair {i j : I} (x : i ∈ s) (y : j ∈ s) : (R i)⁻¹*R j ∈ relatives s R :=
  mem_image.mpr ⟨(i,j),mem_product.mpr ⟨x,y⟩,rfl⟩

theorem rel_one (h : s.Nonempty) : (1 : Rot E) ∈ relatives s R := by
  obtain ⟨i,u⟩ := h
  simpa using rel_pair (R := R) u u

theorem rel_sub (u : b ⊆ s) : relatives b R ⊆ relatives s R := by
  intro W w
  obtain ⟨i,hi,k,hk,rfl⟩ := unpack w
  exact rel_pair (u hi) (u hk)

def orbitLetters (D K : Finset (Rot E)) :=
  (D ×ˢ K).image fun z => z.1*z.2*z.1⁻¹

theorem orbit_word (u : U ∈ D) (x : X ∈ K^m) : U*X*U⁻¹ ∈ (orbitLetters D K)^m := by
  induction m generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    simp [x]
  | succ m ih =>
    rw [pow_succ] at x
    obtain ⟨A,a,B,v,rfl⟩ := mem_mul.mp x
    rw [pow_succ,show U*(A*B)*U⁻¹ = U*A*U⁻¹*(U*B*U⁻¹) by group]
    exact mul_mem_mul (ih a) (mem_image.mpr ⟨(U,B),mem_product.mpr ⟨u,v⟩,rfl⟩)

theorem orbit_one (d : 1 ∈ D) (e : 1 ∈ K) : (1 : Rot E) ∈ orbitLetters D K :=
  mem_image.mpr ⟨(1,1),mem_product.mpr ⟨d,e⟩,by simp⟩

theorem orbit_sub (sym : D⁻¹ = D) (sub : K ⊆ D^r) :
    orbitLetters D K ⊆ D^(r+2) := by
  intro W w
  obtain ⟨⟨U,V⟩,v,rfl⟩ := mem_image.mp w
  obtain ⟨u,h⟩ := mem_product.mp v
  have u' : U ∈ D^1 := by simpa
  rw [show r+2 = 1+r+1 by omega]
  exact sym_word_mul (sym_word_mul u' (sub h)) (sym_word_inv sym u')

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Conjugacy orbits of probes under a centrality hypothesis on letter commutators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}

def MetaCost (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (Rot E)] (m : ℕ) (η ρ : ℝ) (N : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] {s : Finset I} {R : I → Rot E} {D : Finset (Rot E)},
    1 ∈ D → s.Nonempty → (∀ i ∈ s, R i ∈ D) →
    (∀ W ∈ D^m, ∀ i ∈ s, ∀ k ∈ s, ce ⁅R i,W⁆ ⁅R k,W⁆ ≤ η) →
    ∃ b, Shrink s b N ∧ Tight b R ρ

theorem ProbeCost.to_meta (pr : ProbeCost E m j ε δ)
    (first : AbelCost E η ε N) (second : AbelCost E (δ+δ) ρ M) (pos : 0 < N) :
    MetaCost E m η ρ (N^j*M) := by
  intro I _ s R D one h mem small
  exact pr.meta one h mem small first second pos

def metaErr (r n : ℕ) (η : ℝ) : ℝ := (n:ℝ)*((n:ℝ)*(2*((↑(5*(r*n):ℕ):ℝ)*η)))

theorem MetaCost.orbits [Finite I] (mc : MetaCost E m (metaErr r (p*m) η) ρ M)
    (mp : 1 ≤ m) (sym : D⁻¹ = D) (one : 1 ∈ D)
    (e : 1 ∈ K) (h : s.Nonempty) (mem : ∀ i ∈ s, R i ∈ D) (x : X ∈ K^p)
    (sub : orbitLetters D K ⊆ D^r) (fit : 25*(r*(p*m))+8*r ≤ l)
    (small : ∀ A ∈ orbitLetters D K, ∀ B ∈ orbitLetters D K, ∀ W ∈ D,
      ∀ Z ∈ D^l, ce ⁅⁅A,B⁆,W⁆ Z ≤ η) :
    ∃ b, Shrink s b M ∧ Tight b (fun i => R i*X*(R i)⁻¹) ρ := by
  have o := orbit_one one e
  refine mc (D := orbitLetters D K ^ p) (one_mem_pow o) h
    (fun i hi => orbit_word (mem i hi) x) ?_
  intro Y y i hi k hk
  rw [← pow_mul] at y
  have le : p ≤ p*m := Nat.le_mul_of_pos_right _ mp
  exact ce.meta sym one o sub (pow_subset_pow_right o le (orbit_word (mem i hi) x))
    y (pow_subset_pow_right o le (orbit_word (mem k hk) x)) y fit small

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Descent by one scale of almost centrality after paying once for each probe. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}

def Centered (D K : Finset (Rot E)) (δ : ℝ) : Prop :=
  ∀ W ∈ K, ∀ X ∈ D, ce W X ≤ δ

omit [DecidableEq (Rot E)] in
theorem Centered.sub (c : Centered D K δ) (h : T ⊆ K) : Centered D T δ :=
  fun W w => c W (h w)

theorem ProbeCost.pass [Finite I] (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M) (e : 1 ∈ K) (h : s.Nonempty)
    (eq : relatives s R = D) (sub : orbitLetters D K ⊆ D^r)
    (fit : 25*(r*(p*m))+8*r ≤ l)
    (small : ∀ A ∈ orbitLetters D K, ∀ B ∈ orbitLetters D K, ∀ W ∈ D,
      ∀ Z ∈ D^l, ce ⁅⁅A,B⁆,W⁆ Z ≤ η) :
    ∃ b, Shrink s b (M^j) ∧ Centered (relatives b R) K δ := by
  subst D
  obtain ⟨i,hi⟩ := h
  have ne : s.Nonempty := ⟨i,hi⟩
  let Y := fun k => (R i)⁻¹*R k
  obtain ⟨P,u,c,test⟩ := pr K e
  obtain ⟨b,sh,v⟩ := shrink_many (t := P) ne
    (fun W k => Y k*W*(Y k)⁻¹)
    (fun W w _ f n => mc.orbits mp (relatives_inv _ _) (rel_one ne) e n
      (fun k hk => rel_pair hi (f hk)) (u w) sub fit small)
  refine ⟨b,⟨sh.1,sh.2.1,sh.2.2.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos c))⟩,?_⟩
  intro W w X x
  obtain ⟨k,hk,l,hl,rfl⟩ := unpack x
  rw [show (R k)⁻¹*R l = (Y k)⁻¹*Y l by unfold Y; group]
  exact test.translates v hk hl W w

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The nested word tests and their behavior under restriction of the generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

def localLevel (f : ℕ → Rot E → Prop) (a₀ : ℕ → ℕ) (D : Finset (Rot E)) (j : ℕ) :=
  (D^(a₀ j)).filter (f j)

theorem level_mono (sub : T ⊆ D) : localLevel f a₀ T j ⊆ localLevel f a₀ D j := by
  intro U u
  obtain ⟨x,y⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨pow_subset_pow_left sub x,y⟩

theorem level_one (one : 1 ∈ D) (v : f j 1) : 1 ∈ localLevel f a₀ D j :=
  mem_filter.mpr ⟨one_mem_pow one,v⟩

theorem level_orbit (sym : D⁻¹ = D) (one : 1 ∈ D) (w : a₀ j+2 ≤ r) :
    orbitLetters D (localLevel f a₀ D j) ⊆ D^r :=
  (orbit_sub sym (show localLevel f a₀ D j ⊆ D^(a₀ j) from filter_subset _ _)).trans
    (pow_subset_pow_right one w)

def OrbitDecay (D : Finset (Rot E)) (f : ℕ → Rot E → Prop) (r h : ℕ) : Prop :=
  ∀ j < h, ∀ U ∈ D, ∀ V ∈ D, ∀ X ∈ D^r, f j X → ∀ Y ∈ D^r, f j Y →
    f (j+1) ⁅U*X*U⁻¹,V*Y*V⁻¹⁆

theorem OrbitDecay.step (sh : OrbitDecay C f r h) (d : D ⊆ C) (sym : D⁻¹ = D)
    (one : 1 ∈ D) (i : j < h) (w : a₀ j ≤ r) (next : 4*(a₀ j+2) ≤ a₀ (j+1))
    (x : X ∈ orbitLetters D (localLevel f a₀ D j))
    (y : Y ∈ orbitLetters D (localLevel f a₀ D j)) : ⁅X,Y⁆ ∈ localLevel f a₀ D (j+1) := by
  have sub := level_orbit (f := f) (a₀ := a₀) (j := j) sym one le_rfl
  refine mem_filter.mpr ⟨pow_subset_pow_right one next (bracket_charge sym (sub x) (sub y)),?_⟩
  obtain ⟨⟨U,A⟩,u,rfl⟩ := mem_image.mp x
  obtain ⟨⟨V,B⟩,v,rfl⟩ := mem_image.mp y
  obtain ⟨hu,a⟩ := mem_product.mp u
  obtain ⟨hv,b⟩ := mem_product.mp v
  obtain ⟨a₁,a₂⟩ := mem_filter.mp a
  obtain ⟨b₁,b₂⟩ := mem_filter.mp b
  have k : D^(a₀ j) ⊆ C^r := (pow_subset_pow_right one w).trans (pow_subset_pow_left d)
  exact sh j i U (d hu) V (d hv) A (k a₁) a₂ B (k b₁) b₂

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Lengths, restrictions and displacement for arbitrary products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}


theorem closed_word (sub : ∀ X ∈ C, X ∈ H) (w : W ∈ C^m) : W ∈ H := by
  induction m generalizing W with
  | zero =>
    rw [pow_zero,Finset.mem_one] at w
    exact w.symm ▸ H.one_mem
  | succ m ih =>
    rw [pow_succ] at w
    obtain ⟨A,x,B,y,rfl⟩ := mem_mul.mp w
    exact H.mul_mem (ih x) (sub _ y)

theorem Actions.word (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (each : ∀ X ∈ C, Motion P b X δ) (w : W ∈ C^m) : Motion P b W ((m:ℝ)*δ) := by
  induction m generalizing W with
  | zero =>
    rw [pow_zero,Finset.mem_one] at w
    rw [w,Nat.cast_zero,zero_mul]
    exact act.zero le_rfl
  | succ m ih =>
    rw [pow_succ] at w
    obtain ⟨A,x,B,y,rfl⟩ := mem_mul.mp w
    rw [Nat.cast_succ,add_mul,one_mul]
    exact act.sum (closed_word sub x) (sub _ y) (ih x) (each _ y)

def motionTest (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (k : ℕ) (W : Rot E) :=
  Motion P b W ((2:ℝ)^(2^k+1))⁻¹

theorem motion_next (k : ℕ) :
    2*((2:ℝ)^(2^k+1))⁻¹*((2:ℝ)^(2^k+1))⁻¹ = ((2:ℝ)^(2^(k+1)+1))⁻¹ := by
  rw [pow_succ (2:ℕ) k,mul_two,pow_succ,pow_add,pow_succ]
  field_simp
  rw [pow_add,sq]

theorem Actions.decay (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H) :
    OrbitDecay C (motionTest P b) r h := by
  intro k _ U u V v X x a Y y d
  have s := sub _ u
  have t := sub _ v
  have g := closed_word sub x
  have l := closed_word sub y
  unfold motionTest at *
  rw [← motion_next k]
  exact act.quad (H.mul_mem (H.mul_mem s g) (H.inv_mem s))
    (H.mul_mem (H.mul_mem t l) (H.inv_mem t)) (act.invariant s g a) (act.invariant t l d)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! One step of the descending induction with a fixed test for small commutators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

def CentralGap (C : Finset (Rot E)) (l : ℕ) (δ η : ℝ) : Prop :=
  ∀ W ∈ C^l, ud W 1 ≤ δ → ∀ Z ∈ C^l, ce W Z ≤ η

theorem CentralGap.upgrade (gap : CentralGap C l δ η) (sym : D⁻¹ = D) (one : 1 ∈ D)
    (d : D ⊆ C) (len : 8*r+2 ≤ l) (x : X ∈ D^r) (y : Y ∈ D^r)
    (w : W ∈ D) (small : ce ⁅X,Y⁆ W ≤ δ) : ∀ Z ∈ D^l, ce ⁅⁅X,Y⁆,W⁆ Z ≤ η := by
  have u := bracket_charge sym x y
  have v : W ∈ D^1 := by simpa
  have z : ⁅⁅X,Y⁆,W⁆ ∈ D^l := by
    rw [commutatorElement_def ⁅X,Y⁆ W]
    exact pow_subset_pow_right one (by omega : 4*r+1+4*r+1 ≤ l)
      (sym_word_mul (sym_word_mul (sym_word_mul u v) (sym_word_inv sym u)) (sym_word_inv sym v))
  exact fun _ a => gap _ (pow_subset_pow_left d z) ((ce.comm _ _).trans_le small) _
    (pow_subset_pow_left d a)

theorem ProbeCost.down [Finite I] (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M) (len : 8*r+2 ≤ l)
    (fit : 25*(r*(p*m))+8*r ≤ l) (gap : CentralGap C l δ η)
    (sh : OrbitDecay C f r h) (i : k < h) (w : a₀ k+2 ≤ r)
    (next : 4*(a₀ k+2) ≤ a₀ (k+1)) (id : f k 1)
    (ne : s.Nonempty) (d : relatives s R ⊆ C)
    (old : Centered (relatives s R) (localLevel f a₀ (relatives s R) (k+1)) δ) :
    ∃ b, Shrink s b (M^j) ∧ Centered (relatives b R) (localLevel f a₀ (relatives b R) k) δ := by
  have sym := relatives_inv s R
  have one := rel_one (R := R) ne
  have sub := level_orbit (f := f) sym one w
  have small (X) (x : X ∈ orbitLetters (relatives s R) (localLevel f a₀ (relatives s R) k))
      (Y) (y : Y ∈ orbitLetters (relatives s R) (localLevel f a₀ (relatives s R) k))
      (W) (u : W ∈ relatives s R) :=
    gap.upgrade sym one d len (sub x) (sub y) u
      (old _ (sh.step d sym one i (by omega) next x y) _ u)
  obtain ⟨b,c,g⟩ := pr.pass mc mp pos (level_one one id) ne rfl sub fit small
  exact ⟨b,c,g.sub (level_mono (rel_sub c.1))⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Paying for each descent once. All successive relative alphabets are contained in the original one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

variable [Finite I]

theorem ProbeCost.descent (pr : ProbeCost E p j ε δ)
    (mc : MetaCost E m (metaErr r (p*m) η) ε M)
    (mp : 1 ≤ m) (pos : 0 < M) (len : 8*r+2 ≤ l)
    (fit : 25*(r*(p*m))+8*r ≤ l) (gap : CentralGap C l δ η)
    (sh : OrbitDecay C f r h) (w : ∀ k < h, a₀ k+2 ≤ r)
    (next : ∀ k < h, 4*(a₀ k+2) ≤ a₀ (k+1)) (unit : ∀ k < h, f k 1)
    (ne : s.Nonempty) (d : relatives s R ⊆ C)
    (old : Centered (relatives s R) (localLevel f a₀ (relatives s R) h) δ)
    (hi : n ≤ h) : ∃ b, Shrink s b ((M^j)^n) ∧
      Centered (relatives b R) (localLevel f a₀ (relatives b R) (h-n)) δ := by
  induction n with
  | zero =>
    rw [Nat.sub_zero,pow_zero]
    exact ⟨s,⟨Subset.rfl,ne,by simp⟩,old⟩
  | succ n ih =>
    obtain ⟨b,z,prev⟩ := ih (by omega)
    have i : h-(n+1) < h := by omega
    rw [show h-n = h-(n+1)+1 by omega] at prev
    obtain ⟨a,c,t⟩ := pr.down mc mp pos len fit gap sh i (w _ i) (next _ i) (unit _ i)
      z.2.1 ((rel_sub z.1).trans d) prev
    rw [pow_succ]
    exact ⟨a,z.trans c,t⟩

theorem Centered.last (ne : s.Nonempty)
    (center : Centered (relatives s R) (relatives s R) δ)
    (pay : AbelCost E δ ρ N) : ∃ b, Shrink s b N ∧ Tight b R ρ := by
  have a := ne
  obtain ⟨i,hi⟩ := a
  have c : NearComm s (fun k => (R i)⁻¹*R k) δ :=
    fun k hk t ht => (ce.op_eq _ _).symm.trans_le (center _ (rel_pair hi hk) _ (rel_pair hi ht))
  obtain ⟨b,q,h⟩ := pay ne c
  exact ⟨b,q,h.shift⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
