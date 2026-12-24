/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndBulkCycle
public import PowerGap.TightEndLocalProbes
public import PowerGap.TightEndPowerSieve
public import PowerGap.TightEndSummandActions
public import PowerGap.TightEndSymLaw

/-! Two-stage covering of an almost metabelian family by recording commutators, then one vector per rigid part. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Relative alphabets shrink monotonically. Conjugating every letter suffices to handle every word. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Conjugacy orbits of probes under a centrality hypothesis on letter commutators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Descent by one scale of almost centrality after paying once for each probe. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The nested word tests and their behavior under restriction of the generators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! One step of the descending induction with a fixed test for small commutators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Transferring the commutator estimate to all short words on the plane. -/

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
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {F₀ : Finset (Rot P)} {σ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem shadows_word (a : ∀ X ∈ F₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (k : ℕ) (X : Rot P) (x : X ∈ F₀^k) :
    ∃ U ∈ D^k, Shadows P.subtypeₗᵢ U X (k*σ) := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    rw [x]
    refine ⟨1,by simp,?_⟩
    intro v
    change ‖P.subtypeₗᵢ v-P.subtypeₗᵢ v‖ ≤ _
    simp
  | succ k ih =>
    rw [pow_succ] at x
    obtain ⟨Y,y,Z,z,rfl⟩ := mem_mul.mp x
    obtain ⟨U,u,h⟩ := ih Y y
    obtain ⟨V,v,g⟩ := a Z z
    refine ⟨U*V,by rw [pow_succ]; exact mul_mem_mul u v,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact h.mul g

variable [Nontrivial E] {τ d : ℝ}

theorem PlaneBounds.gap (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (lift : ∀ X ∈ F₀^k, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ) :
    CentralGap F₀ k d τ := by
  intro X x close Y y
  obtain ⟨U,u,w⟩ := lift _ x
  obtain ⟨V,v,t⟩ := lift _ y
  exact p.move u v w t close

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Passing to a symmetric alphabet and its corresponding original words. -/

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
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable [DecidableEq (Rot E)] {T₀ : Finset (Rot E)}

def addInverses (C : Finset (Rot E)) := insert 1 (C ∪ C⁻¹)

omit [FiniteDimensional ℝ E] in
theorem addInverses_properties (C : Finset (Rot E)) :
    1 ∈ addInverses C ∧ (addInverses C)⁻¹ = addInverses C ∧ C ⊆ addInverses C := by
  refine ⟨mem_insert_self _ _,?_,fun X h => mem_insert_of_mem
    (mem_union.mpr (Or.inl h))⟩
  ext X
  simp only [addInverses,Finset.mem_inv,mem_insert,mem_union]
  constructor
  · rintro ⟨V,h,rfl⟩
    rcases h with rfl|v|⟨W,w,rfl⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨V,v,rfl⟩)
    · rw [inv_inv]
      exact Or.inr (Or.inl w)
  rintro (rfl|v|⟨V,v,rfl⟩)
  · exact ⟨1,Or.inl rfl,inv_one⟩
  · exact ⟨X⁻¹,Or.inr (Or.inr ⟨X,v,rfl⟩),inv_inv _⟩
  exact ⟨V,Or.inr (Or.inl v),rfl⟩

omit [FiniteDimensional ℝ E] in
theorem addInverses_inside {H : Subgroup (Rot E)} (sub : ∀ X ∈ C, X ∈ H) :
    ∀ X ∈ addInverses C, X ∈ H := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact H.one_mem
  rcases mem_union.mp x with x|x
  · exact sub _ x
  obtain ⟨V,v,rfl⟩ := Finset.mem_inv.mp x
  exact H.inv_mem (sub _ v)

variable [DecidableEq (Rot P)] {C₀ : Finset (Rot P)}

omit [FiniteDimensional ℝ E] in
theorem addInverses_lift (one : 1 ∈ D) (sym : D⁻¹ = D) (nn : 0 ≤ δ)
    (a : ∀ X ∈ C₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X δ) :
    ∀ X ∈ addInverses C₀, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X δ := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · refine ⟨1,one,fun v => ?_⟩
    change ‖P.subtypeₗᵢ v-P.subtypeₗᵢ v‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  rcases mem_union.mp x with x|x
  · exact a _ x
  obtain ⟨Y,y,rfl⟩ := Finset.mem_inv.mp x
  obtain ⟨U,u,h⟩ := a Y y
  have b := Finset.mem_inv.mpr (show ∃ V ∈ D, V⁻¹ = U⁻¹ from ⟨U,u,rfl⟩)
  rw [sym] at b
  exact ⟨U⁻¹,b,h.symm⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Joint bounds on fine packings and on commutators after passage to short products. -/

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
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable [Nontrivial E] [DecidableEq (Rot E)] [DecidableEq (Rot P)]
  {σ d τ : ℝ} {C₀ : Finset (Rot P)} {L : ℕ}

theorem PlaneBounds.restrictions
    (p : PlaneBounds J K D S C P r ((2:ℝ)^l)⁻¹ ε δ ρ σ d τ)
    (a : ∀ X ∈ C₀^k, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ)
    (e : τ ≤ η) (price : (l+3)*2 ≤ L) :
    CentralGap C₀ k d τ ∧ FineCells (C₀^k) η d (2^L) := by
  refine ⟨p.gap a,?_⟩
  intro T sub b X x small
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) price)
  apply p.fine a T sub _ X x small
  exact fun U u V v ne => e.trans_lt (b _ u _ v ne)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem lifted_alphabet (one : 1 ∈ T) (sym : T⁻¹ = T) (nn : 0 ≤ ε)
    (a : ∀ X ∈ C₀, ∃ U ∈ T, Shadows P.subtypeₗᵢ U X ε)
    (inside : T^k ⊆ D) (length : (k:ℝ)*ε ≤ σ) :
    ∀ X ∈ (addInverses C₀)^k, ∃ U ∈ D, Shadows P.subtypeₗᵢ U X σ := by
  intro X x
  obtain ⟨U,u,f⟩ := shadows_word (addInverses_lift one sym nn a) _ _ x
  exact ⟨U,inside u,shadows_relax f length⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Correct the letters of a single cell and lift the locally generated alphabet. -/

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
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ : Finset (Rot E)}

variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable [DecidableEq (Rot P)] {ω ξ : ℝ} {B : Finset a₀}

set_option maxHeartbeats 700000 in
theorem PlaneBounds.alphabet
    (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (f : Spectrum.Selection (angleValues N) g m c)
    (pos : 0 < g) (sm : ε < 1) (fit : dR P^2 * (g⁻¹ * (9*ε)) ≤ ξ)
    (small : c.card*(2*ξ) ≤ 1/2) (cost : 2*ε+4*c.card*ξ ≤ ω)
    (nonneg : 0 ≤ ω) (le : ω ≤ σ) (len : (k:ℝ)*ω ≤ σ)
    (one : 1 ∈ T) (sym : T⁻¹ = T) (incl : T ⊆ D) (inside : T^k ⊆ D)
    (y : W ∈ D) (v : Shadows P.subtypeₗᵢ W N (2*ε))
    (a : Apart a₀ 1) (sub : ∀ Y ∈ a₀, U⁻¹*Y ∈ T)
    (same : ∀ V ∈ B, NearOn ((W*(U⁻¹*V.val))⁻¹*(U⁻¹*V.val*W)) 1 (r+r) (3*η)) :
    ∃ F : Finset (Rot P), F.card = B.card ∧ (∀ X ∈ F, X ∈ subspaceGroup (axesIn N c)) ∧
      (∀ X ∈ (addInverses F)^k, ∃ Z ∈ D, Shadows P.subtypeₗᵢ Z X σ) ∧ UDSeparated F d := by
  let R := fun X : B => U⁻¹*X.val.val
  have u (X : B) : R X ∈ T := sub _ X.val.property
  choose A h s using fun X : B => p.plane.adjust (incl (u X)) v
    (p.bracket _ (incl (u X)) _ y) (same _ X.property) p.pos sm f pos fit small cost
  have far (X : B) (_ : X ∈ univ) (Y : B) (_ : Y ∈ univ) (ne : X ≠ Y) :
      1 < separation (R X) (R Y) := by
    rw [show R X = U⁻¹*X.val.val from rfl,show R Y = U⁻¹*Y.val.val from rfl,separation_left]
    exact a _ X.val.property _ Y.val.property (fun z => ne (Subtype.ext (Subtype.ext z)))
  obtain ⟨b,z⟩ := p.injective (fun X _ => shadows_relax (s X) le) far
  rw [card_univ,Fintype.card_coe] at b
  refine ⟨univ.image A,b,?_,lifted_alphabet one sym nonneg ?_ inside len,z⟩
  · intro X x
    obtain ⟨Y,_,rfl⟩ := mem_image.mp x
    exact h Y
  intro X x
  obtain ⟨Y,_,rfl⟩ := mem_image.mp x
  exact ⟨R Y,u Y,s Y⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Choose a fixed number of separated components for a light word on a common plane. -/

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
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ : Finset (Rot E)}

variable {N : Rot P} {c : Finset (Finset (Spectrum.Axis P))}
  {B₀ : Finset (Rot P)} {σ τ d : ℝ}

variable {q : ℕ} {w ξ : ℝ}

theorem PlaneBounds.selection
    (p : PlaneBounds J K D S C P r η ε δ ρ σ d τ)
    (y : W ∈ D) (light : Disc.Light k W) (sm : ε < 1)
    (small : dR E*(k*(2*ε)+k*(2*ε)) + (160:ℝ)*r ≤ ξ)
    (dim : (k:ℝ)*ξ^2 ≤ dR E^2)
    (cost : 16*(k:ℝ)^2*w ≤ 1) (cover : 384*finrank ℝ E < m*k)
    (pos : 0 < g) (size : dR E*g ≤ w) (mp : 0 < m)
    (many : 4*(160*r) + 8*q*m ≤ 3*finrank ℝ E) :
    ∃ N : Rot P, Shadows P.subtypeₗᵢ W N (2*ε) ∧
      ∃ c : Finset (Finset (Spectrum.Axis P)), c.card = q ∧
        Spectrum.Selection (angleValues N) g m c := by
  obtain ⟨N,s⟩ := plane_polar (p.plane.invariant _ y) sm
  have a : dR P ≤ dR E := Nat.cast_le.mpr P.finrank_le
  have b : dR Pᗮ ≤ 160*(r:ℝ) := by unfold dR; exact_mod_cast p.plane.codim
  have nn := p.pos
  have h := Spectrum.shadows_scattered s (by positivity) light
    ((add_le_add (mul_le_mul_of_nonneg_right a (by positivity)) b).trans small) dim cost cover
  have z := p.plane.codim
  have x := P.finrank_add_finrank_orthogonal
  obtain ⟨c,e,f,_⟩ := h.chunks pos (by
    rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right a pos.le).trans size) mp
    (s := univ) (q := q) (by intro i _ j hj; exact (hj (mem_univ j)).elim)
    (by rw [card_univ,Fintype.card_fin];omega)
  exact ⟨N,s,c,e,f⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Displacement on a union of summands, including the empty union. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Lengths, restrictions and displacement for arbitrary products. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Paying for each descent once. All successive relative alphabets are contained in the original one. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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
end BGT.Gap.Power.Rotations.TightEnd
end
