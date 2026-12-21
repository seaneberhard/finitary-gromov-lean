/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.RankPacking
public import PowerGap.ShorterLocalChunkVolume
public import PowerGap.ShorterLocalQuadratic

/-! An alphabet at inverse polynomial separation contains at most exponentially many words in a cubic dimension allowance. -/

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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


variable {t : ℕ} {S : Finset (Rot E)}
set_option exponentiation.threshold 25000000

omit [DecidableEq (Rot E)] in
theorem ambient_volume (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^13000000)
    (dim : finrank ℝ E ≤ n) (sep : UDSeparated S (invPower n 5)) :
    S.card ≤ 2^(n^3) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have p := invPower_pos large 6
  have z : n^(4+3) ≤ 2^n := (local_power_size big hi (by decide : 4+3 ≤ 6130)).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 3 ≤ 4)).trans lo))
  have cost : invPower n 6 + invPower n 6 ≤ invPower n 5 := by
    rw [← two_mul]
    exact invPower_gain large (by decide) (by norm_num)
  have a := ball_count S op p (local_size (k := 4) large z)
    (fun _ _ => norm_op _) (fun X x Y y e => cost.trans (sep _ x _ y e).le)
  rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E).finrank_eq,
    finrank_linearMap] at a
  exact a.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left n (Nat.mul_le_mul dim dim)).trans_eq (by ring)))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Select a window of lengths where fine records are controlled by a previous coarse packing. -/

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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

variable {v w B : ℕ}

omit [Nontrivial E] in
theorem chunk_window (one : 1 ∈ C) (big : 6000001 ≤ t) (lo : t^4 ≤ n)
    (hi : n ≤ (2^t)^13000000) (dim : finrank ℝ E ≤ n) (vg : 16 ≤ v) (wp : 0 < w)
    (endpt : n^3 < (v/2)^r*B) (len : w^r ≤ l)
    (pay : FineCells (C^l) ε (invPower n 5) (2^B))
    (sub : S ⊆ C) (sep : UDSeparated S (invPower n 5)) (many : 2^B ≤ S.card) :
    ∃ m A b, m*w ≤ l ∧ B ≤ b ∧ A ⊆ C^m ∧ UDSeparated A (invPower n 5) ∧
      2^b ≤ A.card ∧ ∀ T ⊆ C^(m*w), UDSeparated T ε → T.card ≤ 2^(v*b) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  by_contra! bad
  have go (j : ℕ) (h : j ≤ r) :
      ∃ A ⊆ C^(w^j), UDSeparated A (invPower n 5) ∧ 2^((v/2)^j*B) ≤ A.card := by
    induction j with
    | zero => exact ⟨S,by simpa,sep,by simpa⟩
    | succ j ih =>
      obtain ⟨A,a,g,d⟩ := ih (by omega)
      have z : w^j*w ≤ l := by rw [← pow_succ];exact (Nat.pow_le_pow_right wp h).trans len
      have base : B ≤ (v/2)^j*B := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      obtain ⟨T,u,x,y⟩ := bad _ A _ z base a g d
      have e := u.trans (pow_subset_pow_right one z)
      obtain ⟨F,f,b,c⟩ := pay.raise (invPower_pos large _).le e x (by omega : 4 ≤ v) base y
      rw [pow_succ,pow_succ',mul_assoc]
      exact ⟨F,f.trans u,b,c⟩
  obtain ⟨A,_,g,d⟩ := go r le_rfl
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) endpt).not_ge
    (d.trans (ambient_volume big lo hi dim g))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Lift every word in a restricted alphabet to a word of the same length. -/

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
variable {S T : Finset (Rot E)} {M N : ℕ}

theorem sym_in (sub : ∀ X ∈ C, X ∈ H) : ∀ X ∈ symmetric C, X ∈ H := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact H.one_mem
  rcases mem_union.mp x with z|z
  · exact sub _ z
  obtain ⟨U,u,rfl⟩ := Finset.mem_inv.mp z
  exact H.inv_mem (sub _ u)

theorem sym_small (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H) (pos : 0 ≤ δ)
    (each : ∀ X ∈ C, Motion P b X δ) : ∀ X ∈ symmetric C, Motion P b X δ := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact act.zero pos
  rcases mem_union.mp x with z|z
  · exact each _ z
  obtain ⟨U,u,rfl⟩ := Finset.mem_inv.mp z
  intro i h
  rw [act.inv i (sub _ u)]
  simpa only [inv_one] using (ud.inv (P i U) 1).trans_le (each _ u i h)

variable [DecidableEq (Rot (F' i))] {A' : Finset (Rot (F' i))} {X' : Rot (F' i)}

theorem Actions.lift_one (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (le : A' ⊆ C.image (P i)) (x : X' ∈ symmetric A') :
    ∃ X ∈ symmetric C, P i X = X' := by
  rcases mem_insert.mp x with rfl|x
  · exact ⟨1,mem_insert_self _ _,act.unit _⟩
  rcases mem_union.mp x with z|z
  · obtain ⟨U,u,rfl⟩ := mem_image.mp (le z)
    exact ⟨U,mem_insert_of_mem (mem_union_left _ u),rfl⟩
  obtain ⟨V,v,rfl⟩ := Finset.mem_inv.mp z
  obtain ⟨U,u,rfl⟩ := mem_image.mp (le v)
  exact ⟨U⁻¹,mem_insert_of_mem (mem_union_right _ (Finset.mem_inv.mpr ⟨_,u,rfl⟩)),
    act.inv i (sub _ u)⟩

theorem Actions.lift_word (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (le : A' ⊆ C.image (P i)) (x : X' ∈ (symmetric A')^p) :
    ∃ X ∈ (symmetric C)^p, P i X = X' := by
  induction p generalizing X' with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    exact ⟨1,by simp,(act.unit i).trans x.symm⟩
  | succ p ih =>
    rw [pow_succ] at x
    obtain ⟨A,u,B,v,rfl⟩ := mem_mul.mp x
    obtain ⟨U,h,rfl⟩ := ih u
    obtain ⟨V,g,rfl⟩ := act.lift_one sub le v
    exact ⟨U*V,by rw [pow_succ];exact mul_mem_mul h g,
      act.mul i (closed_word (sym_in sub) h) (sym_in sub _ g)⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Use the inductive packing theorem on one restriction with a fine cover of products. -/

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
variable {S T : Finset (Rot E)} {M N : ℕ}

variable [∀ i, FiniteDimensional ℝ (F' i)]

theorem chunk_coarse (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (ih : CoveredProducts p n M N) (dim : finrank ℝ (F' i) ≤ n)
    (fine : δ ≤ ((p:ℝ)^100)⁻¹)
    (sh : Shadow P i ((symmetric C)^p) δ (2^N)) :
    Shadow P i C (1/2000) M := by
  obtain ⟨W,u,v,g⟩ := ud.net (C.image (P i)) (by norm_num : (0:ℝ) ≤ 1/2000)
  obtain ⟨B,a,d⟩ := sh
  refine ⟨W,?_,fun X x => g _ (mem_image_of_mem _ x)⟩
  refine (ih W (B.image op) dim (card_image_le.trans a) v ?_).le
  intro Z z
  obtain ⟨U,h,rfl⟩ := act.lift_word sub u z
  obtain ⟨V,y,q⟩ := d U h
  exact ⟨_,mem_image_of_mem _ y,q.trans fine⟩

theorem sym_subset (one : 1 ∈ C) (sym : C⁻¹ = C) (inside : S ⊆ C^l) :
    symmetric S ⊆ C^l := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact one_mem_pow one
  rcases mem_union.mp x with z|z
  · exact inside z
  obtain ⟨U,u,rfl⟩ := Finset.mem_inv.mp z
  exact sym_word_inv sym (inside u)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A small-displacement alphabet has the improved coarse cost on all summands, including the marked ones. -/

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
variable {S T : Finset (Rot E)} {M N : ℕ}

theorem nearby_powers (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (inside : T ⊆ nearby P b C r σ)
    (pos : 0 ≤ σ) (time : r*p ≤ l) (slack : (p:ℝ)*σ ≤ ρ) :
    (symmetric T)^p ⊆ nearby P b C l ρ := by
  have u : T ⊆ C^r := inside.trans (filter_subset _ _)
  have d := sym_small act (fun _ x => closed_word sub (u x))
    pos (b := b) (fun _ x => (mem_filter.mp (inside x)).2)
  intro X x
  exact mem_filter.mpr ⟨pow_subset_pow_right one time (word_charge (sym_subset one sym u) x),
    (act.word (sym_in (fun _ v => closed_word sub (u v))) d x).mono slack⟩

omit [DecidableEq (Rot E)] in
theorem Shadow.sub (sh : Shadow P i S δ N) (d : T ⊆ S) : Shadow P i T δ N := by
  obtain ⟨A,a,v⟩ := sh
  exact ⟨A,a,fun _ x => v _ (d x)⟩

variable [∀ i, FiniteDimensional ℝ (F' i)]

theorem chunk_descend (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (inside : T ⊆ nearby P b C r σ)
    (pos : 0 ≤ σ) (time : r*p ≤ l) (slack : (p:ℝ)*σ ≤ ρ) (small : σ ≤ 1/2000)
    (ih : CoveredProducts p n M N) (dim : ∀ i ∈ c, finrank ℝ (F' i) ≤ n)
    (fine : δ ≤ ((p:ℝ)^100)⁻¹) (mp : 1 ≤ M)
    (mesh : ∀ i ∈ c, i ∉ b → Shadow P i (nearby P b C l ρ) δ (2^N)) :
    ∀ i ∈ c, Shadow P i T (1/2000) M := by
  intro i h
  by_cases w : i ∈ b
  · refine ⟨{1},by simpa,fun X x => ⟨1,mem_singleton_self _,?_⟩⟩
    exact ((mem_filter.mp (inside x)).2 _ w).trans small
  have a : T ⊆ C^r := inside.trans (filter_subset _ _)
  exact chunk_coarse act (fun _ v => closed_word sub (a v)) ih (dim _ h) fine
    ((mesh _ h w).sub (nearby_powers act sub one sym inside pos time slack))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Simultaneously record the projections on all marked summands, paying the current coarse cost only. -/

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
variable {S T : Finset (Rot E)} {M N : ℕ}

def Cluster (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (S : Finset (Rot E)) (δ : ℝ) :=
  ∀ i ∈ b, ∀ X ∈ S, ∀ Y ∈ S, ud (P i X) (P i Y) ≤ δ

theorem Shadow.cell (sh : Shadow P i S δ N) (d : T ⊆ S) (ne : T.Nonempty) :
    ∃ A, Shrink T A N ∧ ∀ X ∈ A, ∀ Y ∈ A, ud (P i X) (P i Y) ≤ δ+δ := by
  obtain ⟨K,k,z⟩ := sh
  obtain ⟨A,u,U,_,f⟩ := large_record ne
    (p := fun X V => ud (P i X) V ≤ δ) (fun _ x => z _ (d x))
  refine ⟨A,⟨u.1,u.2.1,u.2.2.trans (Nat.mul_le_mul_right _ k)⟩,?_⟩
  intro X x Y y
  exact (ud.tri _ U _).trans (add_le_add (f _ x) ((ud.symm _ _).trans_le (f _ y)))

theorem cluster_many (ne : S.Nonempty) (sh : ∀ i ∈ b, Shadow P i S δ N) :
    ∃ A, Shrink S A (N^b.card) ∧ Cluster P b A (δ+δ) := by
  induction b using Finset.induction_on with
  | empty => exact ⟨S,⟨Subset.rfl,ne,by simp⟩,by simp [Cluster]⟩
  | @insert i b free ih =>
    obtain ⟨A,u,w⟩ := ih (fun _ h => sh _ (mem_insert_of_mem h))
    obtain ⟨B,v,h⟩ := (sh _ (mem_insert_self i b)).cell u.1 u.2.1
    rw [card_insert_of_notMem free,pow_succ]
    refine ⟨B,u.trans v,?_⟩
    intro j e X x Y y
    rcases mem_insert.mp e with rfl|e
    · exact h _ x _ y
    exact w _ e _ (v.1 x) _ (v.1 y)

theorem Cluster.motion (w : Cluster P b S δ) (act : Actions H P)
    (sub : ∀ X ∈ S, X ∈ H) (x : X ∈ S) (y : Y ∈ S) : Motion P b (X⁻¹*Y) δ := by
  intro i h
  rw [act.mul i (H.inv_mem (sub _ x)) (sub _ y),act.inv i (sub _ x),ud.unit_rel]
  exact w _ h _ x _ y

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A single explicit net bound for every precision in the descent. -/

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

omit [DecidableEq (Rot E)]
open Submodule
variable {P : Submodule ℝ E} {τ ρ g : ℝ}

variable {t i k b : ℕ}

theorem abel_cost_bound {η : ℝ} (big : 6000001 ≤ n) (d : finrank ℝ E ≤ n)
    (le : η ≤ invPower n (4*k+31)) (size : n^(k+3) ≤ 2^l) :
    AbelCost E η (invPower n k) (2^(l*finrank ℝ E)) := by
  intro I inst s R ne c
  have p := invPower_pos big (2*k+20)
  have small : invPower n (2*k+20) < 1 := (invPower_tiny big (by omega)).trans_lt (by norm_num)
  have q := invPower_gain big (by omega : k+1 < k+2) (by norm_num : (4:ℝ) ≤ 6000001)
  have h := c.price_aux p.le small (invPower_pos big (4*k+30)).le
    (invPower_pos big (2*k+6)) (invPower_pos big (k+2)) (local_size big size) q
    (local_price_fit big k) (local_price_room big k) d le_rfl
    ((add_le_add_left le _).trans (local_price_reserve big k).1)
  obtain ⟨b,z,g⟩ := shrink_cost (R := R) ne (add_nonneg (invPower_pos big _).le
    (mul_nonneg (by positivity) p.le)) h
  exact ⟨b,z,fun i hi j hj => (g i hi j hj).trans (local_price_reserve big k).2⟩

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Word counts and energy margins for the two families of tests. -/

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

variable {t i k b : ℕ}

theorem probe_many_power (big : 6000001 ≤ n) (d : a ≤ n) (non : 0 ≤ a) (k : ℕ) :
    4*a^2 < (↑(n^(2*k+10):ℕ):ℝ)*(invPower n k)^2 := by
  have e : (n:ℝ)^2 = power n 2 := by simp [power]
  have x : a^2 ≤ power n 2 := by rw [← e]; exact pow_le_pow_left₀ non d _
  change 4*a^2 < power n (2*k+10)*(invPower n k)^2
  rw [invPower_pow,invPower,← div_eq_mul_inv,lt_div_iff₀ (power_pos big _),mul_assoc]
  have h := mul_le_mul_of_nonneg_right x (power_pos big (k*2)).le
  rw [power_mul] at h
  linarith only [h,power_gain big (by omega : 2+k*2 < 2*k+10)
    (by norm_num : (5:ℝ) ≤ 6000001),power_pos big (2+k*2)]

theorem probe_energy_power (big : 6000001 ≤ n) (d : a ≤ n) (non : 0 ≤ a) (low : j ≤ n)
    (gain : (3/4:ℝ)^j ≤ invPower n 2020) :
    (3/4:ℝ)^j*(a^2*2^2) +
      a^2*((↑(n^2010:ℕ):ℝ)*invPower n 3060+j*invPower n 3060)^2 ≤ (invPower n 990)^2 := by
  have e : (n:ℝ)^2 = power n 2 := by simp [power]
  have x : a^2 ≤ power n 2 := by rw [← e]; exact pow_le_pow_left₀ non d _
  have y : (j:ℝ) ≤ power n 2010 := by
    have f : (n:ℝ) = power n 1 := by simp [power]
    exact (Nat.cast_le.mpr low).trans (f.le.trans (power_mono big (by decide : 1 ≤ 2010)))
  have z := (mul_le_mul_of_nonneg_right y (invPower_pos big 3060).le)
  have p : power n 2010*invPower n 3060+j*invPower n 3060 ≤ invPower n 1040 := by
    linarith only [z,power_inv_gain big (by decide : 2010+1040 < 3060)
      (by norm_num : (2:ℝ) ≤ 6000001)]
  have v := mul_le_mul gain (mul_le_mul_of_nonneg_right x (sq_nonneg (2:ℝ)))
    (by positivity) (invPower_pos big _).le
  have hn := invPower_pos big 3060
  have hn₁ := power_pos big 2010
  have w := mul_le_mul x (pow_le_pow_left₀ (by positivity) p 2)
    (sq_nonneg _) (power_pos big _).le
  rw [invPower_pow] at w ⊢
  change (3/4:ℝ)^j*(a^2*2^2)+a^2*(power n 2010*invPower n 3060+j*invPower n 3060)^2 ≤ _
  linarith only [v,w,power_inv_gain big (by decide : 2+990*2 < 2020)
    (by norm_num : (8:ℝ) ≤ 6000001),power_inv_gain big (by decide : 2+990*2 < 1040*2)
    (by norm_num : (2:ℝ) ≤ 6000001)]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! One list of tests with either of the two output accuracies required by the descent. -/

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
set_option exponentiation.threshold 25000000
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {t i k b : ℕ}

theorem probe_error_price (big : 6000001 ≤ n) (d : a ≤ n) (low : j ≤ n)
    (hi : k+4 ≤ 990) :
    (2*invPower n 990+invPower n 1000+2*j*invPower n (k+4))*√a ≤ invPower n k := by
  have e : (n:ℝ) = power n 1 := by simp [power]
  have a₁ : (j:ℝ) ≤ power n 1 := e ▸ (Nat.cast_le.mpr low)
  have a₂ : √a ≤ power n 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨(power_pos big _).le,d.trans (e.trans_le
      (le_self_pow₀ (power_one big _) (by decide)))⟩
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right a₂ (by
    have := invPower_pos big 990
    have := invPower_pos big 1000
    have := invPower_pos big (k+4)
    positivity)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (power_pos big 1).le)
    (power_inv_bound big (by omega : 1+k ≤ k+1))
  have z := mul_le_mul_of_nonneg_right a₁ (invPower_pos big (k+4)).le
  linarith only [z,invPower_gain big (by omega : k+1 < 990) (by norm_num : (6:ℝ) ≤ 6000001),
      invPower_gain big (by omega : k+1 < 1000) (by norm_num : (3:ℝ) ≤ 6000001),
      power_inv_gain big (by omega : 1+(k+1) < k+4) (by norm_num : (6:ℝ) ≤ 6000001)]

theorem probe_cost_scale [Nontrivial E]
    (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n) (low : j ≤ n)
    (gain : (3/4:ℝ)^j ≤ invPower n 2020) (hi : k+4 ≤ 990) :
    ProbeCost E ((n^6130)^j) j (invPower n (k+4)) (invPower n k) := by
  intro D one
  have d : (finrank ℝ E:ℝ) ≤ n := Nat.cast_le.mpr dim
  have nn : 0 ≤ (finrank ℝ E:ℝ) := by positivity
  obtain ⟨s,sub,c,h⟩ := probe_conjugacy (j := j) one (invPower_pos big 3060).le
    (one_le_pow₀ (by omega : 1 ≤ n)) (probe_many_power big d nn 3060)
    (invPower_pos big 1000).le (probe_many_power big d nn 1000)
    (invPower_pos big 990).le (probe_energy_power big d nn low gain)
  refine ⟨s,sub,c,fun U u W w => ?_⟩
  rw [ce.op_eq]
  exact (h U _ (invPower_pos big (k+4)).le (fun V v =>
    (ce.op_eq V U).symm.trans_le (u V v)) W w).trans (probe_error_price big d low hi)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Pay for testing every conjugacy orbit via two covers by almost commuting families. -/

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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}


set_option exponentiation.threshold 25000000

theorem local_meta_bound [Nontrivial E] (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n)
    (low : j ≤ n) (gain : (3/4:ℝ)^j ≤ invPower n 2020)
    (sm : η ≤ invPower n 2591) (size : n^643 ≤ 2^j) :
    MetaCost E ((n^6130)^j) η (invPower n 120)
      ((2^(j*finrank ℝ E))^j * 2^(j*finrank ℝ E)) := by
  have a := probe_cost_scale (E := E) big dim low gain (by decide : 636+4 ≤ 990)
  have d : invPower n 636+invPower n 636 ≤ invPower n (4*120+31) := by
    rw [← two_mul]
    exact invPower_gain big (by decide) (by norm_num)
  intro I fi s R D
  refine a.to_meta (I := I) (s := s) (R := R) (D := D) (abel_cost_bound (k := 640) big dim sm size)
    (abel_cost_bound (l := j) big dim d ?_) (by positivity)
  exact (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 120+3 ≤ 643)).trans size

omit [DecidableEq (Rot E)] in
theorem local_last_bound (big : 6000001 ≤ n) (dim : finrank ℝ E ≤ n)
    (size : n^643 ≤ 2^j) :
    AbelCost E (invPower n 116) (invPower n 5) (2^(j*finrank ℝ E)) :=
  abel_cost_bound big dim (invPower_mono big (by decide))
    ((Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 5+3 ≤ 643)).trans size)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A dimension-linear surcharge suffices when only the finest probes need external records. -/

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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {t : ℕ}
set_option exponentiation.threshold 25000000
variable {I : Type} {s b : Finset I} {R : I → Rot E} {N M : ℕ}
variable {D T : Finset (Rot E)}
variable {f : ℕ → Rot E → Prop} {a₀ : ℕ → ℕ}

variable [Finite I] [Nontrivial E]

theorem local_budget (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^13000000)
    (dim : finrank ℝ E ≤ n) (sm : η ≤ ((2:ℝ)^(t^8))⁻¹)
    (gap : CentralGap C (2^(t^8)) (invPower n 116) η)
    (sh : OrbitDecay C f (2^(t^7)) (t^2)) (unit : ∀ k ≤ t^2, f k 1)
    (first : ∀ X ∈ C, f 0 X) (ne : s.Nonempty) (eq : relatives s R = C)
    (np : 0 < N)
    (cut : ∀ i₀ ∈ s, ∀ W ∈ (localLevel f (fun i => 16^i) C (t^2))^((n^6130)^(t^4)),
      ∀ v ⊆ s, v.Nonempty →
      ∃ b, Shrink v b N ∧ Tight b (fun i => ⁅(R i₀)⁻¹*R i,W⁆) (invPower n 120))
    (sep : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → invPower n 5 < ud (R i) (R k)) :
    s.card ≤ N^(t^4)*2^(t^15*finrank ℝ E) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have gain := local_cost_gain big large hi
  have pr := probe_cost_scale (E := E) large dim lo gain (by decide : 116+4 ≤ 990)
  have a := local_probe_size big hi
  have b := local_reach big le_rfl a
  have z := local_meta_small big large hi le_rfl a sm
  have g := (local_power_size big hi (by decide : 643 ≤ 6130)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 3 ≤ 4)))
  have mp : 1 ≤ (n^6130)^(t^4) := by
    have : 0 < n := by omega
    exact Nat.one_le_pow _ _ (by positivity)
  have h := pr.count (local_meta_bound large dim lo gain z g) mp (by positivity)
    b.1 b.2 gap sh (fun i e => local_ceil big e.le) (fun _ _ => local_step _) unit
    rfl first ne eq np cut (local_last_bound large dim g) sep
  rw [mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_left _ (local_charge big _))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A coarse cell containing near-central differences can be refined to polynomial accuracy at linear cost. -/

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

variable {I : Type} [Finite I] {s b : Finset I} {R : I → Rot E} {N M : ℕ}
  {D T : Finset (Rot E)}

theorem CentralGap.refine (gap : CentralGap C (l+l) δ η) (sym : C⁻¹ = C)
    (ac : AbelCost E η ρ N) (inside : D ⊆ C^l) (sub : T ⊆ D) (mesh : UDMesh D T δ)
    (ne : s.Nonempty) (mem : ∀ i ∈ s, R i ∈ D) :
    ∃ b, Shrink s b (T.card*N) ∧ Tight b R ρ := by
  obtain ⟨b,h,U,u,f⟩ := large_record ne (p := fun i U => ud (R i) U ≤ δ)
    (fun i hi => mesh _ (mem i hi))
  have y (i) (hi : i ∈ b) : U⁻¹*R i ∈ C^(l+l) :=
    sym_word_mul (sym_word_inv sym (inside (sub u))) (inside (mem i (h.1 hi)))
  have a : NearComm b (fun i => U⁻¹*R i) η := by
    intro i hi k hk
    rw [← ce.op_eq]
    apply gap _ (y i hi) _ _ (y k hk)
    rw [ud.unit_rel,ud.symm]
    exact f i hi
  obtain ⟨z,p,q⟩ := ac h.2.1 a
  refine ⟨z,h.trans p,?_⟩
  intro i hi k hk
  exact (ud.left U⁻¹ _ _).symm.trans_le (q i hi k hk)

theorem CentralGap.weaken (gap : CentralGap C (l+l) δ η) (one : 1 ∈ C) (sm : ε ≤ δ) :
    CentralGap C l ε η := by
  have h : C^l ⊆ C^(l+l) := pow_subset_pow_right one (by omega)
  exact fun _ u a _ v => gap _ (h u) (a.trans sm) _ (h v)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Add the cost of refining every coarse cell to the last test precision. -/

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

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

theorem final_cost (big : 6000001 ≤ t) (large : 6000001 ≤ n) (hi : n ≤ (2^t)^13000000)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) :
    η ≤ invPower n (4*120+31) ∧ n^(120+3) ≤ 2^(t^4) := by
  constructor
  · refine sm.trans ?_
    rw [invPower,inv_le_inv₀ (by positivity) (power_pos large _)]
    unfold power
    exact_mod_cast (local_power_size big hi (by decide : 4*120+31 ≤ 6130)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
        (by decide : 3 ≤ 8)))
  exact (local_power_size big hi (by decide : 120+3 ≤ 6130)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 3 ≤ 4)))

theorem final_sum (big : 6000001 ≤ t) (d m : ℕ) :
    (m*2^(t^4*d))^(t^4)*2^(t^15*d) ≤ m^(t^4)*2^(t^16*d) := by
  rw [mul_pow,mul_assoc,← pow_mul,← pow_add (2:ℕ)]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rw [show t^4*d*t^4+t^15*d = (t^8+t^15)*d by ring]
  apply Nat.mul_le_mul_right
  have a := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 8 ≤ 15)
  have u := Nat.mul_le_mul_right (t^15) (show 2 ≤ t by omega)
  rw [show t*t^15 = t^16 by ring] at u
  omega

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Transfer a coarse record on all marked summands to an exponential displacement constraint. -/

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

variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {I : Type} [Finite I] {s : Finset I} {R : I → Rot E}
variable {t : ℕ} [Nontrivial E]
set_option exponentiation.threshold 25000000

theorem Actions.transfer (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (big : 6000001 ≤ t) (lo : t^4 ≤ n) (hi : n ≤ (2^t)^13000000)
    (dim : finrank ℝ E ≤ n) (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) (fine : k+t^7 ≤ 2^(t^2))
    (gap : CentralGap C (2^(t^8)+2^(t^8)) (invPower n 5) η)
    (first : ∀ X ∈ C, Motion P b X (1/4))
    (ne : s.Nonempty) (eq : relatives s R = C)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → invPower n 5 < ud (R i) (R j)) :
    ∃ T ⊆ Sketch.nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹, UDSeparated T (invPower n 5) ∧
      s.card ≤ T.card^(t^4)*2^(t^16*finrank ℝ E) := by
  have large : 6000001 ≤ n := big.trans ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans lo)
  have one : 1 ∈ C := eq ▸ rel_one (R := R) ne
  have sym : C⁻¹ = C := eq ▸ relatives_inv s R
  let D := Sketch.nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹
  have inside : D ⊆ C^(2^(t^8)) := filter_subset _ _
  have d : 1 ∈ D := mem_filter.mpr ⟨one_mem_pow one,act.zero (by positivity)⟩
  obtain ⟨T,u,w,y⟩ := ud.net D (invPower_pos large 5).le
  obtain ⟨U,a,_⟩ := y _ d
  have pos := card_pos.mpr (show T.Nonempty from ⟨U,a⟩)
  have f := final_cost big large hi sm
  have ac : AbelCost E η (invPower n 120) (2^(t^4*finrank ℝ E)) :=
    abel_cost_bound (k := 120) large dim f.1 f.2
  have pr : 1 ≤ (n^6130)^(t^4) := Nat.one_le_pow _ _ (by positivity)
  refine ⟨T,u,w,le_trans ?_ (final_sum big _ _)⟩
  refine local_budget big lo hi dim sm (gap.weaken one (invPower_mono large (by decide)))
    (act.decay (b := b) sub) (fun _ _ => act.zero (by positivity)) (fun X x => ?_)
    ne eq (by positivity) ?_ sep
  · exact (first _ x).mono (by norm_num)
  intro i h W z v r g
  refine gap.refine sym ac inside u y g ?_
  intro j e
  exact act.nearby sub one sym big (local_probe_size big hi) pr fine
    (show (R i)⁻¹*R j ∈ C from eq ▸ rel_pair h (r e)) z

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
