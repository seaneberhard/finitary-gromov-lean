/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Commute
public import PowerGap.Separation

/-! Conjugation on each abelian layer modulo a prime. A stationary step
of the subgroup filtration has trivial image on every tested layer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Subgroup
open scoped Pointwise commutatorElement

open BGT.Layers BGT.LinearLength

variable {G : Type} [Group G] {A B C H : Subgroup G} {p k : ℕ}

theorem zero_symbol {x : A} (h : symbol x = 0) : x.val ∈ ⁅A,A⁆ := by
  rw [← map_subtype_commutator]
  refine ⟨x,?_,rfl⟩
  change x ∈ _root_.commutator A
  rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker]
  exact congrArg Additive.toMul h

theorem symbol_pow (x : A) (k : ℕ) :
    symbol (x^k) = (k:ℤ) • symbol x := by
  induction k with
  | zero => simp [symbol_one]
  | succ k ih => rw [pow_succ,symbol_mul,ih,Nat.cast_succ,add_smul,one_smul]

def layerPowers (A : Subgroup G) (p k : ℕ) : Subgroup G where
  carrier := {x | ∃ hx : x ∈ A, symbol (⟨x,hx⟩ : A) ∈ powers (Layer A) p k}
  one_mem' := ⟨A.one_mem,by
    change symbol (1:A) ∈ _
    rw [symbol_one]
    exact Submodule.zero_mem _⟩
  mul_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    refine ⟨A.mul_mem hx hy,?_⟩
    change symbol ((⟨x,hx⟩ : A)*⟨y,hy⟩) ∈ _
    rw [symbol_mul]
    exact Submodule.add_mem _ px py
  inv_mem' := by
    rintro x ⟨hx,px⟩
    refine ⟨A.inv_mem hx,?_⟩
    change symbol ((⟨x,hx⟩ : A)⁻¹) ∈ _
    rw [symbol_inv]
    exact Submodule.neg_mem _ px

theorem first_layer (A : Subgroup G) (p : ℕ) : layerPowers A p 1 ≤ stepSubgroup A A p := by
  rintro x ⟨hx,hp⟩
  rw [powers,pow_one] at hp
  obtain ⟨y,_,eq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hp
  obtain ⟨z,rfl⟩ := symbol_surj A y
  let a : A := ⟨x,hx⟩
  have u : (a*(z^p)⁻¹).val ∈ ⁅A,A⁆ := zero_symbol (by
    rw [symbol_mul,symbol_inv,symbol_pow,eq]; exact add_neg_cancel _)
  have v : z.val^p ∈ stepSubgroup A A p := generatedPowers_le.mp le_sup_left _ z.property
  change x * (z.val ^ p)⁻¹ ∈ ⁅A,A⁆ at u
  have e : ⁅A,A⁆ ≤ stepSubgroup A A p := le_sup_right
  have t := (stepSubgroup A A p).mul_mem (e u) v
  rwa [inv_mul_cancel_right] at t

variable [A.Normal]

def trivialMod (H A : Subgroup G) [A.Normal] (p : ℕ) :=
  ∀ g ∈ H, ∀ x : Layer A, action A g x - x ∈ (p:ℤ) • (⊤ : Submodule ℤ (Layer A))

theorem trivialMod.shift (t : trivialMod H A p) {g : G} (hg : g ∈ H) :
    Shift (action A) (powers (Layer A) p) 1 g := by
  intro k x hx
  obtain ⟨y,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [map_smul,← smul_sub]
  unfold powers
  rw [pow_succ,mul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (t g hg y)

theorem trivialMod.descend (t : trivialMod H A p) (le : C ≤ layerPowers A p k) :
    stepSubgroup H C p ≤ layerPowers A p (k+1) := by
  apply sup_le
  · apply generatedPowers_le.mpr
    intro x hx
    obtain ⟨a,b⟩ := le hx
    let z : A := ⟨x,a⟩
    refine ⟨A.pow_mem a p,?_⟩
    change symbol (z^p) ∈ _
    rw [symbol_pow,powers,pow_succ',mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ b
  apply commutator_le.mpr
  intro g hg x hx
  obtain ⟨a,b⟩ := le hx
  let z : A := ⟨x,a⟩
  let y : A := conjugation A g z * z⁻¹
  refine ⟨y.property,?_⟩
  change symbol y ∈ _
  rw [show y = conjugation A g z * z⁻¹ from rfl,symbol_mul,symbol_inv,← sub_eq_add_neg,
    ← action_symbol]
  exact t.shift hg k _ b

theorem trivialMod.bound (t : trivialMod H A p) :
    ⁅H,A⁆ ≤ stepSubgroup A A p := by
  have start : A ≤ layerPowers A p 0 := by
    intro x hx
    exact ⟨hx,by rw [powers,pow_zero,one_smul]; trivial⟩
  exact le_sup_right.trans ((t.descend start).trans (first_layer A p))

theorem stationary_layer [Module.Finite ℤ (Layer A)] (le : C ≤ A)
    (triv : ∀ p : ℕ, p.Prime → trivialMod H A p)
    (eq : ∀ p : ℕ, p.Prime → C ≤ stepSubgroup H C p) : C ≤ ⁅A,A⁆ := by
  intro x hx
  apply zero_symbol (x := ⟨x,le hx⟩)
  apply zero_of_prime_powers
  intro p hp k
  have low (j : ℕ) : C ≤ layerPowers A p j := by
    induction j with
    | zero =>
      intro y hy
      exact ⟨le hy,by rw [powers,pow_zero,one_smul]; trivial⟩
    | succ j ih => exact (eq p hp).trans ((triv p hp).descend ih)
  obtain ⟨_,h⟩ := low k hx
  exact h

end BGT.Gap.Power
