/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveBlockQuiet

/-! All short products of the selected letters and their conjugates remain small. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Phases

variable {G : Type} [Group G] {B : Type} {S A U V W : Finset G}
  {x y z : G} {h k l N t J H : ℕ} {η ν : ℝ}

open scoped Pointwise

namespace Gauge
variable (D : Gauge G) {α : ℝ}

theorem inv_one (x : G) : D.d x⁻¹ 1 = D.d x 1 := by
  simpa only [mul_inv_cancel,mul_one,D.symm 1 x] using (D.left x x⁻¹ 1).symm

theorem conj_one (g x : G) : D.d (g*x*g⁻¹) 1 = D.d x 1 := by
  rw [← D.right g,mul_assoc,inv_mul_cancel,mul_one,one_mul]
  simpa using D.left g x 1

theorem prod_one (x y : G) : D.d (x*y) 1 ≤ D.d x 1 + D.d y 1 := by
  refine (D.triangle _ y _).trans ?_
  simpa only [one_mul] using (add_le_add_left (D.right y x 1).le (D.d y 1))

theorem restricted (x y : G) (q : D.d x 1 ≤ α) (p : D.d y 1 ≤ α) : D.d x y ≤ 2*α := by
  refine (D.triangle _ 1 _).trans ?_
  rw [D.symm 1 y,two_mul]
  exact add_le_add q p

variable [DecidableEq G]

theorem dev_pow (C : Finset G) (h : ∀ u ∈ C, D.d u 1 ≤ α) {n : ℕ} (q : x ∈ C^n) :
    D.d x 1 ≤ n*α := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,Finset.mem_one] at q
    simp only [q,D.self,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    rw [pow_succ] at q
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_mul.mp q
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (D.prod_one y z).trans (add_le_add (ih hy) (h z hz))

omit D in
theorem inv_word (S : Finset G) (inv : ∀ g ∈ S, g⁻¹ ∈ S) {l : ℕ} (w : x ∈ S^l) :
    x⁻¹ ∈ S^l := by
  induction l generalizing x with
  | zero =>
    simp only [pow_zero,Finset.mem_one] at w ⊢
    rw [w,_root_.inv_one]
  | succ l ih =>
    rw [pow_succ] at w
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_mul.mp w
    rw [pow_succ',mul_inv_rev]
    exact mul_mem_mul (inv _ hz) (ih hy)

theorem closure (one : 1 ∈ S) (inv : ∀ g ∈ S, g⁻¹ ∈ S) (pos : 0 ≤ α)
    (inWords : U ⊆ S^l) (quiet : ∀ x ∈ U, D.d x 1 ≤ α) :
    ∃ T ⊆ S^(l+2), 1 ∈ T ∧ (∀ y ∈ T, y⁻¹ ∈ T) ∧
      (∀ x ∈ U, ∀ g ∈ S, g*x*g⁻¹ ∈ T) ∧
      ∀ (p : ℕ) (x : G), x ∈ T^p → D.d x 1 ≤ p*α := by
  classical
  let T := (S^(l+2)).filter fun x => D.d x 1 ≤ α
  refine ⟨T,filter_subset _ _,mem_filter.mpr ⟨one_mem_pow one,(D.self _).le.trans pos⟩,?_,?_,
    fun _ _ h => D.dev_pow _ (fun _ hx => (mem_filter.mp hx).2) h⟩
  · intro g h
    obtain ⟨u,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨inv_word S inv u,(D.inv_one _).le.trans v⟩
  · intro x hx g hg
    refine mem_filter.mpr ⟨?_,(D.conj_one g x).le.trans (quiet _ hx)⟩
    rw [pow_succ,pow_succ']
    exact mul_mem_mul (mul_mem_mul hg (inWords hx)) (inv _ hg)

end Gauge
end Phases
end Growth.Sieve
