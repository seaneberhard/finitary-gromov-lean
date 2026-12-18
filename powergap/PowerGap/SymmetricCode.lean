/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SphericalCode
public import Mathlib.Data.Sym.Card

/-! Coordinates for symmetric powers of real unit vectors, including multiplicities. The number of coordinates is a multiset coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v : E} {a θ : ℝ} {s : Finset I} {f : I → E}

open scoped Classical
variable {n k : ℕ}

def pattern (j : Fin k → α) : Sym α k :=
  ⟨(univ : Finset (Fin k)).val.map j, by simp⟩

def monomial (f : α → ℝ) (a : Sym α k) := (a.toMultiset.map f).prod

theorem on_pattern (f : α → ℝ) (j : Fin k → α) :
    monomial f (pattern j) = ∏ i, f (j i) := by
  rw [prod_eq_multiset_prod]
  unfold monomial pattern
  simp only [Sym.coe_mk,Multiset.map_map,Function.comp_def]

variable [Fintype α]

def frequency (a : Sym α k) : ℝ :=
  ((univ : Finset (Fin k → α)).filter fun j => pattern j = a).card

def powers (b : OrthonormalBasis α ℝ E) (x : E) (a : Sym α k) : ℝ :=
  √(frequency a) * monomial (fun i => ⟪x,b i⟫) a

theorem monomial_sum (g : Sym α k → ℝ) :
    ∑ a, frequency a * g a = ∑ j : Fin k → α, g (pattern j) := by
  rw [← sum_fiberwise univ pattern (fun j : Fin k → α => g (pattern j))]
  apply sum_congr rfl
  intro a _
  unfold frequency
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem powers_dot (b : OrthonormalBasis α ℝ E) (x y : E) (k : ℕ) :
    ∑ a : Sym α k, powers b x a * powers b y a = ⟪x,y⟫^k := by
  let p (i : α) := ⟪x,b i⟫
  let q (i : α) := ⟪y,b i⟫
  have prod (a : Sym α k) :
      powers b x a * powers b y a = frequency a * (monomial p a * monomial q a) := by
    unfold powers p q
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (by unfold frequency; positivity)]
  simp_rw [prod]
  rw [monomial_sum (fun a : Sym α k => monomial p a * monomial q a)]
  have h := Fintype.prod_sum (ι := Fin k) (κ := fun _ => α) (fun _ i => p i*q i)
  simp only [on_pattern,prod_mul_distrib] at h ⊢
  rw [← h,prod_const,card_univ,Fintype.card_fin]
  congr 1
  rw [← b.sum_inner_mul_inner x y]
  apply sum_congr rfl
  intro i _
  exact congrArg (fun z => p i*z) (real_inner_comm _ _)

end Sketch
end BGT.Gap.Power.Rotations
