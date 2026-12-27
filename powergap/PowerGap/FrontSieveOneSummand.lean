/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveBlockWords

/-! Count words by one coordinate block, for an arbitrary real orthogonal representation. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace RealBlocks
open Phases Sample Matrix
open scoped Matrix

variable {G I B : Type} [Group G] [Fintype I] [DecidableEq I]
  {u v : I → ℝ} {s : Finset I} {x y z : G} {a b : ℝ}

namespace Motion
variable (F : Motion G I)

open scoped Pointwise

variable [DecidableEq G] [Nonempty I] {S A : Finset G}
  {Q : B → Finset I} {r : Finset B} {η c : ℝ} {t e j k m h z N J K H l : ℕ}

/-- Explicit finite form of the single restriction estimate. Distances are operator
norms, and the local diameter bound uses the squared Frobenius distance.
The stable blocks can overlap. Only the number of missed coordinates matters.
The depth may be taken as t * (1 + 4*(h+z)), hence the required length is
polynomial in the number of blocks when t and z are fixed. -/
theorem one_summand
    (one : 1 ∈ S) (inv : ∀ g ∈ S, g⁻¹ ∈ S)
    (stableBlocks : ∀ i, F.stable (Q i))
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 2*(b+2*a) < c^2) (many : 2 < (t:ℝ)*c^2)
    (budget : (Fintype.card I:ℝ) ≤ k*a)
    (jk : 0 < j) (scale : (k:ℝ) ≤ (j:ℝ)^2*c)
    (cost : 2*(m*(8*(k+1)*j+1)^k) < 2^H)
    (dyadic : l = 2^e) (dim : (Fintype.card I:ℝ)^2 ≤ 2^l)
    (enough : 128*(l:ℝ)^2 ≤ J*b^2)
    (eta : 0 ≤ η) (pos : 0 < J) (price : K ≤ H)
    (blocks : r.card ≤ 2^h) (fit : t*(1+4*(h+z)) ≤ N)
    (precision : (4^N*(2*η))^2 ≤ b/2)
    (miss : (2*pulse z)^2 * Fintype.card I + 4*(missed r Q).card ≤
      (27*c)*Fintype.card I)
    (cap : ∀ U ⊆ S^(4^N), Apart F.ambient η U →
      (∀ x ∈ U, ∀ y ∈ U, F.square x y ≤ (27*c)*Fintype.card I) → U.card ≤ m)
    (cover : ∀ i ∈ r, ∃ f : G → Fin (2^K),
      ∀ x ∈ S^(4^N), ∀ y ∈ S^(4^N), f x = f y → F.distance (Q i) x y ≤ 1/100)
    (sub : A ⊆ S) (sep : Apart F.ambient η A) :
    A.card < 2^((2*J)^(2*t)*H) := by
  have size : 2 * (m * radix k j ^ k) < 2^H := by
    have d : radix k j = 8*(k+1)*j+1 := by unfold radix; ring
    rwa [d]
  refine Phases.count (X := fun x => F.act x) (P := F.system Q stableBlocks)
    hc ha hb small many budget jk scale size dyadic dim enough eta pos price fit blocks
    (fun x _ => F.coords x) (fun x y _ _ e => F.test_cost _ _ e precision) ?_ ?_ ?_ sub sep
  · intro U reach apart q
    exact cap U (words one inv reach) apart q
  · intro U reach i hi
    obtain ⟨f,g⟩ := cover i hi
    refine ⟨f,?_⟩
    intro x hx y hy eq
    have d := F.left (Q i) x (x⁻¹*y) 1
    rw [mul_inv_cancel_left,mul_one,F.flip (Q i) y x] at d
    exact d.ge.trans (g x (words one inv reach hx) y (words one inv reach hy) eq)
  · intro U _ q x hx y hy
    exact (F.quiet_cost stableBlocks q x y hx hy).trans miss

end Motion
end RealBlocks
end Growth.Sieve
