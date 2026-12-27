/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveBlockSteps

/-! Count with smaller-dimensional packing estimates alone, without any joint cost assumption. -/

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
  {Q : B → Finset I} {r : Finset B} {η c : ℝ}
  {t e j k m h z N J l p u w : ℕ} {K H q : ℕ → ℕ}

/-- A cap within a small normalized ball and a sequence of packing estimates in
each block imply the first coarse threshold in the full space. No extra factor
for the number of blocks occurs in the bit price. -/
theorem from_blocks
    (one : 1 ∈ S) (inv : ∀ g ∈ S, g⁻¹ ∈ S)
    (stableBlocks : ∀ i, F.stable (Q i))
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 2*(b+2*a) < c^2) (many : 2 < (t:ℝ)*c^2)
    (budget : (Fintype.card I:ℝ) ≤ k*a)
    (jk : 0 < j) (scale : (k:ℝ) ≤ (j:ℝ)^2*c)
    (dyadic : l = 2^e) (dim : (Fintype.card I:ℝ)^2 ≤ 2^l)
    (enough : 128*(l:ℝ)^2 ≤ J*b^2)
    (eta : 0 ≤ η) (pos : 0 < J)
    (blocks : r.card ≤ 2^h) (fit : t*(1+4*(h+z)) ≤ N)
    (precision : (4^N*(2*η))^2 ≤ b/2)
    (miss : (2*pulse z)^2 * Fintype.card I + 4*(missed r Q).card ≤
      (27*c)*Fintype.card I)
    (cap : ∀ U ⊆ S^((4^N*p)^u), Apart F.ambient η U →
      (∀ x ∈ U, ∀ y ∈ U, F.square x y ≤ (27*c)*Fintype.card I) → U.card ≤ m)
    (hp : 0 < p) (hw : 0 < w) (grid : (Fintype.card I:ℝ) ≤ (w:ℝ)^2 * (27*c))
    (last : m * (8*w+1)^(Fintype.card I^2) < 2^(q u))
    (cost : ∀ i < u, 2*(m*(8*(k+1)*j+1)^k) < 2^(H i))
    (price : ∀ i < u, K i ≤ H i)
    (saving : ∀ i < u, (2*J)^(2*t)*H i ≤ q i)
    (step : ∀ i < u, ∀ y ∈ r, (F.gauge (stableBlocks y)).Step p η (K i) (q (i+1)))
    (sub : A ⊆ S) (sep : Apart F.ambient η A) : A.card < 2^(q 0) := by
  suffices h : F.Bounded η S (q 0) from h A sub sep
  apply F.backward (p := p) (N := N) (q := q) (u := u)
  · intro U hU aU
    exact (F.grid_count hw grid cap hU aU).trans_lt last
  intro i hi next U hU aU
  let L := (4^N*p)^i
  have len : L*4^N ≤ (4^N*p)^u := by
    have h1 : 4^N ≤ 4^N*p := Nat.le_mul_of_pos_right _ hp
    refine (Nat.mul_le_mul_left L h1).trans ?_
    unfold L
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by positivity) hi
  have sublen : (S^L)^(4^N) ⊆ S^((4^N*p)^u) := by
    rw [← pow_mul]; exact pow_subset_pow_right one len
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (saving i hi))
  refine F.one_summand (S := S^L) (one_mem_pow one)
    (fun _ hx => Gauge.inv_word S inv hx) stableBlocks
    hc ha hb small many budget jk scale (cost i hi) dyadic dim enough eta pos
    (price i hi) blocks fit precision miss
    (fun V hV => cap V (hV.trans sublen)) ?_ hU aU
  intro y hy
  apply F.next_cover (stableBlocks y) (one_mem_pow (one_mem_pow one))
    (fun _ hx => Gauge.inv_word _ (fun _ hg => Gauge.inv_word S inv hg) hx)
    eta (step i hi y hy)
  rw [← pow_mul]
  exact next

end Motion
end RealBlocks
end Growth.Sieve
