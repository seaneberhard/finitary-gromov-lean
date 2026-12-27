/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSievePhaseQuiet

/-! Many short words nearly fix all the covered coordinate spaces. -/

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

theorem pulse_small (z : ℕ) : pulse (z+1) ≤ (1/2:ℝ)^(2^z:ℕ) := by
  have strong (k : ℕ) : 64*pulse (k+1) ≤ (1/2:ℝ)^(2^k:ℕ) := by
    induction k with
    | zero => norm_num [pulse]
    | succ k ih =>
      have nn : 0 ≤ 64*pulse (k+1) := by rw [pulse]; positivity
      rw [pulse,show (2:ℕ)^(k+1)=2^k*2 by rw [pow_succ],pow_mul]
      exact (show 64*(64*pulse (k+1)^2) = (64*pulse (k+1))^2 by ring).le.trans
        (pow_le_pow_left₀ nn ih _)
  have nn : 0 ≤ pulse (z+1) := by rw [pulse]; positivity
  linarith only [strong z,nn]

/-- There is no limit on the number of uncovered coordinates.
Only a local upper bound on the size of separated families is required. -/
theorem almost_kernel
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
    (blocks : r.card ≤ 2^h) (fit : t*(1+4*(h+(z+1))) ≤ N)
    (precision : (4^N*(2*η))^2 ≤ b/2)
    (cap : ∀ U ⊆ S^(4^N), Apart F.ambient η U →
      (∀ x ∈ U, ∀ y ∈ U, F.square x y ≤ (27*c)*Fintype.card I) → U.card ≤ m)
    (cover : ∀ i ∈ r, ∃ f : G → Fin (2^K),
      ∀ x ∈ S^(4^N), ∀ y ∈ S^(4^N), f x = f y → F.distance (Q i) x y ≤ 1/100)
    (sub : A ⊆ S) (sep : Apart F.ambient η A)
    (large : 2^((2*J)^(2*t)*H) ≤ A.card) :
    ∃ U ⊆ S^(4^N), Apart F.ambient η U ∧ 2^H ≤ U.card ∧
      ∀ i ∈ r, ∀ x ∈ U, F.distance (Q i) x 1 ≤ (1/2:ℝ)^(2^z:ℕ) := by
  have size : 2 * (m * radix k j ^ k) < 2^H := by
    have d : radix k j = 8*(k+1)*j+1 := by unfold radix; ring
    rwa [d]
  obtain ⟨U,u,smallOn⟩ := Phases.silent (X := fun x => F.act x)
    (P := F.system Q stableBlocks) (z := z+1)
    hc ha hb small many budget jk scale size dyadic dim enough eta pos price fit blocks
    (fun x _ => F.coords x) (fun x y _ _ e => F.test_cost _ _ e precision)
    (fun U reach apart q => cap U (words one inv reach) apart q) (by
      intro U reach i hi
      obtain ⟨f,g⟩ := cover i hi
      refine ⟨f,?_⟩
      intro x hx y hy eq
      have d := F.left (Q i) x (x⁻¹*y) 1
      rw [mul_inv_cancel_left,mul_one,F.flip (Q i) y x] at d
      exact d.ge.trans (g x (words one inv reach hx) y (words one inv reach hy) eq)) sub sep large
  exact ⟨U,words one inv u.reach,u.sep,u.size,fun i hi x hx =>
    (smallOn i hi x hx).trans (pulse_small z)⟩

end Motion
end RealBlocks
end Growth.Sieve
