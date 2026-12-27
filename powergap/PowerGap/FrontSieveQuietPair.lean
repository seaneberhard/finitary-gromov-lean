/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveQuietWords

/-! Use another orthogonal action to get almost trivial restrictions for conjugates and their products. -/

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
  {D : Type} [Fintype D] [DecidableEq D]
  {η c ρ : ℝ} {t e j k m z N J K H l : ℕ}

omit [DecidableEq G] [Nonempty I] in
theorem conditioned_cap (V : Motion G D) (η c : ℝ)
    (cover : ∃ f : G → Fin (2^K), ∀ x ∈ S, ∀ y ∈ S, f x = f y →
      V.distance univ x y ≤ ρ)
    (cap : ∀ U ⊆ S, Apart F.ambient η U →
      (∀ x ∈ U, ∀ y ∈ U, F.square x y ≤ (27*c)*Fintype.card I) →
      (∀ x ∈ U, ∀ y ∈ U, V.distance univ x y ≤ ρ) → U.card ≤ m)
    (U : Finset G) (u : U ⊆ S) (sep : Apart F.ambient η U)
    (tight : ∀ x ∈ U, ∀ y ∈ U, F.square x y ≤ (27*c)*Fintype.card I) :
    U.card ≤ m*2^K := by
  classical
  obtain ⟨f,cov⟩ := cover
  have bound : U.card ≤ m*(univ : Finset (Fin (2^K))).card := by
    apply card_le_mul_card_image_of_maps_to (f := f) (fun _ _ => mem_univ _)
    intro i _
    apply cap _ ((filter_subset _ U).trans u) (sep.sub (filter_subset _ U))
    · intro x hx y hy
      exact tight _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    · intro x hx y hy
      obtain ⟨px,hx⟩ := mem_filter.mp hx
      obtain ⟨py,hy⟩ := mem_filter.mp hy
      exact cov x (u px) y (u py) (hx.trans hy.symm)
  simpa using bound

/-- The second action can be on a different space, with no assumed relation
to the first beyond the local size condition. A whole family of conjugates
is available for use in later estimates on moments. -/
theorem quiet_conjugates (V : Motion G D)
    (one : 1 ∈ S) (inv : ∀ g ∈ S, g⁻¹ ∈ S)
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (small : 2*(b+2*a) < c^2) (many : 2 < (t:ℝ)*c^2)
    (budget : (Fintype.card I:ℝ) ≤ k*a)
    (jk : 0 < j) (scale : (k:ℝ) ≤ (j:ℝ)^2*c)
    (cost : 2*((m*2^K)*(8*(k+1)*j+1)^k) < 2^H)
    (dyadic : l = 2^e) (dim : (Fintype.card I:ℝ)^2 ≤ 2^l)
    (enough : 128*(l:ℝ)^2 ≤ J*b^2)
    (eta : 0 ≤ η) (pos : 0 < J) (price : K ≤ H)
    (fit : t*(1+4*(z+1)) ≤ N)
    (precision : (4^N*(2*η))^2 ≤ b/2) (radius : ρ ≤ 1/100)
    (cover : ∃ f : G → Fin (2^K), ∀ x ∈ S^(4^N), ∀ y ∈ S^(4^N), f x = f y →
      V.distance univ x y ≤ ρ)
    (cap : ∀ U ⊆ S^(4^N), Apart F.ambient η U →
      (∀ x ∈ U, ∀ y ∈ U, F.square x y ≤ (27*c)*Fintype.card I) →
      (∀ x ∈ U, ∀ y ∈ U, V.distance univ x y ≤ ρ) → U.card ≤ m)
    (sub : A ⊆ S) (sep : Apart F.ambient η A)
    (large : 2^((2*J)^(2*t)*H) ≤ A.card) :
    ∃ U ⊆ S^(4^N), Apart F.ambient η U ∧ 2^H ≤ U.card ∧
      ∃ T ⊆ S^(4^N+2), 1 ∈ T ∧ (∀ y ∈ T, y⁻¹ ∈ T) ∧
        (∀ x ∈ U, ∀ g ∈ S, g*x*g⁻¹ ∈ T) ∧
        ∀ (p : ℕ) (x : G), x ∈ T^p →
          V.distance univ x 1 ≤ p*(1/2:ℝ)^(2^z:ℕ) := by
  have size : 2 * ((m*2^K) * radix k j ^ k) < 2^H := by
    have d : radix k j = 8*(k+1)*j+1 := by unfold radix; ring
    rwa [d]
  let P := V.system (fun _ : Unit => univ) (fun _ => V.whole)
  have reach : ∀ Z, Reach S N Z → Offers P {()} Z K := by
    intro Z q _ _
    obtain ⟨f,g⟩ := cover
    refine ⟨f,?_⟩
    intro x hx y hy eq
    have d := V.left univ x (x⁻¹*y) 1
    rw [mul_inv_cancel_left,mul_one,V.flip univ y x] at d
    exact d.ge.trans ((g x (words one inv q hx) y (words one inv q hy) eq).trans radius)
  obtain ⟨U,u,good⟩ := Phases.silent (X := fun x => F.act x)
    (P := P) (z := z+1) (h := 0) (s := {()})
    hc ha hb small many budget jk scale size dyadic dim enough eta pos price
    (by simpa only [stage,zero_add] using fit) (by simp)
    (fun x _ => F.coords x) (fun x y _ _ e => F.test_cost _ _ e precision)
    (fun Z q a v => F.conditioned_cap V η c cover cap Z (words one inv q) a v)
    reach sub sep large
  have stay := words one inv u.reach
  refine ⟨U,stay,u.sep,u.size,V.ambient.closure one inv (by positivity) stay ?_⟩
  exact fun x hx => (good () (mem_singleton_self _) _ hx).trans (pulse_small z)

end Motion
end RealBlocks
end Growth.Sieve
