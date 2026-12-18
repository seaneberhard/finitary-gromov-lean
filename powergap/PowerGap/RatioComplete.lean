/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioOrderUniform
public import PowerGap.RatioCertificate

/-! The complete relative theorem in an arbitrary universe. With a local order bound on just the indicated subball, that very subball covers the group. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {F : Type} [Group F]
  {α β c R : ℝ} {n : ℕ}

def Orders (A : Finset G) (R : ℝ) (o : ℕ) : Prop :=
  ∀ x ∈ ball A R, ∃ p : ℕ, 0 < p ∧ p ≤ o ∧ x^p = 1

structure CompleteCertificate (α c : ℝ) : Prop extends RelativeCertificate.{u} α c where
  orders : ∀ {G : Type u} [Group G] (A : Finset G), Subgroup.closure (A:Set G) = ⊤ →
    ∀ {R : ℝ}, 2 ≤ R → logRatio A R ≤ c*(log R)^α →
      ∀ {D o : ℕ}, OrderRange R D o → Orders A D o → ∀ x, x ∈ ball A D

theorem Complete.certificate (h : Complete α c) (cp : 0 < c) (bp : 0 < β)
    (le : β ≤ α) : CompleteCertificate.{u} β c := by
  classical
  refine ⟨Full.certificate h.1 cp bp le,?_⟩
  intro G _ A top R hr cap D o range ord
  obtain ⟨F,inst,e,T,s,t,b⟩ := small_model A top
  have a := model_ratio A e b R
  have test : ShortOrders (T^D) o := by
    intro x hx
    obtain ⟨p,hp,po,eq⟩ := ord (e x) (by rw [← b]; exact mem_image_of_mem e hx)
    exact ⟨p,hp,po,e.injective (by rwa [map_pow,map_one])⟩
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← b]
  exact mem_image_of_mem e (h.2 hr bp le T s (a.le.trans cap) range test x (by rw [t]; trivial))

theorem CompleteCertificate.local_orders (h : CompleteCertificate.{u} α c)
    (A : Finset G) (top : Subgroup.closure (A:Set G) = ⊤)
    (hr : 1024 ≤ R) (cap : logRatio A R ≤ c*(log R)^α)
    (ord : Orders A (R^(1/10:ℝ)) ⌊R^(1/16:ℝ)⌋₊) :
    ∀ x, x ∈ ball A (R^(1/10:ℝ)) := by
  have p : 0 < R := by linarith
  have eq : ball A (witness R) = ball A (R^(1/10:ℝ)) := by
    rw [witness_eq hr]
    simp [ball,tenth]
  have low : 2 ≤ R := by linarith
  rw [← eq]
  exact h.orders A top low cap (OrderRange.tenth_power low
    (Nat.floor_le (by positivity))) (by unfold Orders; rw [eq]; exact ord)

end BGT.Gap.Power.Ratio
