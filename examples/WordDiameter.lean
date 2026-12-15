import Vtlean

/-!
# The two bounds stated using products of words alone

Run from the repository root with
    lake env lean examples/WordDiameter.lean

Here the diameter is specified as the least natural number of letters
needed to represent every group element. The conclusion also supplies
a short word connecting every ordered pair of group elements.
-/

open Real
open Vtlean.FiniteSimple
namespace WordDiameter
universe u
variable {G : Type u} [Group G]

def products (A : Set G) (R : ℝ) : Set G :=
  {g | ∃ w : List G, (∀ a ∈ w, a ∈ A ∨ a⁻¹ ∈ A) ∧
    (w.length : ℝ) ≤ R ∧ w.prod = g}

variable [Finite G]

theorem covers_iff [Nontrivial G] (A : Set G) (hs : Subgroup.closure A = ⊤)
    {R : ℝ} (hr : 0 ≤ R) :
    (∀ g, g ∈ products A R) ↔ ((SimpleGraph.mulCayley A).diam : ℝ) ≤ R := by
  have hf : A.Finite := Set.toFinite A
  have hgen : Subgroup.closure (hf.toFinset : Set G) = ⊤ := by rwa [hf.coe_toFinset]
  have h := (diam_le_iff hgen hr).symm
  simpa only [hf.coe_toFinset, Vtlean.NonVN.mem_ball_iff hr, hf.mem_toFinset,
    products, Set.mem_ofPred_eq] using h

theorem by_words [IsSimpleGroup G] (hne : ∃ x y : G, x * y ≠ y * x)
    (A : Set G) (hs : Subgroup.closure A = ⊤) :
    ∃ D : ℕ, IsLeast {n : ℕ | ∀ g, g ∈ products A n} D ∧
      (∀ R : ℝ, 1 ≤ R → R ≤ D →
        exp (-9000000) * (log R)^2 / (log (exp 1 + log R))^4 ≤
          log ((products A R).ncard : ℝ)) ∧
      log (D : ℝ) ≤ exp 4500000 * √(log (Nat.card G : ℝ)) *
        (log (exp 1 + log (Nat.card G : ℝ)))^2 ∧
      (∀ x y : G, ∃ w : List G, (∀ a ∈ w, a ∈ A ∨ a⁻¹ ∈ A) ∧
        (w.length : ℝ) ≤ exp (exp 4500000 * √(log (Nat.card G : ℝ)) *
          (log (exp 1 + log (Nat.card G : ℝ)))^2) ∧ x * w.prod = y) := by
  obtain ⟨x,y,hxy⟩ := hne
  have hna : ¬ IsMulCommutative G := fun h => hxy (isMulCommutative_iff.mp h x y)
  let D := (SimpleGraph.mulCayley A).diam
  obtain ⟨hg,hd⟩ := growth_and_diameter_words hna A hs
  have hcov := (covers_iff A hs (Nat.cast_nonneg D)).mpr le_rfl
  refine ⟨D, ⟨hcov, ?_⟩, hg, hd, ?_⟩
  · intro n h
    exact Nat.cast_le.mp ((covers_iff A hs (Nat.cast_nonneg n)).mp h)
  · have hf : A.Finite := Set.toFinite A
    have hgen : Subgroup.closure (hf.toFinset : Set G) = ⊤ := by rwa [hf.coe_toFinset]
    have hu := diameter_exp hna hgen
    rw [hf.coe_toFinset] at hu
    intro p q
    obtain ⟨w,hw,hl,hp⟩ := hcov (p⁻¹ * q)
    exact ⟨w,hw,hl.trans hu,by rw [hp, mul_inv_cancel_left]⟩

#check WordDiameter.by_words
#print axioms WordDiameter.covers_iff
#print axioms WordDiameter.by_words

end WordDiameter
