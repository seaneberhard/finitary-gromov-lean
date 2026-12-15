import Vtlean.Finitary.TorsionFreeAbelianNormal
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # The actual integral lattice representation of abelian conjugation -/

namespace Vtlean.Finitary

open scoped IsMulCommutative
open Matrix

variable {G : Type*} [Group G]

/-- Reinterpreting abelian group automorphisms as integral linear
automorphisms preserves composition and is an actual group isomorphism. -/
def abelianAutIntLinearEquiv (A : Type*) [CommGroup A] :
    MulAut A ≃* (Additive A ≃ₗ[ℤ] Additive A) where
  toFun e := (MulEquiv.toAdditive e).toIntLinearEquiv
  invFun e := MulEquiv.toAdditive.symm e.toAddEquiv
  left_inv e := by ext; rfl
  right_inv e := by ext; rfl
  map_mul' e f := by ext; rfl

/-- Every finitely generated torsion-free abelian group has an actual
finite integral basis. -/
theorem exists_integral_basis (A : Type*) [CommGroup A] [Group.FG A]
    [IsMulTorsionFree A] : ∃ n : ℕ, Nonempty (Module.Basis (Fin n) ℤ (Additive A)) := by
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Additive A)
  exact ⟨n, ⟨b⟩⟩

/-- An infinite abelian group cannot have a zero-dimensional integral basis. -/
theorem integral_basis_rank_pos {A : Type*} [CommGroup A] [Infinite A] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (Additive A)) : 0 < n := by
  have : Infinite (Additive A) := Infinite.of_injective Additive.ofMul
    Additive.ofMul.injective
  have : Infinite (Fin n → ℤ) := Infinite.of_injective b.equivFun b.equivFun.injective
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst n
  exact not_finite (Fin 0 → ℤ)

/-- Passing through an injective homomorphism retains an infinite actual image. -/
theorem infinite_range_comp_of_injective {H K : Type*} [Group H] [Group K]
    (f : G →* H) (j : H →* K) (hj : Function.Injective j) [Infinite f.range] :
    Infinite (j.comp f).range := by
  let i : f.range → (j.comp f).range := fun x =>
    ⟨j x, by obtain ⟨g, hg⟩ := x.property; exact ⟨g, congrArg j hg⟩⟩
  exact Infinite.of_injective i (fun x y hxy =>
    Subtype.ext (hj (congrArg Subtype.val hxy)))

/-- The actual abelian conjugation homomorphism, expressed as integral
linear equivalences. -/
def abelianConjugationLinear (A : Subgroup G) [A.Normal] [IsMulCommutative A] :
    G →* (Additive A ≃ₗ[ℤ] Additive A) :=
  (abelianAutIntLinearEquiv A).toMonoidHom.comp MulAut.conjNormal

/-- Its underlying function is literal ambient conjugation. -/
theorem abelianConjugationLinear_apply (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (g : G) (a : A) :
    ((Additive.toMul (abelianConjugationLinear A g (Additive.ofMul a)) : A) : G) =
      g * a * g⁻¹ :=
  MulAut.conjNormal_apply g a

/-- A chosen integral basis gives the actual homomorphism into `GL(n, ℤ)`. -/
noncomputable def integralConjugation {n : ℕ} (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A)) :
    G →* Matrix.GeneralLinearGroup (Fin n) ℤ :=
  (Matrix.GeneralLinearGroup.toLin' b).symm.toMonoidHom.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Additive A)).symm.toMonoidHom.comp
      (abelianConjugationLinear A))

/-- Matrix multiplication on the basis coordinates is exactly the original
conjugation action, with no chosen substitute representation. -/
theorem integralConjugation_mulVec {n : ℕ} (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A)) (g : G)
    (x : Additive A) :
    (integralConjugation A b g).val *ᵥ b.equivFun x =
      b.equivFun (abelianConjugationLinear A g x) := by
  have h := (Matrix.GeneralLinearGroup.toLin' b).apply_symm_apply
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Additive A)).symm
      (abelianConjugationLinear A g))
  have hx : (Matrix.GeneralLinearGroup.toLin' b (integralConjugation A b g)).toLinearEquiv x =
      abelianConjugationLinear A g x := congrArg (fun e => e.toLinearEquiv x) h
  rw [Matrix.GeneralLinearGroup.toLin'_apply] at hx
  have hc := congrArg b.equivFun hx
  simpa only [Fintype.linearCombination_apply, ← Module.Basis.equivFun_symm_apply,
    LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply] using hc

/-- The integral representation has the same kernel as actual conjugation. -/
theorem integralConjugation_ker {n : ℕ} (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A)) :
    (integralConjugation A b).ker = (MulAut.conjNormal : G →* MulAut A).ker := by
  ext g
  simp [integralConjugation, abelianConjugationLinear, MonoidHom.mem_ker]

/-- Infinite actual conjugation image remains infinite in the integral matrix group. -/
theorem infinite_integralConjugation_range {n : ℕ} (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A))
    [Infinite (MulAut.conjNormal : G →* MulAut A).range] :
    Infinite (integralConjugation A b).range := by
  have : Infinite (abelianConjugationLinear A).range :=
    infinite_range_comp_of_injective MulAut.conjNormal
      (abelianAutIntLinearEquiv A).toMonoidHom (abelianAutIntLinearEquiv A).injective
  have : Infinite
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Additive A)).symm.toMonoidHom.comp
        (abelianConjugationLinear A)).range :=
    infinite_range_comp_of_injective (abelianConjugationLinear A) _
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Additive A)).symm.injective
  exact infinite_range_comp_of_injective _ _
    (Matrix.GeneralLinearGroup.toLin' b).symm.injective

/-- A torsion-free infinite abelian normal subgroup with infinite conjugation
image admits a positive-rank integral basis and an infinite actual matrix image. -/
theorem exists_infinite_integralConjugation (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] [Group.FG A] [IsMulTorsionFree A] [Infinite A]
    [Infinite (MulAut.conjNormal : G →* MulAut A).range] :
    ∃ (n : ℕ) (_ : 0 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
      Infinite (integralConjugation A b).range := by
  obtain ⟨n, ⟨b⟩⟩ := exists_integral_basis A
  exact ⟨n, integral_basis_rank_pos b, b, infinite_integralConjugation_range A b⟩

/-- In the selected just-non-VN quotient, the abelian action is a genuine
positive-rank integral lattice action with infinite image. -/
theorem IsJustNonVirtuallyNilpotent.exists_infinite_integral_abelian_normal
    (h : IsJustNonVirtuallyNilpotent G) (hpoly : IsPolycyclic G) :
    ∃ (A : Subgroup G) (_hA : A.Normal) (_hComm : IsMulCommutative A),
      Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧
      Group.IsVirtuallyNilpotent (G ⧸ A) ∧
      ∃ (n : ℕ) (_ : 0 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
        Infinite (integralConjugation A b).range := by
  obtain ⟨A, hA, hInfinite, hComm, hFG, hFree, hQuot, hAction⟩ :=
    h.exists_infinite_torsionFree_abelian_normal hpoly
  have := hA
  have := hInfinite
  have := hComm
  have := hFG
  have := hFree
  have := hAction
  exact ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, exists_infinite_integralConjugation A⟩

end Vtlean.Finitary
