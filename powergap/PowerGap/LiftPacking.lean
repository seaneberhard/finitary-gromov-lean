/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DoublingShell

/-! Amplifying a packing of letters to a packing of short words at a prescribed coarser scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}

structure Feasible (law : Law E) (q m : ℕ) (ρ ε : ℝ) : Prop where
  length : ∃ (r : ℝ) (n : ℕ), Mixes law r ∧ ρ^2 ≤ r ∧ 0 < n ∧
    1000000*(n:ℝ)*r ≤ 1 ∧ 1000000*(n:ℝ)*r^2 ≤ ρ^2 ∧ 1000000*ε^2 ≤ n*ρ^2 ∧ n*(4*q+1) ≤ m

structure FeasibleOn (law : Law E) (D : Finset (Rot E)) (q m : ℕ) (ρ ε : ℝ) : Prop where
  length : ∃ (r : ℝ) (n : ℕ), (∀ X ∈ D, ‖vector X‖^2 ≤ 4*ρ^2 → StepMix law r X) ∧
    ρ^2 ≤ r ∧ 0 < n ∧
    1000000*(n:ℝ)*r ≤ 1 ∧ 1000000*(n:ℝ)*r^2 ≤ ρ^2 ∧ 1000000*ε^2 ≤ n*ρ^2 ∧ n*(4*q+1) ≤ m

omit [DecidableEq (Rot E)] in
theorem Feasible.expand (u : Feasible law q m ρ ε) (D : Finset (Rot E)) :
    FeasibleOn law D q m ρ ε := by
  obtain ⟨r,n,mix,fine,h,a,b,c,e⟩ := u.length
  exact ⟨r,n,fun _ _ z => mix.step (z.trans (mul_le_mul_of_nonneg_left fine (by norm_num))),
    fine,h,a,b,c,e⟩

theorem multiplicity_mono {b : ℕ} (h : b ≤ N) : multiplicity b ≤ multiplicity N := by
  unfold multiplicity
  have a (j : ℕ) : 3*(100000000*b)^j ≤ 3*(100000000*N)^j := by gcongr
  exact a 16000001

theorem shell_count (hr : 0 < ρ) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (diff : relatives S R ⊆ D) (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (ready : FeasibleOn law (relatives S R) q m ρ ε) (net : Net (D^m) ε c)
    (sub : s ⊆ S) {x : I} (hx : x ∈ S) (sep : Separated R s ρ)
    (close : ∀ i ∈ s, separation (R i) (R x) ≤ 2*ρ) :
    s.card ≤ multiplicity c.card := by
  obtain ⟨r,n,mix,fine,h,a,slack,b,l⟩ := ready.length
  let f := fun i => (R x)⁻¹ * R i
  have u : ∀ i ∈ s, f i ∈ D := fun i hi =>
    diff (mem_image.mpr ⟨(x,i),mem_product.mpr ⟨hx,sub hi⟩,rfl⟩)
  refine (inside_shell hr one sym short
    (fun i hi => mix (f i) (mem_image.mpr ⟨(x,i),mem_product.mpr ⟨hx,sub hi⟩,rfl⟩))
    fine h a slack b l net u ?_ ?_).le
  · intro i hi
    have e := separation_left (R x)⁻¹ (R i) (R x)
    rw [inv_mul_cancel] at e
    exact e.trans_le (close _ hi)
  intro i hi k hk w
  exact (sep _ hi _ hk w).trans_eq (separation_left _ _ _).symm

theorem amplify_on (ep : 0 < ε) (dp : 0 < δ) (last : ε ≤ 2^j*δ)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (le : 1 ≤ m) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (ready : ∀ ρ, δ ≤ ρ → ρ < ε → FeasibleOn law (relatives S R) q m ρ ε)
    (sub : s ⊆ S) (sep : Separated R s δ) (many : N*multiplicity N^j < s.card) :
    ∃ b ⊆ D^m, Apart b ε ∧ N < b.card := by
  by_contra! top
  obtain ⟨c,net⟩ := rot_net (D^m) ep.le
  apply many.not_ge
  refine ladder dp le_rfl last sep sub one le diff top ?_
  intro u du ue a sa x hx far near
  exact (shell_count (dp.trans_le du) one sym diff short (ready u du ue) net sa hx far near).trans
    (multiplicity_mono (top c net.subset net.apart))

theorem amplify (ep : 0 < ε) (dp : 0 < δ) (last : ε ≤ 2^j*δ)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (le : 1 ≤ m) (diff : relatives S R ⊆ D)
    (short : ∀ u ∈ law.atoms, u.2 ∈ D^(2*q))
    (ready : ∀ ρ, δ ≤ ρ → ρ < ε → Feasible law q m ρ ε)
    (sub : s ⊆ S) (sep : Separated R s δ) (many : N*multiplicity N^j < s.card) :
    ∃ b ⊆ D^m, Apart b ε ∧ N < b.card := by
  exact amplify_on ep dp last one sym le diff short (fun _ u v => (ready _ u v).expand _) sub sep many

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
