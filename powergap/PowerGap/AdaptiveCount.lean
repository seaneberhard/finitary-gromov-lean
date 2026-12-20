/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SuccessiveTests

/-! The last step is an injection into the surviving centers of the original fine net. A common translation preserves all separation, even when the word was selected adaptively. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
set_option exponentiation.threshold 25000000
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {q t j m k n : ℕ} {big : 6000001 ≤ t} {L : F →ₗᵢ[ℝ] E}
  {D a b c d e : Finset (Rot E)} {U V W H Y Z : Rot E} {x y : F} {r η ε : ℝ}

variable [DecidableEq (Rot E)] {a' d' : Finset (Rot E)} {v : Fin m → F}

theorem PartOrbit.run [Nontrivial E] (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300000)
    (h : PartOrbit L D t q j a c) (one : 1 ∈ D) (tests : TestChoice t D L)
    (l : m ≤ testCount t) :
    ∃ b d H, ∃ v : Fin m → F, Surviving t j D L a c b d H v := by
  induction m with
  | zero =>
    refine ⟨a,c,1,Fin.elim0,fun i => Fin.elim0 i,Subset.rfl,h.nonempty one,
      by simpa using h.cost,by simp,fun _ _ _ hz _ _ _ => hz⟩
  | succ m ih =>
    obtain ⟨b,d,H,v,p⟩ := ih (by omega)
    obtain ⟨x,r,U,u,e,⟨b',sub,y,w⟩,d',a',z⟩ := tests m l v p.unit b p.ne
      (fun V hv => h.trace V (p.words hv)) d H
    exact ⟨_,_,_,_,p.advance big dim l r u e sub y w a' z⟩

theorem PartOrbit.covers_product (big : 6000001 ≤ t) (h : PartOrbit L D t q j a c)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (p : Surviving t j D L a c b d H v)
    (l : m ≤ testCount t) :
    ∃ f : Rot E → Rot E, ∀ V ∈ b, f V ∈ d ∧ separation (V*H⁻¹) (f V) ≤ resolution t (j+1) := by
  obtain ⟨f,g⟩ := h.net.assign
  have z : Respects t L v 1 := by
    intro i
    change ‖L (v i)-L (v i)‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg (by positivity) (test_error_pos big).le
  refine ⟨fun V => f (V*H⁻¹),?_⟩
  intro V hv
  have k : m*testLength t ≤ orbitLength t q j :=
    (Nat.mul_le_mul_right _ l).trans (tests_length big q j)
  have a : V*H⁻¹ ∈ D^(8*orbitLength t q j + m*testLength t) := by
    rw [pow_add]
    exact mul_mem_mul (h.words (p.words hv)) (word_inv sym p.length)
  obtain ⟨b',e⟩ := g _ (pow_subset_pow_right one (by omega) a)
  exact ⟨p.holds V hv _ b' 1 z (by rw [mul_one]; exact e),e⟩

theorem PartOrbit.lower (big : 6000001 ≤ t) (h : PartOrbit L D t q j a c)
    (one : 1 ∈ D) (sym : D⁻¹ = D) (p : Surviving t j D L a c b d H v)
    (l : m ≤ testCount t) : b.card ≤ d.card := by
  obtain ⟨f,g⟩ := h.covers_product big one sym p l
  refine card_le_card_of_injOn f (fun V hv => (g V hv).1) ?_
  intro U hu V hv e
  by_contra ne
  have x := h.apart U (p.words hu) V (p.words hv) ne
  have w := (g U hu).2
  rw [e] at w
  have y := (g V hv).2
  rw [separation_symm] at y
  rw [← separation_right H⁻¹] at x
  exact x.not_ge ((separation_tri _ _ _).trans
    ((add_le_add w y).trans ((two_mul _).symm.le.trans (last_room big j))))

theorem PartOrbit.no_tests [Nontrivial E] (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^300000)
    (h : PartOrbit L D t q j a c) (one : 1 ∈ D) (sym : D⁻¹ = D) :
    ¬ TestChoice t D L := by
  intro tests
  obtain ⟨b,d,H,v,p⟩ := h.run big dim one tests le_rfl
  have low := h.lower big one sym p le_rfl
  exact (Nat.mul_lt_mul_of_pos_right (tests_gain big) (card_pos.mpr p.ne)).not_ge
    ((Nat.mul_le_mul_left _ low).trans p.cost)

end Sketch
end BGT.Gap.Power.Rotations
