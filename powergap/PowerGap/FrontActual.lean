/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCrowded

/-! Realizing model words by products of relatives of the actual letters, keeping their order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable [DecidableEq (Rot E)] {D : I → Rot E}

theorem Approx.word (h : Approx s B D Z δ) (w : Written s D l X) :
    ∃ U ∈ (relatives s B)^l, ud X U ≤ (l:ℝ)*(2*δ) := by
  induction l generalizing X with
  | zero =>
    change X = 1 at w
    refine ⟨1,by rw [pow_zero]; exact Finset.mem_one.mpr rfl,?_⟩
    rw [w,Nat.cast_zero,zero_mul]
    simp only [ud,sub_self,norm_zero,le_refl]
  | succ l ih =>
    obtain ⟨i,hi,j,hj,Y,y,rfl⟩ := w
    obtain ⟨V,v,e⟩ := ih y
    refine ⟨((B i)⁻¹ * B j)*V,?_,?_⟩
    · rw [pow_succ']
      exact mul_mem_mul (rel_pair hi hj) v
    have d : ud ((B i)⁻¹ * B j) ((D i)⁻¹ * D j) ≤ 2*δ := by
      have c : (Z * D i)⁻¹ * (Z * D j) = (D i)⁻¹ * D j := by
        rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
      rw [← c,two_mul]
      refine (ud.tri _ ((Z*D i)⁻¹*B j) _).trans ?_
      rw [ud.right,ud.inv,ud.left]
      exact add_le_add (h _ hi) (h _ hj)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    refine (ud.tri _ (((B i)⁻¹ * B j)*Y) _).trans ?_
    rw [ud.right,ud.left,ud.symm ((D i)⁻¹*D j)]
    exact add_le_add d e

omit [DecidableEq (Rot E)] in
theorem Model.act_written (m : Model E) {f : I → m.Letters} {Y : m.Letters}
    (a : Written s f l Y) :
    Written s (fun i => m.act (f i)) l (m.act Y) := by
  exact a.push m.act (map_one _) (by intros; rw [map_mul,map_mul,map_inv])


end Front
end BGT.Gap.Power.Rotations
