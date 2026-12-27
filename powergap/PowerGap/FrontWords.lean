/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReduction

/-! Relative words on tuples, before applying a model. Word length includes identity factors. -/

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

variable {H K : Type} [Group H] [Group K] {f : I → H} {C : Finset I} {x : H}

def Written (s : Finset I) (f : I → H) : ℕ → H → Prop
  | 0,X => X = 1
  | n+1,X => ∃ i ∈ s, ∃ j ∈ s, ∃ Y, Written s f n Y ∧ X = ((f i)⁻¹*f j)*Y

theorem Written.sub (w : Written C f l x) (u : C ⊆ s) : Written s f l x := by
  induction l generalizing x with
  | zero => exact w
  | succ l ih =>
    obtain ⟨i,a,j,b,y,z,e⟩ := w
    exact ⟨i,u a,j,u b,y,ih z,e⟩

theorem Written.push (w : Written s f l x) (g : H → K)
    (one : g 1 = 1) (mul : ∀ a b c, g ((a⁻¹*b)*c) = ((g a)⁻¹*g b)*g c) :
    Written s (fun i => g (f i)) l (g x) := by
  induction l generalizing x with
  | zero =>
    change x=1 at w
    change g x=1
    rwa [w]
  | succ l ih =>
    obtain ⟨i,a,j,b,y,z,rfl⟩ := w
    exact ⟨i,a,j,b,g y,ih z,mul _ _ _⟩

namespace Model

theorem represent (m : Model E) [DecidableEq (Rot E)] (f : I → m.Letters)
    (a : X ∈ (relatives s (fun i => m.act (f i)))^l) :
    ∃ Y, Written s f l Y ∧ m.act Y = X := by
  induction l generalizing X with
  | zero =>
    rw [pow_zero,Finset.mem_one] at a
    exact ⟨1,rfl,(map_one m.act).trans a.symm⟩
  | succ l ih =>
    rw [pow_succ'] at a
    obtain ⟨Y,h,Z,k,rfl⟩ := Finset.mem_mul.mp a
    obtain ⟨i,x,j,y,rfl⟩ := unpack h
    obtain ⟨V,w,rfl⟩ := ih k
    exact ⟨((f i)⁻¹*f j)*V,⟨i,x,j,y,V,w,rfl⟩,by rw [map_mul,map_mul,map_inv]⟩

end Model

end Front
end BGT.Gap.Power.Rotations
