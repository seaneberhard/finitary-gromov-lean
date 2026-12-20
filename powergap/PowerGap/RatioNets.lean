/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioCoordinates
public import PowerGap.RatioCell

/-! Displacement and rotation nets with different roles. Only the displacement net contributes to the logarithmic cost of the radius increase. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open BGT.Walks BGT.Spectral Matrix
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {r N l m n k L w B : ℕ} {S : Finset G} {P : Law G} {W : Window P ι N}
  {A C δ t D ε : ℝ} {x y : G} {f g v : ι → ℝ}

open BGT.Gap.Power.Test
variable {T : Finset G} {a M t₀ : ℝ}

variable {d j q z J e : ℕ}
open Wave
set_option exponentiation.threshold 25000000

namespace Frame
variable (V : Frame W L d C δ)

theorem diff_est {U : Finset G} (sub : U ⊆ P.dom)
    (small : ∀ x ∈ U, ∀ y ∈ U, ‖V.coord x-V.coord y‖ ≤ t)
    (g : G) (hg : g ∈ U⁻¹*U) :
    len (V.O.b g) ≤ t+2*((L:ℝ)^24)⁻¹ := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hg
  obtain ⟨x,hx,rfl⟩ := Finset.mem_inv.mp ha
  exact V.coord_close (sub hx) (sub hb) (small _ hx _ hb)

theorem wide (p : 0 < t) (fits : 4*C+t ≤ 2^n*t) :
    ∃ X : Finset G, Alphabet X ∧ X ⊆ P.dom^2 ∧ P.dom.card ≤ 2^(n*d)*X.card ∧
      ∀ x ∈ X, len (V.O.b x) ≤ t+2*((L:ℝ)^24)⁻¹ := by
  obtain ⟨U,sub,ne,h,small⟩ := cell P.dom ⟨1,W.unit⟩ V.coord p fits V.dim V.coord_bound
  obtain ⟨s,inc,amt⟩ := differences V.alpha sub ne
  exact ⟨U⁻¹*U,s,inc,h.trans (Nat.mul_le_mul_left _ amt),V.diff_est sub small⟩

theorem fine (p : 0 < t) (fits : 4*C+t ≤ 2^n*t) (enough : 4+t ≤ 2^n*t) :
    ∃ X : Finset G, Alphabet X ∧ X ⊆ P.dom^2 ∧
      P.dom.card ≤ 2^(n*d+n*d^2)*X.card ∧
      (∀ x ∈ X, len (V.O.b x) ≤ t+2*((L:ℝ)^24)⁻¹) ∧
      ∀ x ∈ X, V.Z.Near x (t+2*((L:ℝ)^1600)⁻¹) := by
  obtain ⟨U,sub,ne,h,small⟩ := cell P.dom ⟨1,W.unit⟩ V.coord p fits V.dim V.coord_bound
  have dim : Module.finrank ℝ (V.Z.space →L[ℝ] V.Z.space) ≤ d^2 := by
    rw [end_dim]
    exact Nat.pow_le_pow_left V.dim _
  obtain ⟨F,sub',ne',h',tiny⟩ := cell U ne V.Z.compress p
    (by rwa [mul_one] : 4*1+t ≤ 2^n*t) dim (fun _ _ => V.Z.compress_norm _)
  obtain ⟨s,inc,amt⟩ := differences V.alpha (sub'.trans sub) ne'
  refine ⟨F⁻¹*F,s,inc,?_,V.diff_est (sub'.trans sub)
    (fun _ hx _ hy => small _ (sub' hx) _ (sub' hy)),?_⟩
  · rw [pow_add,mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ (h'.trans (Nat.mul_le_mul_left _ amt)))
  intro g hg
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hg
  obtain ⟨x,hx,rfl⟩ := Finset.mem_inv.mp ha
  exact V.angle_close (sub (sub' hx)) (sub (sub' hb)) (tiny _ hx _ hb)

end Frame

end BGT.Gap.Power.Ratio
