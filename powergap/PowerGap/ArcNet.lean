/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ArcWords
public import PowerGap.ArcPrecision
public import PowerGap.ArcRefine
public import PowerGap.RayMiddle

/-! Round at the small scale on every translate of a good column. On the whole space only a coarse estimate is needed. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {i h e d j N L : ℕ} {big : 6000001 ≤ t}

variable {a₀ b₀ c₀ : Finset (Rot E)}
variable [Finite I] [DecidableEq (Rot E)]

def ArcRound (D : Finset (Rot E)) (t L : ℕ) (P : Submodule ℝ E) (X Y : Rot E) :=
  separation X Y ≤ invPower t 200 ∧
    ∀ V ∈ D^(3*L), ‖(op X - op Y)*op V*Pᗮ.starProjection‖ ≤ invPower t 1511199

def ArcNet (D : Finset (Rot E)) (t L : ℕ) (P : Submodule ℝ E) (c₀ : Finset (Rot E)) :=
  ∀ X ∈ D^(32*L), ∃ Y ∈ c₀, ArcRound D t L P X Y

theorem Design.arc_net (p : Ready big i h S R J K) (a : Design law Q q t i h S R J K)
    (g : ArcScale t e (finrank ℝ E)) (room : j ≤ n)
    (b : Early ((relatives S R)^gapSpan t q n) J (arcThreshold t e) θ)
    (m : Mesh J ((relatives S R)^(32*orbitLength t q j)) b₀) :
    ∃ c₀, ArcNet (relatives S R) t (orbitLength t q j) (forbidden J K Q) c₀ ∧
      c₀.card ≤ 2^((t^50+3)*2)*b₀.card := by
  let := Ready.nontrivial p
  have lo := g.lo
  have u := g.control big p.units (Ready.arc_access p q room) b (j := 200) (by clear * - lo; rw [Rotations.splitAt_eq]; omega)
  have one := Ready.has_one p
  have sym := relatives_inv S R
  obtain ⟨c,hc,z,h⟩ := m.refine u (fun _ x _ y => arc_diff big one sym le_rfl x y)
  refine ⟨c,fun X hx => ?_,z⟩
  obtain ⟨Y,hy,w⟩ := h X hx
  refine ⟨Y,hy,by rw [separation_symm];exact u.near w,fun V hv => ?_⟩
  have f := arc_precision big p.dim
  refine u.uniform big a.moments rfl (ray_capacity p a) f.1 w ?_
    (invPower_pos big _).le f.2
  intro i hi
  have l := mul_mem_mul hv (atom_word p a hi)
  rw [← pow_add] at l
  refine arc_twist big one sym (hc hy) hx l le_rfl ?_
  have t₀ : q+1 ≤ orbitLength t q j := by simpa using orbit_poly big q j 0 (by decide)
  have d : 5 ≤ t^3000002 := le_trans (by omega : 5 ≤ t) (Nat.le_self_pow (by decide) _)
  exact le_trans (by omega : _ ≤ orbitLength t q j * 5) (Nat.mul_le_mul_left _ d)

end Sketch
end BGT.Gap.Power.Rotations
