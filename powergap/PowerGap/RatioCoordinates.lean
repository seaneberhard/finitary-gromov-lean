/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioFrame

/-! Coordinates for the two nets. Relative density only pays for displacement coordinates. The rotation coordinates are used to retain a normal subgroup through every level. -/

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

open Module

theorem dim : finrank ℝ V.Z.space ≤ d := V.Z.dim_space.le.trans V.rank

def coord (x : G) : V.Z.space :=
  Classical.choose (V.Z.out_onto _ (V.Z.fixed_c x))

theorem coord_eq (x : G) : V.Z.out (V.coord x) = V.Z.c x :=
  Classical.choose_spec (V.Z.out_onto _ (V.Z.fixed_c x))

theorem coord_bound (x : G) (hx : x ∈ P.dom) : ‖V.coord x‖ ≤ C := by
  rw [← V.Z.out_len,V.coord_eq]
  exact (V.Z.shrink _).trans (V.short x hx)

theorem coord_close (hx : x ∈ P.dom) (hy : y ∈ P.dom)
    (close : ‖V.coord x-V.coord y‖ ≤ t) :
    len (V.O.b (x⁻¹*y)) ≤ t+2*((L:ℝ)^24)⁻¹ := by
  have b {g : G} (hg : g ∈ P.dom) : len (V.O.b g - V.Z.c g) ≤ ((L:ℝ)^24)⁻¹ := by
    have r := V.keep g hg
    rw [sub_mulVec,one_mulVec] at r
    exact r
  have c : len (V.Z.c x-V.Z.c y) ≤ t := by
    rw [← V.Z.out_len] at close
    change len (V.Z.out (V.coord x)-V.Z.out (V.coord y)) ≤ t at close
    rwa [V.coord_eq,V.coord_eq] at close
  have hxy : x⁻¹*y ∈ P.dom^(4*N) := mem_power_le W.unit
    (W.letter (W.inv _ hx) (le_refl 1)) (W.letter hy (le_refl 1)) (by have := W.pos; omega)
  rw [← V.O.isometry x (V.O.b _),← V.O.diff (V.O.base hx) hxy,mul_inv_cancel_left,len_comm]
  refine (len_chain _ (V.Z.c x) _).trans ((add_le_add (b hx)
    (len_chain _ (V.Z.c y) _)).trans ?_)
  rw [len_comm (V.Z.c y)]
  linarith only [b hy,c]

theorem angle_close (hx : x ∈ P.dom) (hy : y ∈ P.dom)
    (close : ‖V.Z.compress x - V.Z.compress y‖ ≤ t) :
    V.Z.Near (x⁻¹*y) (t+2*((L:ℝ)^1600)⁻¹) := by
  have a {s} (hs : s ∈ P.dom) (v : V.Z.space) :
      len (V.O.U s *ᵥ V.Z.out v - V.Z.out (V.Z.compress s v)) ≤ ((L:ℝ)^1600)⁻¹*‖v‖ := by
    rw [V.Z.out_compress]
    simpa only [Nat.cast_one,one_mul,V.Z.out_len] using
      V.Z.leak W.pos (W.letter hs (le_refl 1)) (V.Z.out_fixed v)
  apply V.Z.near_pair (W.letter hx W.pos) (W.letter hy W.pos)
  intro v hv
  obtain ⟨w,rfl⟩ := V.Z.out_onto v hv
  have c := (V.Z.compress x-V.Z.compress y).le_of_opNorm_le close w
  rw [← V.Z.out_len] at c
  change len (V.Z.out (V.Z.compress x w) - V.Z.out (V.Z.compress y w)) ≤ _ at c
  apply (len_chain _ (V.Z.out (V.Z.compress x w)) _).trans
  apply (add_le_add (a hx w) (len_chain _ (V.Z.out (V.Z.compress y w)) _)).trans
  rw [len_comm (V.Z.out (V.Z.compress y w)),V.Z.out_len w]
  linarith only [c,a hy w]

end Frame

end BGT.Gap.Power.Ratio
