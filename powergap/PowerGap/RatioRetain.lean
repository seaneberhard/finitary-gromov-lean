/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioResidual

/-! The average residual estimate for the spectral cut. The commutator size is charged to the thickening radius, not the support cardinality. -/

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

variable {d j q : ℕ} {η : ℝ}
variable (O : Orbit P ι N A δ)
variable {h : ℕ}

theorem average_cut (lp : 0 < l) (hl : l ≤ N) (rp : 0 < r) (hd : 2 ≤ d)
    (hp : 0 < h) (hh : h ≤ l) (ep : 0 ≤ ε)
    (tr : (clipped (O.triangle P l) (by positivity : 0 < (r:ℝ)⁻¹)).A.trace ≤ (d:ℝ))
    (tol : ∀ s ∈ P.dom, O.triangleErr P l s ≤ ((2*(r:ℝ)^3)⁻¹)^2 * ε^2)
    (cost : 2*(l:ℝ)^2 * (2*(r:ℝ)⁻¹*d) + h*(2*(h:ℝ)) ≤ h*(l*a))
    (cut : 2*a ≤ 1) :
    ∃ Z : Slice O d ε, Z.Q.rank ≤ d ∧
      P.avg (fun s => len ((1-Z.Q) *ᵥ O.b s)^2) ≤ a := by
  let V := O.triangle P l
  let H := V.cov_hermitian
  have m : BGT.Spectral.mass V.cov ≤ 1 := O.triangle_mass P.dominated_self lp
  have b : ∑ i, H.eigenvalues i ^ 2 ≤ ((1:ℕ):ℝ) := by rw [spectral_mass,Nat.cast_one]; exact m
  obtain ⟨t,lo,hi,sep⟩ := gap _ 1 r (by decide) rp b
  rw [Nat.cast_one,mul_one] at hi
  simp only [Nat.cast_one,mul_one] at sep
  have p : 0 < (r:ℝ)⁻¹ := by positivity
  have dp : 0 < (2*(r:ℝ)^3)⁻¹ := by positivity
  let Q := projection H t
  have rk : Q.rank ≤ d := clipped_rank V p lo tr
  have small : V.avg (fun v => len ((1-Q) *ᵥ v)^2) ≤ 2*(r:ℝ)⁻¹*d :=
    (clipped_residual V p ((le_add_of_nonneg_right dp.le).trans hi)).trans
      (mul_le_mul_of_nonneg_left tr (by positivity))
  let f := fun s => len ((1-Q) *ᵥ O.b s)^2
  have res : P.avg f ≤ a := by
    have x := (letter_tail O (by omega : l ≤ 2*N) hh t).trans
      ((add_le_add_left (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 2*(l:ℝ)^2))
        (h*(2*(h:ℝ)))).trans cost)
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left x (by positivity)) (by positivity)
  obtain ⟨id,st⟩ : Q*Q=Q ∧ star Q=Q := projection_laws _ _
  have total (s) (hs : s ∈ P.dom) : BGT.Spectral.mass (O.U s*Q - Q*O.U s) ≤ ε^2 :=
    le_of_mul_le_mul_left ((cut_comm H dp.le sep (O.U s)).trans (tol s hs)) (by positivity)
  obtain ⟨B,fac,_⟩ := projection_factor H p lo
  refine ⟨⟨Q,id,st,rk.trans (Nat.le_self_pow (by decide) d),?_,ep,
    fun s hs => op_of_mass (total s hs),slice_energy O id st hd res cut⟩,rk,res⟩
  · intro v
    unfold Q
    rw [fac,← mulVec_mulVec]
    exact O.valid_triangle P.dominated_self hl _

set_option exponentiation.threshold 25000000

theorem ratio_comm (u : Overlap S r P) (ctrl : (r:ℝ)^2*32 ≤ L) (big : 4 ≤ L)
    (room : 2*L^512 ≤ N) (s : G) (hs : s ∈ P.dom) :
    O.triangleErr P (2*L^512) s ≤
      ((2*((L^18:ℕ):ℝ)^3)⁻¹)^2 * (((L:ℝ)^200)⁻¹)^2 := by
  let l := 2*L^512
  let f := O.triangleErr P l
  have lp : 0 < L := by omega
  have ll : 0 < l := by unfold l; positivity
  have b : (l:ℝ)*P.avg f ≤ 2 := O.triangle_comm P.dominated_self ll (by unfold l; omega)
  have a := u.motion (O.both _ (O.triangle P l).cov_hermitian
    (O.valid_triangle P.dominated_self room)) hs
  simp_rw [O.both_sq] at a
  have ge : 0 ≤ P.avg f := P.ge fun x _ => O.triangleErr_nn _ _ x
  have cap : f s ≤ (L:ℝ)*(2/(l:ℝ)) :=
    a.trans (mul_le_mul ctrl ((le_div_iff₀ (by positivity : 0 < (l:ℝ))).mpr
      (by rwa [mul_comm])) ge (Nat.cast_nonneg _))
  refine cap.trans ?_
  unfold l
  push_cast
  exact comm_cost (by exact_mod_cast big)

end BGT.Gap.Power.Ratio
