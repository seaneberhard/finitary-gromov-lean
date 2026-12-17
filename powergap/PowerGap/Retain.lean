/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Tail
public import GrowthGap.TriangleBalance

/-! A projected approximate action that retains the original displacement
of every generator. Compare the projection construction in GrowthGap.TriangleCut. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Test
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {N h l d r : ℕ} {A δ t C a ε η : ℝ}

variable (O : Orbit P ι N A δ)

theorem slice_energy {Q : Matrix ι ι ℝ} (id : Q*Q=Q) (st : star Q=Q)
    (hd : 2 ≤ d) (res : P.avg (fun s => len ((1-Q) *ᵥ O.b s)^2) ≤ a)
    (cut : 2*a ≤ 1) :
    1 ≤ (d:ℝ)^2 * P.avg (fun s => len (Q *ᵥ O.b s)^2) := by
  have e := (P.add (fun s => len (Q *ᵥ O.b s)^2) (fun s => len ((1-Q) *ᵥ O.b s)^2)).symm
  simp_rw [len_one_sub id st,O.energy] at e
  have y : 1/2 ≤ P.avg (fun s => len (Q *ᵥ O.b s)^2) := by linarith only [e,res,cut]
  have b : 2 ≤ (d:ℝ)^2 := by
    have q : (2:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [q]
  exact (show (1:ℝ) ≤ 2*(1/2) by norm_num).trans (mul_le_mul b y (by norm_num) (by positivity))

theorem retain (lp : 0 < l) (hl : l ≤ N) (rp : 0 < r) (hd : 2 ≤ d)
    (hp : 0 < h) (hh : h ≤ l) (ep : 0 ≤ ε) (yp : 0 ≤ η)
    (tr : (clipped (O.triangle P l) (by positivity : 0 < (r:ℝ)⁻¹)).A.trace ≤ (d:ℝ))
    (tol : ∀ s ∈ P.dom, O.triangleErr P l s ≤ ((2*(r:ℝ)^3)⁻¹)^2 * ε^2)
    (cost : 2*(l:ℝ)^2 * (2*(r:ℝ)⁻¹*d) + h*(2*(h:ℝ)) ≤ h*(l*a))
    (cut : 2*a ≤ 1) (ctrl : P.Controls C) (cp : 0 ≤ C) (letter : C*a ≤ η^2) :
    ∃ Z : Slice O d ε, Z.Q.rank ≤ d ∧
      ∀ s ∈ P.dom, len ((1-Z.Q) *ᵥ O.b s) ≤ η := by
  let V := O.triangle P l
  let H := V.cov_hermitian
  have m : mass V.cov ≤ 1 := O.triangle_mass P.dominated_self lp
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
  have total (s) (hs : s ∈ P.dom) : mass (O.U s*Q - Q*O.U s) ≤ ε^2 :=
    le_of_mul_le_mul_left ((cut_comm H dp.le sep (O.U s)).trans (tol s hs)) (by positivity)
  obtain ⟨B,fac,_⟩ := projection_factor H p lo
  refine ⟨⟨Q,id,st,rk.trans (Nat.le_self_pow (by decide) d),?_,ep,
    fun s hs => op_of_mass (total s hs),slice_energy O id st hd res cut⟩,rk,?_⟩
  · intro v
    unfold Q
    rw [fac,← mulVec_mulVec]
    exact O.valid_triangle P.dominated_self hl _
  intro s hs
  have bound : f s ≤ η^2 := (ctrl f (fun _ _ => sq_nonneg _) s hs).trans
    ((mul_le_mul_of_nonneg_left res cp).trans letter)
  exact le_of_sq_le_sq bound yp

end BGT.Gap.Power.Test
