/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioShift

/-! Bounds on all short score increments and the mean drift at a maximum correlate a single linear test with a large family of quadratic tests. -/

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

open Wave
namespace Averaged
variable (F : Averaged W C δ)

theorem peak_score (p : 0 ≤ t) (d : δ ≤ C)
    (room : l+2 ≤ 2*N) (u : F.Seen v t) :
    let O := F.toSource.orbit W.pos le_rfl;
    let b := center F.v (2*(t+1));
    ∃ z ∈ P.dom^(2*N), Score P (fun x => -(shift (W.act z).symm *ᵥ (v+b) ⬝ᵥ O.b x))
      (l+1) (8*(t+1)*δ) (16*(t+1)*C) := by
  let O := F.toSource.orbit W.pos le_rfl
  let b := center F.v (2*(t+1))
  have lp : 0 < 2*(t+1) := by linarith
  have size : len b ≤ 6*(t+1) := (center_len _ lp).trans_eq (by ring)
  obtain ⟨z,hz,m⟩ := peak F.toSource v lp u.value
  have dp := O.dp
  have cp := O.ap
  refine ⟨z,hz,?_⟩
  change Score P (fun y => -(shift (O.act z).symm *ᵥ (v+b) ⬝ᵥ O.b y)) _ _ _
  refine ⟨by simp [O.zero],W.unit,
    by positivity,by positivity,fun x hx => m x (O.pad hx (by omega)),?_,?_⟩
  · intro x hx
    have e (s : G) (hs : s ∈ P.dom) := shifted_increment O (v+b) hz (O.pad hx (by omega)) hs
    have a : P.avg (fun s => -((v+b) ⬝ᵥ O.U (z*x) *ᵥ O.b s)) =
        -((v+b) ⬝ᵥ O.U (z*x) *ᵥ P.meanVec O.b) := by
      rw [← P.mean_mulVec,P.dot_mean]
      simpa only [neg_one_mul] using P.mul (-1) (fun s => (v+b) ⬝ᵥ O.U (z*x) *ᵥ O.b s)
    rw [P.congr e,a,add_dotProduct]
    have q : |v ⬝ᵥ O.U (z*x) *ᵥ P.meanVec O.b| ≤ (t+1)*δ :=
      u.drift _ (mem_power_le W.unit hz hx (by omega))
    have j := (dot_le b (O.U (z*x) *ᵥ P.meanVec O.b)).trans
      (mul_le_mul size ((O.isometry _ _).le.trans O.drift) (len_nn _) (by positivity))
    linarith only [(abs_le.mp q).1,(abs_le.mp j).1,mul_nonneg (by linarith : 0 ≤ t+1) dp]
  intro x hx y hy
  rw [shifted_increment O (v+b) hz (O.pad hx (by omega)) hy,abs_neg,add_dotProduct]
  have a : z*x ∈ P.dom^(2*N+(l+1)) := mem_power_le W.unit hz hx le_rfl
  have c : z*x*y ∈ P.dom^(4*N) :=
    mem_power_le W.unit a (in_power W.unit hy (le_refl 1)) (by omega)
  have q : |v ⬝ᵥ O.U (z*x) *ᵥ O.b y| ≤ (t+1)*(3*(C+2*δ)) :=
    u.short _ (O.pad a (by omega)) y hy c
  have j := (dot_le b (O.U (z*x) *ᵥ O.b y)).trans
    (mul_le_mul size ((O.isometry _ _).le.trans (O.short y hy)) (len_nn _) (by positivity))
  refine (abs_add_le _ _).trans ((add_le_add q j).trans ?_)
  nlinarith only [d,p,cp,mul_le_mul_of_nonneg_left d p,mul_nonneg p cp]

end Averaged

end BGT.Gap.Power.Ratio
