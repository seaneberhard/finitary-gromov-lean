/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioPeak
public import PowerGap.Clip

/-! An exact maximizer yields a set of at least half a translate, all with small energy. This compensates for the exceptional quadratic probes. -/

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
variable (F : Averaged W C δ) {θ : ℝ}

theorem bulk (h : Overlap S r P) (p : 0 ≤ t) (d : δ ≤ C)
    (lp : 0 < l) (room : l+2 ≤ 2*N) (u : F.Seen v t)
    (th : 0 < θ)
    (cost : 8*(2*(16*(t+1)*C)*((l+1:ℕ):ℝ)*(8*(t+1)*δ)) ≤ θ*a) :
    let O := F.toSource.orbit W.pos le_rfl;
    let Q := clipped (O.triangle P l) th;
    let b := center F.v (2*(t+1));
    ∃ U ⊆ Space P N, P.dom.card ≤ 2*U.card ∧
      ∀ g ∈ U, Q.energy (shift (W.act g).symm *ᵥ (v+b)) ≤ a := by
  let O := F.toSource.orbit W.pos le_rfl
  let b := center F.v (2*(t+1))
  let V := O.triangle P l
  obtain ⟨z,hz,s⟩ := F.peak_score p d room u
  let y := shift (W.act z).symm *ᵥ (v+b)
  let e (x : G) := V.avg (fun w => (y ⬝ᵥ O.U x *ᵥ w)^2)
  have upper : 8 * P.avg e ≤ θ*a :=
    (mul_le_mul_of_nonneg_left (shifted_avg O lp (by omega : l+1 ≤ 2*N) y s)
      (by norm_num : (0:ℝ) ≤ 8)).trans cost
  obtain ⟨U,sub,size,small⟩ := h.typical (f := e) (fun _ _ => V.ge fun _ _ => sq_nonneg _)
  let T := U.image (fun x => z*x)
  have sz : T.card = U.card := card_image_of_injective _ (fun _ _ eq => mul_left_cancel eq)
  refine ⟨T,?_,by omega,?_⟩
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact place (W := W) (O.pad hz (by omega)) x (sub hx)
  intro g hg
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  apply le_of_mul_le_mul_left _ th
  refine (clipped_energy V th _).trans ((le_of_eq ?_).trans ((small x hx).trans upper))
  exact (product_test O (w := v+b) hz (sub hx) (by omega : l+1 ≤ 2*N)).symm

end Averaged

end BGT.Gap.Power.Ratio
