/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Model

/-! From a bound on each discarded generator displacement to a bound on a
whole commutator. Exact composition is used on short displacements only. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks

variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [DecidableEq G]
  {P : Law G} {N n D : ℕ} {A δ ε η a : ℝ} {O : Orbit P ι N A δ}
  {x y : G}

namespace Displacement

variable (Z : Slice O D ε)

def loss (x : G) := len (O.b x - Z.Q *ᵥ O.b x)

theorem loss_step (hn : n ≤ N) (hx : x ∈ P.dom^n) {s : G} (hs : s ∈ P.dom) :
    loss Z (x*s) ≤ loss Z x + (loss Z s + n*ε*A) := by
  have p := O.pos
  have w := Z.word_comm hn hx (O.valid_b (in_power O.unit hs (by omega)))
  have e : O.U x *ᵥ O.b s - Z.Q *ᵥ O.U x *ᵥ O.b s =
      O.U x *ᵥ (O.b s - Z.Q *ᵥ O.b s) +
        (O.U x *ᵥ Z.Q *ᵥ O.b s - Z.Q *ᵥ O.U x *ᵥ O.b s) := by
    rw [mulVec_sub]; abel
  have ep := Z.ep
  unfold loss
  rw [O.add (O.pad hx (by omega)) (O.base hs),mulVec_add,add_sub_add_comm,e]
  apply (len_add _ _).trans
  refine add_le_add le_rfl ((len_add _ _).trans ?_)
  rw [O.isometry]
  exact add_le_add le_rfl (w.trans
    (mul_le_mul_of_nonneg_left (O.short _ hs) (by positivity)))

theorem loss_word (keep : ∀ s ∈ P.dom, len ((1-Z.Q) *ᵥ O.b s) ≤ η)
    (hn : n ≤ N) (hx : x ∈ P.dom^n) :
    loss Z x ≤ n*η + (n:ℝ)^2*ε*A := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hx
    simp [loss,hx,O.zero]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨y,hy,s,hs,rfl⟩ := mem_mul.mp hx
    have a : loss Z s ≤ η := by
      simpa only [loss,sub_mulVec,one_mulVec] using keep s hs
    refine (loss_step Z (by omega : n ≤ N) hy hs).trans ?_
    rw [Nat.cast_succ]
    have ep := Z.ep
    have ap := O.ap
    linarith only [ih (by omega) hy,a,
      show 0 ≤ ε*A by positivity,show 0 ≤ (n:ℝ)*ε*A by positivity]

theorem bracket_diff (hn : n ≤ N) (hx : x ∈ P.dom^n) (hy : y ∈ P.dom^n) :
    len (O.b ((y*x)⁻¹*(x*y))) =
      len ((O.U x *ᵥ O.b y - O.b y) - (O.U y *ᵥ O.b x - O.b x)) := by
  have hx' := O.pad hx (by omega : n ≤ 4*N)
  have hy' := O.pad hy (by omega : n ≤ 4*N)
  have u := mem_power_le O.unit hy hx (by omega : n+n ≤ 4*N)
  have v := mem_power_le O.unit (inv_power O.inv (mem_power hy hx))
    (mem_power hx hy) (by omega : n+n+(n+n) ≤ 4*N)
  rw [← O.isometry (y*x) (O.b _),← O.diff u v,mul_inv_cancel_left,
    O.add hx' hy',O.add hy' hx']
  congr 1
  abel

theorem bracket_small (keep : ∀ s ∈ P.dom, len ((1-Z.Q) *ᵥ O.b s) ≤ η)
    (hn : n ≤ N) (hx : x ∈ P.dom^n) (hy : y ∈ P.dom^n)
    (ax : Z.Near x a) (ay : Z.Near y a) (ap : 0 ≤ a) :
    len (O.b ((y*x)⁻¹*(x*y))) ≤
      2*a*n*A + 4*(n*η + (n:ℝ)^2*ε*A) := by
  rw [bracket_diff (O := O) hn hx hy]
  have m {u v : G} (au : Z.Near u a) (hv : v ∈ P.dom^n) :
      len (O.U u *ᵥ O.b v - O.b v) ≤ a*(n*A) + 2*(n*η + (n:ℝ)^2*ε*A) := by
    refine (Z.near_off au ap _).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (O.q_bound (by omega) hv) ap
    exact mul_le_mul_of_nonneg_left (loss_word Z keep hn hv) (by norm_num)
  exact (len_sub _ _).trans ((add_le_add (m ax hy) (m ay hx)).trans_eq (by ring))

end Displacement

end BGT.Gap.Power
