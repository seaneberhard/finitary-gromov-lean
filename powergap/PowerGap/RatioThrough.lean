/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioKernel
public import PowerGap.RatioQuotient

/-! Combining the coarse displacement cell with the tiny generators of the bottom subgroup. The enlarged marking is allowed to extend beyond that subgroup. -/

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

variable {X Y E : Finset G} {R R' : ℕ} {budget α η μ : ℝ}

theorem through (h : Overlap S r P) (top : gen S = ⊤)
    (base : V.Return T X Y z) (fine : Alphabet T)
    (zp : 0 < z) (zl : z ≤ L)
    (cap : (S^R).card < 2^w*T.card)
    (wide : Alphabet E) (sub : E ⊆ P.dom^2)
    (dense : log S.card ≤ log E.card + η*budget)
    (tiny : ∀ g ∈ E, len (V.O.b g) ≤ μ)
    (small : ((L:ℝ)^22)⁻¹ ≤ μ)
    (room : r*(2*N) ≤ R/2)
    (radius : ((r*z:ℕ):ℝ) ≤ √R/2)
    (vol : mass S R + w*log 2 ≤ √R/4)
    (inc : 1 ≤ a) (pay : 1+η ≤ a^α)
    (long : 4*exp (a*log R) ≤ R') (cost : 2*((2*R'+1:ℕ):ℝ)*μ*δ < 1) :
    Through S R α budget := by
  classical
  have norm := (gen_mono h.sub).trans base.norm
  have normal : (gen X).Normal := Subgroup.normalizer_eq_top_iff.mp (top_unique (top.ge.trans norm))
  let q := QuotientGroup.mk' (gen X)
  have ker : gen X = q.ker := (QuotientGroup.ker_mk' _).symm
  let A := E ∪ Y
  have u := V.room
  have rp := h.pos
  have big := V.big
  have rz : r*z ≤ R/2 := (Nat.mul_le_mul_left r (by omega : z ≤ 2*N)).trans room
  have guard : P.dom^L ⊆ S^(R/2) :=
    power_sub h ((Nat.mul_le_mul_left _ (by omega : L ≤ 2*N)).trans room)
  have xi := base.sub.trans guard
  have inside : S*T ⊆ S^R := by
    intro g hg
    obtain ⟨s,hs,x,hx,rfl⟩ := mem_mul.mp hg
    exact mem_power_le h.letters.unit (in_power h.letters.unit hs (le_refl 1))
      (xi (base.keep hx)) (by have : 0 < r*z := Nat.mul_pos rp zp; omega)
  have im := log_image h.letters fine q ((gen_mono base.keep).trans ker.le) inside cap
  have denseA : log S.card ≤ log A.card + η*budget :=
    dense.trans (add_le_add_left (log_le_log (pos_size wide)
      (Nat.cast_le.mpr (card_le_card subset_union_left))) _)
  have ep := V.O.dp
  have pos : 0 ≤ μ := (by positivity : 0 ≤ ((L:ℝ)^22)⁻¹).trans small
  have enough : ((2*R'+1:ℕ):ℝ)*μ < len V.F.v := by
    by_contra! b
    linarith only [V.F.norm_lower,cost,mul_le_mul_of_nonneg_right b ep]
  have within : A ⊆ P.dom^(2*N) := union_subset
    (sub.trans (pow_subset_pow_right W.unit (by omega)))
    (base.last.trans (pow_subset_pow_right W.unit (by omega)))
  have back : A^(2*R'+1) ⊆ S^(R/2) :=
    (V.F.return_ball within pos (fun g hg =>
      (mem_union.mp hg).elim (tiny g) (fun m => (base.tiny g m).trans small)) enough).trans
      (power_sub h room)
  obtain ⟨x,hx,bx,ne⟩ := base.ne
  have ll : (R:ℝ) ≤ ((R-r*z:ℕ):ℝ) + √R/2 := by
    rw [Nat.cast_sub (by omega)]
    linarith only [radius]
  have pz : 0 < r*z := by positivity
  exact ⟨_,_,_,q,X,A,Y,R',R-r*z,r*z,x,a,η,ker,xi,by omega,by omega,ll,
    (add_le_add_right im _).trans vol,power_sub h le_rfl hx,letter bx,ne,
    inc,pay,join_alpha wide base.sym,subset_union_right,back,denseA,long,base.lift guard⟩

end Frame

end BGT.Gap.Power.Ratio
