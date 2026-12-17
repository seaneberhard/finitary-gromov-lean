/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Obstruction
public import GrowthGap.RotationPower

/-! The local action as a family of contractions on a real Hilbert space.
Products incur an additive error proportional to the summed word lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

open Matrix BGT.Spectral BGT.Walks Module

variable {ι G : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P : Law G} {N n D b p : ℕ} {A δ ε : ℝ} {O : Orbit P ι N A δ}
  {x y : G}

variable (Z : Slice O D ε)

theorem compress_one : Z.compress 1 = 1 := by
  ext v
  have e : Z.out (Z.compress 1 v) = Z.out v := by
    rw [Z.out_compress,(Z.valid_of_fixed (Z.out_fixed v)).1]
    exact Z.out_fixed _
  exact congrFun e _

theorem compress_lower (hn : n ≤ N) (hx : x ∈ P.dom^n) (v : Z.space) :
    (1-n*ε)*‖v‖ ≤ ‖Z.compress x v‖ := by
  have e := len_diff (O.U x *ᵥ Z.out v) (Z.out (Z.compress x v))
  rw [O.isometry,Z.out_len,Z.out_len] at e
  have a := Z.leak hn hx (Z.out_fixed v)
  rw [Z.out_len] at a
  rw [Z.out_compress] at e
  linarith only [a,e]

theorem compress_pair (hx : x ∈ P.dom^N) (hn : n ≤ N) (hy : y ∈ P.dom^n) :
    ‖Z.compress x * Z.compress y - Z.compress (x*y)‖ ≤ n*ε := by
  have ep := Z.ep
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [← Z.out_len]
  change len (Z.out (Z.compress x (Z.compress y v)) - Z.out (Z.compress (x*y) v)) ≤ _
  rw [Z.out_compress,Z.out_compress,Z.out_compress,
    (Z.valid_of_fixed (Z.out_fixed v)).2 _ hx _ (O.pad hy hn),← mulVec_sub,← mulVec_sub]
  apply (Z.shrink _).trans
  rw [O.isometry,len_comm,← Z.out_len v]
  exact Z.leak hn hy (Z.out_fixed v)

theorem compress_products [DecidableEq (Z.space →L[ℝ] Z.space)]
    (hn : n ≤ N) (room : n*p ≤ N)
    {U : Z.space →L[ℝ] Z.space} (hu : U ∈ ((P.dom^n).image Z.compress)^p) :
    ∃ x ∈ P.dom^(n*p), ‖U - Z.compress x‖ ≤ (n:ℝ)*p*ε := by
  induction p generalizing U with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hu
    exact ⟨1,one_mem_pow O.unit,by
      simp [hu,compress_one]
      apply ContinuousLinearMap.opNorm_le_bound _ le_rfl
      intro v; simp⟩
  | succ p ih =>
    rw [pow_succ] at hu
    obtain ⟨V,hv,W,hw,rfl⟩ := mem_mul.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    rw [Nat.mul_succ] at room ⊢
    obtain ⟨x,hx,err⟩ := ih (by omega) hv
    refine ⟨x*y,mem_power hx hy,?_⟩
    rw [← sub_add_sub_cancel (V * Z.compress y) (Z.compress x * Z.compress y) (Z.compress (x*y))]
    refine (norm_add_le (V * Z.compress y - Z.compress x * Z.compress y)
      (Z.compress x * Z.compress y - Z.compress (x*y))).trans ?_
    rw [← sub_mul]
    have b := (norm_mul_le (V-Z.compress x) (Z.compress y)).trans
      (mul_le_of_le_one_right (norm_nonneg (V-Z.compress x)) (Z.compress_norm y))
    have c := compress_pair Z (O.pad hx (by omega)) hn hy
    rw [Nat.cast_succ]
    exact (add_le_add (b.trans err) c).trans_eq (by ring)

end BGT.Gap.Power
