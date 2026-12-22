/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotEnergySpread
public import PowerGap.IntervalPilotFieldLine
public import PowerGap.IntervalPilotFittedScale
public import PowerGap.IntervalPilotGramTarget
public import PowerGap.IntervalPilotProjectionCapture
public import PowerGap.IntervalPilotRegroupSlot
public import PowerGap.IntervalPilotScaledRoom
public import PowerGap.IntervalPilotStableSum
public import PowerGap.IntervalPilotTierFit
public import PowerGap.PilotPrelude

/-! A spectral cut of the scalar average preserves capture and commutes with the scalar field. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {I : Type} {s : Finset I} {D : Finset (Rot E)} {F : I → Rot E} {r : ℕ} {g η θ : ℝ}

theorem Captures.pull (a : Captures s F r ε δ Q) (p : 0 ≤ δ)
    (low : Below (enlarge J (enlarge K Q.starProjection)) P θ) (fit : θ ≤ δ^2) :
    Captures s F r ε (δ+δ) P := by
  intro R rank fix x hx u
  have e := (enlarge_pos J K Q x).trans (low x hx)
  rw [u,one_pow,mul_one] at e
  have l := le_of_sq_le_sq (e.trans fit) p
  have m := a.unit rank fix (show Qᗮ.starProjection x ∈ Qᗮ from
    (Qᗮ.orthogonalProjectionOnto x).prop)
  have n := mul_le_of_le_one_right p ((Qᗮ.norm_starProjection_apply_le x).trans_eq u)
  rw [← starProjection_add_starProjection_orthogonal (K := Q) x,map_add]
  exact (norm_add_le _ _).trans (add_le_add ((R.norm_starProjection_apply_le _).trans l) (m.trans n))

theorem StableRefine (jk : ScalarList J K) (cj : ∀ U ∈ D, J*op U = op U*J)
    (ck : ∀ U ∈ D, K*op U = op U*K)
    (hard : Rigid D (fun U => op U) r τ) (rank : 5*r ≤ finrank ℝ E)
    (small : finrank ℝ Q ≤ r) (fixed : Fixed D id Q.starProjection η)
    (gp : 0 < g) (fee : (finrank ℝ E:ℝ)^2*(g⁻¹*(4*η)) ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ P ≤ r ∧ forbidden J K P = P ∧
      Fixed D id P.starProjection ((finrank ℝ E:ℝ)^2*(g⁻¹*(4*η))) ∧
      Below (enlarge J (enlarge K Q.starProjection)) P (0+(finrank ℝ E:ℝ)*g) := by
  let S := enlarge J (enlarge K Q.starProjection)
  have a : (J = 0 ∨ Imaginary J) ∧ (K = 0 ∨ Imaginary K) := by
    rcases jk with ⟨j,k⟩|⟨j,k⟩|⟨j,k,_⟩ <;> tauto
  have b : Fixed D id S (4*η) := by
    intro U hu
    refine (enlarge_move a.1 (cj U hu) (enlarge_move a.2 (ck U hu) (fixed U hu))).trans_eq ?_
    ring
  obtain ⟨P,rk,low,comm⟩ := (enlarge_below J K Q).precise
    (by have := forbidden_rank J K Q;omega) hard
    (enlarge_symm J (enlarge_symm K Q.starProjection_isSymmetric)) b gp fee
  have c (X : E →L[ℝ] E) (u : X*S=S*X) : P.starProjection*X=X*P.starProjection := by
    have v := comm X
    change ‖_‖ ≤ _*(g⁻¹*‖S*X-X*S‖) at v
    rw [u,sub_self,norm_zero,mul_zero,mul_zero] at v
    exact sub_eq_zero.mp (norm_le_zero_iff.mp v)
  obtain ⟨j,k⟩ := enlarge_both jk Q.starProjection
  exact ⟨P,rk,forbidden_eq (c J j) (c K k),fun U hu =>
    (comm _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (b U hu) (inv_pos.mpr gp).le) (by positivity)),low⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Produce an invariant exceptional space that captures all almost fixed rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 1500000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {I : Type} {s : Finset I} {D : Finset (Rot E)} {F : I → Rot E} {r : ℕ} {g η θ : ℝ}

variable {t i h : ℕ} {big : 6000001 ≤ t} [Finite I] [DecidableEq (Rot E)]

theorem stable_common (a : Ready big i h s F J K) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      Captures (relatives s F) id (t^(splitSize t (finrank ℝ E))) (blockTrack t i h*tower t 20760)
        (tower t 20670)⁻¹ Q ∧
      Fixed (relatives s F) id Q.starProjection (blockTrack t i h*tower t 20765) := by
  have p := (block_δ big i).le.trans (block_base big i h)
  have w : (finrank ℝ E:ℝ)^2 * (((tower t 20690)⁻¹)⁻¹*
      (((2^(t^20680):ℕ):ℝ)*(blockTrack t i h*tower t 20760))) ≤
      blockTrack t i h*tower t 20765 := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact stable_fee big a.dim (by decide) (by decide) (tower_pos t 20680).le
      (tower_mono big (by decide))
  have b : CaptureBudget (relatives s F) id (t^(splitSize t (finrank ℝ E))) (2^(t^20680))
      ((outer big).τ i-4*blockTrack t i h) (blockTrack t i h*tower t 20760)
      (tower t 20690)⁻¹ (tower t 20670)⁻¹ := by
    refine ⟨rigid_rel a,capture_dim big a.rank,mul_nonneg p (tower_pos _ _).le,
      inv_pos.mpr (tower_pos _ _),w.trans ((mul_le_mul_of_nonneg_left
        (tower_mono big (by decide)) p).trans (stable_limit big a.stage)),
        inv_nonneg.mpr (tower_pos _ _).le,?_,?_⟩
    all_goals rw [Nat.cast_pow,Nat.cast_ofNat]
    · exact stable_small big a.dim
    · exact stable_large big a.dim
  obtain ⟨Q,rk,capt,fix⟩ := b.stable
  exact ⟨Q,rk,capt,fun U hu => (fix U hu).trans w⟩

theorem stable_cover (a : Ready big i h s F J K) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
      Captures (relatives s F) id (t^(splitSize t (finrank ℝ E))) (blockTrack t i h*tower t 20760)
        (tower t 20640)⁻¹ Q ∧
      Fixed (relatives s F) id (forbidden J K Q).starProjection (blockTrack t i h*tower t 20775) := by
  obtain ⟨Q,rk,capt,fix⟩ := stable_common a
  have fee := stable_fee (i := i) (h := h) (m := 20765) (n := 20775) big a.dim
    (by decide) (by decide) (by norm_num : (0:ℝ) ≤ 4)
    (le_trans (by norm_num) (tower_big big _ (by decide)))
  obtain ⟨P,rP,eq,fixed,low⟩ := StableRefine a.units (fun _ hu => central_rel a.left hu)
    (fun _ hu => central_rel a.right hu) (rigid_rel a) (stable_dim big a.rank)
    rk fix (inv_pos.mpr (tower_pos _ _)) (fee.trans (stable_limit big a.stage))
  have u : 0+(finrank ℝ E:ℝ)*(tower t 20690)⁻¹ ≤ ((tower t 20670)⁻¹)^2 := by
    rw [zero_add]
    exact (le_mul_of_one_le_left (mul_nonneg (by positivity) (inv_pos.mpr (tower_pos _ _)).le)
      (tower_one t 20680)).trans ((stable_small big a.dim).trans
        (div_le_self (sq_nonneg _) (by norm_num)))
  refine ⟨P,rP,fun R r v x hx n =>
    (capt.pull (inv_pos.mpr (tower_pos _ _)).le low u R r v x hx n).trans
      (stable_relax big),?_⟩
  rw [eq]
  exact fun U hu => (fixed U hu).trans fee

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Charge a square for the action on the almost invariant exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 1500000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {t i h d r m : ℕ}

theorem stable_square (big : 6000001 ≤ t) (dim : t^287396 ≤ d) (rank : r ≤ 4*t^(splitSize t d)) :
    r^2 ≤ d*t^287339 := by
  have tp : 0 < t := by omega
  have pos := (pow_pos tp _).trans_le dim
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) dim
  have p := (Nat.mul_le_mul_right (t^(splitSize t d)) (by omega : 4 ≤ t)).trans_eq
    (pow_succ' t (splitSize t d)).symm
  refine (Nat.pow_le_pow_left (rank.trans p) 2).trans ?_
  rw [← pow_mul]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_log_le_self t pos.ne'))
  rw [← pow_add]
  refine Nat.pow_le_pow_right tp ?_
  unfold splitSize Rotations.Interval.Pilot.splitAt
  split <;> omega

theorem stable_charge (big : 6000001 ≤ t) (samples : m ≤ t^287339)
    (size : r^2 ≤ d*t^287339) :
    (t^10+3)*r^2+(t^9+3)*(m*d) ≤ d*t^287368 := by
  have tp : 0 < t := by omega
  have p : t^10+3 ≤ t^11 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  have q : t^9+3 ≤ t^11 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  rw [mul_comm m d]
  refine (Nat.add_le_add (Nat.mul_le_mul p size)
    (Nat.mul_le_mul q (Nat.mul_le_mul_left _ samples))).trans ?_
  rw [mul_left_comm,← mul_add,← pow_add]
  exact Nat.mul_le_mul_left _ (power_add (by omega) (by decide) (by decide))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Fix the action on a repeated table by recording one common exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 1500000

variable {I L E D M : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype D]
  [Finite L] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Finset L} {U : L → Rot E} {t i h : ℕ} {big : 6000001 ≤ t}

variable [DecidableEq (Rot E)] {J K : E →L[ℝ] E}

theorem walsh_cell [Nonempty D] [DecidableEq D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^20530)
    {samples : ℕ} (ys : samples ≤ 300001) (fee : Fintype.card I*t^samples ≤ t^287339)
    {z : Finset D} {f : D → WalshBits D → Bool} (tag : GoodTag z f) {R : Submodule ℝ E}
    (bad : ∀ x ∉ z, b x ∈ R) (rankR : (finrank ℝ R)^2 ≤ finrank ℝ E*t^287339)
    (stable : Fixed (relatives s U) id R.starProjection (blockTrack t i h*tower t 20775))
    {v : (I → D) → E}
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 20760))
    (u : I → Table (Fin (t^samples)) D)
    (energy : padEnergy (taggedRows f u) v ≤ 4*Fintype.card (I → Fin (t^samples) × (WalshBits D → Bool))) :
    ∀ {q : ℕ}, (2*(q:ℝ)+1)*(blockTrack t i h*tower t 20775) ≤ (tower t 20550)⁻¹ →
    ∀ W ∈ (relatives s U)^q, ∀ r ⊆ s, r.Nonempty →
    ∃ z ⊆ r, z.Nonempty ∧
      price r U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^287368)*price z U ((weak big).ρ 0) ∧
      ∀ x ∈ z, ∀ y ∈ z,
        ‖(op (U x*W) - op (U y*W))*mat (sampled (taggedRows f u) v)‖ ≤ (tower t 4)⁻¹ := by
  have tp : 0 < t := by omega
  have : NeZero (t^samples) := ⟨by positivity⟩
  intro q bound W hw r inc ne
  obtain ⟨z,sub,n,keep,fix⟩ := freeze_tagged_stable big ne inc hw b u tag bad stable bound ((weak big).ρ 0)
  refine ⟨z,sub,n,keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),
    fun x hx y hy => ?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact stable_charge big fee rankR
  have m : (U y)⁻¹*U x ∈ relatives s U :=
    mem_image.mpr ⟨(y,x),mem_product.mpr ⟨inc (sub hy),inc (sub hx)⟩,rfl⟩
  have d : Fintype.card D ≤ t^300001 := (Module.finrank_eq_card_basis b.toBasis).ge.trans a.dim
  rw [← op_left (U y*W)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one,sub_mul,
    one_mul]
  have jo : Fintype.card I ≤ t^300001 := ord.trans (Nat.pow_le_pow_right tp (by decide))
  have sz : Fintype.card (Fin (t^samples)) ≤ t^300001 := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right tp ys
  have all := walsh_card _ _ d sz
  have ds : Fintype.card D ≤ t^300001 * (2*t^300001) :=
    d.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have act := test_shift test m hw
  rw [show W⁻¹*((U y)⁻¹*U x)*W = (U y*W)⁻¹*(U x*W) by
    rw [mul_inv_rev]; simp only [mul_assoc]] at act
  have ep := mul_pos (turn_positive big i h) (tower_pos t 20760)
  have p := padded_motion b (by positivity) act (fix y hy x hx) (walsh_cost big ds d) (walsh_cost big all d)
    (inv_nonneg.mpr (tower_pos _ _).le) (pad_fit big jo) energy
  have bd := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tower_mono big (by decide : 20760 ≤ 20775)) (turn_positive big i h).le)
    (by positivity : (0:ℝ) ≤ 2*(q:ℝ)+1)).trans bound
  exact p.trans (pad_total big jo (pad_test big (by decide : 6 ≤ 20540) (by decide)
    bd (by positivity) (array_size big d ord)))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The entropy cost of the masked sampling criterion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule

set_option exponentiation.threshold 1500000

variable {t i h d k : ℕ} {big : 6000001 ≤ t} {L E : Type} [Finite L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r s : Finset L} {U : L → Rot E} {J K : E →L[ℝ] E}
  {Y : E ⊗[ℝ] E}

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [DecidableEq (Rot E)] {b : OrthonormalBasis D ℝ E} {v : (I → D) → E}

theorem tagged_price [Nonempty D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^20530)
    {samples : ℕ} (ys : samples ≤ 300001) (fee : Fintype.card I*t^samples ≤ t^287339)
    {z : Finset D} {f : D → WalshBits D → Bool} (tag : GoodTag z f) {R : Submodule ℝ E}
    (bad : ∀ x ∉ z, b x ∈ R) (rankR : (finrank ℝ R)^2 ≤ finrank ℝ E*t^287339)
    (stable : Fixed (relatives s U) id R.starProjection (blockTrack t i h*tower t 20775))
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 20760))
    (u : I → Table (Fin (t^samples)) D)
    (energy : padEnergy (taggedRows f u) v ≤ 4*Fintype.card (I → Fin (t^samples) × (WalshBits D → Bool)))
    (small : ∃ W : Submodule ℝ E, finrank ℝ W * t^508 ≤ finrank ℝ E ∧
      ‖defect (sampled (taggedRows f u) v) * Wᗮ.starProjection‖ ≤ (power t 4)⁻¹) :
    ∃ k : ℕ, k*t^(turnRank t (finrank ℝ E)) ≤ finrank ℝ E ∧
      price s U ((weak big).ρ 0) ≤ 2^((turns t (finrank ℝ E))*(finrank ℝ E*t^287368)+(18+3)*(k*k)) := by
  have tp : 0 < t := by omega
  have ne := Finset.card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^574794)).trans_le
    (a.size.trans (cost_le_card _ _ _)))
  obtain ⟨P,rank,cut⟩ := small
  have one : 1 ∈ relatives s U := by
    obtain ⟨x,hx⟩ := ne
    exact mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,inv_mul_cancel (U x)⟩
  obtain ⟨q,bd,drop⟩ := auxiliary_drops a one rank
  have record : ∀ W ∈ (relatives s U)^q, ∀ r ⊆ s, r.Nonempty →
      ∃ z ⊆ r, z.Nonempty ∧
        price r U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^287368)*price z U ((weak big).ρ 0) ∧
          ∀ x ∈ z, ∀ y ∈ z, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*tilted P W‖ ≤
            3/100000000 := by
    intro W hw r inc n
    obtain ⟨z,sub,nz,keep,m⟩ := walsh_cell a b ord ys fee tag bad rankR stable test u energy bd W hw r inc n
    exact ⟨z,sub,nz,keep,fun x hx y hy => cell_difference big a.dim cut (m x hx y hy)⟩
  obtain ⟨r,_,nr,keep,X,xp,xm,cells⟩ := repeat_cells ne drop record le_rfl
  obtain ⟨k,rk,card⟩ := turn_cover r nr U big xp xm cells
  exact ⟨k,rk,keep.trans (by rw [pow_add]; exact Nat.mul_le_mul_left _ card)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The schedule guarantees the variance criterion and leaves room for the common exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


set_option exponentiation.threshold 1500000

variable {t n h : ℕ} {big : 6000001 ≤ t} {A : Type} [Finite A] [DecidableEq (Rot E)]
  {l : Finset A} {U : A → Rot E}

variable {m k L : ℕ} {T : (I → D) → ℝ}

omit [DecidableEq (Rot E)] in
theorem discard_rank (big : 6000001 ≤ t) {d p w : ℕ}
    (rank : t^287396 ≤ d) (cost : p*t^511 ≤ d) (r : w ≤ 4*t^(splitSize t d)) :
    (p+2*w)*t^508 ≤ d := by
  have a : p*t^509 ≤ d :=
    (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 509 ≤ 511))).trans cost
  have b : w*t^509 ≤ d := by
    have s := r.trans ((Nat.mul_le_mul_right _ (by omega : 4 ≤ t)).trans
      (pow_succ' t (splitSize t d)).symm.le)
    refine (Nat.mul_le_mul_right _ s).trans ?_
    rw [← pow_add]
    exact split_power big rank (by omega)
  rw [pow_succ,← mul_assoc] at a b
  have u := (Nat.mul_le_mul_left (p*t^508) (show 3 ≤ t by omega)).trans a
  have v := (Nat.mul_le_mul_left (w*t^508) (show 3 ≤ t by omega)).trans b
  rw [add_mul,mul_assoc]
  omega

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Every step in the induction on the order exponent stays within the sampling budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 1500000
variable {t d j k l m a u : ℕ}

variable {N : ℕ}

theorem tier_ranges (big : 6000001 ≤ t) (y : t^287396 ≤ d)
    (ok : N ≤ powerLength t d+20) :
    TierRange N (listOrder t d) (Nat.log t d) (N/2) (splitSize t d) := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) y
  have a := powerLength_hi t d
  have b : 3 * powerLength t d ≤ max 10200 (4 * Nat.log t d - 1143996) := by
    unfold powerLength
    omega
  unfold listOrder
  obtain ⟨s₁,s₂⟩ := rank_lines h
  have lo := splitSize_lo t d
  generalize powerLength t d = L at a b ok ⊢
  generalize splitSize t d = r at lo s₁ s₂ ⊢
  generalize Nat.log t d = e at h s₁ s₂ b ⊢
  constructor <;> omega

theorem tier_room (big : 6000001 ≤ t) (y : t^287396 ≤ d)
    (ok : N ≤ powerLength t d+20) :
    t^((splitSize t d)+N/2+50) ≤ d := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) y
  have p := (pow_pos (by omega : 0 < t) _).trans_le y
  refine (Nat.pow_le_pow_right (by omega : 0 < t) ?_).trans (Nat.pow_log_le_self t p.ne')
  unfold powerLength at ok
  obtain ⟨s₁,s₂⟩ := rank_lines h
  have lo := splitSize_lo t d
  omega

end CutGram

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A captured exceptional space in a basis adapted to the scalar operators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 1500000

variable {I D E F L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {v : (I → D) → E} {T : E ⊗[ℝ] F} {ε : ℝ}

variable {t i h : ℕ} {big : 6000001 ≤ t}
  [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}

open CutGram

def Prepared (b : OrthonormalBasis D ℝ E) (_a : Ready big i h s U J K) : Prop :=
  ∃ (Q : Submodule ℝ E) (q : Finset D), finrank ℝ Q ≤ t^(splitSize t (finrank ℝ E)) ∧
    Aligned b q (forbidden J K Q) ∧ Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q ∧
      Fixed (relatives s U) _root_.id (forbidden J K Q).starProjection (blockTrack t i h*tower t 20775)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The induction step excludes a flat harmonic tensor at the next order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 1500000

variable {I D E F L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {v : (I → D) → E} {T : E ⊗[ℝ] F} {ε : ℝ}

variable {t i h : ℕ} {big : 6000001 ≤ t}
  [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}

open CutGram

theorem tier_step {N : ℕ} (a : Ready big i h s U J K) (prep : Prepared b a)
    (tier : Tier b a (N/2) ε) (ok : N ≤ powerLength t (finrank ℝ E)+20)
    (ord : Fintype.card I ≤ t^N)
    (norm : ‖T‖ = 1) (flat : (finrank ℝ E : ℝ)*‖marginal T‖ ≤ 10)
    (harm : FirstHarmonic b c J K T) :
    ∃ V ∈ relatives s U,
      ε < 2*‖T-rotateFirst b c V T‖ := by
  by_contra! fixed
  let v := fun x => mat T (c x)
  have p : pack c v = T := rebuild c _
  have m : ∑ x, ‖v x‖^2 = 1 := by rw [← pack_norm c,p,norm,one_pow]
  have f (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε := by
    rw [p]
    exact fixed V hV
  rw [← p,pack_cov] at flat
  have tp : 0 < t := by omega
  have dp := (by positivity : 0 < t^287396).trans_le a.rank
  have : Nonempty D := Fintype.card_pos_iff.mp
    (dp.trans_eq (Module.finrank_eq_card_basis b.toBasis))
  obtain ⟨Q,q,rQ,good,cQ,stable⟩ := prep
  obtain ⟨f',tag⟩ := some_tag q
  have rg := tier_ranges big a.rank ok
  have d := Nat.pow_log_le_self t dp.ne'
  obtain ⟨u,near,en⟩ := tier_lists c a tier rg d ord rQ good cQ m.le flat f harm tag
  have large (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ blockTrack t i h*tower t 20760 :=
    (f V hV).trans ((le_mul_of_one_le_left tier.pos (tower_one t _)).trans tier.cap)
  have ord' : Fintype.card I ≤ momentOrder t (finrank ℝ E) :=
    ord.trans (Nat.pow_le_pow_right tp ok)
  let B := forbidden J K Q
  have rank := (forbidden_rank J K Q).trans (Nat.mul_le_mul_left _ rQ)
  let w := taggedRows f' u
  have y := sampled_fitted (Y := adjustedSample B w v) a m flat
    ⟨F,inferInstance,inferInstance,inferInstance,c,fun V hV => ⟨liftRot b c V,large V hV⟩⟩
    (by rw [adjustedSample,add_sub_cancel_left]; exact near)
  obtain ⟨P,r,cut⟩ := tilt_discard (m := 511) big (adjusted_symmetric B w v) y
  obtain ⟨W,rw,cw⟩ := adjusted_cut P B w v cut
  have small : ∃ W : Submodule ℝ E, finrank ℝ W * t^508 ≤ finrank ℝ E ∧
      ‖defect (sampled w v) * Wᗮ.starProjection‖ ≤ (power t 4)⁻¹ :=
    ⟨W,(Nat.mul_le_mul_right _ rw).trans (discard_rank big a.rank r rank),cw⟩
  obtain ⟨k,rk,cost⟩ := tagged_price a b (ord'.trans (moment_order_le big _))
    rg.samples (wide_fee big ord') tag good.right (stable_square big a.rank rank) stable
    (fun V hV => tracked b c v V (large V hV)) u en small
  exact (a.bits.trans cost).not_gt
    (Nat.pow_lt_pow_right (by decide) (recording_room big dp a.dim rk))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Iterate the order increase. At exponent N the previous test exponent is at most N/2+1. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 1500000

variable {I D E F L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {v : (I → D) → E} {T : E ⊗[ℝ] F} {ε : ℝ}

variable {t i h : ℕ} {big : 6000001 ≤ t}
  [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}

open CutGram

theorem tier_induction (a : Ready big i h s U J K) (prep : Prepared b a)
    {N : ℕ} (ok : N ≤ powerLength t (finrank ℝ E)+20) (p : 0 ≤ ε)
    (cost : (tower t 18500)^N*ε ≤ blockTrack t i h*tower t 20760) :
    Reject b s U J K (t^N) ε := by
  have w := tower_one t 18500
  have tp : 0 < t := by omega
  induction N using Nat.strong_induction_on generalizing ε with
  | ind N ih =>
    intro I F _ _ _ _ _ c ord T norm flat harm
    by_cases lo : N ≤ 65
    · obtain ⟨V,hV,z⟩ := no_flat b c a (ord.trans
        (Nat.pow_le_pow_right tp (by omega))) norm flat harm
      exact ⟨V,hV,lt_of_le_of_lt ((le_mul_of_one_le_left p (one_le_pow₀ w)).trans cost) z⟩
    have small : N/2+1 < N := by omega
    have cap : (tower t 18500)^(N/2+1)*(tower t 18500*ε) ≤ blockTrack t i h*tower t 20760 := by
      rw [← mul_assoc,← pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w small) p).trans cost
    have v := mul_nonneg (zero_le_one.trans w) p
    have prev : Reject b s U J K (t^(N/2+1)) (tower t 18500*ε) :=
      ih _ small (small.le.trans ok) v cap
    have lim := powerLength_hi t (finrank ℝ E)
    have tier : Tier b a (N/2) ε :=
      ⟨by omega,by omega,tier_room big a.rank ok,p,
        (le_mul_of_one_le_left v (one_le_pow₀ w)).trans cap,prev⟩
    exact tier_step b c a prep tier ok ord norm flat harm

theorem tier_flat (a : Ready big i h s U J K) (prep : Prepared b a)
    (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (norm : ‖T‖ = 1) (flat : (finrank ℝ E : ℝ)*‖marginal T‖ ≤ 10)
    (harm : FirstHarmonic b c J K T) :
    ∃ V ∈ relatives s U,
      blockTrack t i h*tower t 20759 < 2*‖T-rotateFirst b c V T‖ := by
  have m := powerLength_hi t (finrank ℝ E)
  have p := (block_δ big i).le.trans (block_base big i h)
  have cost : (tower t 18500)^(powerLength t (finrank ℝ E)+20)*
      (blockTrack t i h*tower t 20759) ≤ blockTrack t i h*tower t 20760 := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p
    have cap : (tower t 18500)^(powerLength t (finrank ℝ E)+20) ≤ tower t 20759 :=
      tower_raise big (by decide) (by omega)
    exact (mul_le_mul_of_nonneg_right cap (tower_pos t _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  exact tier_induction b a prep le_rfl (mul_nonneg p (tower_pos _ _).le) cost c ord norm flat harm

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A second output cut costs only the small projection of the previously flattened tensor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}


theorem twice_return (a : Ready big i h s U J K) (prep : Prepared b a)
    (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    {m : ℝ} (spread : TwiceSpread L l m (t^(splitSize t (finrank ℝ E))))
    (rank : finrank ℝ P ≤ t^(splitSize t (finrank ℝ E))) (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z) (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2)
    (fixed : InPlace b c s U W ε) (p : 0 ≤ ε)
    (cost : 4*(1+8*(finrank ℝ E:ℝ)^4)*ε ≤ blockTrack t i h*tower t 20759) :
    ‖W‖ ≤ 2/3 := by
  let B := 1+8*(finrank ℝ E:ℝ)^4
  let X := Lᗮ.starProjection W
  have xn : ‖X‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans
    (hw.symm ▸ (first_contract Pᗮ Z).trans norm)
  have xf : InPlace b c s U X ε := (stable.orth b c).project b c fixed
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 20760 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 20759 ≤ 20760))
      ((block_δ big i).le.trans (block_base big i h)))
    linarith only [cost,p,mul_nonneg (by positivity : 0 ≤ (finrank ℝ E:ℝ)^4) p]
  have room := capture_dim big a.rank
  have pos : 0 < finrank ℝ E := (pow_pos (by omega : 0 < t) _).trans_le a.rank
  obtain ⟨Q,bound,_,low,motion⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    xn (rigid_rel a) pos (by omega) xf (ok.trans (removal_limit big a.stage i))
  obtain ⟨small,cut⟩ := spread.initial rank hz norm hw flat bound.le
  let Y := firstOp Qᗮ.starProjection X
  obtain ⟨d₁,d₂,fn⟩ := spread.final_projection bound.le
    (Lᗮ.starProjection_apply_mem W) cut rfl low
  have yf : InPlace b c s U Y (B*ε) := motion
  let R := Lᗮ.starProjection Y
  have rf : InPlace b c s U R (B*ε) := (stable.orth b c).project b c yf
  refine twice_restore L Q (Z := X) (T := Y) rfl rfl small d₁ d₂ ?_
  change ‖R‖ ≤ 3/5
  by_contra! high
  have g : 0 < ‖R‖ := by linarith
  have harm := kill _ (Lᗮ.smul_mem (‖R‖⁻¹) (show R ∈ Lᗮ from Lᗮ.starProjection_apply_mem Y))
  obtain ⟨V,hV,bad⟩ := tier_flat b c a prep ord
    (by rw [norm_smul,norm_inv,Real.norm_of_nonneg g.le,inv_mul_cancel₀ g.ne'])
    (renorm_flat high fn) harm
  rw [map_smul,← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg g.le,
    mul_left_comm,lt_inv_mul_iff₀ g] at bad
  have k := rf V hV
  have n := ((norm_nonneg _).trans k)
  change 4*B*ε ≤ _ at cost
  nlinarith only [k,n,bad,high,cost]

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! One contraction step for a stable space with the required spreading and harmonicity properties. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

set_option exponentiation.threshold 1500000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem one_removal (a : Ready big i h s U J K) (prep : Prepared b a) (ord : Fintype.card I ≤ momentOrder t (finrank ℝ E))
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : TwiceSpread L (power t (spreadDegree t (finrank ℝ E)))
      (power t (halfDegree t (finrank ℝ E))) (t^(splitSize t (finrank ℝ E))))
    (captures : Captures (relatives s U) _root_.id (t^(splitSize t (finrank ℝ E)))
      (blockTrack t i h*tower t 20760) (tower t 20640)⁻¹ Q)
    (norm : ‖T‖ ≤ 1) (fix : InPlace b c s U T ε) (p : 0 ≤ ε)
    (cost : tower t 5*ε ≤ blockTrack t i h*tower t 20759) :
    ∃ H W, H ∈ L ∧ ‖H‖ ≤ 1 ∧ InPlace b c s U H ε ∧ ‖W‖ ≤ 2/3 ∧
      InPlace b c s U W (tower t 5*ε/4) ∧
      ‖firstOp Qᗮ.starProjection (T-H-W)‖ ≤ (tower t 20640)⁻¹ := by
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans norm
  have zf : InPlace b c s U Z ε := (stable.orth b c).project b c fix
  have sm := mul_le_mul_of_nonneg_right (removal_factor big a.dim) p
  have ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ blockTrack t i h*tower t 20760 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tower_mono big (by decide : 20759 ≤ 20760))
      ((block_δ big i).le.trans (block_base big i h)))
    have w := tower_pos t 5
    nlinarith only [sm,cost,p,mul_nonneg w.le p]
  have room := capture_dim big a.rank
  have dim := a.rank
  have tp : 1 ≤ t := by omega
  have pos : 0 < finrank ℝ E := (by positivity : 0 < t^287396).trans_le dim
  obtain ⟨P,rank,pf,flat,wf⟩ := peel_move (U := _root_.id) (V := liftRot b c)
    zn (rigid_rel a) pos (by omega) zf (ok.trans (removal_limit big a.stage i))
  let W := firstOp Pᗮ.starProjection Z
  have w : InPlace b c s U W (tower t 5*ε/4) := fun V hV =>
    (wf V hV).trans (by linarith only [sm])
  have v : InPlace b c s U W ((1+8*(finrank ℝ E:ℝ)^4)*ε) := wf
  have fee := mul_le_mul_of_nonneg_right (twice_budget big a.dim) p
  have wn : ‖W‖ ≤ 2/3 := twice_return b c a prep ord stable kill spread rank.le
    (Lᗮ.orthogonalProjectionOnto T).prop zn rfl flat v (by positivity)
    (by linarith only [fee,cost])
  refine ⟨L.starProjection T,W,(L.orthogonalProjectionOnto T).prop,
    (L.norm_starProjection_apply_le T).trans norm,stable.project b c fix,wn,w,?_⟩
  have eq : T-L.starProjection T = Z := by unfold Z; rw [L.starProjection_orthogonal]; rfl
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  have dp := inv_nonneg.mpr (tower_pos t 20640).le
  exact (first_capture captures rank.le (fun v hv => (pf v hv).trans ok) dp Z).trans
    (mul_le_of_le_one_right dp zn)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
