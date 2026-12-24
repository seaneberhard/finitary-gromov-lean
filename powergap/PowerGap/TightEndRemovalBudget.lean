/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.TightEndAnchoredCover
public import PowerGap.TightEndPairMass
public import PowerGap.TightEndProjectionCapture
public import PowerGap.TightEndRawFit

/-! Only the final high singular directions of the product have to be recorded. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 25000000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem turned_recovery {A : Rot E} (big : 6000001 ≤ t)
    (rec : ‖compression P (A⁻¹*V)-compression P (A⁻¹*W)‖ ≤ ((2:ℝ)^18)⁻¹)
    (v : ‖(op V-op A)*Pᗮ.starProjection‖ ≤ 6/100000)
    (w : ‖(op W-op A)*Pᗮ.starProjection‖ ≤ 6/100000)
    (ne : ‖(op V-op W)*Pᗮ.starProjection‖ ≤ 6/100000) :
    ‖op V-op W‖ ≤ (weak big).ρ 0 := by
  have g := anchored_motion v
  have h := anchored_motion w
  have z : ‖Pᗮ.starProjection*(op (A⁻¹*V)-op (A⁻¹*W))‖ ≤ 12/100000 := by
    rw [← sub_sub_sub_cancel_right (op (A⁻¹*V)) (op (A⁻¹*W)) 1,mul_sub Pᗮ.starProjection]
    exact (norm_sub_le _ _).trans ((add_le_add g h).trans_eq (by norm_num))
  have r : ‖(op (A⁻¹*V)-op (A⁻¹*W))*Pᗮ.starProjection‖ ≤ 6/100000 := by
    rw [map_mul,map_mul,← mul_sub,mul_assoc,op_left]
    exact ne
  have u := compression_triangle rec z r
  rw [map_mul,map_mul,← mul_sub,op_left] at u
  exact u.trans_eq (by change (3:ℝ)/10000 = widthAt (t^300000) 3 0; norm_num [widthAt])

theorem turned_square {L : Type} [Finite L] (r : Finset L) (ne : r.Nonempty)
    (U : L → Rot E) (big : 6000001 ≤ t)
    (near : ∀ x ∈ r, ∀ y ∈ r,
      ‖(op (U x) - op (U y))*Pᗮ.starProjection‖ ≤ 6/100000) :
    price r U ((weak big).ρ 0) ≤ 2^((18+3)*(finrank ℝ P*finrank ℝ P)) := by
  obtain ⟨a,ha⟩ := ne
  let F := fun x => (U a)⁻¹*U x
  obtain ⟨f,b,c⟩ := realization r (fun x => compression P (F x)) ((2:ℝ)^18)⁻¹
  refine cells.bound ⟨f,b.trans (compression_cost P r F 18),fun x hx y hy h eq => ?_⟩
  exact turned_recovery (A := U a) big (c _ hx _ hy h eq)
    (near _ hx _ ha) (near _ hy _ ha) (near _ hx _ hy)

theorem turn_cover {L : Type} [Finite L] (r : Finset L) (ne : r.Nonempty)
    (U : L → Rot E) (big : 6000001 ≤ t) (h : ‖D‖ ≤ 1)
    (size : ‖vec D‖^2*(power t 507)^(turns t (finrank ℝ E)) ≤ finrank ℝ E)
    (test : ∀ x ∈ r, ∀ y ∈ r, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*D‖ ≤
      (↑((turns t (finrank ℝ E)):ℕ):ℝ)*(3/100000000)) :
    ∃ k : ℕ, k*t^(turnRank t (finrank ℝ E)) ≤ finrank ℝ E ∧ price r U ((weak big).ρ 0) ≤ 2^((18+3)*(k*k)) := by
  obtain ⟨Q,qk,cut⟩ := turn_spectrum big h size
  refine ⟨_,qk,turned_square r ne U big ?_⟩
  intro x hx y hy
  let B := op (U x)-op (U y)
  have g : ‖B‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have e : B*Qᗮ.starProjection = (B-B*D)*Qᗮ.starProjection + B*(D*Qᗮ.starProjection) := by
    rw [sub_mul B (B*D),mul_assoc B D,sub_add_cancel]
  change ‖B*Qᗮ.starProjection‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) Qᗮ.starProjection_norm_le).trans (test x hx y hy)))
    ((norm_mul_le _ _).trans (mul_le_mul g cut (norm_nonneg _) (by norm_num)))).trans ?_)
  have f : ((turns t (finrank ℝ E):ℕ):ℝ) ≤ 1600 := by exact_mod_cast (turns_bound t (finrank ℝ E)).2
  linarith only [f]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Rotate the same probe list fifty times and record a single final compression. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule

set_option exponentiation.threshold 25000000

variable {t i h d k : ℕ} {big : 6000001 ≤ t} {L E : Type} [Finite L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r s : Finset L} {U : L → Rot E} {J K : E →L[ℝ] E}
  {Y : E ⊗[ℝ] E}

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [DecidableEq (Rot E)] {b : OrthonormalBasis D ℝ E} {v : (I → D) → E}

theorem turned_price [Nonempty D] (a : Ready big i h s U J K)
    (b : OrthonormalBasis D ℝ E) (ord : Fintype.card I ≤ t^493730)
    {samples : ℕ} (ys : samples ≤ 3000001) (fee : Fintype.card I*t^samples ≤ t^2094939)
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 493960))
    (u : I → Table (Fin (t^samples)) D)
    (energy : padEnergy u v ≤ 4*Fintype.card (I → Fin (t^samples)))
    (small : ∃ W : Submodule ℝ E, finrank ℝ W * t^508 ≤ finrank ℝ E ∧
      ‖defect (sampled u v) * Wᗮ.starProjection‖ ≤ (power t 4)⁻¹) :
    ∃ k : ℕ, k*t^(turnRank t (finrank ℝ E)) ≤ finrank ℝ E ∧
      price s U ((weak big).ρ 0) ≤ 2^((turns t (finrank ℝ E))*(finrank ℝ E*t^2094968)+(18+3)*(k*k)) := by
  have tp : 0 < t := by omega
  have ne := Finset.card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^4189994)).trans_le
    (a.size.trans (cost_le_card _ _ _)))
  obtain ⟨P,rank,cut⟩ := small
  have one : 1 ∈ relatives s U := by
    obtain ⟨x,hx⟩ := ne
    exact mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,inv_mul_cancel (U x)⟩
  obtain ⟨q,bd,drop⟩ := auxiliary_drops a one rank
  have bd' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tower_mono big (by decide : 493960 ≤ 493975)) (turn_positive big i h).le)
    (by positivity : (0:ℝ) ≤ 2*(q:ℝ)+1)).trans bd
  have record : ∀ W ∈ (relatives s U)^q, ∀ r ⊆ s, r.Nonempty →
      ∃ z ⊆ r, z.Nonempty ∧
        price r U ((weak big).ρ 0) ≤ 2^(finrank ℝ E*t^2094968)*price z U ((weak big).ρ 0) ∧
          ∀ x ∈ z, ∀ y ∈ z, ‖(op (U x)-op (U y))-(op (U x)-op (U y))*tilted P W‖ ≤
            3/100000000 := by
    intro W hw r inc n
    obtain ⟨z,sub,nz,keep,m⟩ := rotated_cell a b ord ys fee test u energy bd' W hw r inc n
    exact ⟨z,sub,nz,keep,fun x hx y hy => cell_difference big a.dim cut (m x hx y hy)⟩
  obtain ⟨r,_,nr,keep,X,xp,xm,cells⟩ := repeat_cells ne drop record le_rfl
  obtain ⟨k,rk,card⟩ := turn_cover r nr U big xp xm cells
  exact ⟨k,rk,keep.trans (by rw [pow_add]; exact Nat.mul_le_mul_left _ card)⟩

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A common factor of the actual block dimension occurs in both records and in the lower bound for the number of labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

/-- Pay separately for the probes and the columns left over. Both charges
contain the actual dimension, so it cancels before we use an upper bound. -/
theorem scaled_joint {d a b c : ℕ} (dp : 0 < d) (room : a+b < c) :
    d*a + b*d < d*c := by
  rw [mul_comm b,← Nat.mul_add]
  exact Nat.mul_lt_mul_of_pos_left room dp

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A large adjusted family cannot have a flat unit tensor with the stated tests and pairwise slices. The case of no remaining slots is included. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct Submodule

set_option exponentiation.threshold 25000000

variable {t i h d k : ℕ} {big : 6000001 ≤ t} {L E : Type} [Finite L]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r s : Finset L} {U : L → Rot E} {J K : E →L[ℝ] E}
  {Y : E ⊗[ℝ] E}

theorem anchor_square_budget (big : 6000001 ≤ t) (dim : d ≤ t^3000001)
    (rk : k*t^(turnRank t d) ≤ d) : k*k ≤ d*t^2094919 := by
  have tp : 0 < t := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^((turnRank t d)+(turnRank t d)) by positivity)
  rw [pow_add, mul_mul_mul_comm k k, mul_assoc d, ← pow_add, ← pow_add]
  exact (Nat.mul_le_mul rk rk).trans (Nat.mul_le_mul_left d (turns_fit big dim))

theorem recording_room (big : 6000001 ≤ t) (dp : 0 < d)
    (dim : d ≤ t^3000001) (rk : k*t^(turnRank t d) ≤ d) :
    (turns t d)*(d*t^2094968) + (18+3)*(k*k) < d*t^2094997 := by
  have p : 1 < t := by omega
  have b : (18+3)*t^2094919 ≤ t^2094971 := by
    refine (Nat.mul_le_mul (show 18+3 ≤ t by omega) le_rfl).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have c : (turns t d)*t^2094968 ≤ t^2094971 := by
    refine (Nat.mul_le_mul (show (turns t d) ≤ t from (turns_bound _ _).2.trans (by omega)) le_rfl).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have h : (turns t d)*t^2094968 + (18+3)*t^2094919 < t^2094997 :=
    ((Nat.add_le_add c b).trans
    (power_add (k := 2094974) p (by decide) (by decide))).trans_lt
      (Nat.pow_lt_pow_right p (by decide))
  refine lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (anchor_square_budget big dim rk)) _) ?_
  rw [mul_left_comm (turns t d),mul_left_comm (18+3),← Nat.mul_add]
  exact Nat.mul_lt_mul_of_pos_left h dp

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [DecidableEq (Rot E)] {b : OrthonormalBasis D ℝ E} {v : (I → D) → E}

theorem no_sample (a : Ready big i h s U J K)
    (ord : Fintype.card I ≤ t^65) (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s U) id v (blockTrack t i h*tower t 493960))
    (test : ∀ V ∈ relatives s U, TracksTest b v V (blockTrack t i h*tower t 493960))
    (pairs : ∀ j : I,
      moves (relatives s U) (fun V => congrIsometry V V) (reframe (splitAt j D) b v)
        (blockTrack t i h*tower t 493960))
    (harm : ∀ j : I, ∀ y, PairHarmonic J K (reframe (splitAt j D) b v y)) :
    False := by
  have tp : 0 < t := by omega
  have : Nonempty D := Fintype.card_pos_iff.mp
    (((by positivity : 0 < t^2094996).trans_le a.rank).trans_eq
      (Module.finrank_eq_card_basis b.toBasis))
  obtain ⟨u,near,en⟩ := mass_lists a b ord norm.le flat pairs harm
  have small := sampled_fit a norm flat fixed near
  have allowed : Fintype.card I ≤ t^493730 := ord.trans (Nat.pow_le_pow_right tp (by decide))
  have fee : Fintype.card I*t^2094864 ≤ t^2094939 := by
    refine (Nat.mul_le_mul_right _ ord).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  obtain ⟨k,rk,cost⟩ := turned_price a b allowed (by decide : 2094864 ≤ 3000001) fee test u en (tilt_discard (m := 508) big (defect_symm _ _) small)
  have dp := (by positivity : 0 < t^2094996).trans_le a.rank
  exact (a.bits.trans cost).not_gt
    (Nat.pow_lt_pow_right (by decide) (recording_room big dp a.dim rk))

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A finite model of a real tensor power. Pure tensors have the product inner product and orthogonal changes of basis lift to rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)

def mono (z : I → E) : F := ∑ x, (∏ i, ⟪z i,b (x i)⟫) • c x

theorem mono_entry (z : I → E) (x : I → D) :
    ⟪mono b c z,c x⟫ = ∏ i, ⟪z i,b (x i)⟫ := by
  classical
  simp [mono,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

theorem mono_inner (z w : I → E) :
    ⟪mono b c z,mono b c w⟫ = ∏ i, ⟪z i,w i⟫ := by
  rw [← c.sum_inner_mul_inner]
  have m (x : I → D) : ⟪c x,mono b c w⟫ = ∏ i, ⟪b (x i),w i⟫ := by
    rw [real_inner_comm,mono_entry]
    exact prod_congr rfl fun i _ => real_inner_comm _ _
  simp only [mono_entry,m,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => ⟪z i,b a⟫*⟪b a,w i⟫)]
  simp only [b.sum_inner_mul_inner]

theorem mono_norm (z : I → E) :
    ‖mono b c z‖ = ∏ i, ‖z i‖ := by
  have e : ‖mono b c z‖^2 = (∏ i, ‖z i‖)^2 := by
    rw [← real_inner_self_eq_norm_sq,mono_inner]
    simp only [real_inner_self_eq_norm_sq,prod_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)).mp e

theorem mono_basis [DecidableEq D] (x : I → D) :
    mono b c (fun i => b (x i)) = c x := by
  unfold mono
  have h (y : I → D) :
      (∏ i, ⟪b (x i),b (y i)⟫) = diag x y := by
    simp only [OrthonormalBasis.inner_eq_ite]
    exact diag_prod x y
  simp [h,diag,ite_smul]

theorem mono_orthonormal [DecidableEq D] (V : Rot E) :
    Orthonormal ℝ (fun x : I → D => mono b c (fun i => V (b (x i)))) := by
  rw [orthonormal_iff_ite]
  intro x y
  rw [mono_inner]
  simp only [V.inner_map_map,OrthonormalBasis.inner_eq_ite]
  exact diag_prod x y

variable [FiniteDimensional ℝ F] [DecidableEq D]

def liftedBasis (V : Rot E) : OrthonormalBasis (I → D) ℝ F :=
  OrthonormalBasis.mk (mono_orthonormal b c V)
    ((mono_orthonormal b c V).linearIndependent.span_eq_top_of_card_eq_finrank'
      (Module.finrank_eq_card_basis c.toBasis).symm).ge

def liftRot (V : Rot E) : Rot F := c.equiv (liftedBasis b c V) (Equiv.refl _)

theorem lift_basis (V : Rot E) (x : I → D) :
    liftRot b c V (c x) = mono b c (fun i => V (b (x i))) := by
  rw [liftRot,OrthonormalBasis.equiv_apply_basis,liftedBasis,OrthonormalBasis.coe_mk]
  rfl

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The product rotation acts on pure tensors. Evaluating a vector-valued array on the resulting tensor recovers the tests used for the probe argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)

theorem lift_pure (V : Rot E) (z : I → E) :
    liftRot b c V (mono b c z) = mono b c (fun i => V (z i)) := by
  let B := c.map (liftRot b c V)
  apply B.repr.injective
  ext x
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]
  unfold B
  rw [OrthonormalBasis.map_apply,LinearIsometryEquiv.inner_map_map,real_inner_comm _ (c x),
    mono_entry,lift_basis,real_inner_comm,mono_inner]
  simp only [V.inner_map_map]

variable [FiniteDimensional ℝ E] (v : (I → D) → E)

omit [DecidableEq D] in
theorem eval_pack (z : I → E) : mat (pack c v) (mono b c z) = test b v z := by
  unfold test
  rw [mono,map_sum]
  simp only [map_smul,pack_at]

def rotateFirst (V : Rot E) := congrIsometry V (liftRot b c V)

def entryLoss (V : Rot E) (x : I → D) :=
  test b v (fun i => V (b (x i))) - V (v x)

theorem displacement (V : Rot E) :
    ‖pack c v - rotateFirst b c V (pack c v)‖^2 = ∑ x, ‖entryLoss b v V x‖^2 := by
  rw [pair_norm (c.map (liftRot b c V))]
  refine sum_congr rfl fun x _ => ?_
  rw [OrthonormalBasis.map_apply,map_sub,sub_apply,rotateFirst,mat_action,pack_at,
    lift_basis,eval_pack,entryLoss]

theorem tracked (V : Rot E) {ε : ℝ}
    (fixed : 2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε) :
    TracksTest b v V ε := by
  intro z h
  let W := liftRot b c V
  have a : ‖mat (pack c v - rotateFirst b c V (pack c v))‖ ≤ ε :=
    (mat_op _).trans (by linarith only [fixed,norm_nonneg (pack c v - rotateFirst b c V (pack c v))])
  have p := (norm_nonneg _).trans a
  have e : ‖W (mono b c z)‖ ≤ (Fintype.card D : ℝ)^Fintype.card I := by
    rw [W.norm_map,mono_norm]
    exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h i)).trans_eq
      (by rw [prod_const,card_univ])
  have q := (mat (pack c v - rotateFirst b c V (pack c v))).le_opNorm (W (mono b c z))
  have l := q.trans (mul_le_mul a e (norm_nonneg _) p)
  unfold W at l
  rwa [map_sub,sub_apply,rotateFirst,mat_action,eval_pack,lift_pure,eval_pack,norm_sub_rev] at l

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Regrouping one input with the output leaves the norm of the displacement unchanged. This works for each input and the same tensor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (j : I) (b : OrthonormalBasis D ℝ E)
  (c : OrthonormalBasis ({i // i ≠ j} → D) ℝ F) (v : (I → D) → E)

theorem eval_slice (z : I → E) :
    mat (mat (slice (splitAt j D) b c v) (mono b c (fun l => z l))) (z j) =
      test b v z := by
  rw [mat_slice,slice_assoc,pack,map_sum,_root_.sum_apply,test]
  rw [← (splitAt j D).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply,mat_pure,InnerProductSpace.rankOne_apply,
    OrthonormalBasis.tensorProduct_apply',real_inner_comm,inner_tmul,mono_entry]
  change (⟪z j,b (x j)⟫ * ∏ l : {i // i ≠ j}, ⟪z l,b (x l)⟫) • v x = _
  rw [← prod_subtype (univ.erase j) (p := fun i => i ≠ j) (by simp)
    (fun i => ⟪z i,b (x i)⟫),mul_prod_erase _ (fun i => ⟪z i,b (x i)⟫) (mem_univ j)]

variable [DecidableEq D]

theorem slice_entry (V : Rot E) (x : I → D) :
    let S := slice (splitAt j D) b c v
    let W := liftRot b c V
    let p := splitAt j D x
    mat (mat (S-congrIsometry (congrIsometry V V) W S) (W (c p.2))) (V (b p.1)) =
      entryLoss b v V x := by
  dsimp only
  rw [map_sub,sub_apply,mat_action,map_sub,sub_apply,mat_action,lift_basis]
  change mat (mat (slice (splitAt j D) b c v)
      (mono b c (fun l => V (b (x l))))) (V (b (x j))) - _ = _
  rw [eval_slice j b c v (fun i => V (b (x i))),slice,pack_at,reframe,pack_at,
    Prod.eta (splitAt j D x),Equiv.symm_apply_apply]
  rfl

theorem slice_displacement (V : Rot E) :
    let S := slice (splitAt j D) b c v
    ‖S-congrIsometry (congrIsometry V V) (liftRot b c V) S‖^2 =
      ∑ x, ‖entryLoss b v V x‖^2 := by
  dsimp only
  rw [pair_norm (c.map (liftRot b c V))]
  simp_rw [pair_norm (b.map V),OrthonormalBasis.map_apply]
  rw [sum_comm,← Fintype.sum_prod_type' (fun a y =>
    ‖mat (mat (slice (splitAt j D) b c v -
      congrIsometry (congrIsometry V V) (liftRot b c V) (slice (splitAt j D) b c v))
        (liftRot b c V (c y))) (V (b a))‖^2)]
  symm
  refine Fintype.sum_equiv (splitAt j D) _ _ fun x => ?_
  exact congrArg (fun z : E => ‖z‖^2) (slice_entry j b c v V x).symm

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! A single nearly fixed tensor cannot be harmonic in every pair involving the distinguished slot while its first covariance is flat. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct

set_option exponentiation.threshold 25000000

variable {I D E F L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {v : (I → D) → E} {T : E ⊗[ℝ] F} {ε : ℝ}

def FirstHarmonic (J K : E →L[ℝ] E) (T : E ⊗[ℝ] F) :=
  ∀ j : I, ∀ y, PairHarmonic J K
    (reframe (splitAt j D) b (fun x => mat T (c x)) y)

theorem regroup_moves (s : Finset (Rot E))
    (f : ∀ V ∈ s, 2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε) (j : I) :
    moves s (fun V => congrIsometry V V) (reframe (splitAt j D) b v) ε := by
  let W := EuclideanSpace ℝ ({i // i ≠ j} → D)
  let d : OrthonormalBasis ({i // i ≠ j} → D) ℝ W :=
    EuclideanSpace.basisFun _ _
  refine ⟨W,inferInstance,inferInstance,inferInstance,d,fun V hV => ⟨liftRot b d V,?_⟩⟩
  refine le_trans ?_ (f V hV)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact ((slice_displacement j b d v V).trans (displacement b c v V).symm).le

variable {t i h : ℕ} {big : 6000001 ≤ t}
  [Finite L] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}

theorem no_flat (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^65)
    (norm : ‖T‖ = 1) (flat : (finrank ℝ E : ℝ)*‖marginal T‖ ≤ 10)
    (harm : FirstHarmonic b c J K T) :
    ∃ V ∈ relatives s U,
      blockTrack t i h*tower t 493960 < 2*‖T-rotateFirst b c V T‖ := by
  by_contra! fixed
  let v := fun x => mat T (c x)
  have p : pack c v = T := rebuild c _
  have m : ∑ x, ‖v x‖^2 = 1 := by rw [← pack_norm c,p,norm,one_pow]
  have f (V) (hV : V ∈ relatives s U) :
      2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ blockTrack t i h*tower t 493960 := by
    rw [p]
    exact fixed V hV
  rw [← p,pack_cov] at flat
  exact no_sample a ord m flat ⟨F,inferInstance,inferInstance,inferInstance,c,fun V hV => ⟨liftRot b c V,f V hV⟩⟩
    (fun V hV => tracked b c v V (f V hV)) (regroup_moves b c _ f) harm

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! After a spectral cut on a harmonic tensor, the component in the insertion space is small and very flat. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {D : E →L[ℝ] E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

def Spread (L : Submodule ℝ (E ⊗[ℝ] F)) (l : ℝ) :=
  ∀ H ∈ L, √(finrank ℝ E:ℝ)*‖mat H‖ ≤ l*‖H‖

theorem Spread.projection (a : Spread L l) (rank : finrank ℝ P ≤ r)
    (lp : 1 ≤ l) (fit : 20*l^2*√(r:ℝ) ≤ √(finrank ℝ E:ℝ))
    (h : H ∈ L) : l*‖firstOp P.starProjection H‖ ≤ ‖H‖/20 := by
  have p := zero_le_one.trans lp
  have w : √(finrank ℝ P:ℝ) ≤ √(r:ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr rank)
  refine (mul_le_mul_of_nonneg_left (first_rank _ _) p).trans ?_
  have q := a H h
  have f := (mul_le_mul_of_nonneg_right fit (norm_nonneg (mat H))).trans q
  have e := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 20*l^2)
  have v := (mul_le_mul_of_nonneg_right e (norm_nonneg (mat H))).trans f
  apply le_of_mul_le_mul_left _ (show 0 < l by linarith)
  linarith

theorem projection_pair (hz : Z ∈ Lᗮ) (P : Submodule ℝ E)
    (hw : W = firstOp Pᗮ.starProjection Z) (hh : H = L.starProjection W) :
    ‖H‖^2 = -⟪firstOp P.starProjection H,Z⟫ := by
  have h : H ∈ L := hh.symm ▸ (show L.starProjection W ∈ L from (L.orthogonalProjectionOnto W).prop)
  have v : ⟪H,W⟫ = ‖H‖^2 := by rw [hh,proj_inner]
  rw [← v,hw,first_orth,inner_sub_right,(mem_orthogonal _ _).mp hz _ h,zero_sub,first_move]

theorem Spread.return_bound (a : Spread L l) (rank : finrank ℝ P ≤ r)
    (lp : 1 ≤ l) (fit : 20*l^2*√(r:ℝ) ≤ √(finrank ℝ E:ℝ))
    (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z) (hh : H = L.starProjection W) :
    l * ‖H‖ ≤ 1/20 := by
  have h : H ∈ L := hh.symm ▸ (show L.starProjection W ∈ L from (L.orthogonalProjectionOnto W).prop)
  have q := a.projection rank lp fit h
  by_cases z : H = 0
  · rw [z,norm_zero,mul_zero]; norm_num
  have v : ‖H‖^2 ≤ ‖firstOp P.starProjection H‖ := by
    rw [projection_pair hz P hw hh]
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) norm)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  linarith only [q,mul_le_mul_of_nonneg_left v (zero_le_one.trans lp)]

theorem Spread.return_flat (a : Spread L l) (rank : finrank ℝ P ≤ r)
    (lp : 1 ≤ l) (fit : 20*l^2*√(r:ℝ) ≤ √(finrank ℝ E:ℝ))
    (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z)
    (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2) :
    ‖L.starProjection W‖ ≤ 1/20 ∧
      √(finrank ℝ E:ℝ)*‖mat (Lᗮ.starProjection W)‖ ≤ 8/5 := by
  have k := a.return_bound rank lp fit hz norm hw rfl
  refine ⟨(le_mul_of_one_le_left (norm_nonneg _) lp).trans k,?_⟩
  rw [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,map_sub]
  have v := (a (L.starProjection W) (L.orthogonalProjectionOnto W).prop).trans k
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add flat v).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! Control both the operator norm and the restriction to a low-dimensional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap TensorProduct
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T W : E ⊗[ℝ] F} {P Q : Submodule ℝ E} {D : E →L[ℝ] E} {θ ε : ℝ}

variable {L : Submodule ℝ (E ⊗[ℝ] F)} {H Z : E ⊗[ℝ] F} {l : ℝ} {r : ℕ}

def StableSpread (L : Submodule ℝ (E ⊗[ℝ] F)) (l : ℝ) (r : ℕ) :=
  Spread L l ∧ ∀ P : Submodule ℝ E, finrank ℝ P ≤ r →
    ∀ H ∈ L, l*‖firstOp P.starProjection H‖ ≤ ‖H‖/20

theorem StableSpread.return_bound (a : StableSpread L l r) (rank : finrank ℝ P ≤ r)
    (lp : 1 ≤ l)
    (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z) (hh : H = L.starProjection W) :
    l * ‖H‖ ≤ 1/20 := by
  have h : H ∈ L := hh.symm ▸ (show L.starProjection W ∈ L from (L.orthogonalProjectionOnto W).prop)
  have q := a.2 P rank H h
  by_cases z : H = 0
  · rw [z,norm_zero,mul_zero]; norm_num
  have v : ‖H‖^2 ≤ ‖firstOp P.starProjection H‖ := by
    rw [projection_pair hz P hw hh]
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) norm)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  linarith only [q,mul_le_mul_of_nonneg_left v (zero_le_one.trans lp)]

theorem StableSpread.return_flat (a : StableSpread L l r) (rank : finrank ℝ P ≤ r)
    (lp : 1 ≤ l)
    (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z)
    (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2) :
    ‖L.starProjection W‖ ≤ 1/20 ∧
      √(finrank ℝ E:ℝ)*‖mat (Lᗮ.starProjection W)‖ ≤ 8/5 := by
  have k := a.return_bound rank lp hz norm hw rfl
  refine ⟨(le_mul_of_one_le_left (norm_nonneg _) lp).trans k,?_⟩
  rw [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,map_sub]
  have v := (a.1 (L.starProjection W) (L.orthogonalProjectionOnto W).prop).trans k
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add flat v).trans (by norm_num)

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! The part remaining after the spectral cut must contract by a fixed factor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

def InPlace (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    (s : Finset A) (U : A → Rot E) (T : E ⊗[ℝ] F) (ε : ℝ) :=
  ∀ V ∈ relatives s U, ‖T - rotateFirst b c V T‖ ≤ ε

def BlockStable (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    (s : Finset A) (U : A → Rot E) (L : Submodule ℝ (E ⊗[ℝ] F)) :=
  ∀ V ∈ relatives s U, ∀ X, L.starProjection (rotateFirst b c V X) =
    rotateFirst b c V (L.starProjection X)

omit [Finite A] in
theorem BlockStable.project (a : BlockStable b c s U L) (f : InPlace b c s U T ε) :
    InPlace b c s U (L.starProjection T) ε := by
  intro V hV
  rw [← a V hV,← map_sub]
  exact (L.norm_starProjection_apply_le _).trans (f V hV)

omit [Finite A] in
theorem BlockStable.orth (a : BlockStable b c s U L) : BlockStable b c s U Lᗮ := by
  intro V hV X
  simp only [L.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,map_sub,a V hV]

omit [DecidableEq (Rot E)] in
theorem renorm_flat (high : 3/5 < ‖T‖) (flat : √(finrank ℝ E:ℝ)*‖mat T‖ ≤ 8/5) :
    (finrank ℝ E:ℝ)*‖marginal (‖T‖⁻¹ • T)‖ ≤ 10 := by
  have p : 0 < ‖T‖ := by linarith
  rw [marginal_norm,map_smul,norm_smul,norm_inv,Real.norm_of_nonneg p.le,mul_pow,inv_pow,
    mul_comm _ (‖mat T‖^2),← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have q := pow_le_pow_left₀ (by positivity) flat 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at q
  nlinarith

theorem return_small (a : Ready big i h s U J K) (ord : Fintype.card I ≤ t^65)
    (stable : BlockStable b c s U L) (kill : ∀ X ∈ Lᗮ, FirstHarmonic b c J K X)
    (spread : StableSpread L (power t 920) (t^(splitSize t (finrank ℝ E))))
    (rank : finrank ℝ P ≤ t^(splitSize t (finrank ℝ E))) (hz : Z ∈ Lᗮ) (norm : ‖Z‖ ≤ 1)
    (hw : W = firstOp Pᗮ.starProjection Z) (flat : √(finrank ℝ E:ℝ)*‖mat W‖ ≤ 3/2)
    (fixed : InPlace b c s U W ε) (cost : 4*ε ≤ blockTrack t i h*tower t 493960) :
    ‖W‖ ≤ 2/3 := by
  obtain ⟨small,low⟩ := spread.return_flat rank (power_one big _)
    hz norm hw flat
  let X := Lᗮ.starProjection W
  have fn : InPlace b c s U X ε := (stable.orth b c).project b c fixed
  have goal : ‖X‖ ≤ 3/5 := by
    by_contra! high
    have p : 0 < ‖X‖ := by linarith
    have harm := kill _ (Lᗮ.smul_mem (‖X‖⁻¹) (show X ∈ Lᗮ from (Lᗮ.orthogonalProjectionOnto W).prop))
    obtain ⟨V,hV,bad⟩ := no_flat b c a ord
      (by rw [norm_smul,norm_inv,Real.norm_of_nonneg p.le,inv_mul_cancel₀ p.ne'])
      (renorm_flat high low) harm
    rw [map_smul,← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg p.le,
      mul_left_comm,lt_inv_mul_iff₀ p] at bad
    have k := fn V hV
    have n := ((norm_nonneg _).trans k)
    nlinarith only [k,n,bad,high,cost]
  have eq : X = W-L.starProjection W := by unfold X; rw [L.starProjection_orthogonal]; rfl
  rw [eq] at goal
  linarith only [goal,small,norm_le_norm_sub_add W (L.starProjection W)]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end

/-! One contraction step for a stable space with the required spreading and harmonicity properties. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.TightEnd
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

set_option exponentiation.threshold 25000000
variable {A I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {t i h : ℕ} {big : 6000001 ≤ t} [Finite A] [DecidableEq (Rot E)]
  {s : Finset A} {U : A → Rot E} {J K : E →L[ℝ] E}

theorem removal_factor {n : ℕ} (big : 6000001 ≤ t) (dim : n ≤ t^3000001) :
    4*(1+8*(n:ℝ)^4) ≤ tower t 5 := by
  let B := tower t 4
  have p : 1 ≤ B := tower_one _ _
  have q : 36 ≤ B := (by norm_num : (36:ℝ) ≤ 80000).trans (tower_big big 4 (by decide))
  have k : (n:ℝ)^4 ≤ B^4 :=
    pow_le_pow_left₀ (by positivity) (strong_dim big dim 4 (by decide)) _
  refine le_trans ?_ (tower_raise big (by decide : 4 < 5) (by omega : 5 ≤ t))
  change _ ≤ B^5
  rw [pow_succ' B 4]
  linarith only [k,one_le_pow₀ p (n := 4),mul_le_mul_of_nonneg_right q (show 0 ≤ B^4 by positivity)]

theorem removal_limit (big : 6000001 ≤ t) (st : h ≤ 2) (i : ℕ) :
    blockTrack t i h*tower t 493960 ≤ (outer big).τ i-4*blockTrack t i h := by
  let B := tower t 494035
  have a := (block_δ big i).le.trans (block_base big i h)
  have p : 1 ≤ B := tower_one _ _
  have e : 20*B^6*blockTrack t i h ≤ (outer big).τ i :=
    (stepError_hold (le_trans (by norm_num) (tower_big big 494035 (by decide)))
      (block_δ big i).le (block_limit big i) st).2
  rw [le_sub_iff_add_le,mul_comm,← add_mul]
  refine (mul_le_mul_of_nonneg_right ?_ a).trans e
  have k : tower t 493960 ≤ B := tower_mono big (by decide)
  linarith only [k,one_le_pow₀ p (n := 6),le_self_pow₀ p (by decide : 6 ≠ 0)]

end Sketch
end BGT.Gap.Power.Rotations.TightEnd
end
