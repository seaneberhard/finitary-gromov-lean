/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PowerGap.Budgets
public import PowerGap.Cap
public import PowerGap.CornerCost
public import PowerGap.LateBudget
public import PowerGap.PilotPrelude
public import PowerGap.RankDepth
public import PowerGap.RankPacking
public import PowerGap.StrongStages
public import PowerGap.SuccinctDeepPrelude
public import PowerGap.SuccinctLastPassOrbitExclusion
public import PowerGap.SuccinctLastPassSelect

/-! A variable rank threshold. The fixed schedule supplies the tolerances for all blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

set_option exponentiation.threshold 2500000

variable {t i j d : ℕ}


def splitAt (e : ℕ) := if 900001 < e then 844107 else
  max 815701 (min (e-2050) (816691+(e-817751)/3))
def blockRank (e : ℕ) := splitAt (e-1)
def splitSize (t d : ℕ) := splitAt (Nat.log t d)
def stageCount (t : ℕ) := t^17911

def outer (big : 6000001 ≤ t) :
    Schedule (t^900001) (t^1717752) (t^882090) (t^1633272) :=
  geometric (j := stageCount t) (z := 2^(t^330363)) (D := 31/8)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (adjusted_power_room big (by decide))
    (by unfold stageCount;rw [← pow_add])
    (adjusted_huge_ratio big _ (by decide)) (by norm_num)

theorem stageCount_range (big : 6000001 ≤ t) (hi : i < stageCount t) :
    0 ≤ (outer big).τ i ∧ (outer big).τ i ≤ 1/80000 := by
  have tp : 1 ≤ t := by omega
  have np : 1 ≤ t^900001 := one_le_pow₀ tp
  have np' : 1 ≤ (↑(t^900001:ℕ):ℝ) := by exact_mod_cast np
  refine ⟨by change 0 ≤ cut (stageCount t) (2^(t^330363)) i; unfold cut; positivity,
    (cut_small np (adjusted_huge_ratio big 330363 (by decide)) hi).trans ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) np')

theorem splitSize_lo (t d : ℕ) : 815701 ≤ splitSize t d := by
  unfold splitSize splitAt
  split <;> omega

theorem splitSize_hi (t d : ℕ) : splitSize t d ≤ 844107 := by
  unfold splitSize splitAt
  split <;> omega

theorem splitAt_mono : Monotone splitAt := by
  intro i k h
  unfold splitAt
  split_ifs <;> omega

theorem blockRank_steps : RankSteps blockRank := by
  intro j k jk
  unfold blockRank splitAt
  split_ifs <;> omega

theorem blockRank_base (e : ℕ) : 815701 ≤ blockRank e := by
  unfold blockRank splitAt
  split <;> omega

theorem blockRank_budget {e : ℕ} (lo : 817749 ≤ e) (hi : e ≤ 900001) :
    blockRank e + 1 < e ∧ blockRank e + blockRank e + 1 ≤ e+817749 := by
  unfold blockRank splitAt
  split <;> omega

theorem split_room (big : 6000001 ≤ t) (dim : t^817748 ≤ d) :
    splitSize t d + 2047 ≤ Nat.log t d := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) dim
  unfold splitSize splitAt
  split <;> omega

theorem split_power (big : 6000001 ≤ t) (dim : t^817748 ≤ d) {k : ℕ}
    (fit : k ≤ splitSize t d + 2047) : t^k ≤ d := by
  have p := (pow_pos (by omega : 0 < t) _).trans_le dim
  exact (Nat.pow_le_pow_right (by omega : 0 < t) (fit.trans (split_room big dim))).trans
    (Nat.pow_log_le_self t p.ne')

theorem stage_total (big : 6000001 ≤ t) : stageCount t + 2 ≤ t^17912 := by
  have p : 1 ≤ t := by omega
  have a : 1 ≤ t^17911 := one_le_pow₀ p
  exact le_trans (by unfold stageCount; omega : stageCount t+2 ≤ 4*t^17911)
    ((Nat.mul_le_mul_right _ (show 4 ≤ t by omega)).trans_eq (pow_succ' _ _).symm)

end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! Bounding the remaining tolerance cost by the 415/1000 power of the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

set_option exponentiation.threshold 2500000

variable {u d e : ℕ}

theorem rank_entry (big : 6000001 ≤ u) (d : ℕ)
    (limit : u^1717752 ≤ 32*u^900001*d) : u^817749 ≤ d := by
  have p : 0 < u := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*u^900001)
  apply le_trans _ limit
  calc
    _ ≤ u*u^900001*u^817749 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = u^(900001+1+817749) := by rw [← pow_succ',← pow_add]
    _ ≤ u^1717752 := Nat.pow_le_pow_right p (by decide)

theorem rank_time (big : 6000001 ≤ u) (lo : 817749 ≤ e) (hi : e ≤ 900001)
    (x : Nat.log u d = e) : blockDepth u blockRank d + 2 ≤ u^(e+2-blockRank e) := by
  have room := blockRank_budget lo hi
  have a := depth_digits (a := blockRank) (by omega) x
  have p : 1 ≤ u^(e+1-blockRank e) := one_le_pow₀ (by omega)
  unfold blockDepth
  dsimp only
  rw [x,show e+2-blockRank e = (e+1-blockRank e)+1 by omega,pow_succ']
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show e+4 ≤ u by omega))
  rw [show e+4=e+1+3 by omega,add_mul _ 3]
  omega

theorem rank_volume (big : 6000001 ≤ u) {m : ℕ} (pos : 0 < m) (dim : d ≤ m)
    (limit : m*u^817751 ≤ 16*d^2) : u^817749 ≤ d := by
  have tp : 0 < u := by omega
  have p : 0 < d := by
    by_contra! h
    rw [show d=0 by omega] at limit
    have a : 0 < m*u^817751 := by positivity
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at limit
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 16*d)
  calc
    _ = d*(16*u^817749) := by ring
    _ ≤ d*(u*u^817749) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ m*u^817751 := by
      rw [← pow_succ']
      exact Nat.mul_le_mul dim (Nat.pow_le_pow_right tp (by decide))
    _ ≤ _ := limit.trans_eq (by ring)


end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! Applying the dimension-dependent rank test at every adjusted scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 300000000

variable {t u d : ℕ}


end Sketch
end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! At the selected depth the rank threshold is evaluated one dimension level below the block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 2500000

variable {t i j d : ℕ}

theorem width_eighth {n r : ℕ} (np : 0 < n) (rp : 8 ≤ r) (space : i*r < n) :
    (i:ℝ)/(n:ℝ) ≤ 1/8 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast (Nat.mul_le_mul_left _ rp).trans space.le

theorem outer_width (big : 6000001 ≤ t) (space : i*t^882090 < t^900001) :
    15/40000 ≤ (outer big).ρ i := by
  have p : 1 ≤ t := by omega
  have z := width_eighth (pow_pos p _) ((by omega : 8 ≤ t).trans
    (le_self_pow₀ p (by decide))) space
  change 15/40000 ≤ widthAt (t^900001) (31/8) i
  unfold widthAt
  linarith only [z]

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

def Pressure (big : 6000001 ≤ t) (i : ℕ) (s : Finset I) (A : I → Rot F) (c : ℝ) :=
  ∀ q : ℕ, 2*q ≤ 2^(t^817727) →
    Cap s A q (2^(t^1978227))
      (2*(c*(q:ℝ)*(outer big).δ i+(((2^(t^817727):ℕ):ℝ)^100)⁻¹))

structure SecondBlock (big : 6000001 ≤ t) (i r : ℕ) (ρ : ℝ) (s : Finset I)
    (A : I → Rot F) : Prop where
  dim : finrank ℝ F ≤ t^900001
  index : i < stageCount t
  rank : t^817749 ≤ finrank ℝ F
  range : r = blockRank (Nat.log t (finrank ℝ F))
  width : 15/40000 ≤ ρ
  bits : 2^(2*(finrank ℝ F*t^817749)) ≤ price s A ρ
  stable : NoSplitAfter s A (t^r) (3*t^1633242) ρ ((outer big).τ i)
  control : Pressure big i s A 4

omit [DecidableEq (Rot F)] in
theorem second_stable {m n p k : ℕ} {plan : Schedule n m p (t^1633272)}
    (big : 6000001 ≤ t) (stop : ¬ RankSplit plan (t^815701) t blockRank k s A) :
    NoSplitAfter s A (t^blockRank (Nat.log t (finrank ℝ F))) (3*t^1633242) (plan.ρ k) (plan.τ k) := by
  have price : 3*t^1633242 ≤ splitPrice n m (t^815701) (t^1633272) (finrank ℝ F) := by
    refine le_trans ?_ split_base
    exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  exact fun u sub keep b base P l k a c => stop ⟨u,sub,
    keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) price)),b,base,P,l,k,a,c⟩

omit [Finite I] [FiniteDimensional ℝ F] in
theorem Pressure.weaken (ctrl : Pressure big i s A 2) : Pressure big i s A 4 := by
  have p : 0 ≤ (outer big).δ i := by
    change 0 ≤ gap (stageCount t) (2^(t^330363)) _
    unfold gap
    positivity
  intro q hq v sub sep
  apply ctrl q hq v sub
  intro X hx Y hy ne
  exact lt_of_le_of_lt (by linarith only [mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) p])
    (sep X hx Y hy ne)

end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! The stopping block has the required density at its chosen threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 2500000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

theorem rank_stop (dim : finrank ℝ F ≤ t^900001) (idx : i < stageCount t)
    (bits : t^1717752 ≤ 32*t^900001*finrank ℝ F)
    (dens : Dense (t^900001) (t^1717752) (t^815701)
      (finrank ℝ F) (price s A ((outer big).ρ i)))
    (stop : ¬ RankSplit (outer big) (t^815701) t blockRank i s A) (ctrl : Pressure big i s A 2) :
    SecondBlock big i (blockRank (Nat.log t (finrank ℝ F))) ((outer big).ρ i) s A := by
  have p : 0 < t := by omega
  have hi : i*t^882090 < t^900001 := by
    refine (Nat.mul_lt_mul_of_pos_right idx (by positivity : 0 < t^882090)).trans_eq ?_
    unfold stageCount
    rw [← pow_add]
  have width := outer_width big hi
  exact ⟨dim,idx,rank_entry big _ bits,rfl,by linarith only [width],
    dens.linear_bits big (by decide),second_stable big stop,ctrl.weaken⟩

end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! Scalar stages for either split threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 2500000

variable {t i j d : ℕ}

variable {n : ℕ}

def blockTrack (t i h : ℕ) := stepError (gap (stageCount t) (tower t 330363) i) (tower t 330353) h
theorem block_limit (big : 6000001 ≤ t) (i : ℕ) :
    (outer big).δ i*(tower t 330353)^24 ≤ (outer big).τ i := by
  let z := tower t 330363
  let B := tower t 330353
  change gap _ z i*B^24 ≤ cut _ z i
  have zp : 0 < z := tower_pos _ _
  have b : 3 ≤ B := le_trans (by norm_num) (tower_big big 330353 (by decide))
  have fit : 3*B^24 ≤ z := (mul_le_mul_of_nonneg_right b
    (by positivity : 0 ≤ B^24)).trans
      ((pow_succ' B 24).symm.le.trans (tower_raise big (by decide) (by omega)))
  rw [gap_exact zp,mul_right_comm]
  apply mul_le_of_le_one_left (by unfold cut; positivity)
  rw [div_mul_eq_mul_div,div_le_one zp]
  exact fit


theorem block_δ (big : 6000001 ≤ t) (i : ℕ) : 0 < (outer big).δ i := by
  change 0 < gap _ (tower t 330363) i
  have p := tower_pos t 330363
  unfold gap
  positivity

def blockStages (r : ℕ) (big : 6000001 ≤ t) (dim : n ≤ t^900001) (hi : i < stageCount t) :
    Stages n (t^r) ((outer big).τ i) :=
  scaleStages (pow_pos (by omega : 0 < t) _) (tower_one t 4) (adjusted_dim big dim 4 (by decide))
    (le_trans (by norm_num) (tower_big big 330353 (by decide)))
    (tower_raise big (by decide) (by omega)) (block_δ big i).le (block_limit big i)
    ((stageCount_range big hi).2.trans (by norm_num))


theorem block_base (big : 6000001 ≤ t) (i h : ℕ) :
    (outer big).δ i ≤ blockTrack t i h :=
  le_mul_of_one_le_right (block_δ big i).le (one_le_pow₀ (one_le_pow₀ (tower_one _ _)))

theorem block_width {ρ : ℝ} (big : 6000001 ≤ t) (hi : i < stageCount t)
    (w : 7/20000 ≤ ρ) {h : ℕ} (low : h ≤ 2) :
    (weak big).ρ 0 + 4*blockTrack t i h + ((2:ℝ)^18)⁻¹ ≤ ρ := by
  have b := tower_big big 330353 (by decide)
  have a := stepError_hold (le_trans (by norm_num) b) (block_δ big i).le (block_limit big i) low
  have l := (stageCount_range big hi).2
  have u : (weak big).ρ 0 = 3/10000 := by
    change widthAt (t^300000) 3 0 = _
    norm_num [widthAt]
  have e : blockTrack t i h ≤ 1/1600000 := by
    change stepError ((outer big).δ i) (tower t 330353) h ≤ _
    linarith only [a.1,a.2,l]
  linarith only [w,u,e]

def adjustedWidth (t i h q : ℕ) : ℝ :=
  16*(q:ℝ)*blockTrack t i h + 2*(((2^(t^817727):ℕ):ℝ)^100)⁻¹

end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! After a scalar restriction, the discarded corner is affordable at the prescribed rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 2500000

variable {t i j d : ℕ}


variable {v r h : ℕ}

theorem second_price (big : 6000001 ≤ t) (rank : t^v ≤ d) (lo : 817749 ≤ v)
    (fit : r+r+1 ≤ v+817749) (low : h ≤ 2) :
    h*t^1633242+(18+3)*(h*t^r*(h*t^r)) ≤ d*t^817749 := by
  have tp : 0 < t := by omega
  have first : 2*(h*t^1633242) ≤ t^v*t^817749 := by
    rw [← mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (by omega : 2*h ≤ t)).trans
      ((pow_succ' t 1633242).symm.le.trans (Nat.pow_le_pow_right tp (by omega)))
  have last : 2*((18+3)*(h*t^r*(h*t^r))) ≤ t^v*t^817749 := by
    rw [show 2*((18+3)*(h*t^r*(h*t^r))) = (42*h*h)*(t^r*t^r) by ring,
      ← pow_add,← pow_add]
    have b : 42*h*h ≤ t := by
      have u := Nat.mul_le_mul (Nat.mul_le_mul_left 42 low) low
      omega
    exact (Nat.mul_le_mul_right _ b).trans
      ((pow_succ' t _).symm.le.trans (Nat.pow_le_pow_right tp fit))
  exact le_trans (by omega : h*t^1633242+(18+3)*(h*t^r*(h*t^r)) ≤ t^v*t^817749)
    (Nat.mul_le_mul_right _ rank)

theorem second_room (big : 6000001 ≤ t) (rank : t^v ≤ d) (fit : r < v) :
    3*t^r ≤ d := by
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' t r).symm.le.trans ((Nat.pow_le_pow_right (by omega) fit).trans rank))

theorem second_left (big : 6000001 ≤ t) {n a : ℕ} (rank : t^(a+1) ≤ d) (fit : r < a)
    (low : h ≤ 2) (loss : d ≤ n+h*t^r) : t^a ≤ n := by
  have p : 0 < t := by omega
  have b : h*t^r ≤ t^a :=
    (Nat.mul_le_mul_right _ (low.trans (by omega : 2 ≤ t))).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right p fit))
  have c := power_add (k := a+1) (a := a) (b := a) (by omega : 2 ≤ t)
    (by omega) (by omega)
  omega

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ}
variable [DecidableEq (Rot F)]

theorem SecondBlock.scale (a : SecondBlock big i r ρ s A) :
    let e := Nat.log t (finrank ℝ F)
    t^e ≤ finrank ℝ F ∧ 817749 ≤ e ∧ r + 1 < e ∧ r + r + 1 ≤ e + 817749 := by
  have p : 1 < t := by omega
  have lo := Nat.le_log_of_pow_le p a.rank
  have hi := (Nat.log_mono_right (b := t) a.dim).trans_eq (Nat.log_pow p 900001)
  have pos : 0 < finrank ℝ F := (pow_pos (by omega : 0 < t) _).trans_le a.rank
  rw [a.range]
  exact ⟨Nat.pow_log_le_self _ pos.ne',lo,blockRank_budget lo hi⟩

theorem SecondBlock.room (a : SecondBlock big i r ρ s A) : 3*t^r ≤ finrank ℝ F := by
  obtain ⟨base,_,low,_⟩ := a.scale
  exact second_room big base (by omega)

theorem SecondBlock.price (a : SecondBlock big i r ρ s A) (low : h ≤ 2) :
    h*t^1633242+(18+3)*(h*t^r*(h*t^r)) ≤ finrank ℝ F*t^817749 := by
  obtain ⟨base,lo,_,fit⟩ := a.scale
  exact second_price big base lo fit low

theorem SecondBlock.remaining (a : SecondBlock big i r ρ s A) (low : h ≤ 2)
    (high : t^824027 ≤ finrank ℝ F) (loss : finrank ℝ F ≤ d+h*t^r) :
    t^824026 ≤ d ∧ t^r ≤ t^(splitSize t d) := by
  obtain ⟨base,lo,small,_⟩ := a.scale
  have p : 1 < t := by omega
  let e := Nat.log t (finrank ℝ F)
  have z : t^(e-1) ≤ d :=
    second_left big (by rw [show e-1+1 = e by unfold e;omega]; exact base)
      (by unfold e;omega) low loss
  have lower := Nat.le_log_of_pow_le p high
  refine ⟨(Nat.pow_le_pow_right (by omega) (by unfold e;omega)).trans z,?_⟩
  rw [a.range]
  exact Nat.pow_le_pow_right (by omega) (splitAt_mono (Nat.le_log_of_pow_le p z))

end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! A smaller average gcd loss at an explicit larger starting parameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 1200000

theorem cutoff_exists : ∃ x : ℕ, x = 2^360 := ⟨_,rfl⟩
def primeCutoff : ℕ := Classical.choose cutoff_exists
theorem primeCutoff_eq : primeCutoff = 2^360 := Classical.choose_spec cutoff_exists

/-- Keep the very large but explicit threshold out of kernel reduction. -/
theorem base_exists : ∃ x : ℕ, x = 6000001 + 2^primeCutoff := ⟨_,rfl⟩

def divisorBase : ℕ := Classical.choose base_exists

theorem divisorBase_eq : divisorBase = 6000001 + 2^primeCutoff :=
  Classical.choose_spec base_exists

theorem divisorBase_start : 6000001 ≤ divisorBase :=
  divisorBase_eq.symm ▸ Nat.le_add_right _ _

namespace Spectrum

theorem dividend_factor {p : ℕ} (prime : 2 ≤ p) (a : ℕ) :
    (a+1)^360 ≤ (if p < primeCutoff then 2^3240 else 1) * p^a := by
  split
  · let r := a/360
    have low : a+1 ≤ 2^9*2^r := by
      have u : a+1 ≤ 360 * (r+1) := by unfold r; omega
      exact u.trans (Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self (n := r)))
    refine (Nat.pow_le_pow_left low 360).trans ?_
    rw [mul_pow,← pow_mul,← pow_mul]
    refine Nat.mul_le_mul (by rfl) ?_
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self a 360)).trans
      (Nat.pow_le_pow_left prime a)
  · rename_i big
    rw [one_mul]
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a) : a+1 ≤ 2^a) 360).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (primeCutoff_eq.ge.trans (le_of_not_gt big)) _

private theorem count_minor_primes (S : Finset ℕ) (m a : ℕ) :
    (∏ p ∈ S, if p < m then 2^a else (1:ℕ)) ≤ 2^(a*m) := by
  have h : S.filter (· < m) ⊆ range m := by
    intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  rw [← prod_filter,prod_const,← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (by simpa using card_le_card h))

theorem divisor_degree {q : ℕ} (hq : q ≠ 0) :
    q.divisors.card^360 ≤ 2^(3240*primeCutoff)*q := by
  rw [Nat.card_divisors hq,← prod_pow]
  refine (prod_le_prod (f := fun p => (q.factorization p+1)^360) (s := q.primeFactors)
      (fun p hp => dividend_factor (Nat.prime_of_mem_primeFactors hp).two_le _)).trans ?_
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hq]
  exact Nat.mul_le_mul_right _ (count_minor_primes q.primeFactors primeCutoff 3240)

theorem divisor_limit {t q r : ℕ} (base : divisorBase ≤ t)
    (hq : 0 < q) (le : r ≤ q) (cap : r ≤ t^68600) :
    r*q.divisors.card ≤ t^201*q := by
  have big := divisorBase_start.trans base
  have scale : 2^primeCutoff ≤ t :=
    (Nat.le_add_left _ 6000001).trans (divisorBase_eq.ge.trans base)
  have c : (2:ℕ)^(3240*primeCutoff) ≤ t^3760 := by
    rw [mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left scale 3240).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply le_of_pow_le_pow_left₀ (by decide : (360:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ (r*q^359)*(2^(3240*primeCutoff)*q) := Nat.mul_le_mul (by
      rw [pow_succ' r 359]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) (divisor_degree hq.ne')
    _ ≤ (t^68600*q^359)*(t^3760*q) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_right _ c)
    _ = _ := by rw [mul_mul_mul_comm,← pow_add,← pow_succ,← pow_mul]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! Carry the packing hypothesis at strictly smaller initial parameters through dimension descent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 4000000

theorem divisorBase_log : 2^primeCutoff ≤ divisorBase := by
  rw [divisorBase_eq]
  exact Nat.le_add_left _ _

theorem primeCutoff_large : 2^64 ≤ primeCutoff := by
  rw [primeCutoff_eq]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem divisorBase_three : 1800003 ≤ divisorBase :=
  (by decide : 1800003 ≤ (2:ℕ)^21).trans ((Nat.pow_le_pow_right (by decide)
    ((by decide : 21 ≤ (2:ℕ)^64).trans primeCutoff_large)).trans divisorBase_log)

end Sketch
end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! The remaining rotation problem after scalar selection. The original alphabet no longer appears. Every cheap partition has a cell on which all scalar tests apply. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 2500000

variable {I E F : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {A : I → Rot F} {B : I → Rot E} {s u : Finset I}
  {J K : E →L[ℝ] E} {w r t i h : ℕ} {ρ τ ε η : ℝ}
  {L R : E →ₗᵢ[ℝ] F} {p : Stages (finrank ℝ F) r τ}

def ScalarCells (s : Finset I) (B : I → Rot E) (J K : E →L[ℝ] E) (r w : ℕ)
    (τ ε η : ℝ) : Prop :=
  ∀ f : I → ℕ, (s.image f).card ≤ 2^w →
    ∃ u ⊆ s, u.Nonempty ∧ (∀ i ∈ u, ∀ j ∈ u, f i = f j) ∧
      ∀ b ∈ u, Rigid u (fun i => op ((B b)⁻¹*B i)) r τ ∧
        ∀ Y, Controlled u (fun i => (B b)⁻¹*B i) Y ε → Fits Y J K r η

theorem ScalarBlock.cells (a : ScalarBlock s A w ρ p h u B L R J K)
    (stable : NoSplitAfter s A r (3*w) ρ τ) (room : 3*r ≤ finrank ℝ F)
    (ne : u.Nonempty) :
    ScalarCells u B J K r w (τ-4*p.track h) (p.test h) p.error := by
  intro f cost
  obtain ⟨v,sub,d,cheap,c⟩ := select_color f u (fun x => op (A x)) ρ ne
  have use : price u A ρ ≤ 2^w*price v A ρ :=
    cheap.trans (Nat.mul_le_mul_right _ cost)
  exact ⟨v,sub,d,c,fun b hb => ⟨(a.test stable room sub use hb).hard,
    a.scalar v sub use b hb⟩⟩

omit [Finite I] in
theorem ScalarCells.uniform (a : ScalarCells s B J K r w τ ε η) :
    ∃ b ∈ s, Rigid s (fun i => op ((B b)⁻¹*B i)) r τ ∧
      ∀ Y, Controlled s (fun i => (B b)⁻¹*B i) Y ε → Fits Y J K r η := by
  have m : (s.image (fun _ => (0:ℕ))).card ≤ 2^w := by
    exact (card_le_card (show s.image (fun _ => (0:ℕ)) ⊆ {0} from
      fun _ hx => by obtain ⟨_,_,rfl⟩ := mem_image.mp hx; simp)).trans
        ((card_singleton 0).le.trans (one_le_pow₀ (by decide)))
  obtain ⟨u,sub,⟨b,hb⟩,_,ok⟩ := a _ m
  obtain ⟨r',k⟩ := ok b hb
  refine ⟨b,sub hb,fun P test => r' P (fun i hi => test i (sub hi)),fun Y y => ?_⟩
  exact k Y ⟨y.bound,fun i hi => y.fixed _ (sub hi)⟩

structure Ready [DecidableEq (Rot E)] (big : 6000001 ≤ t) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E) : Prop where
  scale : Sketch.divisorBase ≤ t
  index : i < stageCount t
  stage : h ≤ 2
  dim : finrank ℝ E ≤ t^900001
  rank : t^817748 ≤ finrank ℝ E
  high : t^824026 ≤ finrank ℝ E
  size : 2^(t^1635498) ≤ price s B ((weak big).ρ 0)
  bits : 2^(finrank ℝ E*t^817749) ≤ price s B ((weak big).ρ 0)
  units : ScalarList J K
  left : Central s B J
  right : Central s B K
  cells : ScalarCells s B J K (t^(splitSize t (finrank ℝ E))) (t^1633242)
    ((outer big).τ i-4*blockTrack t i h) (blockTrack t i h*tower t 330353) (tower t 4)⁻¹
  cap : ∀ q : ℕ, 2*q ≤ 2^(t^817727) →
    Cap s B q (2^(t^1978227)) (adjustedWidth t i h q)

def ReadyBlock (t : ℕ) : Prop :=
  ∃ (big : 6000001 ≤ t) (I E : Type) (_ : Finite I) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : DecidableEq (Rot E)) (i h : ℕ) (s : Finset I)
    (B : I → Rot E) (J K : E →L[ℝ] E), Ready big i h s B J K

end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! Passing a scalar restriction through the two choices of minimum rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 2500000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {ρ : ℝ} {r h : ℕ}

omit [Finite I] in
theorem ScalarCells.widen {m k : ℕ} {τ ε η : ℝ} (a : ScalarCells u B J K r m τ ε η)
    (le : r ≤ k) : ScalarCells u B J K k m τ ε η := by
  intro f fee
  obtain ⟨w,sub,ne,c,g⟩ := a f fee
  refine ⟨w,sub,ne,c,fun x hx => ⟨?_,?_⟩⟩
  · intro P p
    exact ((g x hx).1 P p).imp (fun e => e.trans_le le) (fun e => e.trans_le le)
  intro Y y
  obtain ⟨b,c,d,e,z⟩ := (g x hx).2 _ y
  exact ⟨b,c,d,e,z.relax (Nat.mul_le_mul_left _ le) le_rfl⟩

variable {big : 6000001 ≤ t} [DecidableEq (Rot F)]

omit [FiniteDimensional ℝ E] in
theorem SecondBlock.mass (a : SecondBlock big i r ρ s A)
    (b : Retained s A (t^1633242) ρ (blockStages r big a.dim a.index) h u B L R) :
    2^(finrank ℝ F*t^817749) ≤ Rotations.price u B ((weak big).ρ 0) := by
  have ne : u.Nonempty := by
    have e := (by positivity : 0 < (2:ℕ)^(2*(finrank ℝ F*t^817749))).trans_le
      (a.bits.trans b.price_ok)
    exact card_pos.mp ((Nat.pos_of_mul_pos_left e).trans_le (cost_le_card _ _ _))
  have dp := (block_δ big i).le.trans (block_base big i h)
  have wp : 0 ≤ (weak big).ρ 0 := by
    change 0 ≤ widthAt (t^300000) 3 0
    norm_num [widthAt]
  have f := b.track.square_price ne wp dp (block_width (ρ:=ρ) big a.index (by linarith only [a.width]) b.stage) b.rank
  have cost := a.bits.trans (b.price_ok.trans (Nat.mul_le_mul_left _ f))
  rw [← mul_assoc (2^(h*t^1633242)),← pow_add] at cost
  apply Nat.le_of_mul_le_mul_left _ (by positivity :
    0 < (2:ℕ)^(h*t^1633242+(18+3)*(h*t^r*(h*t^r))))
  rw [← pow_add]
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) cost
  have k := a.price b.stage
  omega

omit [Finite I] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Pressure.adjust [DecidableEq (Rot E)] (cap : Pressure big i s A 4)
    (sub : u ⊆ s) (a : Tracks u A B L R (blockTrack t i h))
    (q : ℕ) (len : 2*q ≤ 2^(t^817727)) : Cap u B q (2^(t^1978227)) (adjustedWidth t i h q) := by
  have p := block_δ big i
  have d := block_base big i h
  refine (cap q len).pullback a sub (p.le.trans d) (by positivity) ?_
  unfold adjustedWidth
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg q : 0 ≤ (q:ℝ)),
    mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) p.le]

end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! One obstruction for the two ranges, with the same cap on relative words. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 2500000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

theorem inner_precision (big : 6000001 ≤ t) (last : i+t^17905 < stageCount t) :
    16*(outer big).δ i ≤ (tower t 348267)⁻¹ := by
  let z := tower t 330363
  have zp : 0 < z := tower_pos _ _
  have g : 48*tower t 348267 ≤ z^(t^17905) := by
    have x : 48 ≤ tower t 348267 := (by norm_num : (48:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    refine (mul_le_mul_of_nonneg_right x (tower_pos _ _).le).trans ?_
    rw [← sq]
    have zt : z^(t^17905) = tower t 348268 := by
      unfold z tower;rw [← pow_mul,← pow_add]
    rw [zt]
    exact tower_raise big (by decide) (by omega)
  change 16*gap (stageCount t) z i ≤ _
  rw [gap,← one_div,← mul_div_assoc,div_le_div_iff₀ (pow_pos (tower_pos _ _) _) (tower_pos _ _),one_mul]
  calc
    _ = z^i*(48*tower t 348267) := by ring
    _ ≤ z^i*z^(t^17905) := mul_le_mul_of_nonneg_left g (by positivity)
    _ ≤ z^(stageCount t+2) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (tower_one _ _) (by omega)

theorem inner_width {v q : ℕ} (big : 6000001 ≤ t) (last : i+t^17905 < stageCount t) (qp : 0 < q)
    (less : v^348267 ≤ t^348267) :
    2*(4*(q:ℝ)*(outer big).δ i+(((2^(t^817727):ℕ):ℝ)^100)⁻¹) ≤
      q*(↑(2^(v^348267):ℕ):ℝ)⁻¹ := by
  have x := inner_precision big last
  have y : 4*((((2^(t^817727):ℕ):ℝ)^100)⁻¹) ≤ (tower t 348267)⁻¹ := by
    have p : 4 ≤ tower t 348267 := (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
    rw [Nat.cast_pow,Nat.cast_ofNat,← div_eq_mul_inv,← one_div]
    change 4/(tower t 817727)^100 ≤ _
    rw [div_le_div_iff₀ (pow_pos (tower_pos _ _) _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right p (tower_pos _ _).le).trans
      ((sq _).symm.le.trans ((tower_raise big (by decide : 348267 < 817727) (by omega)).trans
        (le_self_pow₀ (tower_one _ _) (by decide))))
  have pos := (inv_pos.mpr (tower_pos t 348267)).le
  have ql : 1 ≤ (q:ℝ) := by exact_mod_cast qp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_anti₀
    (by positivity : 0 < (↑(2^(v^348267):ℕ):ℝ))
    (show (↑(2^(v^348267):ℕ):ℝ) ≤ tower t 348267 by
      rw [Nat.cast_pow,Nat.cast_ofNat];exact pow_le_pow_right₀ (by norm_num) less)) (Nat.cast_nonneg q))
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg q),y,
    mul_le_mul_of_nonneg_right ql pos]


set_option maxHeartbeats 400000 in
theorem SecondBlock.high (a : SecondBlock big i r ρ s A)
    (scale : Sketch.divisorBase ≤ t) (late : i+t^17905 < stageCount t) :
    t^824027 ≤ finrank ℝ F := by
  by_contra! dim
  have pos : 0 < t := by omega
  have low : t^817745 ≤ finrank ℝ F :=
    (Nat.pow_le_pow_right pos (by decide : 817745 ≤ 817749)).trans a.rank
  have seed : 2^(finrank ℝ F*t^817745) ≤
      Rotations.price s A ((LastPass.outer big).ρ (BGT.Gap.Power.Rotations.Succinct.Sketch.last_pass_start t)) := by
    have w : (LastPass.outer big).ρ (BGT.Gap.Power.Rotations.Succinct.Sketch.last_pass_start t) ≤ ρ := by
      refine le_trans ?_ a.width
      change widthAt (t^900001) (15/4) (BGT.Gap.Power.Rotations.Succinct.Sketch.last_pass_start t) ≤ _
      unfold widthAt
      have x : 0 ≤ (↑(BGT.Gap.Power.Rotations.Succinct.Sketch.last_pass_start t):ℝ)/(↑(t^900001:ℕ):ℝ) := by positivity
      linarith only [x]
    refine le_trans ?_ (a.bits.trans ?_)
    · exact Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide : 817745 ≤ 817749))).trans
          (Nat.le_mul_of_pos_left _ (by decide)))
    obtain ⟨g,card,col⟩ := realization s (fun x => op (A x)) ((LastPass.outer big).ρ (BGT.Gap.Power.Rotations.Succinct.Sketch.last_pass_start t))
    exact cells.bound ⟨g,card,fun x h y h' ne eq => (col x h y h' ne eq).trans w⟩
  have base : LastPass.Sketch.divisorBase ≤ Sketch.divisorBase := by
    rw [LastPass.Sketch.divisorBase_eq,Sketch.divisorBase_eq,LastPass.Sketch.primeCutoff_eq,
      Sketch.primeCutoff_eq]
  obtain ⟨q,qp,len,bad⟩ := BGT.Gap.Power.Rotations.Succinct.Sketch.last_pass_select big low dim.le
    (LastPass.no_ready (m:=t^900001) big (base.trans scale)
      (fun z => LastPass.Sketch.no_design t (LastPass.Sketch.design_block z))) seed
  apply bad
  intro w h sep
  refine a.control q (len.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right pos (by decide : 817721 ≤ 817727)))) w h ?_
  intro X hx Y hy ne
  exact (inner_width big late qp le_rfl).trans_lt (sep X hx Y hy ne)

theorem SecondBlock.ready (a : SecondBlock big i r ρ s A)
    (scale : Sketch.divisorBase ≤ t) (late : i+t^17905 < stageCount t) : ReadyBlock t := by
  classical
  have tp : 0 < t := by omega
  obtain ⟨h,E,e₁,e₂,e₃,u,B,L,R,J,K,b⟩ :=
    scalar_block a.stable a.room (blockStages r big a.dim a.index)
  obtain ⟨rank,allow⟩ := a.remaining b.stage (a.high scale late) b.rank
  have out := a.mass b.toRetained
  have size := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show t^1635498 ≤ finrank ℝ F*t^817749 from
      (pow_add t 817749 817749).le.trans (Nat.mul_le_mul_right _ a.rank))).trans out
  have inc := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  have bits := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ inc)).trans out
  have ne : u.Nonempty := card_pos.mp ((by positivity : 0 < (2:ℕ)^(t^1635498)).trans_le
    (size.trans (cost_le_card _ _ _)))
  exact ⟨big,I,E,_,e₁,e₂,e₃,_,i,h,u,B,J,K,scale,a.index,b.stage,inc.trans a.dim,
    (Nat.pow_le_pow_right tp (by decide : 817748 ≤ 824026)).trans rank,rank,size,bits,b.units,b.left,b.right,(ScalarBlock.cells b a.stable a.room ne).widen allow,
    a.control.adjust b.sub b.track⟩

omit [DecidableEq (Rot F)] in
theorem no_ready {m : ℕ} (big : 6000001 ≤ t) (scale : Sketch.divisorBase ≤ t) (h : ¬ ReadyBlock t) :
    Sketch.RankExpansion (outer big) (t^815701) t (stageCount t-t^17905) blockRank (2^(t^817727)) (t^1978227) m := by
  intro I E f e₁ e₂ e₃ d i s U _ dim subm idx bits dens _ stop
  by_contra! no
  have ctrl : Pressure big i s U 2 := by
    intro q len u sub sep
    exact le_of_not_gt fun large => by
      obtain ⟨X,hx,Y,hy,ne,small⟩ := no q len u sub large
      exact (sep X hx Y hy ne).not_ge small
  have a := rank_stop dim (lt_of_lt_of_le idx (Nat.sub_le _ _)) bits dens stop ctrl
  exact h (a.ready scale (by omega))

end BGT.Gap.Power.Rotations.Succinct.Deep
end

/-! Recording a nearly invariant subspace and making all its vectors almost fixed after one restriction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct.Deep
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap Submodule

variable {I F E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U V : Rot E}
  {X : E →L[ℝ] E} {ρ σ τ ε δ : ℝ}

def act (U : Rot E) (X : E →L[ℝ] E) := op U * X * op U⁻¹

theorem act_isometry (U : Rot E) (X Y : E →L[ℝ] E) :
    ‖act U X-act U Y‖ = ‖X-Y‖ := by
  rw [act,act,← sub_mul,← mul_sub,op_right,op_left]

theorem act_mul (U V : Rot E) (X : E →L[ℝ] E) : act (U*V) X = act U (act V X) := by
  rw [act,act,act,map_mul,mul_inv_rev,map_mul]
  simp only [mul_assoc]

theorem comm_relative (U V : Rot E) (X : E →L[ℝ] E) :
    commError X (U⁻¹*V) = ‖act U X-act V X‖ := by
  rw [commError_as_conjugate,← act_isometry U]
  change ‖act U X-act U (act (U⁻¹*V) X)‖ = _
  rw [← act_mul,mul_inv_cancel_left]

theorem act_rebase (W U V : Rot E) (X : E →L[ℝ] E) :
    ‖act (W⁻¹*U) X-act (W⁻¹*V) X‖ = commError X (U⁻¹*V) := by
  rw [act_mul,act_mul,act_isometry,comm_relative]

variable [Finite I] [FiniteDimensional ℝ F] {u s : Finset I} {l w : ℕ}
  {A : I → Rot F} {P : Submodule ℝ F}

theorem record (a : Fixed s A P.starProjection δ) (_dp : 0 ≤ δ)
    (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*(finrank ℝ P)^2 ≤ w) :
    ∃ f : I → ℕ, (s.image f).card ≤ 2^w ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → ∀ v : P, ‖A i v - A j v‖ ≤ ε*‖v‖ := by
  let C := fun i => compress P (op (A i))
  have m := unit_family_cost s C (fun _ _ => (compress_le P _).trans (norm_op _)) l
  rw [BGT.Walks.end_dim] at m
  obtain ⟨f,c,h⟩ := realization s C ((2:ℝ)^l)⁻¹
  refine ⟨f,c.trans (m.trans (Nat.pow_le_pow_right (by decide) room)),?_⟩
  intro i hi j hj eq v
  have b := close_in_cell (by positivity) h i hi j hj eq
  have e : ‖(C i v:F) - (C j v:F)‖ ≤ ((2:ℝ)^l)⁻¹*‖v‖ := by
    rw [← Submodule.coe_sub,norm_coe]
    exact ((C i - C j).le_opNorm v).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  refine (three_distances (A i v) (A j v) (C i v:F) (C j v:F)).trans ?_
  exact (add_le_add (add_le_add (compressed_action (a _ hi) v) e)
    (compressed_action (a _ hj) v)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right fit (norm_nonneg v)])

variable [FiniteDimensional ℝ E] {r : ℕ} {B : I → Rot E} {J K : E →L[ℝ] E}

theorem ScalarCells.matrix_space (a : ScalarCells s B J K r w τ ε ρ)
    (R : Rot E → Rot F) (T : F →L[ℝ] (E →L[ℝ] E))
    (small : ‖T‖ ≤ 1) (action : ∀ U v, T (R U v) = act U (T v))
    (fixed : ∀ b ∈ s, Fixed s (fun i => R ((B b)⁻¹*B i)) P.starProjection δ)
    (dp : 0 ≤ δ) (fit : ((2:ℝ)^l)⁻¹+2*δ ≤ ε)
    (room : (l+3)*(finrank ℝ P)^2 ≤ w)
    (v : P) (norm : ‖v‖ ≤ 1) : Fits (T v) J K r ρ := by
  obtain ⟨z,hz,_⟩ := a.uniform
  obtain ⟨f,c,h⟩ := record (fixed z hz) dp fit room
  obtain ⟨u,sub,⟨b,hb⟩,same,ok⟩ := a f c
  have k (y : F) : ‖T y‖ ≤ ‖y‖ :=
    (T.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  refine (ok _ hb).2 _ ⟨(k _).trans norm,fun i hi => ?_⟩
  rw [← act_rebase (B z),← action,← action,← map_sub]
  have ep := le_trans (by positivity) fit
  exact (k _).trans ((h _ (sub hb) _ (sub hi) (same _ hb _ hi) v).trans
    (mul_le_of_le_one_right ep norm))

end BGT.Gap.Power.Rotations.Succinct.Deep
end
