/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Budgets
public import PowerGap.Cap
public import PowerGap.CornerCost
public import PowerGap.LateBudget
public import PowerGap.PilotPrelude
public import PowerGap.RankDepth
public import PowerGap.RankPacking

/-! A variable rank threshold. The fixed schedule supplies the tolerances for all blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}


def splitAt (e : ℕ) := if 3000001 < e then 2652000 else
  max 2307949 (min (e-2050) (min (2308499+(e-2309999)/2) 2652000))
def blockRank (e : ℕ) := max 2307949 (splitAt (e-1))
def splitSize (t d : ℕ) := splitAt (Nat.log t d)
def stageCount (t : ℕ) := t^348010

def reservedStages (t : ℕ) := stageCount t + t^1100

def outer (big : 6000001 ≤ t) :
    Schedule (t^3000001) (t^5313000) (t^2651991) (t^4617030) :=
  geometric (j := reservedStages t) (z := 2^(t^696050)) (D := 9/2)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (rank_power_room big (by decide))
    (by
      have a : stageCount t*t^2651991 = t^3000001 := by unfold stageCount; rw [← pow_add]
      exact a.ge.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (rank_huge_ratio big _ (by decide)) (by norm_num)

theorem stageCount_range (big : 6000001 ≤ t) (hi : i < stageCount t) :
    0 ≤ (outer big).τ i ∧ (outer big).τ i ≤ 1/80000 := by
  have tp : 1 ≤ t := by omega
  have np : 1 ≤ t^3000001 := one_le_pow₀ tp
  have np' : 1 ≤ (↑(t^3000001:ℕ):ℝ) := by exact_mod_cast np
  refine ⟨by change 0 ≤ cut (reservedStages t) (2^(t^696050)) i; unfold cut; positivity,
    (cut_small np (rank_huge_ratio big 696050 (by decide)) (hi.trans_le (Nat.le_add_right _ _))).trans ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) np')

theorem splitSize_lo (t d : ℕ) : 2307949 ≤ splitSize t d := by
  unfold splitSize splitAt
  split <;> omega

theorem splitSize_hi (t d : ℕ) : splitSize t d ≤ 2652000 := by
  unfold splitSize splitAt
  split <;> omega

theorem splitAt_eq (e : ℕ) : splitAt e =
    max 2307949 (min (e-2050) (min (2308499+(e-2309999)/2) 2652000)) := by
  unfold splitAt
  split <;> omega

theorem splitAt_mono : Monotone splitAt := by
  intro i k h
  rw [splitAt_eq,splitAt_eq]
  refine max_le_max le_rfl (min_le_min (Nat.sub_le_sub_right h _) (min_le_min ?_ le_rfl))
  omega

theorem blockRank_steps : RankSteps blockRank := by
  intro j k jk
  unfold blockRank
  rw [splitAt_eq,splitAt_eq]
  apply lim_max (by omega)
  exact lim_max (by omega) (lim_min (by omega) (lim_min (by omega) (by omega)))
where
  lim_min {a b c d i j : ℕ} (u : a+i ≤ c+j) (v : b+i ≤ d+j) : min a b+i ≤ min c d+j := by omega
  lim_max {a b c d i j : ℕ} (u : a+i ≤ c+j) (v : b+i ≤ d+j) : max a b+i ≤ max c d+j := by omega

theorem blockRank_base (e : ℕ) : 2307949 ≤ blockRank e := by
  unfold blockRank splitAt
  split <;> omega

theorem blockRank_budget {e : ℕ} (lo : 2312996 ≤ e) (hi : e ≤ 3000001) :
    blockRank e + 1 < e ∧ blockRank e + blockRank e + 1 ≤ e+2309997 := by
  unfold blockRank splitAt
  split <;> omega

theorem blockRank_agrees {e : ℕ} (_lo : 2312996 ≤ e) :
    blockRank e = splitAt (e-1) := by
  apply max_eq_right
  rw [splitAt_eq]
  omega

theorem split_room (big : 6000001 ≤ t) (dim : t^2309996 ≤ d) :
    splitSize t d + 2047 ≤ Nat.log t d := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) dim
  unfold splitSize splitAt
  split <;> omega

theorem split_power (big : 6000001 ≤ t) (dim : t^2309996 ≤ d) {k : ℕ}
    (fit : k ≤ splitSize t d + 2047) : t^k ≤ d := by
  have p := (pow_pos (by omega : 0 < t) _).trans_le dim
  exact (Nat.pow_le_pow_right (by omega : 0 < t) (fit.trans (split_room big dim))).trans
    (Nat.pow_log_le_self t p.ne')

theorem stage_total (big : 6000001 ≤ t) : reservedStages t + 2 ≤ t^348011 := by
  have p : 1 ≤ t := by omega
  have a : 1 ≤ t^348010 := one_le_pow₀ p
  have x := Nat.pow_le_pow_right p (by decide : 1100 ≤ 348010)
  exact le_trans (by unfold reservedStages stageCount; omega : reservedStages t+2 ≤ 4*t^348010)
    ((Nat.mul_le_mul_right _ (show 4 ≤ t by omega)).trans_eq (pow_succ' _ _).symm)

end BGT.Gap.Power.Rotations.Shorter
end

/-! Uniform linear bounds on the changing rank at a selected block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

theorem rank_lines {t d : ℕ} (h : 2309996 ≤ Nat.log t d) :
    splitSize t d + 2047 ≤ Nat.log t d ∧
    2 * splitSize t d ≤ Nat.log t d + 2306999 := by
  unfold splitSize Rotations.Shorter.splitAt
  generalize Nat.log t d = e at h ⊢
  split <;> omega

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Bounding the remaining tolerance cost by the 34810/100000 power of the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

set_option exponentiation.threshold 25000000

variable {u d e : ℕ}

theorem rank_entry (big : 6000001 ≤ u) (d : ℕ)
    (limit : u^5313000 ≤ 32*u^3000001*d) : u^2312997 ≤ d := by
  have p : 0 < u := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*u^3000001)
  apply le_trans _ limit
  calc
    _ ≤ u*u^3000001*u^2312997 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = u^(3000001+1+2312997) := by rw [← pow_succ',← pow_add]
    _ ≤ u^5313000 := Nat.pow_le_pow_right p (by decide)

theorem rank_time (big : 6000001 ≤ u) (lo : 2312996 ≤ e) (hi : e ≤ 3000001)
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

private theorem rank_length_depth {e : ℕ} (lo : 2312996 ≤ e) :
    e+2-blockRank e ≤ max (e+2-2652000) ((e-2309999)/2+1506) := by
  let z := max (e+2-2652000) ((e-2309999)/2+1506)
  have h : e+2-z ≤ blockRank e := by
    rw [blockRank_agrees (by omega),splitAt_eq]
    apply le_max_of_le_right
    apply le_min
    · have a : (e-2309999)/2+1506 ≤ z := le_max_right _ _
      omega
    apply le_min
    · have a : (e-2309999)/2+1506 ≤ z := le_max_right _ _
      omega
    · have b : e+2-2652000 ≤ z := le_max_left _ _
      omega
  change e+2-blockRank e ≤ z
  omega

private theorem rank_length_bound {e z : ℕ} (lo : 2312996 ≤ e) (hi : e ≤ 3000001)
    (bound : z ≤ max (e+2-2652000) ((e-2309999)/2+1506)) :
    z ≤ 348010 ∧ (max z 1100+1+696050)*100000 ≤ e*34810 := by
  rw [le_max_iff] at bound
  rcases bound with a|b <;> omega

theorem rank_cost (big : 6000001 ≤ u) (dim : d ≤ u^3000001)
    (low : u^2312996 ≤ d) :
    blockDepth u blockRank d ≤ stageCount u ∧
    ((blockDepth u blockRank d + 2 + u^1100)*u^696050)^100000 ≤ d^34810 := by
  let e := Nat.log u d
  have p : 1 < u := by omega
  have lo : 2312996 ≤ e := Nat.le_log_of_pow_le p low
  have hi : e ≤ 3000001 := (Nat.log_mono_right dim).trans_eq (Nat.log_pow p 3000001)
  have h := rank_time big (by omega : 2312996 ≤ e) hi (rfl : Nat.log u d = e)
  have a : e+2-blockRank e ≤ 348010 ∧ (max (e+2-blockRank e) 1100+1+696050)*100000 ≤ e*34810 := by
    have bound : e+2-blockRank e ≤ max (e+2-2652000) ((e-2309999)/2+1506) := by
      apply rank_length_depth lo
    exact rank_length_bound lo hi bound
  refine ⟨((Nat.le_add_right _ 2).trans h).trans (Nat.pow_le_pow_right (by omega) a.1),?_⟩
  let M := max (e+2-blockRank e) 1100
  have h' : blockDepth u blockRank d + 2 + u^1100 ≤ u^(M+1) := by
    rw [pow_succ' u M]
    exact (Nat.add_le_add (h.trans (Nat.pow_le_pow_right p.le (le_max_left _ _)))
      (Nat.pow_le_pow_right p.le (le_max_right _ _))).trans
        ((two_mul (u^M)).symm.le.trans (Nat.mul_le_mul_right (u^M) (by omega : 2 ≤ u)))
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h') 100000).trans ?_
  rw [← pow_add,← pow_mul]
  have pos : 0 < d := (pow_pos (by omega : 0 < u) _).trans_le low
  refine (Nat.pow_le_pow_right (by omega) a.2).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ pos.ne') _

end BGT.Gap.Power.Rotations.Shorter
end

/-! Applying the dimension-dependent rank test at every adjusted scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t u d : ℕ}

private theorem rank_stretch {t a b c x : ℕ} (pos : 0 < t) (h : a*b ≤ c*x) :
    (t^a)^b ≤ (t^c)^x := by
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right pos h

theorem rank_floor (big : 6000001 ≤ t) (y : t ≤ u) (dim : d ≤ t^3000001)
    (low : u^2312996 ≤ d) :
    ∃ z, z + blockDepth u blockRank d ≤ stageCount u ∧ ∀ i, z ≤ i → i < stageCount u →
      2 ≤ (↑(2^(t^1044500):ℕ):ℝ)*(outer (big.trans y)).δ i := by
  obtain ⟨h,p⟩ := rank_cost (big.trans y) (dim.trans (Nat.pow_le_pow_left y _)) low
  refine ⟨stageCount u - blockDepth u blockRank d,by omega,?_⟩
  intro i le hi
  apply geometric_floor _ (hi.le.trans (Nat.le_add_right _ _))
  refine (Nat.mul_le_mul_right _ (show reservedStages u-i+2 ≤ blockDepth u blockRank d+2+u^1100 by unfold reservedStages; omega)).trans ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 100000 ≠ 0)).mp
  refine p.trans ((Nat.pow_le_pow_left dim 34810).trans ?_)
  exact rank_stretch (by omega) (by decide)

theorem rank_volume (big : 6000001 ≤ u) {m : ℕ} (pos : 0 < m) (dim : d ≤ m)
    (limit : m*u^2312999 ≤ 16*d^2) : u^2312996 ≤ d := by
  have tp : 0 < u := by omega
  have p : 0 < d := by
    by_contra! h
    rw [show d=0 by omega] at limit
    have a : 0 < m*u^2312999 := by positivity
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at limit
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 16*d)
  calc
    _ = d*(16*u^2312996) := by ring
    _ ≤ d*(u*u^2312996) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ m*u^2312999 := by
      rw [← pow_succ']
      exact Nat.mul_le_mul dim (Nat.pow_le_pow_right tp (by decide))
    _ ≤ _ := limit.trans_eq (by ring)

theorem rank_scale {m : ℕ} (pos : 0 < m) (bound : m ≤ t^3000001) (big : 6000001 ≤ t) (lower : t ≤ u)
    (test : RankExpansion (outer (big.trans lower)) (u^2307949)
      u (stageCount u) blockRank (2^(u^2309975)) (u^5313004) m) :
    CoveredProducts (2^(t^1044500)) m (2^(m*u^2312999)) (u^5313004) := by
  intro F _ _ _ _ W B dim
  have p : 0 < t := by omega
  have cap := bound.trans (Nat.pow_le_pow_left lower 3000001)
  have q := big.trans lower
  have scale : m*u^5313000 ≤ u^3000001*(m*u^2312999) := by
    rw [mul_left_comm,← pow_add]
  refine rank_packing (a := outer q) (p := 2^(t^1044500)) (by positivity) scale (by positivity)
    cap (by omega) blockRank_steps (fun k => Nat.pow_le_pow_right (by omega) (blockRank_base k))
    (rank_power_room q (by decide)) (by unfold stageCount;rw [← pow_add]) ?_ ?_
    ?_ test W B dim
  · intro k
    change widthAt (u^3000001) (9/2) k ≤ 1/2000
    unfold widthAt
    have h : 0 ≤ (k:ℝ)/(u^3000001:ℕ) := by positivity
    linarith only [h]
  · unfold outer
    apply roomy_geometric
  · intro d sm count
    exact Or.inr (rank_floor big lower (sm.trans bound) (rank_volume q pos sm count))

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! At the selected depth the rank threshold is evaluated one dimension level below the block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

theorem width_quarter {n r : ℕ} (np : 0 < n) (rp : 4 ≤ r) (space : i*r < n) :
    (i:ℝ)/(n:ℝ) ≤ 1/4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast (Nat.mul_le_mul_left _ rp).trans space.le

theorem outer_width (big : 6000001 ≤ t) (space : i*t^2651991 < t^3000001) :
    17/40000 ≤ (outer big).ρ i := by
  have p : 1 ≤ t := by omega
  have z := width_quarter (pow_pos p _) ((by omega : 4 ≤ t).trans
    (le_self_pow₀ p (by decide))) space
  change 17/40000 ≤ widthAt (t^3000001) (9/2) i
  unfold widthAt
  linarith only [z]

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

def Pressure (big : 6000001 ≤ t) (i : ℕ) (s : Finset I) (A : I → Rot F) (c : ℝ) :=
  ∀ q : ℕ, 2*q ≤ 2^(t^2309975) →
    Cap s A q (2^(t^5313004))
      (2*(c*(q:ℝ)*(outer big).δ i+(((2^(t^2309975):ℕ):ℝ)^100)⁻¹))

structure SecondBlock (big : 6000001 ≤ t) (i r : ℕ) (ρ : ℝ) (s : Finset I)
    (A : I → Rot F) : Prop where
  dim : finrank ℝ F ≤ t^3000001
  index : i < stageCount t
  rank : t^2312997 ≤ finrank ℝ F
  range : r = blockRank (Nat.log t (finrank ℝ F))
  width : 7/20000 ≤ ρ
  wide : 4/10000 ≤ ρ
  bits : 2^(2*(finrank ℝ F*t^2309997)) ≤ price s A ρ
  stable : NoSplitAfter s A (t^r) (3*t^4617000) ρ ((outer big).τ i)
  control : Pressure big i s A 4

omit [DecidableEq (Rot F)] in
theorem second_stable {m n p k : ℕ} {plan : Schedule n m p (t^4617030)}
    (big : 6000001 ≤ t) (stop : ¬ RankSplit plan (t^2307949) t blockRank k s A) :
    NoSplitAfter s A (t^blockRank (Nat.log t (finrank ℝ F))) (3*t^4617000) (plan.ρ k) (plan.τ k) := by
  have price : 3*t^4617000 ≤ splitPrice n m (t^2307949) (t^4617030) (finrank ℝ F) := by
    refine le_trans ?_ split_base
    exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  exact fun u sub keep b base P l k a c => stop ⟨u,sub,
    keep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) price)),b,base,P,l,k,a,c⟩

omit [Finite I] [FiniteDimensional ℝ F] in
theorem Pressure.weaken (ctrl : Pressure big i s A 2) : Pressure big i s A 4 := by
  have p : 0 ≤ (outer big).δ i := by
    change 0 ≤ gap (reservedStages t) (2^(t^696050)) _
    unfold gap
    positivity
  intro q hq v sub sep
  apply ctrl q hq v sub
  intro X hx Y hy ne
  exact lt_of_le_of_lt (by linarith only [mul_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) p])
    (sep X hx Y hy ne)

end BGT.Gap.Power.Rotations.Shorter
end

/-! The stopping block has the required density at its chosen threshold. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ} {r h : ℕ}
variable [DecidableEq (Rot F)]

theorem rank_stop (dim : finrank ℝ F ≤ t^3000001) (idx : i < stageCount t)
    (bits : t^5313000 ≤ 32*t^3000001*finrank ℝ F)
    (dens : Dense (t^3000001) (t^5313000) (t^2307949)
      (finrank ℝ F) (price s A ((outer big).ρ i)))
    (stop : ¬ RankSplit (outer big) (t^2307949) t blockRank i s A) (ctrl : Pressure big i s A 2) :
    SecondBlock big i (blockRank (Nat.log t (finrank ℝ F))) ((outer big).ρ i) s A := by
  have p : 0 < t := by omega
  have hi : i*t^2651991 < t^3000001 := by
    refine (Nat.mul_lt_mul_of_pos_right idx (by positivity : 0 < t^2651991)).trans_eq ?_
    unfold stageCount
    rw [← pow_add]
  have width := outer_width big hi
  exact ⟨dim,idx,rank_entry big _ bits,rfl,by linarith only [width],by linarith only [width],
    dens.linear_bits big (by decide),second_stable big stop,ctrl.weaken⟩

end BGT.Gap.Power.Rotations.Shorter
end
