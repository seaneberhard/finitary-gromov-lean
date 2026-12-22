/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Budgets
public import PowerGap.LateBudget
public import PowerGap.LatePacking
public import PowerGap.LateSelection
public import PowerGap.PilotPrelude
public import PowerGap.RankDepth
public import PowerGap.RankPacking

/-! A variable rank threshold. The fixed schedule supplies the tolerances for all blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}


def splitAt (e : ℕ) := if 3000001 < e then 2785000 else
  max 2577949 (min (e-2050) (min (2578499+(e-2579999)/2) 2785000))
def blockRank (e : ℕ) := max 2577949 (splitAt (e-1))
def splitSize (t d : ℕ) := splitAt (Nat.log t d)
def stageCount (t : ℕ) := t^215010

def reservedStages (t : ℕ) := stageCount t + 0

def outer (big : 6000001 ≤ t) :
    Schedule (t^3000001) (t^5580000) (t^2784991) (t^5157030) :=
  geometric (j := reservedStages t) (z := 2^(t^319050)) (D := 9/2)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (rank_power_room big (by decide))
    (by
      have a : stageCount t*t^2784991 = t^3000001 := by unfold stageCount; rw [← pow_add]
      exact a.ge.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (rank_huge_ratio big _ (by decide)) (by norm_num)

theorem stageCount_range (big : 6000001 ≤ t) (hi : i < stageCount t) :
    0 ≤ (outer big).τ i ∧ (outer big).τ i ≤ 1/80000 := by
  have tp : 1 ≤ t := by omega
  have np : 1 ≤ t^3000001 := one_le_pow₀ tp
  have np' : 1 ≤ (↑(t^3000001:ℕ):ℝ) := by exact_mod_cast np
  refine ⟨by change 0 ≤ cut (reservedStages t) (2^(t^319050)) i; unfold cut; positivity,
    (cut_small np (rank_huge_ratio big 319050 (by decide)) (hi.trans_le (Nat.le_add_right _ _))).trans ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) np')

theorem splitSize_lo (t d : ℕ) : 2577949 ≤ splitSize t d := by
  unfold splitSize splitAt
  split <;> omega

theorem splitSize_hi (t d : ℕ) : splitSize t d ≤ 2785000 := by
  unfold splitSize splitAt
  split <;> omega

theorem splitAt_eq (e : ℕ) : splitAt e =
    max 2577949 (min (e-2050) (min (2578499+(e-2579999)/2) 2785000)) := by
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

theorem blockRank_base (e : ℕ) : 2577949 ≤ blockRank e := by
  unfold blockRank splitAt
  split <;> omega

theorem blockRank_budget {e : ℕ} (lo : 2635000 ≤ e) (hi : e ≤ 3000001) :
    blockRank e + 1 < e ∧ blockRank e + blockRank e + 1 ≤ e+2579997 := by
  unfold blockRank splitAt
  split <;> omega

theorem blockRank_agrees {e : ℕ} (_lo : 2635000 ≤ e) :
    blockRank e = splitAt (e-1) := by
  apply max_eq_right
  rw [splitAt_eq]
  omega

theorem split_room (big : 6000001 ≤ t) (dim : t^2579996 ≤ d) :
    splitSize t d + 2047 ≤ Nat.log t d := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) dim
  unfold splitSize splitAt
  split <;> omega

theorem split_power (big : 6000001 ≤ t) (dim : t^2579996 ≤ d) {k : ℕ}
    (fit : k ≤ splitSize t d + 2047) : t^k ≤ d := by
  have p := (pow_pos (by omega : 0 < t) _).trans_le dim
  exact (Nat.pow_le_pow_right (by omega : 0 < t) (fit.trans (split_room big dim))).trans
    (Nat.pow_log_le_self t p.ne')

theorem stage_total (big : 6000001 ≤ t) : reservedStages t + 2 ≤ t^215011 := by
  have p : 1 ≤ t := by omega
  have a : 1 ≤ t^215010 := one_le_pow₀ p
  exact le_trans (by unfold reservedStages stageCount; omega : reservedStages t+2 ≤ 4*t^215010)
    ((Nat.mul_le_mul_right _ (show 4 ≤ t by omega)).trans_eq (pow_succ' _ _).symm)

end BGT.Gap.Power.Rotations.Interval
end

/-! Uniform linear bounds on the changing rank at a selected block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

theorem rank_lines {t d : ℕ} (h : 2579996 ≤ Nat.log t d) :
    splitSize t d + 2047 ≤ Nat.log t d ∧
    2 * splitSize t d ≤ Nat.log t d + 2576999 := by
  unfold splitSize Rotations.Interval.splitAt
  generalize Nat.log t d = e at h ⊢
  split <;> omega

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Bounding the remaining tolerance cost by the 17995/100000 power of the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

set_option exponentiation.threshold 25000000

variable {u d e : ℕ}

theorem rank_entry (big : 6000001 ≤ u) (d : ℕ)
    (limit : u^5580000 ≤ 32*u^3000001*d) : u^2579997 ≤ d := by
  have p : 0 < u := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32*u^3000001)
  apply le_trans _ limit
  calc
    _ ≤ u*u^3000001*u^2579997 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = u^(3000001+1+2579997) := by rw [← pow_succ',← pow_add]
    _ ≤ u^5580000 := Nat.pow_le_pow_right p (by decide)

theorem rank_time (big : 6000001 ≤ u) (lo : 2635000 ≤ e) (hi : e ≤ 3000001)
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

private theorem rank_length_depth {e : ℕ} (lo : 2789900 ≤ e) :
    e+2-blockRank e ≤ max (e+2-2785000) ((e-2579999)/2+1506) := by
  let z := max (e+2-2785000) ((e-2579999)/2+1506)
  have h : e+2-z ≤ blockRank e := by
    rw [blockRank_agrees (by omega),splitAt_eq]
    apply le_max_of_le_right
    apply le_min
    · have a : (e-2579999)/2+1506 ≤ z := le_max_right _ _
      omega
    apply le_min
    · have a : (e-2579999)/2+1506 ≤ z := le_max_right _ _
      omega
    · have b : e+2-2785000 ≤ z := le_max_left _ _
      omega
  change e+2-blockRank e ≤ z
  omega

private theorem rank_length_bound {e z v : ℕ} (choice : v = 0 ∨ v = 187000 ∧ 2939000 ≤ e) (lo : 2789900 ≤ e) (hi : e ≤ 3000001)
    (bound : z ≤ max (e+2-2785000) ((e-2579999)/2+1506)) :
    z ≤ 215009 ∧ (max z v+1+319050)*100000 ≤ e*17995 := by
  rw [le_max_iff] at bound
  rcases bound with a|b <;> omega

theorem rank_cost {v : ℕ} (big : 6000001 ≤ u) (dim : d ≤ u^3000001)
    (low : u^2789900 ≤ d) (choice : v = 0 ∨ v = 187000 ∧ u^2939000 ≤ d) :
    blockDepth u blockRank d + u^v ≤ stageCount u ∧
    ((blockDepth u blockRank d + 2 + u^v)*u^319050)^100000 ≤ d^17995 := by
  let e := Nat.log u d
  have p : 1 < u := by omega
  have lo : 2789900 ≤ e := Nat.le_log_of_pow_le p low
  have hi : e ≤ 3000001 := (Nat.log_mono_right dim).trans_eq (Nat.log_pow p 3000001)
  have h := rank_time big (by omega : 2635000 ≤ e) hi (rfl : Nat.log u d = e)
  have a : e+2-blockRank e ≤ 215009 ∧ (max (e+2-blockRank e) v+1+319050)*100000 ≤ e*17995 := by
    have bound : e+2-blockRank e ≤ max (e+2-2785000) ((e-2579999)/2+1506) := by
      apply rank_length_depth lo
    have cv : v = 0 ∨ v = 187000 ∧ 2939000 ≤ e :=
      choice.imp_right (fun h => ⟨h.1,Nat.le_log_of_pow_le p h.2⟩)
    exact rank_length_bound cv lo hi bound
  constructor
  · have bound := ((Nat.le_add_right _ 2).trans h).trans (Nat.pow_le_pow_right (by omega) a.1)
    have extra := Nat.pow_le_pow_right p.le (show v ≤ 215009 by omega)
    refine le_trans (Nat.add_le_add bound extra) ?_
    rw [← two_mul,stageCount,pow_succ' u 215009]
    exact Nat.mul_le_mul_right _ (by omega)
  let M := max (e+2-blockRank e) v
  have h' : blockDepth u blockRank d + 2 + u^v ≤ u^(M+1) := by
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

end BGT.Gap.Power.Rotations.Interval
end

/-! The cost of prescribing a subspace can be higher near the root.
The quadratic term in the required number of bits pays for this dependence on dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch

variable {n h r w d a b l m H s x y : ℕ}

/-- The second term is proportional to the dimension times the current lower bound on either child. -/
def variablePrice (n h w d r : ℕ) := max w (d*r*h/(4*n^2))

def convexAllowance (n h l d : ℕ) := (2*n*d+n*(d-l)+d*d)*h

def ConvexDense (n h l d s : ℕ) : Prop :=
  2^(convexAllowance n h l d) ≤ s^(4*n^2)

theorem convex_seed (dim : d ≤ m) (top : m ≤ n) (inc : m*h ≤ n*H)
    (count : 2^H ≤ s) : ConvexDense n h l d s := by
  refine le_trans ?_ (Nat.pow_le_pow_left count _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold convexAllowance
  calc
    _ ≤ (2*n*m+n*m+n*m)*h :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ dim)
        (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans dim))) (Nat.mul_le_mul (dim.trans top) dim))
    _ = 4*n*(m*h) := by ring
    _ ≤ 4*n*(n*H) := Nat.mul_le_mul_left _ inc
    _ = H*(4*n^2) := by ring

theorem ConvexDense.dense (high : ConvexDense n h l d s) : Dense n h d d s := by
  refine (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp ?_
  rw [← pow_mul,← pow_mul,show 2*n^2*2=4*n^2 by ring]
  refine le_trans ?_ high
  apply Nat.pow_le_pow_right (by decide)
  unfold allowance convexAllowance
  rw [Nat.sub_self,mul_zero,add_zero,show n*d*h*2=2*n*d*h by ring]
  exact Nat.mul_le_mul_right _ (by omega)

theorem convex_add (n h : ℕ) (ha : l ≤ a) (hb : l ≤ b) :
    convexAllowance n h l (a+b) =
      convexAllowance n h l a + convexAllowance n h l b + (n*l+2*a*b)*h := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold convexAllowance
  rw [add_assoc l u,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  ring

theorem variable_saving (ha : r ≤ a) (hb : r ≤ b) (room : 4*n*w ≤ l*h) :
    (2^variablePrice n h w (a+b) r)^(4*n^2) ≤ (2:ℕ)^((n*l+2*a*b)*h) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold variablePrice
  rw [max_mul]
  refine max_le ?_ ?_
  · calc
      _ = n*(4*n*w) := by ring
      _ ≤ n*(l*h) := Nat.mul_le_mul_left _ room
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · refine (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_right _ ?_)
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [add_mul,show 2*a*b=a*b+b*a by ring]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ ha)

theorem ConvexDense.descend (high : ConvexDense n h l (a+b) s)
    (ha : l ≤ a) (hb : l ≤ b) (cover : s ≤ m*(x*y))
    (loss : m^(4*n^2) ≤ 2^((n*l+2*a*b)*h)) :
    ConvexDense n h l a x ∨ ConvexDense n h l b y := by
  have eq := high.trans (Nat.pow_le_pow_left cover (4*n^2))
  rw [convex_add _ _ ha hb,pow_add,pow_add,mul_pow,mul_pow] at eq
  have q : 2^(convexAllowance n h l a)*2^(convexAllowance n h l b) ≤ x^(4*n^2)*y^(4*n^2) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^((n*l+2*a*b)*h))
    exact eq.trans ((Nat.mul_le_mul_right _ loss).trans_eq (mul_comm _ _))
  by_contra! fail
  obtain ⟨l1,l2⟩ := fail
  exact q.not_gt (Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge l1) (lt_of_not_ge l2))

end BGT.Gap.Power.Rotations.Interval
end

/-! Extracting a child with an affordable split at the current dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

open Submodule

variable {n h r w l i u j : ℕ} {g : ℕ → ℕ}
variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : I → (F ≃ₗᵢ[ℝ] F)} {s₀ s : Finset I} {U : I → (E ≃ₗᵢ[ℝ] E)}
  (a : Schedule n h r w)

def ConvexSplit (_l u : ℕ) (g : ℕ → ℕ) (i : ℕ) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∃ t ⊆ s, price s U (a.ρ i) ≤ 2^variablePrice n h w (finrank ℝ E) (u^(g (Nat.log u (finrank ℝ E)))) * price t U (a.ρ i) ∧
    ∃ b ∈ t, ∃ P : Submodule ℝ E, u^(g (Nat.log u (finrank ℝ E))) ≤ finrank ℝ P ∧
      u^(g (Nat.log u (finrank ℝ E))) ≤ finrank ℝ Pᗮ ∧
      Preserves t U (U b) P (a.τ i) ∧ Preserves t U (U b) Pᗮ (a.τ i)

/-- Keep all labels in the original domain, and update the two
isometric embeddings when choosing a summand. -/
def ConvexReached (l u j : ℕ) (g : ℕ → ℕ) (W : I → (F ≃ₗᵢ[ℝ] F)) (s₀ : Finset I) (i : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E))
    (L R : E →ₗᵢ[ℝ] F), s ⊆ s₀ ∧ 0 < finrank ℝ E ∧ finrank ℝ E ≤ n ∧
      i + blockDepth u g (finrank ℝ E) ≤ j ∧
      Tracks s W U L R (a.δ i) ∧ ConvexDense n h l (finrank ℝ E) (price s U (a.ρ i))

theorem convex_next {L R : E →ₗᵢ[ℝ] F}
    (base : 1 < u) (slope : RankSteps g) (minimum : ∀ e, l ≤ u^(g e))
    (weight : 4*n*w ≤ l*h)
    (slots : j*r ≤ n) (sub : s ⊆ s₀) (dim : finrank ℝ E ≤ n)
    (space : i + blockDepth u g (finrank ℝ E) ≤ j)
    (tracks : Tracks s W U L R (a.δ i))
    (high : ConvexDense n h l (finrank ℝ E) (price s U (a.ρ i)))
    (step : ConvexSplit a l u g i s U) :
    ConvexReached a l u j g W s₀ (i+1) := by
  obtain ⟨t,ts,cheap,b,_,P,h₁,h₂,p,q⟩ := step
  have ranks := P.finrank_add_finrank_orthogonal
  have pos := a.rp
  have child₁ := (pow_pos (by omega : 0 < u) _).trans_le h₁
  have child₂ := (pow_pos (by omega : 0 < u) _).trans_le h₂
  have big := (minimum _).trans h₁
  have wide := (minimum _).trans h₂
  have leftDrop := depth_falls (f := finrank ℝ P) (d := finrank ℝ E) base slope
    ((Nat.add_le_add_left h₂ _).trans_eq ranks)
  have rightDrop := depth_falls (f := finrank ℝ Pᗮ) (d := finrank ℝ E) base slope
    (by rw [add_comm]; exact (Nat.add_le_add_right h₁ _).trans_eq ranks)
  have leftPos : 0 < blockDepth u g (finrank ℝ P) := depth_positive base _ _
  have idx := (Nat.mul_lt_mul_of_pos_right (by omega : i+1 < j) pos).trans_le slots
  have d := a.diameter i idx
  have e := a.error i idx
  obtain ⟨p0,p1⟩ := a.range i (by rw [Nat.succ_mul] at idx; omega)
  obtain ⟨A,ac⟩ := p.letters p0 p1
  obtain ⟨B,bc⟩ := q.letters p0 p1
  have width := a.large _ idx
  have c : price t U (a.ρ i) ≤ price t A (a.ρ (i+1)) * price t B (a.ρ (i+1)) :=
    join_cost (by positivity) (by linarith) (by linarith) ac bc
  have fit := variable_saving h₁ h₂ weight
  rw [ranks] at fit
  have hi : ConvexDense n h l (finrank ℝ P + finrank ℝ Pᗮ) (price s U (a.ρ i)) := by
    rw [ranks]
    exact high
  rcases hi.descend big wide (cheap.trans (Nat.mul_le_mul_left _ c))
      fit with left|right
  · exact ⟨P,inferInstance,inferInstance,inferInstance,t,A,_,_,ts.trans sub,by omega,
      by omega,by omega,
      tracks.restrict_block ts ac e,left⟩
  exact ⟨Pᗮ,inferInstance,inferInstance,inferInstance,t,B,_,_,ts.trans sub,by omega,
      by omega,by omega,
    tracks.restrict_block ts bc e,right⟩

end BGT.Gap.Power.Rotations.Interval
end

/-! Selecting a strong block using a threshold that varies with dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

open Submodule

variable {n h r w l i u j : ℕ} {g : ℕ → ℕ}
variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : I → (F ≃ₗᵢ[ℝ] F)} {s₀ s : Finset I} {U : I → (E ≃ₗᵢ[ℝ] E)}
  (a : Schedule n h r w)

theorem convex_selection [FiniteDimensional ℝ F] {z : ℕ}
    (base : 1 < u) (slope : RankSteps g) (minimum : ∀ e, l ≤ u^(g e))
    (weight : 4*n*w ≤ l*h)
    (slots : j*r ≤ n) (dim : finrank ℝ F ≤ n)
    (first : z + blockDepth u g (finrank ℝ F) ≤ j)
    (many : 1 < price s₀ W (a.ρ z))
    (seed : ConvexDense n h l (finrank ℝ F) (price s₀ W (a.ρ z))) :
  ∃ (i : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E))
    (L R : E →ₗᵢ[ℝ] F), z ≤ i ∧ s ⊆ s₀ ∧ 0 < finrank ℝ E ∧ finrank ℝ E ≤ n ∧ i < j ∧
      Tracks s W U L R (a.δ i) ∧ Dense n h (finrank ℝ E) (finrank ℝ E) (price s U (a.ρ i)) ∧
      h ≤ 32*n*finrank ℝ E ∧ 2^(h^2) ≤ (price s U (a.ρ i))^(64*n^2) ∧ ¬ ConvexSplit a l u g i s U := by
  classical
  have rp := a.rp
  have np := a.np
  have z0 : z*r < n := (Nat.mul_lt_mul_of_pos_right
    (by have := depth_positive base g (finrank ℝ F); omega : z < j) rp).trans_le slots
  have start : ConvexReached a l u j g W s₀ z := by
    have pos : 0 < finrank ℝ F := by
      have bound := many.trans_le (price_upper s₀ W (a.large z z0))
      by_contra! d
      rw [show finrank ℝ F = 0 by omega] at bound
      simp at bound
    refine ⟨F,inferInstance,inferInstance,inferInstance,s₀,W,LinearIsometry.id,LinearIsometry.id,Subset.rfl,pos,
      dim,first,?_,seed⟩
    intro x _ v
    change ‖W x v - W x v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg (a.nonneg z z0) (norm_nonneg v)
  let good := (range j).filter (ConvexReached a l u j g W s₀)
  have zp := depth_positive base g (finrank ℝ F)
  have zin : z ∈ good := mem_filter.mpr ⟨mem_range.mpr (by omega),start⟩
  have seed : good.Nonempty := ⟨z,zin⟩
  obtain ⟨i,hi,last⟩ := exists_max_image _ id seed
  obtain ⟨E,e₁,e₂,e₃,s,U,L,R,sub,pos,sz,space,tracks,high⟩ := (mem_filter.mp hi).2
  have ix : i < j := mem_range.mp (mem_filter.mp hi).1
  have dim' := high.dense.dimension np pos (price_upper s U (a.large i ((Nat.mul_lt_mul_of_pos_right ix rp).trans_le slots)))
  refine ⟨i,E,e₁,e₂,e₃,s,U,L,R,last z zin,sub,pos,sz,ix,tracks,high.dense,dim',high.dense.mass dim',?_⟩
  intro cut
  have next := convex_next a base slope minimum weight slots sub sz space tracks high cut
  have bound : i+1 < j := by
    obtain ⟨E',f₁,f₂,f₃,_,_,_,_,_,_,_,v,_⟩ := next
    have := depth_positive base g (finrank ℝ E')
    omega
  exact Nat.not_succ_le_self i (last (i+1) (mem_filter.mpr ⟨mem_range.mpr bound,next⟩))

end BGT.Gap.Power.Rotations.Interval
end

/-! A packing estimate using the remaining number of permissible splits. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {n h r w l i j p q u : ℕ} {g : ℕ → ℕ} {a : Schedule n h r w}

def ConvexExpansion (a : Schedule n h r w) (l u j : ℕ) (g : ℕ → ℕ) (p c m : ℕ) : Prop :=
  ∀ {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
    (i : ℕ) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)),
    0 < finrank ℝ E → finrank ℝ E ≤ n → finrank ℝ E ≤ m → i < j → h ≤ 32*n*finrank ℝ E →
    Dense n h (finrank ℝ E) (finrank ℝ E) (price s U (a.ρ i)) →
    2^(h^2) ≤ (price s U (a.ρ i))^(64*n^2) →
    ¬ ConvexSplit a l u g i s U →
    ∃ q : ℕ, 2*q ≤ p ∧ ∃ t ⊆ (relatives s U)^q, 2^c < t.card ∧
      ∀ X ∈ t, ∀ Y ∈ t, X ≠ Y →
        2*(2*(q:ℝ)*a.δ i + ((p:ℝ)^100)⁻¹) < ‖op X-op Y‖

theorem convex_packing {c m H : ℕ} (hp : 0 < H) (inc : m*h ≤ n*H) (pp : 0 < p) (fit : m ≤ n)
    (base : 1 < u) (slope : RankSteps g) (minimum : ∀ e, l ≤ u^(g e))
    (weight : 4*n*w ≤ l*h)
    (slots : j*r ≤ n) (fine : ∀ i, a.ρ i ≤ 1/2000) (room : Roomy a)
    (floor : ∀ d ≤ m, H ≤ 16*d^2 →
      CoveredProducts p d (2^H) c ∨ ∃ z, z + blockDepth u g d ≤ j ∧ ∀ i, z ≤ i → i < j → 2 ≤ (p:ℝ)*a.δ i)
    (expand : ConvexExpansion a l u j g q c m) :
    CoveredProducts p m (2^H) c := by
  classical
  intro F _ _ _ _ A B dim size sep cover
  by_contra! many
  let W := fun x : A => (x:F ≃ₗᵢ[ℝ] F)
  have many' (b : ℕ) : 2^H ≤ price univ W (a.ρ b) := by
    apply many.trans
    rw [← Fintype.card_coe A,← card_univ]
    apply card_le_cost
    intro i _ j _ ne
    exact (fine b).trans_lt (sep i i.prop j j.prop (fun e => ne (Subtype.ext e)))
  have count := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((many' 0).trans (price_upper _ _ (a.large 0 (by simpa using a.np))))
  rcases floor _ dim count with localBound | ⟨z,start,le⟩
  · exact many.not_gt (localBound A B le_rfl size sep cover)
  obtain ⟨i,E,e₁,e₂,e₃,s,U,L,R,bi,_,pos,space,hi,tracks,high,rank,mass,stop⟩ :=
    convex_selection (tighter a room) base slope minimum weight slots (dim.trans fit) start
      ((one_lt_pow₀ (by decide : (1:ℕ) < 2) hp.ne').trans_le (many' z)) (convex_seed dim fit inc (many' z))
  have inj := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  obtain ⟨k,_,t,sub,big,apart⟩ := expand i s U pos space (inj.trans dim) hi rank high mass stop
  have large : 1 < t.card := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans_lt big
  obtain ⟨X,hx,Y,hy,ne,_⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun _ => (0:ℕ)) (s := t) (t := {0}) (by simpa using large) (fun _ _ => mem_singleton_self _)
  have dp := le i bi hi
  have nn := a.nonneg i ((Nat.mul_lt_mul_of_pos_right hi a.rp).trans_le slots)
  have kp : 0 < k := by
    by_contra! z
    have g := card_le_card sub
    rw [show k = 0 by omega,pow_zero] at g
    exact large.not_ge (g.trans_eq (by simp))
  have len : 2*k ≤ p := by
    have f : 0 < a.δ i := pos_of_mul_pos_right (by linarith only [dp] : 0 < (p:ℝ)*a.δ i) (by positivity)
    have e := (apart X hx Y hy ne).trans_le ((norm_sub_le _ _).trans (add_le_add (norm_op X) (norm_op Y)))
    have y : 0 ≤ ((q:ℝ)^100)⁻¹ := by positivity
    have le : 2*(k:ℝ) ≤ p := le_of_mul_le_mul_right (by linarith only [dp,e,y]) f
    exact_mod_cast le
  have u := slack_width (show 1 ≤ (p:ℝ) by exact_mod_cast pp)
    (show 1 ≤ (k:ℝ) by exact_mod_cast kp) dp
  change Tracks s W U L R (3/4*a.δ i) at tracks
  refine big.not_ge ((packing_lift tracks (fun x _ => x.prop) len cover
    (by positivity) t sub ?_).trans size)
  intro x h y k' ne'
  have y' : 0 ≤ ((q:ℝ)^100)⁻¹ := by positivity
  linarith only [u,y',apart x h y k' ne']

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! A denser initial price removes the need to reserve additional stages for small blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {n h r w l i j p q u : ℕ} {g : ℕ → ℕ} {a : Schedule n h r w}

def ReserveExpansion (Y M : ℕ) (a : Schedule n h r w) (l u j : ℕ) (g : ℕ → ℕ) (p c m : ℕ) : Prop :=
  ∀ {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
    (i : ℕ) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)),
    0 < finrank ℝ E → finrank ℝ E ≤ n → finrank ℝ E ≤ m → i < j → h ≤ 32*n*finrank ℝ E →
    Dense n h (finrank ℝ E) (finrank ℝ E) (price s U (a.ρ i)) →
    2^(h^2) ≤ (price s U (a.ρ i))^(64*n^2) →
    (Y < finrank ℝ E ∨ i + M < j) →
    ¬ ConvexSplit a l u g i s U →
    ∃ q : ℕ, 2*q ≤ p ∧ ∃ t ⊆ (relatives s U)^q, 2^c < t.card ∧
      ∀ X ∈ t, ∀ Y ∈ t, X ≠ Y →
        2*(2*(q:ℝ)*a.δ i + ((p:ℝ)^100)⁻¹) < ‖op X-op Y‖

def enriched (a : Schedule n h r w) {b : ℕ} (raise : h ≤ b) : Schedule n b r w :=
  { a with
    hp := a.hp.trans_le raise
    room := a.room.trans (Nat.mul_le_mul_left _ raise) }

variable {Y M c m b v : ℕ}

theorem ReserveExpansion.early (test : ReserveExpansion Y M a l u j g p c m) :
    ConvexExpansion a l u (j-M) g p c m := by
  intro I E _ _ _ _ _ i s U pos dim cap idx money dens mass stop
  exact test i s U pos dim cap (by omega) money dens mass (Or.inr (by omega)) stop

theorem ReserveExpansion.small (test : ReserveExpansion Y M a l u j g p c m)
    (raise : h ≤ b) (high : 32*n*Y < b) (less : v ≤ m) :
    ConvexExpansion (enriched a raise) l u j g p c v := by
  intro I E _ _ _ _ _ i s U pos dim cap idx money dens mass stop
  have rank : Y < finrank ℝ E := by
    by_contra! low
    exact high.not_ge (money.trans (Nat.mul_le_mul_left _ low))
  refine test i s U pos dim (cap.trans less) idx (raise.trans money) ?_ ?_ (Or.inl rank) ?_
  · exact (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (Nat.mul_le_mul_left (n*finrank ℝ E+n*(finrank ℝ E-finrank ℝ E)) raise)).trans dens
  · exact (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (Nat.pow_le_pow_left raise 2)).trans mass
  · rintro ⟨t,sub,cheap,rest⟩
    refine stop ⟨t,sub,cheap.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)),rest⟩
    exact max_le_max le_rfl (Nat.div_le_div_right (Nat.mul_le_mul_left _ raise))

end Sketch
end BGT.Gap.Power.Rotations.Interval
end

/-! Charge for recording a pair of slots in proportion to the selected dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
open BGT.Gap.Power.Rotations.Sketch

set_option exponentiation.threshold 25000000

def columnIndex (t d : ℕ) := (min 3000001 (Nat.log t d)+999-2580000)/2

def pairIndex (t d : ℕ) := 2*columnIndex t d

def cellIndex (t d : ℕ) := max 5157000 (2574001 + 3*columnIndex t d)

variable {t d g e h : ℕ}

theorem cell_mono (le : e ≤ d) : cellIndex t e ≤ cellIndex t d := by
  have grow := Nat.log_mono_right (b := t) le
  unfold cellIndex columnIndex
  omega

theorem cell_base (t d : ℕ) : 5157000 ≤ cellIndex t d := le_max_left _ _

theorem pair_limit (t d : ℕ) : pairIndex t d ≤ 421000 := by
  unfold pairIndex columnIndex
  omega

theorem record_index (t d : ℕ) : 2574001+(columnIndex t d+pairIndex t d) ≤ cellIndex t d := by
  unfold pairIndex cellIndex
  omega

theorem pair_room (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    t^520*d ≤ t^2579799*t^(pairIndex t d) := by
  have tp : 1 < t := by omega
  have h := (Nat.log_mono_right (b := t) dim).trans_eq (Nat.log_pow tp 3000001)
  refine (Nat.mul_le_mul_left (t^520) (Nat.lt_pow_succ_log_self tp d).le).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by unfold pairIndex columnIndex; omega)

theorem cell_payment (big : 6000001 ≤ t) (rank : t^2579996 ≤ d)
    (low : h ≤ 2) : 2*(h*t^(cellIndex t d)) ≤ d*t^2579997 := by
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (by omega : 2*h ≤ t)).trans ?_
  rw [← pow_succ']
  have tp : 1 < t := by omega
  have dp := (pow_pos (by omega : 0 < t) _).trans_le rank
  have min := Nat.le_log_of_pow_le tp rank
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_log_le_self t dp.ne'))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by unfold cellIndex columnIndex; omega)

theorem column_allowance (e g : ℕ)
    (floor : 5157000 < max 5157000 (2574001 + 3*((min 3000001 e+999-2580000)/2)))
    (threshold : min (e-2051) (min (2578499+(e-2580000)/2) 2785000) ≤ g) :
    max 5157000 (2574001 + 3*((min 3000001 e+999-2580000)/2)) + 3000001*2 + 1 ≤
      e+g+5580000 := by
  have y := lt_of_not_ge (show ¬ 2574001 + 3*((min 3000001 e+999-2580000)/2) ≤ 5157000 by omega)
  rw [max_eq_right y.le]
  by_cases large : 3000001 ≤ e
  · rw [min_eq_left large]
    omega
  rw [min_eq_right (by omega : e ≤ 3000001)]
  have large' : 2700000 ≤ e := by clear threshold; omega
  clear floor y
  have lower : e + 2566000 ≤ 2*g := by
    rw [min_le_iff,min_le_iff] at threshold
    rcases threshold with p|p|p <;> omega
  clear threshold
  omega

theorem cell_price (big : 6000001 ≤ t)
    (threshold : min (Nat.log t d-2051) (min (2578499+(Nat.log t d-2580000)/2) 2785000) ≤ g) :
    3*t^(cellIndex t d) ≤ variablePrice (t^3000001) (t^5580000) (t^5157030) d (t^g) := by
  unfold variablePrice
  have tp : 0 < t := by omega
  by_cases low : cellIndex t d ≤ 5157000
  · refine le_trans ?_ (le_max_left _ _)
    exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by omega)))
  have dp : d ≠ 0 := by
    intro h
    simp [cellIndex,columnIndex,h] at low
  refine le_trans ?_ (le_max_right _ _)
  rw [Nat.le_div_iff_mul_le (by positivity)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_log_le_self t dp)))
  rw [show 3*t^(cellIndex t d)*(4*(t^3000001)^2) =
    12*(t^(cellIndex t d)*(t^3000001)^2) by ring,
    ← pow_mul,← pow_add,← pow_add,← pow_add]
  refine (Nat.mul_le_mul_right _ (by omega : 12 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right tp (column_allowance _ _ (not_le.mp low) threshold)

theorem main_rank_price (big : 6000001 ≤ t) :
    4*t^3000001*t^5157030 ≤ t^2577949*t^5580000 := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 4 ≤ t))).trans ?_
  rw [← pow_succ',← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end BGT.Gap.Power.Rotations.Interval
end

/-! Applying the dimension-dependent rank test at every adjusted scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval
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

theorem rank_floor {b v : ℕ} (big : 6000001 ≤ t) (y : t ≤ u) (dim : d ≤ t^3000001)
    (low : u^2789900 ≤ d) (choice : v = 0 ∨ v = 187000 ∧ u^2939000 ≤ d)
    (width : b ≤ u^v) :
    ∃ z, z + blockDepth u blockRank d ≤ stageCount u-b ∧ ∀ i, z ≤ i → i < stageCount u-b →
      2 ≤ (↑(2^(t^540000):ℕ):ℝ)*(outer (big.trans y)).δ i := by
  obtain ⟨h,p⟩ := rank_cost (big.trans y) (dim.trans (Nat.pow_le_pow_left y _)) low choice
  refine ⟨stageCount u - b - blockDepth u blockRank d,by omega,?_⟩
  intro i le hi
  apply geometric_floor _ (by unfold reservedStages; omega)
  refine (Nat.mul_le_mul_right _ (show reservedStages u-i+2 ≤ blockDepth u blockRank d+2+u^v by unfold reservedStages; omega)).trans ?_
  apply (Nat.pow_le_pow_iff_left (by decide : 100000 ≠ 0)).mp
  refine p.trans ((Nat.pow_le_pow_left dim 17995).trans ?_)
  exact rank_stretch (by omega) (by decide)

theorem rank_scale {m : ℕ} (dim0 : m ≤ t^2999941) (big : 6000001 ≤ t) (lower : t ≤ u)
    (test : ReserveExpansion (u^2635000) (u^187000) (outer (big.trans lower)) (u^2577949)
      u (stageCount u) blockRank (2^(u^2579975)) (u^5580004) m) :
    CoveredProducts (2^(t^540000)) m (2^(u^5579940)) (u^5580004) := by
  intro F _ _ _ _ W B dim
  have p : 0 < t := by omega
  have bound : m ≤ t^3000001 := dim0.trans (Nat.pow_le_pow_right p (by decide))
  have cap := bound.trans (Nat.pow_le_pow_left lower 3000001)
  have q := big.trans lower
  have scale : m*u^5580000 ≤ u^3000001*u^5579940 := by
    refine (Nat.mul_le_mul_right _ (dim0.trans (Nat.pow_le_pow_left lower _))).trans ?_
    rw [← pow_add,← pow_add]
  have up : 1 < u := by omega
  have stages : stageCount u * u^2784991 ≤ u^3000001 := by
    unfold stageCount
    rw [← pow_add]
  have fine : ∀ k, (outer q).ρ k ≤ 1/2000 := by
    intro k
    change widthAt (u^3000001) (9/2) k ≤ 1/2000
    unfold widthAt
    have h : 0 ≤ (k:ℝ)/(u^3000001:ℕ) := by positivity
    linarith only [h]
  have room : Roomy (outer q) := by
    unfold outer
    apply roomy_geometric
  have dense : ∀ f ≤ m, f ≤ u^2939000 →
      CoveredProducts (2^(t^540000)) f (2^(u^5579940)) (u^5580004) := by
    intro f sm low D _ _ _ _ U V dimV
    have raised : u^5580000 ≤ u^5640000 := Nat.pow_le_pow_right up.le (by decide)
    have high : 32*u^3000001*u^2635000 < u^5640000 := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 32 ≤ u))) ?_
      rw [← pow_succ',← pow_add]
      exact Nat.pow_lt_pow_right up (by decide)
    have total : f * u^5640000 ≤ u^3000001 * u^5579940 := by
      refine (Nat.mul_le_mul_right _ low).trans ?_
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right up.le (by decide)
    refine convex_packing (a := enriched (outer q) raised) (p := 2^(t^540000))
      (by positivity) total (by positivity) (sm.trans cap) up blockRank_steps
      (fun k => Nat.pow_le_pow_right up.le (blockRank_base k))
      ((main_rank_price q).trans (Nat.mul_le_mul_left _ raised)) stages fine (fun i hi => room i hi)
      ?_ (test.small raised high sm) U V dimV
    intro d hd count
    have y : u^2789900 ≤ d := by
      by_contra! low
      have bad : 16*d^2 < u^5579940 := by
        refine (Nat.mul_le_mul (by omega : 16 ≤ u) (Nat.pow_le_pow_left low.le 2)).trans_lt ?_
        rw [← pow_mul,← pow_succ']
        exact Nat.pow_lt_pow_right (by omega) (by decide)
      exact count.not_gt bad
    exact Or.inr (rank_floor (v := 0) (b := 0) big lower ((hd.trans sm).trans bound) y
      (Or.inl rfl) (Nat.zero_le _))
  refine convex_packing (a := outer q) (p := 2^(t^540000)) (by positivity) scale (by positivity)
    cap up blockRank_steps (fun k => Nat.pow_le_pow_right up.le (blockRank_base k))
    (main_rank_price q) ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans stages) fine room
    ?_ test.early W B dim
  intro d hd _
  rcases le_total d (u^2939000) with low|high
  · exact Or.inl (dense d hd low)
  exact Or.inr (rank_floor (v := 187000) big lower (hd.trans bound)
    ((Nat.pow_le_pow_right up.le (by decide : 2789900 ≤ 2939000)).trans high)
    (Or.inr ⟨rfl,high⟩) le_rfl)

end Sketch
end BGT.Gap.Power.Rotations.Interval
end
