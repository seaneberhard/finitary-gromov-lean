/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhRootLaw
public import PowerGap.FrontSievePhaseWindow

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Changing the two bases of a packing estimate while retaining room for the next fine net. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem round_grid (big : 120000000 ≤ t) (lg : t ≤ m)
    (pd : 0 < D) (sd : D ≤ 6000000) (low : m^D ≤ t^n) :
    ∃ y : ℕ, m ≤ y ∧ t^n ≤ y^D ∧ y^D ≤ t^(n+1) := by
  obtain ⟨y,r,a,b⟩ := Fractional.round pd (by omega : 2*D+1 ≤ m) low
  refine ⟨y,r,a,?_⟩
  rw [pow_succ']
  exact b.trans (Nat.mul_le_mul_right _ (by omega))

theorem grid_lower (pos : 0 < t) (pd : 0 < D) (l : y^D ≤ t^n)
    (v : n*w ≤ D*x) : y^w ≤ t^x := by
  apply (Nat.pow_le_pow_iff_left pd.ne').mp
  rw [← pow_mul,← pow_mul,mul_comm w,mul_comm x,pow_mul y]
  exact (Nat.pow_le_pow_left l w).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right pos v))

theorem cover_weaken (cp : CoveredProducts p d (2^G) H)
    (pp : 0 < p) (len : p ≤ q) (dim : n ≤ d) (cheap : G ≤ A)
    (budget : U ≤ H) : CoveredProducts q n (2^A) U := by
  intro E _ _ _ _ W B d' h sep cover
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) cheap)
  refine cp W B (d'.trans dim) (h.trans (Nat.pow_le_pow_right (by decide) budget)) sep ?_
  intro X hx
  obtain ⟨Y,l,e⟩ := cover X (pow_subset_pow_right (mem_insert_self _ _) len hx)
  exact ⟨Y,l,e.trans (precision_shrink pp len)⟩

def GridCovers (t n A : ℕ) :=
  ∀ i : ℕ, CoveredProducts (2^(t^26221270)) n (2^(t^(A+4*i))) (t^(A+4*(i+1)+2))

end

/-! An explicit four-unit step in the power exponent for the price array. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem price_array (big : 120000000 ≤ t) (pd : 0 < D) (sd : D ≤ 6000000)
    (pz : 0 < z) (sz : z ≤ 6000000) (edge : z+4 ≤ r) (top : r ≤ 6000000)
    (floor : 53000000 ≤ A)
    (given : ∀ y ≥ t, ∀ u ≥ y, CoveredProducts (2^(y^w)) (y^D) (2^(u^z)) (u^r))
    (lower : D ≤ x) (time : (x+1)*w ≤ D*26221270)
    (cost : (x+1)*r ≤ D*A) (dim : n ≤ t^x) : GridCovers t n A := by
  have tp : 0 < t := by omega
  obtain ⟨y,ty,lo,hi⟩ := round_grid big le_rfl pd sd (Nat.pow_le_pow_right tp lower)
  have len := grid_lower tp pd hi time
  have high := grid_lower tp pd hi cost
  intro i E _ _ _ _ W B
  have e : y^r ≤ t^(A+4*(i+1)+2) := high.trans (Nat.pow_le_pow_right tp (by omega))
  obtain ⟨u,yu,base,last⟩ := round_grid big ty (by omega) top e
  have k : (A+4*(i+1)+2+1)*z ≤ r*(A+4*i) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ edge)
    rw [add_mul z,mul_comm z,show A+4*(i+1)+2+1 = (A+4*i)+7 by omega,add_mul]
    omega
  exact cover_weaken (given y ty u yu) (by positivity)
    (Nat.pow_le_pow_right (by decide) len) (dim.trans lo) (grid_lower tp (by omega) last k) base W B

end

/-! Two independent ways to pay for the restrictions in a spectral block. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem Earlier.grid (given : Earlier H) (big : 120000000 ≤ t) (start : H ≤ t)
    (floor : 53000000 ≤ A) (low : 2999941 ≤ x) (time : (x+1)*1013300 ≤ 2999941*26221270)
    (cost : (x+1)*5014624 ≤ 2999941*A) (dim : n ≤ t^x) : GridCovers t n A :=
  price_array big (by decide) (by decide) (by decide : 0 < 5014584) (by decide)
    (by decide) (by decide) floor (fun y ty => given y (start.trans ty)) low time cost dim

theorem Prior.grid (given : Prior H 1153847 4153870) (big : 120000000 ≤ t) (start : H ≤ t)
    (floor : 53000000 ≤ A) (low : 3000000 ≤ x) (time : (x+1)*1153847 ≤ 3000000*26221270)
    (cost : (x+1)*4153874 ≤ 3000000*A) (dim : n ≤ t^x) : GridCovers t n A :=
  price_array big (by decide) (by decide) (by decide : 0 < 4153870) (by decide)
    (by decide) (by decide) floor (fun y ty => given y (start.trans ty)) low time cost dim

end

/-! A sufficiently large scale pays every fixed power of a logarithm. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

open Filter
theorem poly_log_cutoff (r : ℕ) :
    ∃ C : ℕ, ∀ t ≥ C, 10^160 ≤ Nat.log 2 t ∧ (Nat.log 2 t)^r ≤ t := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt r
    (by norm_num : (1:ℝ)<2)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨v,hv⟩ := eventually_atTop.mp h
  refine ⟨2^(max v (10^160)),?_⟩
  intro t ht
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have lg := (Nat.le_log_iff_pow_le (by decide : 1<2) tp.ne').mpr ht
  obtain ⟨a,b⟩ := max_le_iff.mp lg
  refine ⟨b,le_trans ?_ (Nat.pow_log_le_self 2 tp.ne')⟩
  have v₁ : ((Nat.log 2 t:ℕ):ℝ)^r / 2^(Nat.log 2 t) < 1 := hv _ a
  rw [div_lt_one (by positivity)] at v₁
  exact_mod_cast v₁.le

def ProbeSpace (t : ℕ) : Prop :=
  10^160 ≤ Nat.log 2 t ∧ (Nat.log 2 t)^(3*(2*10^49)) ≤ t

theorem probe_cutoff : ∃ C : ℕ, ∀ t ≥ C, ProbeSpace t :=
  poly_log_cutoff (3*(2*10^49))

end

/-! A dyadic degree and an explicit number of probes, with a small total loss. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

def probeBits (l : ℕ) := 10^110*l^2

theorem probe_degree (s : ProbeSpace t)
    (dim : d ≤ t^71300000) :
    ∃ e, d^2 ≤ 2^(2^e) ∧ (2*probeBits (2^e))^(2*10^49) ≤ t := by
  let q := Nat.log 2 t
  have h : 10^160 ≤ q := s.1
  have qp : q ≠ 0 := by omega
  let e := Nat.log 2 q+30
  have ell : (q+1)*142600000 ≤ 2^e := by
    have a : q+1 ≤ 2^(Nat.log 2 q+1) := Nat.lt_pow_succ_log_self (by decide) q
    rw [show e = Nat.log 2 q+1+29 from rfl,pow_add _ _ 29]
    exact Nat.mul_le_mul a (by decide)
  have up : 2^e ≤ q*2^30 := by
    rw [show e = Nat.log 2 q+30 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 qp)
  refine ⟨e,?_,?_⟩
  · have u := dim.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self
      (by decide : 1<2) t).le _)
    refine (Nat.pow_le_pow_left u 2).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ell
  apply le_trans _ s.2
  change _ ≤ q^(3*(2*10^49))
  rw [pow_mul q]
  apply Nat.pow_le_pow_left
  unfold probeBits
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up 2))).trans ?_
  rw [mul_pow]
  nlinarith only [Nat.mul_le_mul_left (q^2) h]

end

/-! The phase depth and the logarithmic grid precision fit. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}

theorem probe_depth (e : ℕ) (h : (2*probeBits (2^e))^(2*10^49) ≤ t) :
    10^49*(1+4*(2^e+6)) ≤ t := by
  have a := (Nat.le_self_pow (by decide : 2*10^49 ≠ (0:ℕ)) _).trans h
  unfold probeBits at a
  have b := Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) (2^e)
  have s : 0 < (2:ℕ)^e := by positivity
  omega

theorem probe_enough (l : ℕ) :
    128*(l:ℝ)^2 ≤ probeBits l*(1/10^52:ℝ)^2 := by
  unfold probeBits
  push_cast
  linarith only [sq_nonneg (l:ℝ)]

theorem probe_pulse : (2*Growth.Sieve.Phases.pulse 6)^2 ≤ (1/10^24:ℝ) := by
  norm_num [Growth.Sieve.Phases.pulse]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
