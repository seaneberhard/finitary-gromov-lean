/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetCoverWave

/-! An explicit common scale for all the polynomial factors and all the sampled orders. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin retained retained_card)

def fullDegree (r L A J k : ℕ) : ℝ :=
  totalPrice r L A J + ↑(k*L) + ↑(degreePrice k L)

def timePrice (k L : ℕ) : ℝ :=
  16*(L:ℝ)*depth (rounds k)*↑(32*L)*2^(40+10*rounds k)

def weightAt (k L : ℕ) (D : ℝ) : ℝ :=
  (1+(↑(k*L):ℝ)^2+D+timePrice k L)⁻¹

variable {r k L A J : ℕ} {D : ℝ}

theorem weight_range (ap : 0 < A) (d : fullDegree r L A J k ≤ D) :
    let t := weightAt k L D
    0 ≤ D ∧ 0 < t ∧ t ≤ 1 ∧ CostRange r L A J k t ∧ Time (rounds k) L t := by
  let B := 1+(↑(k*L):ℝ)^2+D+timePrice k L
  have pr := price_positive r L J ap
  have dp : 0 ≤ D := le_trans (by unfold fullDegree; positivity) d
  have v : 0 ≤ timePrice k L := by unfold timePrice; positivity
  have pos : 0 < B := by unfold B; positivity
  have w : (0:ℝ) ≤ ↑(degreePrice k L) := Nat.cast_nonneg _
  have y : (0:ℝ) ≤ ↑(k*L) := Nat.cast_nonneg _
  have q := sq_nonneg (↑(k*L):ℝ)
  have b : (↑(k*L):ℝ)^2 ≤ B := by unfold B; linarith only [dp,v]
  unfold fullDegree at d
  have c : totalPrice r L A J ≤ B := by unfold B; linarith only [d,q,v,w,y]
  have e : timePrice k L ≤ B := by unfold B; linarith only [q,dp]
  have short {u : ℝ} (l : u ≤ B) : u*B⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ pos,one_mul]
    exact l
  change 0 ≤ D ∧ 0 < B⁻¹ ∧ B⁻¹ ≤ 1 ∧ CostRange r L A J k B⁻¹ ∧ Time (rounds k) L B⁻¹
  refine ⟨dp,inv_pos.mpr pos,?_,⟨by positivity,short b,short c⟩,by positivity,?_⟩
  · rw [inv_le_one₀ pos]
    unfold B
    linarith only [q,v,dp]
  · rw [eps,← one_div ((2:ℝ)^(40+10*rounds k)),le_div_iff₀ (by positivity)]
    convert short e using 1
    unfold timePrice
    ring

end Growth.ScalarGrid.Multiscale

end

/-! A simultaneous interpolation frame from a summable auxiliary polynomial. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin retained retained_card)

open Growth.ScalarGrid.Sublist Growth.ScalarGrid.Row Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Farey (gap)

variable {α : Type} [Fintype α] [DecidableEq α] {w : α → σ → ℂ} {S : Finset σ}
  {m : σ → σ} {r : α → ℕ} {L A J : ℕ} {D t : ℝ}

theorem supplied_frame (c : ∀ i, Sampled (r i) (w i) S A L) (h : ∀ i, Paired m (w i) S)
    (dist : Distinct w S univ) (rl : ∀ i, r i ≤ L) (ap : 0 < A) (k : 0 < S.card)
    (budget : S.card ≤ A^2*J) (i : α)
    (de : fullDegree (r i) L A J S.card ≤ D)
    (good : CostRange (r i) L A J S.card t)
    (M : Poly) (v : eval (w i) M = 1) (deg : M.totalDegree ≤ degreePrice S.card L)
    (cost : mass M ≤ gridMass S.card) (localBound : mass (zoom (w i) t M) ≤ Real.exp 1)
    (sums : ∑ j ∈ univ.erase i, mass (zoom (w j) t M) ≤ L*Real.exp 2) :
    ∃ P R V, Frame w J t D (totalMass S.card J L * gridMass S.card)
      (Row.error S.card J A L) i P R V := by
  have cw := c i
  have hw := h i
  have lp := cw.pos.trans_le (rl i)
  obtain ⟨R,e⟩ := global_exists cw.pos (rl i) ap J (w i) S
  have core := make_core e cw.pos cw.unit
  let U := R*onGrid (r i) L A J (w i) S
  let C₀ := cutoff m (w i) S A L
  let P := U*C₀
  have val : eval (w i) C₀ = 1 := cap_one hw (width_pos ap lp).le _
  refine ⟨P*M,R*C₀*M,representative P M J,?_,?_,?_,?_,?_,repr_ok P M J,?_⟩
  · rw [map_mul,map_mul,core.one,val,v,one_mul,one_mul]
  · unfold P
    rw [← sub_mul,← sub_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ core.same)
  · have d : ((P*M).totalDegree:ℝ) ≤ (P.totalDegree:ℝ) + ↑(degreePrice S.card L) := by
      exact_mod_cast (totalDegree_mul P M).trans (Nat.add_le_add_left deg P.totalDegree)
    exact d.trans ((add_le_add_left (core.product_degree m) _).trans de)
  · exact (mass_mul _ _).trans (mul_le_mul (core.product_mass hw k lp ap)
      cost (mass_nonneg _) (by unfold totalMass allowanceMass; positivity))
  · rw [map_mul]
    exact (mass_mul _ _).trans (mul_le_mul (core.left hw k cw.unit lp ap good)
      localBound (mass_nonneg _) (by positivity))
  · apply le_trans _ (mul_le_mul_of_nonneg_left sums (damped_nonneg S.card J A))
    rw [mul_sum]
    refine sum_le_sum fun j hj => repr_mass _ _ _ _ (damped_nonneg _ _ _) ?_
    rcases lt_or_ge (4*((A:ℝ)*L)^2*gap (w i) (w j) S) (S.card:ℝ) with near|far
    · exact Or.inl (Ideal.mul_mem_right _ _ (cw.close (c j) e (rl i) (rl j)
        budget (other dist hj) near))
    · exact Or.inr (core.right hw k (h j) (c j).unit lp ap far good)

end Growth.ScalarGrid.Multiscale

end

/-! Simultaneous Taylor separation with a linear grid cost. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin retained retained_card)

open Growth.ScalarGrid.Sublist Growth.ScalarGrid.Row Growth.ScalarGrid.TaylorJet
variable {α : Type} [Fintype α] [DecidableEq α] {k A L J : ℕ}
    {x : α → Fin k → ℂ} {r : α → ℕ} {D : ℝ}

theorem linear_pairs (c : ∀ i, Sampled (r i) (twin (x i)) (retained k) A L)
    (dist : Function.Injective x) (rl : ∀ i, r i ≤ L) (ap : 0 < A) (kp : 4 ≤ k)
    (budget : k ≤ A^2*J)
    (de : ∀ i, fullDegree (r i) L A J k ≤ D)
    (small : Row.error k J A L * liftCost J (weightAt k L D) ≤ 1/2)
    (i : α) :
    ∃ Q : MvPolynomial (Pair k) ℂ,
      (∀ j, Q-(if j = i then 1 else 0) ∈ (atPoint (twin (x j)))^(J+1)) ∧
      (Q.totalDegree:ℝ) ≤ D + ↑J ∧
      mass Q ≤ totalMass k J L * gridMass k * liftCost J (weightAt k L D) * 2 := by
  let t := weightAt k L D
  have u : ∀ j a, ‖x j a‖ = 1 := fun j a => (c j).unit (Sum.inl a)
  have z : ∀ j a, x j a ^ r j = 1 := fun j a => (c j).root (Sum.inl a)
  have h : ∀ j, Paired Sum.swap (twin (x j)) (retained k) := fun j => paired (u j)
  obtain ⟨pd,tp,ta,_,time⟩ := weight_range ap (de i)
  have pm : 0 ≤ totalMass k J L * gridMass k := by
    unfold totalMass allowanceMass gridMass
    positivity
  have good : ∀ j, CostRange (r j) L A J k t := fun j => (weight_range ap (de j)).2.2.2.1
  have lp := (c i).pos.trans_le (rl i)
  have frames : ∀ j, ∃ P R V, Frame (fun a => twin (x a)) J t D
      (totalMass k J L * gridMass k) (Row.error k J A L) j P R V := by
    intro j
    obtain ⟨M,one,deg,cost,all⟩ := linear_mesh (u j) kp lp
    have b : Uniform L t M := fun s sp sl => all s sp sl t time
    have f := supplied_frame c h (pair_distinct dist) rl ap
      (by rw [retained_card]; omega) (by rwa [retained_card]) j
      (by rw [retained_card]; exact de j) (t := t) (D := D)
      (by rw [retained_card]; exact good j) M one
      (by rwa [retained_card]) (by rwa [retained_card])
      (b.center (c j).pos (rl j) (z j)) (b.all dist (fun a => (c a).pos) rl z)
    simpa only [retained_card] using f
  obtain ⟨Q,vals,deg,cost⟩ := TaylorJet.select (fun j => (c j).unit) tp ta pd pm small frames i
  refine ⟨Q,fun j => ?_,deg,cost⟩
  apply unscale_pair tp
  rw [vals]
  split
  · rw [map_one,cut_fix (by simp)]
  · rw [map_zero,map_zero]

end Growth.ScalarGrid.Multiscale

end

/-! Exact Laurent interpolation on samples with degree linear in the grid size. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open MvPolynomial
variable {σ : Type}

local notation "Poly" => MvPolynomial σ ℂ

open Growth.ScalarGrid.Sublist (Pair twin retained retained_card)

open Growth.ScalarGrid.Laurent Growth.ScalarGrid.TaylorJet
open Growth.ScalarGrid.Sublist (pair_sample)
open Growth.ScalarGrid.Farey (Controlled)
open Growth.ScalarGrid.Row (totalMass)
variable {α : Type} [Fintype α] [DecidableEq α] {N k A L J : ℕ}
    {Z : α → Fin N → ℂ} {r : α → ℕ} {D ε : ℝ}

theorem linear_selector (c : ∀ i, Controlled (r i) (Z i) ε) (φ : α → Fin k ↪ Fin N)
    (dist : Function.Injective (fun i => Z i ∘ φ i))
    (rl : ∀ i, r i ≤ L) (ap : 0 < A) (kp : 4 ≤ k)
    (room : 8*((N:ℝ)+((A+1)/2:ℕ)*ε) ≤ (k:ℝ)*((A+1)/2:ℕ))
    (budget : k ≤ A^2*J) (de : ∀ i, fullDegree (r i) L A J k ≤ D)
    (small : Row.error k J A L * liftCost J (weightAt k L D) ≤ 1/2)
    (i : α) :
    ∃ (Q : LP k) (nz : ∀ j a, (Z j ∘ φ j) a ≠ 0),
      (∀ j, Q-(if j = i then 1 else 0) ∈ (RingHom.ker (value (nz j)))^(J+1)) ∧
      (Laurent.degree Q:ℝ) ≤ D + ↑J ∧
      weight Q ≤ totalMass k J L * gridMass k * liftCost J (weightAt k L D) * 2 := by
  have s := fun j => pair_sample (c j) (φ j) ap (by omega) room L
  obtain ⟨Y,ok,d,cost⟩ := linear_pairs s dist rl ap kp budget de small i
  have nz : ∀ j a, (Z j ∘ φ j) a ≠ 0 := by
    intro j a
    exact norm_ne_zero_iff.mp (by rw [Function.comp_apply,(c j).unit]; norm_num)
  refine ⟨fold Y,nz,fun j => ?_,(Nat.cast_le.mpr (fold_degree Y)).trans d,
    (fold_cost Y).trans cost⟩
  have h := fold_vanish (nz j) (ok j)
  rw [map_sub] at h
  split <;> rename_i u
  · rwa [ite_eq_left u,map_one] at h
  · rwa [ite_eq_right u,map_zero] at h

end Growth.ScalarGrid.Multiscale

end

/-! Polynomial scale bounds for the linear interpolation result. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Multiscale
open Growth.ScalarGrid.Seam Growth.ScalarGrid.Bump

open Growth.ScalarGrid.Farey (divisors)
open Growth.ScalarGrid.TaylorJet (liftCost invCost)

variable {k A J L r : ℕ} {x : ℝ}

theorem rounds_upper (kp : 4 ≤ k) : 256^rounds k ≤ 256*k := by
  have lo : 256^(rounds k).pred < k := Nat.pow_pred_clog_lt_self 256 (by omega)
  apply le_trans (b := 256^((rounds k).pred+1))
  · exact Nat.pow_le_pow_right (by decide) (by rw [Nat.pred_eq_sub_one]; omega)
  rw [pow_succ',mul_comm 256 k,mul_comm 256]
  exact Nat.mul_le_mul_right _ lo.le

theorem depth_upper (r : ℕ) : depth r ≤ 2^12*2^r := by
  have h : 0 < 2^r := by positivity
  unfold depth orderAt
  omega

theorem time_upper (kp : 4 ≤ k) (L : ℕ) :
    timePrice k L ≤ 2^77 * (↑(k*L):ℝ)^2 := by
  let R := rounds k
  have a : 2^(11*R) ≤ (256*k)^2 := by
    apply le_trans _ (Nat.pow_le_pow_left (rounds_upper kp) 2)
    rw [show (256:ℕ) = 2^8 by decide,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold R;omega)
  have b : depth R * 2^(40+10*R) ≤ 2^52 * (256*k)^2 := by
    apply le_trans (Nat.mul_le_mul_right _ (depth_upper R))
    rw [← pow_add,← pow_add,show 12+R+(40+10*R)=52+11*R by omega,pow_add 2 52]
    exact Nat.mul_le_mul_left _ a
  have e : (depth R:ℝ) * 2^(40+10*R) ≤ 2^52 * (256*(k:ℝ))^2 := by
    exact_mod_cast b
  calc
    timePrice k L = (16 * (L:ℝ) * ↑(32*L)) * ((depth R:ℝ) * 2^(40+10*R)) := by
      unfold timePrice R
      ring
    _ ≤ (16 * (L:ℝ) * ↑(32*L)) * (2^52 * (256*(k:ℝ))^2) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by push_cast; ring

theorem time_tenth (kp : 4 ≤ k) (big : 1024 ≤ k*L) :
    timePrice k L ≤ (↑(k*L):ℝ)^10 := by
  have h : (1024:ℝ) ≤ ↑(k*L) := by exact_mod_cast big
  have s : (2:ℝ)^77 ≤ (↑(k*L):ℝ)^8 :=
    (by norm_num : (2:ℝ)^77 ≤ 1024^8).trans (pow_le_pow_left₀ (by norm_num) h _)
  apply (time_upper kp L).trans
  apply (mul_le_mul_of_nonneg_right s (sq_nonneg _)).trans
  rw [← pow_add]

end Growth.ScalarGrid.Multiscale

end
