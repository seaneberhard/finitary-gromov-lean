/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IntervalPilotBalancedAdjoint
public import PowerGap.IntervalPilotGramTail
public import PowerGap.IntervalPilotMixedDiagonal
public import PowerGap.IntervalPilotPhaseCluster
public import PowerGap.PilotPrelude

/-! The power average costs an inverse length in the total dimension and a first moment on the prescribed rows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n v : ℕ}

set_option exponentiation.threshold 1200000

variable [Nontrivial E]

theorem OpeningWord.ad_mass (w : OpeningWord t v J W) (big : 6000001 ≤ t) :
    realTr (adjoint (adAverage W (balancedLength t v))*adAverage W (balancedLength t v)) ≤
      2*dR E^2 / power t (2*v-316) := by
  have i := w.lo
  rw [power,Nat.cast_pow]
  exact Spectrum.ad_mass big (by omega) w.squares

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The loss from passing to a family with small pairwise scalar traces. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {H k j n : ℕ} {ε : ℝ} {w : ℕ → ℂ} {u v : ℂ}

variable {I F : Type} [Finite I] {S : Finset I} {R : I → Rot E}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {η δ θ x : ℝ} {r l : ℕ}

variable {D : Finset (Rot E)} {Q m q : ℕ} {a : ℝ}

variable [Nontrivial E]

theorem EarlyFamily.cluster (p : EarlyFamily D J H Q S R) (s : ScalarList J K)
    (b : Early D J ε θ) (ph : 0 < H) (pq : 0 < Q) (nn : 0 ≤ ε) (tiny : ε ≤ 1/100)
    (few : 3000*(dR E*ε^2) ≤ r) (pos : 0 < η) (room : 8/H ≤ η^2)
    (fits : 2+η/4 ≤ 2^l*(η/4)) (le : 10*η ≤ δ)
    (cap : ∀ T ⊆ S, ThinFamily T R J → T.card ≤ n) :
    price S R δ ≤ n * 2^(l*2 + 2*l*(r*finrank ℝ E)) := by
  rcases eq_empty_or_nonempty S with e|ne
  · refine (cost_le_card _ _ _).trans ?_
    rw [e,card_empty]
    exact Nat.zero_le _
  let score := fun i j => bias J ((R i)⁻¹*R j)
  have sym (i j) : score i j = score j i := by
    rw [show score i j = bias J ((R i)⁻¹*R j) from rfl,← bias_reverse s,
      mul_inv_rev,inv_inv]
  have self (i) (_ : i ∈ S) : 1/50 ≤ score i i := by
    simp only [score,inv_mul_cancel,bias,map_one,ctau_one (scalar_skew (scalar_cases s).1),norm_one]
    norm_num
  have bound (T : Finset I) (t : T ⊆ S)
      (g : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → score i j < 1/50) : T.card ≤ n :=
    cap T t fun i hi j hj e =>
      b.small ((p i (t hi) j (t hj)).mem pq ph) nn tiny (g i hi j hj e)
  obtain ⟨T,h,j,hj,c,u⟩ := score_cluster S ne (fun i => op (R i)) δ score (1/50)
    sym self bound
  refine c.trans (Nat.mul_le_mul_left _ (flat_cover _ _ s (R j)
    (fun i hi => (p j hj i (h hi)).central) ?_ ph nn tiny few pos room fits le))
  intro i hi
  exact b.flat s nn tiny (by omega) ((p j hj i (h hi)).initial pq)
    ((by norm_num : (1:ℝ)/100 < 1/50).trans_le (u i hi))

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Taking the product over several powers and recording the cost once. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

def angleSieve (s : Finset ℕ) (h : ℕ) (U : Rot E) := ∏ q ∈ s, angleFilter h q U

variable {s : Finset ℕ} {h Q q : ℕ}

theorem sieve_one (pos : ∀ j ∈ s, 0 < j) (lim : h ≤ finrank ℝ E) :
    angleSieve s h (1 : Rot E) = 1 :=
  prod_eq_one fun j hj => angleFilter_one (pos j hj) lim

theorem sieve_unit (pos : ∀ j ∈ s, 0 < j) (lim : h ≤ finrank ℝ E) (U : Rot E) :
    |angleSieve s h U| ≤ 1 := by
  rw [angleSieve,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j hj => angleFilter_unit (pos j hj) lim U

theorem sieve_le (pos : ∀ j ∈ s, 0 < j) (lim : h ≤ finrank ℝ E) (U : Rot E) (e : q ∈ s) :
    |angleSieve s h U| ≤ |angleFilter h q U| := by
  rw [angleSieve,← mul_prod_erase _ _ e,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (sieve_unit (fun j hj => pos j (mem_of_mem_erase hj)) lim U)

theorem sieve_degree {I : Type} {W : Submodule ℝ (I → ℝ)}
    (f : I → Rot E) (one : (1 : I → ℝ) ∈ W)
    (rows : ∀ x y : E, (fun i => ⟪op (f i) x,y⟫) ∈ W)
    (g : Rot E) (lim : h ≤ finrank ℝ E) (top : ∀ j ∈ s, j ≤ Q) :
    (fun i => angleSieve s h (g⁻¹*f i)) ∈ W^(Q*finrank ℝ E*h*s.card) := by
  let v (q : ℕ) (i : I) := angleFilter h q (g⁻¹*f i)
  have p (q : ℕ) (hq : q ∈ s) : v q ∈ W^(Q*finrank ℝ E*h) :=
    row_power_mono one (Nat.mul_le_mul_right _ <| Nat.mul_le_mul_right _ <|
      (Nat.sub_le _ _).trans (top q hq)) (angleFilter_degree f one rows g lim q)
  have e : (fun i => angleSieve s h (g⁻¹*f i)) = ∏ q ∈ s, v q := by
    ext
    rw [Finset.prod_apply]
    rfl
  rw [e,pow_mul]
  exact row_prod p

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A version of the code bound allowing exceptional pairs detected by the determinant at a single power. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

variable {F I : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype I] {s : Finset ℕ} {h Q k M : ℕ} {a : ℝ}

def filterRank (d e k M : ℕ) := (e+k-1).choose k * (d^2+1)^M

omit [FiniteDimensional ℝ F] in
theorem filter_code_b (b : OrthonormalBasis A ℝ F) (f : I → Rot E) (v : I → F) (unit : ∀ i, ‖v i‖ = 1)
    (pos : ∀ j ∈ s, 0 < j) (top : ∀ j ∈ s, j ≤ Q) (lim : h ≤ finrank ℝ E)
    (deg : Q*finrank ℝ E*h*s.card ≤ M)
    (pair : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ a ∨
       ∃ q ∈ s, |angleFilter h q ((f i)⁻¹*f j)| ≤ a^k)
    (small : 2*((Fintype.card (Sym A k) * (finrank ℝ E^2+1)^M):ℝ)*(a^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*(Fintype.card (Sym A k) * (finrank ℝ E^2+1)^M) := by
  obtain ⟨W,p,one,rows⟩ := coordinate_space f (stdOrthonormalBasis ℝ E)
  rw [Fintype.card_fin] at p
  refine polynomial_code (a := a) b v unit p M k
    (fun i j => angleSieve s h ((f i)⁻¹*f j))
    (fun i => row_power_mono one deg (sieve_degree f one rows (f i) lim top)) ?_ ?_ ?_
  · intro i
    rw [inv_mul_cancel,sieve_one pos lim]
  · intro i j e
    rw [abs_mul,abs_pow]
    rcases pair i j e with l|⟨q,hq,r⟩
    · exact (mul_le_of_le_one_right (by positivity) (sieve_unit pos lim _)).trans
        (pow_le_pow_left₀ (abs_nonneg _) l _)
    · have b : |⟪v i,v j⟫| ≤ 1 := by simpa [unit] using abs_real_inner_le_norm (v i) (v j)
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) b)).trans
        ((sieve_le pos lim _ hq).trans r)
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using small

theorem filter_code (f : I → Rot E) (v : I → F) (unit : ∀ i, ‖v i‖ = 1)
    (pos : ∀ j ∈ s, 0 < j) (top : ∀ j ∈ s, j ≤ Q) (lim : h ≤ finrank ℝ E)
    (deg : Q*finrank ℝ E*h*s.card ≤ M)
    (pair : ∀ i j, i ≠ j → |⟪v i,v j⟫| ≤ a ∨
       ∃ q ∈ s, |angleFilter h q ((f i)⁻¹*f j)| ≤ a^k)
    (small : 2*(filterRank (finrank ℝ E) (finrank ℝ F) k M:ℝ)*(a^k)^2 ≤ 1) :
    Fintype.card I ≤ 2*filterRank (finrank ℝ E) (finrank ℝ F) k M := by
  have y := filter_code_b (stdOrthonormalBasis ℝ F) f v unit pos top lim deg pair
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at y
  exact y (by simpa only [filterRank,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using small)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Absorb the auxiliary polynomial dimension into one spare power in the spherical code estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000
variable {t d e n j i k m l r M L H a : ℕ}

theorem coordinate_price_bound (big : 6000001 ≤ t) (dim : d ≤ t^300001) :
    d^2+1 ≤ 2^(t^2) := by
  have a : d^2 ≤ t^600002 :=
    (Nat.pow_le_pow_left dim 2).trans_eq (pow_mul t 300001 2).symm
  have p : 0 < t^600002 := pow_pos (by omega) _
  calc
    _ ≤ 2*t^600002 := by omega
    _ ≤ t*t^600002 := Nat.mul_le_mul_right _ (by omega)
    _ = t^600003 := (pow_succ' _ _).symm
    _ ≤ (2^(t-2))^600003 := by
      apply Nat.pow_le_pow_left
      rw [show t-2=t-3+1 by omega,pow_succ']
      have := Nat.lt_two_pow_self (n := t-3)
      omega
    _ ≤ 2^(t^2) := by
      rw [← pow_mul,sq]
      apply Nat.pow_le_pow_right (by decide)
      refine (Nat.mul_le_mul_left (t-2) (show 600003 ≤ t+2 by omega)).trans ?_
      have ht : t-2+2=t := by omega
      nlinarith

theorem sieve_price_bound (big : 6000001 ≤ t) (dim : d ≤ t^300001)
    (deg : M ≤ d*t^m) (room : 2+m ≤ j) :
    (d^2+1)^M ≤ 2^(d*t^j) := by
  refine (Nat.pow_le_pow_left (coordinate_price_bound big dim) _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ deg).trans ?_
  rw [mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) room)

theorem filter_discount (big : 6000001 ≤ t) {N : ℕ} (cost : N ≤ 2^k) (i : ℕ) :
    (N:ℝ)*invPower t (i+1)^(2*k) ≤ invPower t i^(2*k) := by
  have h : N ≤ (t^1)^(2*k) := by
    rw [pow_mul]
    exact cost.trans (Nat.pow_le_pow_left (by
      rw [pow_one]; exact (show 2 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)) _)
  have g : (N:ℝ) ≤ power t 1^(2*k) := by unfold power; exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right g
    (pow_nonneg (invPower_pos big _).le _)).trans_eq ?_
  rw [← mul_pow,← invPower_mul,mul_left_comm,show invPower t 1 = (power t 1)⁻¹ from rfl,
    mul_inv_cancel₀ (power_pos big _).ne',mul_one]

theorem filter_small (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^300001)
    (size : e ≤ d*t^l) (deg : M ≤ d*t^m) (room : 2+m ≤ j) (cap : j ≤ l)
    (angle : l < j+(i+i)) :
    2*(filterRank d e (d*t^j) M:ℝ)*(invPower t (i+1)^(d*t^j))^2 ≤ 1 := by
  have tp : 0 < t := by omega
  have cheap : 8*((e+d*t^j-1:ℕ):ℝ)*invPower t i^2 ≤ ((d*t^j:ℕ):ℝ) := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _)]
    have a : 8*(e+d*t^j-1) ≤ (d*t^j)*t^(i+i) := by
      rw [mul_assoc,← pow_add]
      refine le_trans (b := 16*(d*t^l)) ?_ ?_
      · have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp cap)
        omega
      rw [mul_left_comm]
      refine Nat.mul_le_mul_left _ ?_
      apply (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)).trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right tp angle
    unfold power
    exact_mod_cast a
  have two := ((by omega : 2 ≤ t).trans (Nat.le_self_pow (by omega : j ≠ 0) t)).trans
    (Nat.le_mul_of_pos_left _ dp)
  refine le_trans ?_ (small_binomial _ _ two cheap)
  rw [filterRank,Nat.cast_mul,← mul_assoc,mul_assoc (2*_:ℝ),← pow_mul,mul_comm (d*t^j) 2]
  have p := invPower_pos big (i+1)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (filter_discount big (sieve_price_bound big dim deg room) i) (by positivity) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bound the size of a finite family after removing resonant pairs with a polynomial. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1500000
variable {t d e n j i k m l r M L H a : ℕ}

theorem filter_price (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^300001)
    (size : e ≤ d*t^l) (deg : M ≤ d*t^m) (room : 2+m ≤ j) (cap : j ≤ l) (hi : l ≤ 300001) :
    2*filterRank d e (d*t^j) M ≤ 2^(d*t^(j+4)) := by
  have tp : 0 < t := by omega
  have a := angular_rectangle_cost big (by decide : 0 ≤ 600002) (cap.trans hi) dim dp
    (size.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp hi)))
  have w : 2 ≤ 4*t^0 := by simp
  rw [filterRank,← Nat.mul_assoc]
  refine (Nat.mul_le_mul ((Nat.mul_le_mul_right _ w).trans a)
    (sieve_price_bound big dim deg room)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_add,show j+4 = j+3+1 by omega,pow_succ' t (j+3)]
  apply Nat.mul_le_mul_left
  have v := Nat.pow_le_pow_right tp (by omega : j ≤ j+3)
  exact (show t^(j+3)+t^j ≤ 2*t^(j+3) by omega).trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ t))

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Finset ℕ} {Q h : ℕ}

theorem filter_card (big : 6000001 ≤ t) (dp : 0 < finrank ℝ E)
    (dim : finrank ℝ E ≤ t^300001) (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (room : 2+m ≤ j) (cap : j ≤ l) (hi : l ≤ 300001) (angle : l < j+(i+i))
    (S : Finset I) (f : I → Rot E) (v : I → F) (unit : ∀ i ∈ S, ‖v i‖ = 1)
    (pos : ∀ j ∈ P, 0 < j) (top : ∀ j ∈ P, j ≤ Q) (lim : h ≤ finrank ℝ E)
    (deg : Q*finrank ℝ E*h*P.card ≤ finrank ℝ E*t^m)
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |⟪v x,v y⟫| ≤ invPower t (i+1) ∨
       ∃ q ∈ P, |angleFilter h q ((f x)⁻¹*f y)| ≤ invPower t (i+1)^(finrank ℝ E*t^j)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have a := filter_small big dp dim size le_rfl room cap angle
  have b := filter_code (fun x : S => f x) (fun x => v x)
    (fun x => unit x x.property) pos top lim deg
    (fun x y e => pair x x.property y y.property (fun l => e (Subtype.ext l))) a
  rw [Fintype.card_coe] at b
  exact b.trans (filter_price big dp dim size le_rfl room cap hi)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! First-order addition of small rotations in operator norm, with a quadratic error in the total length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

def offset (U : Rot E) := op U - 1

structure RotJet (U : Rot E) (A : E →L[ℝ] E) (r : ℝ) : Prop where
  length : ‖offset U‖ ≤ r
  error : ‖offset U - A‖ ≤ r^2

theorem jet_one : RotJet (1 : Rot E) 0 0 := by
  constructor <;> simp [offset]

theorem jet_letter (a : ‖offset U‖ ≤ r) : RotJet U (offset U) r :=
  ⟨a, by rw [sub_self,norm_zero]; exact sq_nonneg _⟩

theorem RotJet.mul (u : RotJet U A r) (v : RotJet V B s) : RotJet (U*V) (A+B) (r+s) := by
  constructor
  · have e : offset (U*V) = op U * offset V + offset U := by
      rw [offset,offset,offset,map_mul,mul_sub,mul_one]; abel
    rw [e,add_comm r s]
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans v.length)) u.length)
  have e : offset (U*V) - (A+B) =
      (offset U - A) + (offset V - B) + offset U * offset V := by
    simp only [offset,map_mul,sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add u.error v.error)) ((norm_mul_le _ _).trans
      (mul_le_mul u.length v.length (norm_nonneg _) ((norm_nonneg _).trans u.length)))).trans ?_)
  linarith only [mul_nonneg ((norm_nonneg _).trans u.length) ((norm_nonneg _).trans v.length)]

theorem RotJet.pow (u : RotJet U A r) (n : ℕ) : RotJet (U^n) ((n:ℝ) • A) (n*r) := by
  induction n with
  | zero => simpa using (jet_one (E := E))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
    exact ih.mul u

theorem RotJet.extend (u : RotJet U A r) (rs : r ≤ s) : RotJet U A s :=
  ⟨u.length.trans rs,u.error.trans (pow_le_pow_left₀ ((norm_nonneg _).trans u.length) rs _)⟩

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Changing the last exponent by any nonzero integer moves the linear term outside the earlier span. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

theorem gap_integer {a b : ℕ} (ne : a ≠ b) : 1 ≤ |(a:ℝ)-b| := by
  rcases lt_or_gt_of_ne ne with h|h
  · have p : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    linarith only [p,neg_le_abs ((a:ℝ)-b)]
  have p : (b:ℝ)+1 ≤ a := by exact_mod_cast h
  linarith only [p,le_abs_self ((a:ℝ)-b)]

def OutsideSpan (H : Submodule ℝ (E →L[ℝ] E)) (X : E →L[ℝ] E) (ε : ℝ) :=
  ∀ A ∈ H, ε < ‖X-A‖

variable {X : E →L[ℝ] E}

theorem OutsideSpan.digit (h : OutsideSpan H X ε) (a : A ∈ H) (b : B ∈ H)
    (ne : n ≠ m) : ε < ‖((n:ℝ) • X + A) - ((m:ℝ) • X + B)‖ := by
  let c := (n:ℝ)-m
  have p : 1 ≤ |c| := gap_integer ne
  have nz : c ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one p)
  have e : (n:ℝ) • X + A - ((m:ℝ) • X + B) = c • (X - c⁻¹ • (B-A)) := by
    rw [smul_sub,smul_inv_smul₀ nz,show c=(n:ℝ)-m from rfl,sub_smul]
    abel
  rw [e,norm_smul,Real.norm_eq_abs]
  exact (h _ (H.smul_mem _ (H.sub_mem b a))).trans_le (le_mul_of_one_le_left (norm_nonneg _) p)

theorem RotJet.apart (u : RotJet U A r) (v : RotJet V B r)
    (g : ε < ‖A-B‖) (room : δ + 2*r^2 ≤ ε) : δ < ‖op U-op V‖ := by
  have h : A-B = (op U-op V) - ((offset U-A)-(offset V-B)) := by
    unfold offset; abel
  rw [h] at g
  have p := g.trans_le ((norm_sub_le _ _).trans
    (add_le_add le_rfl (norm_sub_le_of_le u.error v.error)))
  linarith only [p,room]

theorem rot_shift_le (W U V : Rot E) : ‖op U - op V‖ ≤ ‖op (W*U) - op (W*V)‖ := by
  have e : op W⁻¹ * (op (W*U) - op (W*V)) = op U - op V := by
    rw [mul_sub,← map_mul,← map_mul,inv_mul_cancel_left,inv_mul_cancel_left]
  exact e.symm ▸ (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_op _))

theorem OutsideSpan.extend [FiniteDimensional ℝ E] (h : OutsideSpan H X ε)
    (e : 0 ≤ ε) (k : finrank ℝ H ≤ n) :
    finrank ℝ (H ⊔ ℝ ∙ X : Submodule ℝ (E →L[ℝ] E)) ≤ n+1 := by
  have nz : X ≠ 0 := by
    have q := e.trans_lt (h _ H.zero_mem)
    rwa [sub_zero,norm_pos_iff] at q
  have w := finrank_sup_add_finrank_inf_eq H (ℝ ∙ X)
  rw [finrank_span_singleton nz] at w
  omega

variable [DecidableEq (Rot E)]

structure JetTable {I : Type} (f : I → Rot E)
    (P : Finset (Rot E)) (H : Submodule ℝ (E →L[ℝ] E)) (r δ : ℝ) : Prop where
  mem : ∀ i, f i ∈ P
  approx : ∀ i, ∃ A ∈ H, RotJet (f i) A r
  apart : ∀ i j, i ≠ j → δ < ‖op (f i)-op (f j)‖

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Add a digit of length m. The quadratic remainder depends only on the sum of all the lengths used. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

variable [DecidableEq (Rot E)] {P : Finset (Rot E)}

variable {I : Type} {f : I → Rot E}

omit [DecidableEq (Rot E)] in
theorem digit_jet {i : Fin m} (u : ‖offset U‖ ≤ r) (v : RotJet V A s) :
    RotJet (U^(i:ℕ)*V) (((i:ℕ):ℝ) • offset U + A) (m*r+s) := by
  refine (((jet_letter u).pow i).mul v).extend (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le)
    ((norm_nonneg _).trans u)

theorem JetTable.step (a : JetTable f (P^n) H s δ)
    (one : 1 ∈ P) (mem : U ∈ P) (u : ‖offset U‖ ≤ r)
    (o : OutsideSpan H (offset U) ε)
    (room : δ+2*((m:ℝ)*r+s)^2 ≤ ε) :
    JetTable (fun p : Fin m × I => U^(p.1:ℕ) * f p.2)
      (P^(m+n)) (H ⊔ ℝ ∙ offset U) (m*r+s) δ := by
  constructor
  · rintro ⟨i,x⟩
    rw [pow_add]
    exact mul_mem_mul (pow_subset_pow_right one i.isLt.le (pow_mem_pow mem)) (a.mem x)
  · rintro ⟨i,x⟩
    obtain ⟨Y,hY,j⟩ := a.approx x
    exact ⟨_,Submodule.add_mem _ (Submodule.smul_mem _ (i.val:ℝ)
      (show offset U ∈ (H ⊔ ℝ ∙ offset U : Submodule ℝ (E →L[ℝ] E))
        from (show (ℝ ∙ offset U : Submodule ℝ (E →L[ℝ] E)) ≤ H ⊔ ℝ ∙ offset U from le_sup_right) (mem_span_singleton_self _)))
      ((show H ≤ H ⊔ ℝ ∙ offset U from le_sup_left) hY), digit_jet (i := i) u j⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ ne
  by_cases e : i = j
  · subst j
    exact (a.apart x y fun h => ne (by rw [h])).trans_le (rot_shift_le _ _ _)
  obtain ⟨Y,hY,c⟩ := a.approx x
  obtain ⟨Z,hZ,b⟩ := a.approx y
  exact (digit_jet (i := i) u c).apart (digit_jet (i := j) u b)
    (o.digit hY hZ fun h => e (Fin.ext h)) room

variable [FiniteDimensional ℝ E]

theorem digits_exists (one : 1 ∈ P) (en : 0 ≤ ε)
    (rich : ∀ H : Submodule ℝ (E →L[ℝ] E), finrank ℝ H < k →
      ∃ U ∈ P, ‖offset U‖ ≤ r ∧ OutsideSpan H (offset U) ε)
    (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) (l : n ≤ k) :
    ∃ (A : Type) (_ : Fintype A) (f : A → Rot E) (H : Submodule ℝ (E →L[ℝ] E)),
      Fintype.card A = m^n ∧ finrank ℝ H ≤ n ∧ JetTable f (P^(n*m)) H ((n*m:ℕ)*r) δ := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,⊥,by simp,by simp,?_,?_,?_⟩
    · simp
    · intro _
      exact ⟨0,zero_mem _,by simpa using (jet_one (E := E))⟩
    · intro _ _ ne; exact (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    obtain ⟨A,fa,f,H,c,h,j⟩ := ih (by omega)
    obtain ⟨U,u,b,o⟩ := rich H (by omega)
    have t : δ+2*((n.succ*m:ℕ)*r)^2 ≤ ε := by
      refine le_trans ?_ room
      gcongr
    rw [Nat.succ_mul,Nat.add_comm,Nat.cast_add,add_mul] at t
    refine ⟨Fin m × A,inferInstance,fun p => U^(p.1:ℕ)*f p.2,_,?_,o.extend en h,?_⟩
    · rw [Fintype.card_prod,c,Fintype.card_fin,pow_succ']
    · rw [Nat.succ_mul,Nat.add_comm,Nat.cast_add,add_mul]
      exact j.step one u b o t

theorem tiny_span (one : 1 ∈ P) (dn : 0 ≤ δ)
    (cap : ∀ D ⊆ P^(k*m), (∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ‖op U - op V‖) →
      D.card < m^k)
    (rn : 0 ≤ r) (room : δ+2*((k*m:ℕ)*r)^2 ≤ ε) :
    ∃ H : Submodule ℝ (E →L[ℝ] E), finrank ℝ H < k ∧
      ∀ U ∈ P, ‖offset U‖ ≤ r → ∃ A ∈ H, ‖offset U - A‖ ≤ ε := by
  by_contra! bad
  have en : 0 ≤ ε := le_trans (by positivity) room
  obtain ⟨A,fa,g,H,c,_,j⟩ := digits_exists one en bad rn room le_rfl
  have co : (univ.image g).card = m^k := by
    rw [card_image_of_injOn,card_univ,c]
    intro i _ l _ e
    by_contra ne
    have p := j.apart i l ne
    rw [e,sub_self,norm_zero] at p
    exact dn.not_gt p
  refine co.not_lt (cap _ (image_subset_iff.mpr fun i _ => j.mem i) ?_)
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨l,_,rfl⟩ := mem_image.mp hy
  exact j.apart i l fun e => ne (congrArg _ e)

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A coefficient of the conjugation action is quadratic in the entries of the rotation. Squaring the distance to a subspace costs degree four. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

theorem adj_coefficient (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    PolyTest 2 (dR E ^ 3) (fun U : Rot E => ⟪adRot U X,Y⟫) := by
  let b := stdOrthonormalBasis ℝ E
  have m := (test_op.mul (MatrixTest.fixed ((mat_op X).trans x))).mul test_op.adj
  have a (i) : ‖mat Y (b i)‖ ≤ 1 := ((mat Y).le_opNorm _).trans (by
    rw [b.orthonormal.norm_eq_one,mul_one]
    exact (mat_op Y).trans y)
  have h := poly_sum (I := Fin (finrank ℝ E)) univ fun i _ =>
    m (b i) (mat Y (b i)) (b.orthonormal.norm_eq_one i).le (a i)
  have u (U : Rot E) : mat (adRot U X) =
      op U * mat X * adjoint (op U) := by
    rw [adj_op_inv]
    exact mat_act U X
  simp_rw [pair_inner b,u]
  simp only [card_univ,Fintype.card_fin] at h
  exact h.weaken le_rfl (by unfold dR; exact le_of_eq (by ring))

theorem adj_coefficient_rev (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    PolyTest 2 (dR E ^ 3) (fun U : Rot E => ⟪adRot U⁻¹ X,Y⟫) := by
  have e (U : Rot E) : ⟪adRot U⁻¹ X,Y⟫ = ⟪adRot U Y,X⟫ := by
    rw [map_inv,← (adRot U).inner_map_map,real_inner_comm]
    change ⟪_,adRot U ((adRot U).symm X)⟫ = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  simp_rw [e]
  exact adj_coefficient y x

theorem project_norm_formula {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Submodule ℝ F) (v : F) :
    ‖S.starProjection v‖^2 =
      ∑ i, ⟪v,((stdOrthonormalBasis ℝ S) i : F)⟫^2 := by
  let b := stdOrthonormalBasis ℝ S
  change ‖S.orthogonalProjectionOnto v‖^2 = _
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i),← sq,real_inner_comm]
  change ⟪S.starProjection v,(b i : F)⟫^2 = _
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (b i).prop]

theorem polynomial_projection (T : Submodule ℝ (E ⊗[ℝ] E)) (x : ‖X‖ ≤ 1) :
    PolyTest 4 (dR T * dR E^6)
      (fun U : Rot E => ‖T.starProjection (adRot U⁻¹ X)‖^2) := by
  let b := stdOrthonormalBasis ℝ T
  have p (i) := adj_coefficient_rev x
    (show ‖(b i : E ⊗[ℝ] E)‖ ≤ 1 from (b.orthonormal.norm_eq_one i).le)
  have h := poly_sum (I := Fin (finrank ℝ T)) univ fun i _ => (p i).mul (p i)
  simp_rw [project_norm_formula T,sq]
  simp only [card_univ,Fintype.card_fin,← pow_add] at h
  exact h

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Mean square left outside a subspace by the orbit of a displacement. Fourth moments allow a different admissible rotation before sampling. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 1500000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

def residualAd (law : Law E) (T : Submodule ℝ (E ⊗[ℝ] E)) (X : E ⊗[ℝ] E) : ℝ :=
  law.mean (fun U => ‖Tᗮ.starProjection (adRot U⁻¹ X)‖^2)

omit [FiniteDimensional ℝ E] in
theorem Admissible.product {W : Rot E} (u : Admissible Q J K V)
    (v : Admissible Q J K W) : Admissible Q J K (V*W) := by
  constructor
  · rw [map_mul,← mul_assoc,u.left,mul_assoc,v.left,mul_assoc]
  · rw [map_mul,← mul_assoc,u.right,mul_assoc,v.right,mul_assoc]
  intro x h
  change V (W x) = x
  rw [v.fix x h,u.fix x h]

omit [FiniteDimensional ℝ E] in
theorem Admissible.inverse (u : Admissible Q J K V) : Admissible Q J K V⁻¹ := by
  have f (A : E →L[ℝ] E) (h : A * op V = op V * A) : A * op V⁻¹ = op V⁻¹ * A := by
    have e := congrArg (fun X => op V⁻¹ * X * op V⁻¹) h.symm
    simp only [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] at e
    simpa only [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] using e
  refine ⟨f J u.left,f K u.right,fun x hx => ?_⟩
  change V.symm x = x
  exact V.symm_apply_eq.mpr (u.fix x hx).symm

theorem residual_rotate (lawtest : MomentLaw law t Q J K)
    (ord : 4 ≤ momentOrder t (finrank ℝ E)) (x : ‖X‖ ≤ 1) (v : Admissible Q J K V)
    (T : Submodule ℝ (E ⊗[ℝ] E)) :
    residualAd law T (adRot V X) ≤ residualAd law T X +
      (dR Tᗮ*dR E^6)*(tower t 20610)⁻¹ := by
  have h := (abs_le.mp (lawtest.poly v.inverse ord (polynomial_projection Tᗮ x))).2
  change law.mean (fun U => ‖Tᗮ.starProjection (adRot (V⁻¹ * U)⁻¹ X)‖^2)
    - residualAd law T X ≤ _ at h
  simp only [mul_inv_rev,inv_inv,map_mul] at h
  exact (sub_le_iff_le_add'.mp h)

theorem residual_sub (law : Law E) (T : Submodule ℝ (E ⊗[ℝ] E))
    (X Y : E ⊗[ℝ] E) :
    residualAd law T (X-Y) ≤ 2*residualAd law T X + 2*residualAd law T Y := by
  unfold residualAd Law.mean
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  simp only [smul_eq_mul,map_sub]
  have h (x y : E ⊗[ℝ] E) : ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    linarith only [sq_nonneg (‖x‖-‖y‖)]
  refine (mul_le_mul_of_nonneg_left (h _ _) (law.pos i hi)).trans_eq ?_
  ring

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Reflections negating field lines are admissible. Reflecting in the line of a difference exchanges two orthogonal unit vectors. -/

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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

variable [FiniteDimensional ℝ E]

def negateOn (P : Submodule ℝ E) : Rot E := Pᗮ.reflection

theorem negateOn_fix (v : x ∈ Pᗮ) : negateOn P x = x :=
  reflection_mem_subspace_eq_self v

theorem negateOn_flip (v : x ∈ P) : negateOn P x = -x :=
  reflection_mem_subspace_orthogonalComplement_eq_neg (by rwa [orthogonal_orthogonal])

theorem negateOn_inv (P : Submodule ℝ E) : (negateOn P)⁻¹ = negateOn P :=
  reflection_inv

theorem negateOn_skew (a : adjoint A = -A) (h : ∀ z ∈ P, A z ∈ P) :
    A * op (negateOn P) = op (negateOn P) * A := by
  ext z
  change A (negateOn P z) = negateOn P (A z)
  rw [← starProjection_add_starProjection_orthogonal (K := P) z]
  have u := P.starProjection_apply_mem z
  have v := Pᗮ.starProjection_apply_mem z
  rw [map_add,negateOn_flip u,negateOn_fix v,map_add,map_neg,map_add A,
    map_add,negateOn_flip (h _ u),negateOn_fix (skew_preserves_orthogonal a h v)]

theorem field_sign (s : ScalarList J K) (free : fieldLine J K x ≤ Qᗮ) :
    Admissible Q J K (negateOn (fieldLine J K x)) := by
  obtain ⟨a,b,_⟩ := field_skew s
  obtain ⟨u,v⟩ := field_stable s x
  exact ⟨negateOn_skew a u,negateOn_skew b v,fun _ h => negateOn_fix (perp_symmetry free h)⟩

theorem field_skew_entry_zero (a : adjoint A = -A) (x : E) : ⟪A x,x⟫ = 0 := by
  have h := A.adjoint_inner_left x x
  rw [a,neg_apply,inner_neg_left,real_inner_comm x (A x)] at h
  rw [real_inner_comm]
  linarith

theorem field_swap_perp (s : ScalarList J K) (e : ‖x‖ = ‖y‖)
    (h : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    x+y ∈ (fieldLine J K (x-y))ᗮ := by
  apply perp_symmetry (Q := ℝ ∙ (x+y)) _ (mem_span_singleton_self _)
  rw [fieldLine_le]
  have b (u : E) : u ∈ (ℝ ∙ (x+y) : Submodule ℝ E)ᗮ ↔ ⟪u,x+y⟫ = 0 := by
    rw [mem_orthogonal_singleton_iff_inner_left]
  have m {D : E →L[ℝ] E} (a : adjoint D = -D) (v : D x ∈ fieldLine J K x)
      (w : D y ∈ fieldLine J K y) : D (x-y) ∈ (ℝ ∙ (x+y) : Submodule ℝ E)ᗮ := by
    rw [b,map_sub,inner_sub_left,inner_add_right,inner_add_right,
      field_skew_entry_zero a,field_skew_entry_zero a,
      (mem_orthogonal' _ _).mp (h v) _ (fieldLine_self _ _ _),
      (mem_orthogonal' _ _).mp (perp_symmetry h w) _ (fieldLine_self _ _ _)]
    ring
  obtain ⟨j,k,p,_⟩ := field_skew s
  obtain ⟨_,a,c,d⟩ := (fieldLine_le (J := J) (K := K) (x := x)).mp le_rfl
  obtain ⟨_,f,i,l⟩ := (fieldLine_le (J := J) (K := K) (x := y)).mp le_rfl
  refine ⟨?_,m j a f,m k c i,m p d l⟩
  rw [b,inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm x y,e]
  ring

theorem field_swap (s : ScalarList J K) (e : ‖x‖ = ‖y‖)
    (h : fieldLine J K x ≤ (fieldLine J K y)ᗮ) :
    negateOn (fieldLine J K (x-y)) x = y := by
  have a := negateOn_fix (field_swap_perp s e h)
  have b := negateOn_flip (fieldLine_self J K (x-y))
  rw [map_add] at a
  rw [map_sub] at b
  generalize negateOn (fieldLine J K (x-y)) x = u at *
  generalize negateOn (fieldLine J K (x-y)) y = v at *
  have r : u + u = y + y := by
    calc
      _ = (u+v)+(u-v) := by abel
      _ = _ := by rw [a,b]; abel
  exact smul_right_injective E (two_ne_zero' ℝ) (show (2:ℝ) • u = 2 • y by rw [two_smul,two_smul,r])

end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
