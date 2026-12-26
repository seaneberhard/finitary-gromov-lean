/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BulkBudget
public import PowerGap.PilotPrelude
public import PowerGap.SuccinctDiscComplex
public import PowerGap.SuccinctDiscRegular
public import PowerGap.SuccinctDiscShift
public import PowerGap.SuccinctProjectionCapture

/-! Weighted sums of consecutive shifts have Hilbert–Schmidt norm at most the square root of twice the length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

open TensorProduct
variable {a b' : ℕ → ℝ}

def packet (V : Rot E) (L n : ℕ) (a : ℕ → ℝ) :=
  ∑ i ∈ range L, a i • frame (op (V^(n+i)))

theorem packet_inner (V : Rot E) (L n m : ℕ) (a b : ℕ → ℝ) :
    ⟪packet V L n a,packet V L m b⟫ =
      ∑ i ∈ range L, ∑ j ∈ range L, a i*(b j*corr V (n+i) (m+j)) := by
  rw [packet,packet,sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  erw [real_inner_smul_left (frame _) _ (a i),real_inner_smul_right (frame _) (frame _) (b j),
    frame_pair,corr]

variable [Nontrivial E]

theorem Tiny.packet_norm (t : Tiny L V) (n : ℕ) (p : ∀ i, |a i| ≤ 1) :
    ‖packet V L n a‖^2 ≤ 2*(L:ℝ) := by
  rw [← real_inner_self_eq_norm_sq,packet_inner]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_).trans (t.gram le_rfl)
  rw [corr_move]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (p i)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (p j))

theorem Tiny.packet_pair (t : Tiny L V) (n : ℕ) (p : ∀ i, |a i| ≤ 1) (q : ∀ i, |b' i| ≤ 1) :
    |∑ i ∈ range L, ∑ j ∈ range L, a i * (b' j * corr V i (n+j))| ≤ 2*(L:ℝ) := by
  have h := abs_real_inner_le_norm (packet V L 0 a) (packet V L n b')
  rw [packet_inner] at h
  simp only [zero_add] at h
  refine h.trans ?_
  linarith only [t.packet_norm 0 p,t.packet_norm n q,
    sq_nonneg (‖packet V L 0 a‖ - ‖packet V L n b'‖)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The rectangular Cesàro sum is bounded linearly in the long side, even on bad phases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

open TensorProduct
variable {a b' : ℕ → ℝ}

def block (V : Rot E) (L n : ℕ) (a b : ℕ → ℂ) :=
  ∑ i ∈ range L, ∑ j ∈ range L, a i * (b j * corr V i (n+j))

variable [Nontrivial E]

theorem Tiny.block_norm (t : Tiny L V) (n : ℕ) {a b : ℕ → ℂ} (p : ∀ i, ‖a i‖ ≤ 1)
    (q : ∀ i, ‖b i‖ ≤ 1) : ‖block V L n a b‖ ≤ 8*(L:ℝ) := by
  have ax (i : ℕ) := (Complex.abs_re_le_norm (a i)).trans (p i)
  have ay (i : ℕ) := (Complex.abs_im_le_norm (a i)).trans (p i)
  have bx (i : ℕ) := (Complex.abs_re_le_norm (b i)).trans (q i)
  have by' (i : ℕ) := (Complex.abs_im_le_norm (b i)).trans (q i)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [block,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,zero_add,sum_sub_distrib,sum_add_distrib]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  linarith only [t.packet_pair n ax bx,t.packet_pair n ay by',t.packet_pair n ax by',
    t.packet_pair n ay bx]

def rect (V : Rot E) (L N : ℕ) (z : ℂ) :=
  ∑ i ∈ range L, ∑ j ∈ range N, (conj z)^i*(z^j*corr V i j)

theorem Tiny.rect_norm (t : Tiny L V) (u : ‖z‖ ≤ 1) (l : L ∣ N) :
    ‖rect V L N z‖ ≤ 8*(N:ℝ) := by
  obtain ⟨k,rfl⟩ := l
  induction k with
  | zero => simp [rect]
  | succ k ih =>
    have eq : rect V L (L*(k+1)) z = rect V L (L*k) z +
        block V L (L*k) (fun i => conj z ^ i) (fun i => z ^ (L*k+i)) := by
      simp only [rect,block,Nat.mul_succ,sum_range_add,sum_add_distrib]
    have p (i : ℕ) : ‖conj z ^ i‖ ≤ 1 := by
      rw [norm_pow,Complex.norm_conj];exact pow_le_one₀ (norm_nonneg _) u
    have q (i : ℕ) : ‖z ^ (L*k+i)‖ ≤ 1 := by
      rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) u
    rw [eq]
    exact (norm_add_le _ _).trans
      ((add_le_add ih (t.block_norm _ p q)).trans_eq (by rw [Nat.mul_succ,Nat.cast_add,mul_add]))

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The omitted endpoint and the excess tail in the shift cost at most three per short index. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

theorem high_end (V : Rot E) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol) (l : i < N) :
    ‖∑ j ∈ range (i+1), place V z i (N+j)‖ ≤ 1 := by
  have p (j : ℕ) : ‖place V z i (N+j)‖ ≤ ‖z‖^N := by
    rw [place_norm]
    have a : |corr V i (N+j)| ≤ 1 := (tau_bound _).trans (norm_op _)
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) u)).trans
      ((mul_le_of_le_one_right (by positivity) a).trans
        (pow_le_pow_of_le_one (norm_nonneg _) u (by omega)))
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => p j).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  have h := (Nat.cast_le (α := ℝ)).mpr (show i+1 ≤ N from l)
  have r : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact (mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ r (by decide : 2 ≠ 0)))
    (by positivity)).trans (d.trans (by norm_num [tol]))

variable [Nontrivial E]

theorem Tiny.one_row (t : Tiny L V) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol)
    (l : L ≤ N) (j : i < L) :
    ‖(↑((‖z‖^2)^i):ℂ) * signal N V z - ∑ k ∈ range N, place V z i k‖ ≤ 3 := by
  have eq := congrArg (fun m => ∑ k ∈ range m, place V z i k) (Nat.add_comm (i+1) N)
  rw [sum_range_add _ (i+1) N,sum_range_add _ N (i+1),shifted] at eq
  rw [show (↑((‖z‖^2)^i):ℂ) * signal N V z - ∑ k ∈ range N, place V z i k =
      (∑ k ∈ range (i+1), place V z i (N+k)) -
        ∑ k ∈ range (i+1), place V z i k by linear_combination eq]
  exact (norm_sub_le _ _).trans ((add_le_add (high_end V u d (j.trans_le l))
    (t.low u j.le)).trans (by norm_num))

theorem Tiny.all_rows (t : Tiny L V) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol)
    (l : L ≤ N) (r : L ∣ N) :
    (∑ i ∈ range L, (‖z‖^2)^i) * ‖signal N V z‖ ≤ 11*(N:ℝ) := by
  have a : ‖(↑(∑ i ∈ range L, (‖z‖^2)^i):ℂ) * signal N V z - rect V L N z‖ ≤ (L:ℝ)*3 := by
    rw [Complex.ofReal_sum,sum_mul,rect,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi =>
      t.one_row u d l (mem_range.mp hi)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  have c := (norm_le_norm_sub_add _ _).trans (add_le_add a (t.rect_norm u r))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)] at c
  linarith only [c,(Nat.cast_le (α := ℝ)).mpr l]

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The exceptional-phase loss is bounded by the ratio of the two test lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

theorem Tiny.uniform [Nontrivial E] (t : Tiny L V) (u : ‖z‖ ≤ 1) (d : (N:ℝ)^2*‖z‖^N ≤ tol)
    (l : L ≤ N) (r : L ∣ N) (p : 0 < L) (v : 1/2 ≤ ‖z‖^L) :
    ‖signal N V z‖ ≤ 44*(N:ℝ)/L := by
  have h : (L:ℝ)*(1/2)^2 ≤ ∑ i ∈ range L, (‖z‖^2)^i := by
    have w (i : ℕ) (hi : i ∈ range L) : (1/2:ℝ)^2 ≤ (‖z‖^2)^i := by
      rw [pow_right_comm]
      exact pow_le_pow_left₀ (by norm_num) (v.trans
        (pow_le_pow_of_le_one (norm_nonneg _) u (mem_range.mp hi).le)) 2
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum w
  rw [le_div_iff₀ (by positivity)]
  linarith only [(mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (t.all_rows u d l r)]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! The high-order square-sum estimate only uses the linear trace estimate for the short prefix. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

variable {A₀ B₀ : MomentGrid} {M₀ : ℕ} {δ : ℝ}

structure Window (N M L h : ℕ) (ε : ℝ) : Prop where
  high : 12 ≤ N
  length : N ≤ 2^h
  long : M ≤ N
  short : L ≤ M
  divides : L ∣ N
  positive : 0 < L
  cost : 45*(N:ℝ)/L * (2*h+2) * (144*arcDebit h N ε) ≤ (N:ℝ)/5000
  cut : ∃ m : ℕ, M ≤ m ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧ (N:ℝ)^2*ρ^N ≤ tol ∧
    Quiet N m h ρ (45*(N:ℝ)/L)

theorem Window.estimate [Nontrivial E] (w : Window N M₀ L h ε)
    (f : Bounded A₀) (g : Bounded B₀) (a : MixedStart A₀ true) (d : MixedStart B₀ false)
    (r : ∀ i, A₀ 0 i = traces J V i) (q : Charge N (144*arcDebit h N ε) (ordered N A₀ B₀))
    (t : Tiny L V) : Light M₀ V := by
  obtain ⟨m,lm,ρ,e,j,l,k,sc⟩ := w.cut
  have mn := sc.extra
  have ll := w.short.trans w.long
  have lp := w.positive
  have np : 0 < N := (by decide : 0 < 12).trans_le w.high
  obtain ⟨A,fee,ok⟩ := q
  refine trim_light np (by omega : m ≤ N) lm e j l (sc.energy e j (by positivity) w.cost ?_ A fee ?_)
  · intro z hz
    have eq : ‖(ρ:ℂ)*z‖ = ρ := by rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
    have a := t.uniform (eq.le.trans j) (by rw [eq]; exact k) ll w.divides lp
      (by rw [eq]; exact l.trans (pow_le_pow_of_le_one e j w.short))
    refine (add_le_add_left a 1).trans ?_
    have b : (L:ℝ) ≤ N := by exact_mod_cast ll
    have lp' : 0 < (L:ℝ) := by positivity
    field_simp
    linarith only [b]
  intro i hi
  exact ⟨(ok i hi).1,fun h => good_signal w.high f g a d r e j k
    (phase_norm np i) ((ok i hi).2 h)⟩

theorem tiny_of_step (p : StepMeets L δ A₀ B₀) (q : StepMeets L δ B₀ A₀) (e : δ ≤ 1/1000)
    (a : MixedStart A₀ true) (d : MixedStart B₀ false) (r : ∀ i, A₀ 0 i = traces J V i) :
    Tiny L V := by
  have l := local_summable p q e a d
  simp_rw [r] at l
  exact (sum_le_sum fun i _ => coeff_le V J i).trans l

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A finite radius retaining at least half of every required moment while damping the discarded degrees. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

set_option exponentiation.threshold 25000000
variable {t L M : ℕ}

theorem radial_point (p : 0 < M) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧ ρ^(2*M) ≤ 1/2 := by
  let x := 1/(2*(M:ℝ))
  have m : (1:ℝ) ≤ M := by exact_mod_cast p
  have q : 0 < x := by unfold x; positivity
  have b : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h : (M:ℝ)*x=1/2 := by unfold x; field_simp
  refine ⟨1-x,by linarith,by linarith,?_,?_⟩
  · have a := one_add_mul_le_pow (show -2 ≤ -x by linarith) M
    rw [sub_eq_add_neg]
    linarith only [a,h]
  have a : 2 ≤ (1+x)^(2*M) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ x) (2*M))
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h]
  have r : 0 ≤ 1-x := by linarith
  have v := mul_le_mul_of_nonneg_left a (pow_nonneg r (2*M))
  rw [← mul_pow] at v
  have k : (1-x)*(1+x) ≤ 1 := by nlinarith
  linarith only [v,pow_le_one₀ (mul_nonneg r (by positivity)) k (n := 2*M)]

theorem radius_tail (p : 0 < M) (q : (100000000:ℕ) ≤ 2^h)
    (n : N ≤ 2^h) (r : (2*M)*(3*h) ≤ N) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧ (N:ℝ)^2*ρ^N ≤ tol := by
  obtain ⟨a,u,v,l,k⟩ := radial_point p
  refine ⟨a,u,v,l,?_⟩
  have b : (N:ℝ) ≤ 2^h := by exact_mod_cast n
  have c : (100000000:ℝ) ≤ 2^h := by exact_mod_cast q
  have d : a^N ≤ (1/2)^(3*h) := by
    refine (pow_le_pow_of_le_one u v r).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) k _
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) b 2) d (by positivity) (by positivity)).trans ?_
  rw [Nat.mul_comm 3,pow_mul,div_pow,one_pow,div_pow,one_pow,tol,mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 100000000),one_mul]
  exact (mul_le_mul_of_nonneg_left c (by positivity)).trans_eq (pow_succ _ _).symm

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! An explicit damping and height budget for the first-return argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {H : ℝ}

theorem quiet_size (pos : 0 < m) (room : (h+1)*m < N) (extra : m+m < N)
    (long : K ≤ m) (low : 0 ≤ ρ) (hi : ρ ≤ 1)
    (mid : ρ^(2*K) ≤ 1/2) (tail : (N:ℝ)^3 * ρ^m ≤ tol)
    (tall : H ≤ 45*N) (grid : 100000000*(N:ℝ) ≤ 2^h) :
    Quiet N m h ρ H := by
  have x : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have y : (m:ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
  have z : (K:ℝ) ≤ N := by exact_mod_cast (by omega : K ≤ N)
  have b : (m:ℝ)^2 + 1 ≤ 2*(N:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) y 2,one_le_pow₀ x (n := 2)]
  have l : (N:ℝ)^2*ρ^m ≤ tol :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ x (by decide : 2 ≤ 3)) (by positivity)).trans tail
  have f : (N:ℝ)*ρ^m ≤ tol :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ x (by decide : 2 ≠ 0)) (by positivity)).trans l
  have a := mul_le_mul_of_nonneg_right b (pow_nonneg low m)
  have c : (2*H+1)*((m:ℝ)^2+1) ≤ (91*(N:ℝ))*(2*(N:ℝ)^2) :=
    mul_le_mul (by linarith only [tall,x]) b (by positivity) (by positivity)
  unfold tol at tail l f
  refine ⟨pos,room,extra,?_,by linarith only [f],?_,by linarith only [a,l],by linarith only [tall,grid,x]⟩
  · have s := one_add_mul_le_pow (show -2 ≤ ρ-1 by linarith) (2*K)
    rw [show 1 + (ρ-1) = ρ by ring, Nat.cast_mul,Nat.cast_ofNat] at s
    have r := mul_le_mul_of_nonneg_right z (show 0 ≤ 1-ρ by linarith)
    have p : 3*ρ^m + ρ ≤ 1 := by
      apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le x)
      linarith only [f,s,mid,r]
    nlinarith only [p,mul_le_of_le_one_right low hi]
  linarith only [mul_le_mul_of_nonneg_right c (pow_nonneg low m),tail]
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Choose a radius that damps the shorter truncation and retains the desired moments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

theorem return_radius (p : 0 < K) (d : K ≤ m) (x : (h+1)*m < N)
    (y : m+m < N) (n : 100000000*N ≤ 2^h) (r : (2*K)*(4*h) ≤ m) (l : 0 < b) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^K ∧ (N:ℝ)^2*ρ^N ≤ tol ∧
      Quiet N m h ρ (45*(N:ℝ)/b) := by
  obtain ⟨a,u,v,k,o⟩ := radial_point p
  have w : 100000000*(N:ℝ) ≤ 2^h := by exact_mod_cast n
  have s : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have f : (N:ℝ) ≤ 2^h := by linarith only [s,w]
  have g : 100000000 ≤ (2:ℝ)^h := by linarith only [s,w]
  have j : a^m ≤ (1/2)^(4*h) := by
    refine (pow_le_pow_of_le_one u v r).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) o _
  have t : (N:ℝ)^3*a^m ≤ tol := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) f 3) j (by positivity) (by positivity)).trans ?_
    rw [Nat.mul_comm 4,pow_mul,div_pow,one_pow,div_pow,one_pow,tol,mul_one_div]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 100000000),one_mul]
    exact (mul_le_mul_of_nonneg_left g (by positivity)).trans_eq (pow_succ _ _).symm
  refine ⟨a,u,v,k,?_,quiet_size (p.trans_le d) x y d u v o t
    (div_le_self (by positivity) (by exact_mod_cast l)) w⟩
  exact (mul_le_mul (pow_le_pow_right₀ s (by decide : 2 ≤ 3))
    (pow_le_pow_of_le_one u v (by omega : m ≤ N)) (by positivity) (by positivity)).trans t

set_option exponentiation.threshold 25000000
theorem return_scale {t : ℕ} (big : 6000001 ≤ t) (high : m+8 ≤ t) (b : ℕ) (l : 0 < b) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^(t^m) ∧ (↑(t^(m+6):ℕ):ℝ)^2*ρ^(t^(m+6)) ≤ tol ∧
      Quiet (t^(m+6)) (t^(m+3)) (t^2) ρ (45*(↑(t^(m+6):ℕ):ℝ)/b) := by
  have p : 0 < t := by omega
  refine return_radius (by positivity) (Nat.pow_le_pow_right p (by omega)) ?_ ?_ ?_ ?_ l
  · have a : t^2+1 < t^3 := by
      have h := Nat.mul_le_mul_right (t^2) (show 3 ≤ t by omega)
      rw [pow_succ' t 2]
      have v : 0 < t^2 := by positivity
      omega
    rw [show m+6=3+(m+3) by omega,pow_add t 3]
    exact Nat.mul_lt_mul_of_pos_right a (by positivity)
  · rw [show m+6=3+(m+3) by omega,pow_add t 3,← two_mul]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by omega : 2 < t) (Nat.le_self_pow (by decide) _))
      (by positivity)
  · have k : 100000000 ≤ t^2 := by
      exact le_trans (by decide) (Nat.pow_le_pow_left big 2)
    have u : t^(m+6+2) ≤ 2^(t^2) := by
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
      rw [← pow_mul,sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    rw [mul_comm]
    refine (Nat.mul_le_mul_left _ k).trans ?_
    rwa [← pow_add]
  rw [pow_add t m 3,pow_succ' t 2]
  exact (le_of_eq (by ring : 2*t^m*(4*t^2)=t^m*(8*t^2))).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A prefix slightly beyond the square root pays for every nonlinear phase correction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

set_option exponentiation.threshold 25000000
variable {t L : ℕ}

theorem return_limit (p : 0 < L) (e : 0 ≤ ε) (l : (L:ℝ)*ε ≤ 1)
    (r : 10^30*((h:ℝ)+1)^4*(N:ℝ) ≤ (L:ℝ)^2) :
    45*(N:ℝ)/L * (2*(h:ℝ)+2) * (144*arcDebit h N ε) ≤ (N:ℝ)/5000 := by
  have f : 0 < (L:ℝ) := by positivity
  have u := mul_le_mul r l (by positivity) (by positivity)
  have v := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) N)
  unfold arcDebit firstRate tol
  field_simp
  apply le_of_mul_le_mul_right _ f
  have k : 0 ≤ ((h:ℝ)+1)^4*(N:ℝ)^2*L*ε := by positivity
  have j : 0 ≤ (N:ℝ)*(L:ℝ)^2 := by positivity
  linarith only [v,k,j]

theorem return_room (big : 6000001 ≤ t) (r : n + 16 ≤ 2*m) :
    10^30*((↑(t^2:ℕ):ℝ)+1)^4*(↑(t^n:ℕ):ℝ) ≤ (↑(t^m:ℕ):ℝ)^2 := by
  have p : 6000001 ≤ (t:ℝ) := by exact_mod_cast big
  have f : 16*10^30 ≤ (t:ℝ)^8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) p 8)
  have h : (t:ℝ)^2 + 1 ≤ 2*t^2 := by linarith only [one_le_pow₀ (by linarith : (1:ℝ) ≤ t) (n := 2)]
  simp only [Nat.cast_pow]
  have l : ((t:ℝ)^2+1)^4 ≤ (2*(t:ℝ)^2)^4 := pow_le_pow_left₀ (by positivity) h 4
  have g : 10^30*((t:ℝ)^2+1)^4 ≤ (t:ℝ)^16 := by
    linarith only [l,mul_le_mul_of_nonneg_right f (show 0 ≤ (t:ℝ)^8 by positivity)]
  refine (mul_le_mul_of_nonneg_right g (by positivity)).trans ?_
  rw [← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)
end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A prefix of order one half in logarithmic scale suffices for the nonexceptional trace conclusion at the full order. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

set_option exponentiation.threshold 25000000
variable {t L M : ℕ}

def prefixDegree (m : ℕ) := m/2+14

theorem window_powers (big : 6000001 ≤ t) (low : 100 ≤ m) (high : m+8 ≤ t)
    (e : 0 ≤ ε) (l : power t (prefixDegree m)*ε ≤ 1) :
    Window (t^(m+6)) (t^m) (t^(prefixDegree m)) (t^2) ε := by
  have p : 0 < t := by omega
  have u : t^(m+6) ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  have q : prefixDegree m ≤ m := by unfold prefixDegree; omega
  have d : 0 < t^(prefixDegree m) := by positivity
  refine ⟨le_trans (by omega : 12 ≤ t) (Nat.le_self_pow (by omega) _),u,
    Nat.pow_le_pow_right p (by omega),Nat.pow_le_pow_right p q,
    pow_dvd_pow _ (by omega),d,return_limit d e l (return_room big (by unfold prefixDegree; omega)),?_⟩
  exact ⟨t^(m+3),Nat.pow_le_pow_right p (by omega),return_scale big high _ d⟩

theorem within_tol (big : 6000001 ≤ t) : (power t 2)⁻¹ ≤ tol := by
  rw [← one_div,tol]
  apply one_div_le_one_div_of_le (by norm_num)
  unfold power
  rw [Nat.cast_pow]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show (6000001:ℝ) ≤ t by exact_mod_cast big) 2)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! A linear estimate for the excess of a shortened trace polynomial. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {V : Rot E}


variable [Nontrivial E] {H c : ℝ}

theorem Quiet.charge (sc : Quiet N m h ρ H)
    (unit : ‖z‖ = ρ) (u : ‖z‖ ≤ 1) (nonneg : 0 ≤ c)
    (good : c ≤ 1 → ‖signal N V z‖ ≤ 1/40)
    (big : ‖signal N V z‖+1 ≤ H) :
    Bulk.excess (signal m V z) ≤ (signal m V z*(jump m V z)^h).re + (1/2:ℝ)^h + (2*h+2)*c := by
  have r := sc.extra
  have small : ‖signal m V z‖ ≤ ‖signal N V z‖ + 1/10000 := by
    have l := signal_trim V (show m ≤ N by omega) u
    rw [unit] at l
    have y := norm_sub_norm_le (signal m V z) (signal N V z)
    rw [norm_sub_rev] at y
    linarith only [l,y,sc.trim]
  have fit : 3*‖z‖^m + ‖z‖^2 ≤ 1 := by rw [unit]; exact sc.half
  have g := jump_near V sc.pos u fit
  rw [unit] at g
  have b := jump_unit V sc.pos fit
  have a := real_half (by linarith only [small,big] : ‖signal m V z‖ ≤ H)
    (mul_nonneg (by positivity) (pow_nonneg (unit ▸ norm_nonneg z) _)) sc.tiny b g
  refine Bulk.point_charge nonneg a (jump_diff b (g.trans (sc.acc.trans (by norm_num))) h) ?_
  intro x
  have ok : ‖signal m V z‖ ≤ 1/36 := by linarith only [small,good x]
  exact ⟨ok,jump_small ok b (g.trans sc.acc)⟩

theorem Quiet.total (sc : Quiet N m h ρ H)
    (e : 0 ≤ ρ) (u : ρ ≤ 1)
    (big : ∀ w : ℂ, ‖w‖ = 1 → ‖signal N V (ρ*w)‖ + 1 ≤ H)
    (A : ℕ → ℝ) (fee : ∑ i ∈ range N, A i ≤ c)
    (g : ∀ i ∈ range N, 0 ≤ A i ∧ (A i ≤ 1 → ‖signal N V (ρ*phase N i)‖ ≤ 1/40)) :
    ∑ i ∈ range N, Bulk.excess (signal m V (ρ*phase N i)) ≤ N*(1/2:ℝ)^h + (2*h+2)*c := by
  have r := sc.extra
  refine Bulk.sum_charge ?_ (return_cancel V ρ sc.room) fee
  intro i hi
  have l := phase_norm (by omega : 0 < N) i
  have d : ‖(ρ:ℂ)*phase N i‖ = ρ := by rw [norm_mul,l,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
  exact sc.charge d (d.le.trans u) (g i hi).1 (g i hi).2 (big _ l)

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Two consequences of the same screening argument. The excess estimate will allow a smaller exceptional subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

variable {A₀ B₀ : MomentGrid} {M₀ : ℕ} {δ : ℝ}

def Strong (N M L : ℕ) (V : Rot E) : Prop :=
  Light M V ∧ ∃ m : ℕ, M ≤ m ∧ m+m < N ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 1/2 ≤ ρ^M ∧
    (N:ℝ)*ρ^m ≤ 1/8 ∧ ∑ i ∈ range N, Bulk.excess (signal m V (ρ*phase N i)) ≤ L

set_option exponentiation.threshold 25000000

/-- In large dimension, retain the full rank saving in the charge instead
of estimating the rank fraction by the reciprocal of the prefix length. -/
theorem direct_excess_bound {J : ℕ} (n : N ≤ 2^h) (large : 2 ≤ J)
    (pos : 0 ≤ ε)
    (fee : 10^30*((h:ℝ)+1)^4*(N:ℝ)*ε ≤ (J:ℝ)) :
    (N:ℝ)*(1/2:ℝ)^h + (2*(h:ℝ)+2)*(144*arcDebit h N ε) ≤ (J:ℝ) := by
  have a : (N:ℝ)*(1/2:ℝ)^h ≤ 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast n
  have b : 2 ≤ (J:ℝ) := by exact_mod_cast large
  have q : 0 ≤ ((h:ℝ)+1)^4*(N:ℝ)*ε := by positivity
  have c : 2*((2*(h:ℝ)+2)*(144*arcDebit h N ε)) ≤ (J:ℝ) := by
    unfold arcDebit firstRate tol
    linarith only [q,fee]
  linarith only [a,b,c]

theorem direct_excess_powers {t l : ℕ} (big : 6000001 ≤ t) (bound : l ≤ 470000)
    (length : t^(l+6) ≤ 2^(t^2)) (pos : 0 ≤ ε)
    (scale : (↑(t^350000:ℕ):ℝ)*ε ≤ 1) :
    (↑(t^(l+6):ℕ):ℝ)*(1/2:ℝ)^(t^2) +
      (2*(↑(t^2:ℕ):ℝ)+2)*(144*arcDebit (t^2) (t^(l+6)) ε) ≤ (↑(t^140000:ℕ):ℝ) := by
  apply direct_excess_bound length (le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) _)) pos
  have q := return_room (n := l+6) (m := 245000) big (by omega)
  refine (mul_le_mul_of_nonneg_right q pos).trans ?_
  rw [← Nat.cast_pow,← pow_mul,show 245000*2 = 140000+350000 by decide,pow_add,Nat.cast_mul,mul_assoc]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (α := ℝ) (t^140000))

theorem direct_excess_rank {t d r : ℕ} (big : 6000001 ≤ t)
    (dim : t^2920000 ≤ d) (small : r ≤ t^2560000) :
    (↑(t^350000:ℕ):ℝ)*(4*(r:ℝ)*(d:ℝ)⁻¹) ≤ 1 := by
  have p : 0 < t := by omega
  have dp : 0 < (d:ℝ) := by exact_mod_cast (pow_pos p 2920000).trans_le dim
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ dp,one_mul]
  have a : t^350000*(4*r) ≤ d := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 4 ≤ t) small)).trans ?_
    rw [← pow_succ',← pow_add]
    exact (Nat.pow_le_pow_right p (by decide)).trans dim
  exact_mod_cast a

/-- Above this dimension the exceptional proportion is much smaller
than the square root estimate used in the first trace calculation. -/
def excessDegree (t d l : ℕ) := if t^2920000 ≤ d then 140000 else prefixDegree l

theorem Window.rank_excess {t l d : ℕ}
    (w : Window (t^(l+6)) (t^l) (t^(prefixDegree l)) (t^2) ε)
    (big : 6000001 ≤ t) (bound : l ≤ 470000) (pos : 0 ≤ ε)
    (saving : t^2920000 ≤ d → (↑(t^350000:ℕ):ℝ)*ε ≤ 1) :
    (↑(t^(l+6):ℕ):ℝ)*(1/2:ℝ)^(t^2) +
      (2*(↑(t^2:ℕ):ℝ)+2)*(144*arcDebit (t^2) (t^(l+6)) ε) ≤
      (↑(t^(excessDegree t d l):ℕ):ℝ) := by
  unfold excessDegree
  split
  · exact direct_excess_powers big bound w.length pos (saving (by assumption))
  obtain ⟨_,_,_,_,_,_,_,sc⟩ := w.cut
  exact Bulk.arc_budget (pow_pos (by omega : 0 < t) (l+6)) w.positive w.cost sc.wide

def AtLevel (t l : ℕ) (V : Rot E) : Prop :=
  Strong (t^(l+6)) (t^l) (t^(excessDegree t (finrank ℝ E) l)) V

theorem Window.strong [Nontrivial E] {L₂ : ℕ} (w : Window N M₀ L h ε)
    (f : Bounded A₀) (g : Bounded B₀) (a : MixedStart A₀ true) (d : MixedStart B₀ false)
    (r : ∀ i, A₀ 0 i = traces J V i) (q : Charge N (144*arcDebit h N ε) (ordered N A₀ B₀))
    (t : Tiny L V)
    (fee₂ : (N:ℝ)*(1/2:ℝ)^h + (2*(h:ℝ)+2)*(144*arcDebit h N ε) ≤ (L₂:ℝ)) : Strong N M₀ L₂ V := by
  refine ⟨w.estimate f g a d r q t,?_⟩
  obtain ⟨m,lm,ρ,e,j,l,k,sc⟩ := w.cut
  have mn := sc.extra
  have ll := w.short.trans w.long
  have lp := w.positive
  have np : 0 < N := (by decide : 0 < 12).trans_le w.high
  obtain ⟨A,fee,ok⟩ := q
  refine ⟨m,lm,mn,ρ,e,j,l,sc.trim.trans (by norm_num),?_⟩
  refine le_trans (sc.total e j ?_ A fee ?_) fee₂
  · intro z hz
    have eq : ‖(ρ:ℂ)*z‖ = ρ := by rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg e]
    have a := t.uniform (eq.le.trans j) (by rw [eq]; exact k) ll w.divides lp
      (by rw [eq]; exact l.trans (pow_le_pow_of_le_one e j w.short))
    refine (add_le_add_left a 1).trans ?_
    have b : (L:ℝ) ≤ N := by exact_mod_cast ll
    have lp' : 0 < (L:ℝ) := by positivity
    field_simp
    linarith only [b]
  intro i hi
  exact ⟨(ok i hi).1,fun h => good_signal w.high f g a d r e j k
    (phase_norm np i) ((ok i hi).2 h)⟩

end Disc

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Pair the rank error with the four neighboring moment entries. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X Y M H D B : E →L[ℝ] E} {ε η : ℝ}
variable {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ E)

open Submodule
variable [FiniteDimensional ℝ E] {Q W : Submodule ℝ E} {R : Fin 4 → E →L[ℝ] E}
  {J K P : E →L[ℝ] E}

variable {S A : E →L[ℝ] E}

variable {Z : E →L[ℝ] E} {k t : ℕ} {law : Law E}
set_option exponentiation.threshold 25000000

variable {U : Rot E} {m L : ℕ}

def loopPrice (A B : MomentGrid) (ε : ℝ) (m i j : ℕ) :=
  ‖A 0 i‖ + ‖A m (j+1)‖ + ε + (‖B 1 i‖ + ‖A (m+1) j‖ + ε)

theorem screen_cost (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (cx : Commute J X) (cy : Commute J Y)
    {w : Fin 4} (lo : w = 0 ∨ w = 1) (m i j : ℕ) (l : Fin 4) :
    |loopTerm (units4 J K l) (adjoint (units4 J K w)*X^(m+1)) X Y i j -
      loopTerm (screen P (units4 J K) l) (adjoint (screen P (units4 J K) w)*X^(m+1)) X Y i j| ≤
      2*ε*loopPrice (momentsOf J X Y) (momentsOf J Y X) ε m i j := by
  have a (k : ℕ) : Commute J (altWord X Y k) := cy.mul_right ((cx.mul_right cy).pow_right _)
  have b := screen_pair s p t ep (pow_small x (m+1)) (pow_small (mul_small y x) i)
    (alt_small x y j) (cx.pow_right _) ((cy.mul_right cx).pow_right _) (a j) lo l
  have c := screen_pair s p t ep (pow_small x (m+1)) (alt_small x y i) (pow_small (mul_small x y) j)
    (cx.pow_right _) (a i) ((cx.mul_right cy).pow_right _) lo l
  have e : X^(m+1)*altWord X Y j = X^m*(X*Y)^(j+1) := by
    rw [pow_succ X,mul_assoc,alt_power]
  rw [ctau_swap s cx,e] at b
  rw [ctau_alt s cy] at c
  simp only [loopTerm,loopPrice,momentsOf,pow_zero,one_mul,pow_one]
  rw [sub_sub_sub_comm,mul_add (2*ε) (_ + _ + ε)]
  exact (abs_sub _ _).trans (add_le_add b c)

theorem screen_loop (s : ScalarList J K) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) (cx : Commute J X) (cy : Commute J Y)
    {w : Fin 4} (lo : w = 0 ∨ w = 1) (m k : ℕ) :
    |loopSum (units4 J K) (adjoint (units4 J K w)*X^(m+1)) X Y k -
      loopSum (screen P (units4 J K)) (adjoint (screen P (units4 J K) w)*X^(m+1)) X Y k| ≤
      8*ε*∑ i ∈ range (k+1), loopPrice (momentsOf J X Y) (momentsOf J Y X) ε m i (k-i) := by
  rw [loopSum,loopSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _ =>
    screen_cost s p t ep x y cx cy lo m i (k-i) l).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end

/-! Sum the other factors in the convolution before adding up the rank errors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Succinct
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε δ : ℝ}

theorem small_tail_one (a : ∀ m i, ‖A m i‖ ≤ 1) (m : ℕ) (h : k ≤ 1) :
    sizeTail A m k ≤ 2^m := by
  refine le_trans ?_ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  interval_cases k
  · simp [sizeTail]
  simpa [sizeTail] using a m 1

theorem small_rows (a : ∀ m i, ‖A m i‖ ≤ 1) (b : ∀ m i, ‖B m i‖ ≤ 1)
    (m : ℕ) (h : k ≤ 1) : TightRows A B m k :=
  ⟨by simpa using small_tail_one a 0 h,by simpa using small_tail_one b 1 h,
   small_tail_one a m h,small_tail_one a (m+1) h⟩

theorem head_tail (a : ∀ m i, ‖A m i‖ ≤ 1) (m : ℕ) (h : n ≤ k) :
    ∑ j ∈ range (n+1), ‖A m j‖ ≤ sizeTail A m k + 1 := by
  rw [sum_range_succ']
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => norm_nonneg _)) (a _ _)

theorem screen_row (a : ∀ m i, ‖A m i‖ ≤ 1) (b : ∀ m i, ‖B m i‖ ≤ 1)
    (row : TightRows A B m k) (h : n ≤ k) (fee : (↑(n+1:ℕ):ℝ)*ε ≤ 1) :
    ∑ i ∈ range (n+1), loopPrice A B ε m i (n-i) ≤ 12*2^m := by
  have u := sum_range_reflect (fun i => ‖A m (i+1)‖) (n+1)
  have v := sum_range_reflect (fun i => ‖A (m+1) i‖) (n+1)
  rw [Nat.add_sub_cancel] at u v
  have w : ∑ i ∈ range (n+1), ‖A m (i+1)‖ ≤ sizeTail A m k + 1 := by
    rw [sum_range_succ]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun _ _ _ => norm_nonneg _)) (a _ _)
  simp only [loopPrice,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [u,v]
  obtain ⟨e,f,g,k'⟩ := row
  rw [pow_succ] at k'
  linarith only [w,head_tail a 0 h,head_tail b 1 h,head_tail a (m+1) h,e,f,g,k',fee,
    one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]

end Sketch
end BGT.Gap.Power.Rotations.Succinct
end
