/- Finite estimates for the growth project, 24 December 2026.
Apache-2.0. -/
module
public import PowerGap.GridJetPlaneFactor
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Passing from rational angle parameters to complex roots of unity. -/

@[expose] public noncomputable section
open Finset Polynomial
namespace Growth.ScalarGrid.Farey

variable {T m : ℕ}

variable {z w : ℂ}

def RootAtMost (T : ℕ) (z : ℂ) : Prop := ∃ m : ℕ, 0 < m ∧ m ≤ T ∧ z^m=1

theorem residue (j : ℤ) (hm : 0 < m) :
    ∃ a : ℕ, a < m ∧ ∃ q : ℤ, (j:ℝ) = a+(q:ℝ)*m := by
  have pos : 0 < (m:ℤ) := by exact_mod_cast hm
  let a := j % m
  have lo : 0 ≤ a := Int.emod_nonneg j pos.ne'
  have hi : a < (m:ℤ) := Int.emod_lt_of_pos j pos
  have eq : j = (a.toNat : ℤ)+ (j/m)*m := by
    rw [Int.toNat_of_nonneg lo,mul_comm]
    exact (Int.emod_add_mul_ediv _ _).symm
  refine ⟨a.toNat,by omega,j/m,?_⟩
  exact_mod_cast eq

theorem RootAtMost.grid_rep (h : RootAtMost T z) :
    ∃ x ∈ grid T, turn x = z := by
  obtain ⟨m,mp,mt,hm⟩ := h
  have nz : z ≠ 0 := by
    intro eq
    rw [eq,zero_pow mp.ne'] at hm
    exact zero_ne_one hm
  have root : Complex.exp ((m:ℂ)*Complex.log z) = 1 := by
    rw [Complex.exp_nat_mul,Complex.exp_log nz,hm]
  obtain ⟨j,r⟩ := Complex.exp_eq_one_iff.mp root
  obtain ⟨a,lt,q,hq⟩ := residue j mp
  refine ⟨(a:ℝ)/m,in_grid lt mt,?_⟩
  have den : (m:ℂ) ≠ 0 := by exact_mod_cast mp.ne'
  have expr : Complex.log z =
      (↑(2*Real.pi*((a:ℝ)/m) : ℝ) : ℂ)*Complex.I + (q:ℂ)*(2*↑Real.pi*Complex.I) := by
    have rr := congrArg Complex.ofReal hq
    push_cast at rr ⊢
    apply mul_left_cancel₀ den
    rw [r,rr]
    field_simp
  have eq := Complex.exp_log nz
  rw [expr,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one] at eq
  exact eq

theorem RootAtMost.unit (h : RootAtMost T z) : ‖z‖ = 1 := by
  obtain ⟨x,_,rfl⟩ := h.grid_rep
  exact turn_unit x

theorem cardinal_on_roots (hw : RootAtMost T w) :
    ∃ P : ℝ[X], Probability P ∧
      (P.natDegree:ℝ) ≤ 4*(T:ℝ)^2 * (1+Real.log ((T:ℝ)^2)) ∧
      atPoint P (w/w) = 1 ∧
      ∀ z, RootAtMost T z → z ≠ w → atPoint P (z/w) = 0 := by
  obtain ⟨x,hx,rfl⟩ := hw.grid_rep
  obtain ⟨P,p,d,v,k⟩ := cardinal_polynomial hx
  refine ⟨P,p,d,v,?_⟩
  intro z hz ne
  obtain ⟨y,hy,rfl⟩ := hz.grid_rep
  exact k y hy (fun q => ne (congrArg turn q))

end Growth.ScalarGrid.Farey

end

/-! Rotation preserves the coefficient norm of the positive polynomial. -/

@[expose] public noncomputable section
open Finset Polynomial
namespace Growth.ScalarGrid.Farey

variable {T m : ℕ}

variable {P : ℝ[X]} {w z : ℂ}

def weight (Q : ℂ[X]) : ℝ := ∑ i ∈ Q.support, ‖Q.coeff i‖

def shift (P : ℝ[X]) (w : ℂ) : ℂ[X] :=
  P.sum fun i a => monomial i ((a:ℂ)*(w⁻¹)^i)

theorem shift_coeff (P : ℝ[X]) (w : ℂ) (i : ℕ) :
    (shift P w).coeff i = (P.coeff i:ℂ)*(w⁻¹)^i := by
  rw [shift,coeff_sum,sum_def]
  by_cases hi : i ∈ P.support
  · rw [sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hji
      simp [coeff_monomial,hji.symm]
  · have z : P.coeff i = 0 := not_not.mp (by simpa only [mem_support_iff] using hi)
    rw [z,Complex.ofReal_zero,zero_mul]
    apply sum_eq_zero
    intro j hj
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    simp [coeff_monomial,ne.symm]

theorem shift_degree (P : ℝ[X]) (w : ℂ) :
    (shift P w).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [shift_coeff,coeff_eq_zero_of_natDegree_lt hi,Complex.ofReal_zero,zero_mul]

theorem shift_eval (P : ℝ[X]) (w z : ℂ) :
    (shift P w).eval z = atPoint P (z/w) := by
  rw [shift,sum_def,eval_finsetSum,atPoint,eval₂_eq_sum,sum_def]
  apply sum_congr rfl
  intro i _
  rw [eval_monomial,div_eq_mul_inv,mul_pow]
  change (P.coeff i:ℂ)*(w⁻¹)^i*z^i = (P.coeff i:ℂ)*(z^i*(w⁻¹)^i)
  ring

theorem shift_weight (hp : Probability P) (hw : ‖w‖ = 1) : weight (shift P w) = 1 := by
  have val : ∀ i, ‖(shift P w).coeff i‖ = P.coeff i := by
    intro i
    rw [shift_coeff,norm_mul,norm_pow,norm_inv,hw,inv_one,one_pow,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp.pos i)]
  have eq : (shift P w).support = P.support := by
    ext i
    rw [mem_support_iff,mem_support_iff,← norm_ne_zero_iff,val]
  have h := hp.total
  rw [eval_eq_sum,sum_def] at h
  simp only [one_pow,mul_one] at h
  rw [weight,eq]
  exact (sum_congr rfl (fun i _ => val i)).trans h

theorem exact_cardinal (hw : RootAtMost T w) :
    ∃ Q : ℂ[X], weight Q = 1 ∧
      (Q.natDegree:ℝ) ≤ 4*(T:ℝ)^2 * (1+Real.log ((T:ℝ)^2)) ∧ Q.eval w = 1 ∧
      ∀ z, RootAtMost T z → z ≠ w → Q.eval z = 0 := by
  obtain ⟨P,p,d,v,k⟩ := cardinal_on_roots hw
  have r : ((shift P w).natDegree:ℝ) ≤ P.natDegree := by exact_mod_cast shift_degree P w
  refine ⟨shift P w,shift_weight p hw.unit,r.trans d,?_,?_⟩
  · rw [shift_eval,v]
  · intro z hz ne
    rw [shift_eval,k z hz ne]

end Growth.ScalarGrid.Farey

end

/-! The factor for all competitors with one prescribed common divisor. It annihilates the required jets. -/

@[expose] public noncomputable section
open Finset Polynomial
namespace Growth.ScalarGrid.Farey

variable {T m : ℕ}

variable {P : ℝ[X]} {w z : ℂ} {r d s L A : ℕ}

theorem Probability.power (p : Probability P) (k : ℕ) : Probability (P^k) := by
  induction k with
  | zero => rw [pow_zero];exact Probability.one
  | succ k ih => rw [pow_succ];exact ih.mul p

theorem Probability.compose_power (p : Probability P) (d : ℕ) :
    Probability (P.comp (X^d)) := by
  refine ⟨?_,by rw [eval_comp,eval_pow,eval_X,one_pow,p.total]⟩
  intro i
  rw [comp_eq_sum_left,coeff_sum,sum_def]
  refine sum_nonneg ?_
  intro j _
  rw [← pow_mul]
  exact ((Nonneg.const (p.pos j)).mul (Nonneg.powX (d*j))) i

theorem shift_pow (P : ℝ[X]) (w : ℂ) (k : ℕ) :
    shift (P^k) w = (shift P w)^k := by
  apply Polynomial.funext
  intro x
  rw [eval_pow,shift_eval,shift_eval,atPoint,atPoint,eval₂_pow]

theorem lift_power (P : ℝ[X]) (w z : ℂ) (d : ℕ) :
    (shift (P.comp (X^d)) w).eval z = atPoint P (z^d / w^d) := by
  rw [shift_eval,atPoint,atPoint,eval₂_comp,eval₂_X_pow,div_pow]

theorem quotient_order (a : 0 < r) (b : r ≤ L) (h : w^r = 1) (div : d ∣ r)
    (lo : 0 < d) (small : r/d ≤ A) : RootAtMost (min A (L/d)) (w^d) := by
  refine ⟨r/d,Nat.div_pos (Nat.le_of_dvd a div) lo,le_min small (Nat.div_le_div_right b),?_⟩
  rw [← pow_mul,Nat.mul_div_cancel' div,h]

theorem separated (a : w^r = 1) (b : z^s = 1) (div : Nat.gcd r s = d)
    (lo : 0 < d) (off : w^d ≠ 1) : z^d ≠ w^d := by
  subst d
  intro eq
  have y : (w^r.gcd s)^(r/r.gcd s) = 1 := by
    rw [← pow_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left r s),a]
  have x : (w^r.gcd s)^(s/r.gcd s) = 1 := by
    rw [← eq,← pow_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right r s),b]
  have h := pow_gcd_eq_one.mpr ⟨y,x⟩
  rw [(Nat.coprime_div_gcd_div_gcd lo).gcd_eq_one,pow_one] at h
  exact off h

/-- For fixed d the single chosen factor works at every competing order s with gcd r s = d.
There is no accumulated error in the coefficient norm. -/
theorem off_grid (a : 0 < r) (b : r ≤ L) (h : w^r = 1) (div : d ∣ r)
    (lo : 0 < d) (small : r/d ≤ A) (off : w^d ≠ 1) (J : ℕ) :
    ∃ Q : ℂ[X], weight Q = 1 ∧ Q.eval w = 1 ∧
      (Q.natDegree:ℝ) ≤ 4*(J+1:ℝ)*L*A*(1+Real.log ((↑(min A (L/d)) : ℝ)^2)) ∧
      ∀ s : ℕ, 0 < s → s ≤ L → Nat.gcd r s = d → s/d ≤ A →
        ∀ z : ℂ, z^s = 1 → (X-C z)^(J+1) ∣ Q := by
  let T := min A (L/d)
  have hv := quotient_order a b h div lo small
  obtain ⟨P,pos,deg,one,k⟩ := cardinal_on_roots hv
  have unit := RootAtMost.unit (show RootAtMost r w from ⟨r,a,le_rfl,h⟩)
  refine ⟨(shift (P.comp (X^d)) w)^(J+1),?_,?_,?_,?_⟩
  · rw [← shift_pow]
    exact shift_weight ((pos.compose_power d).power (J+1)) unit
  · rw [eval_pow,lift_power,one,one_pow]
  · have deg' : (P.natDegree:ℝ) ≤ 4*(T:ℝ)^2*(1+Real.log ((T:ℝ)^2)) := deg
    have cap : 1 ≤ T := by
      obtain ⟨m,mpos,mt,_⟩ := hv
      exact mpos.trans_le mt
    have ta : T ≤ A := min_le_left _ _
    have tl : d*T ≤ L := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le lo).mp (min_le_right _ _)
    have upper : (d:ℝ)*T*T ≤ (L:ℝ)*A := by exact_mod_cast Nat.mul_le_mul tl ta
    have lg : 0 ≤ Real.log ((T:ℝ)^2) := Real.log_nonneg
      (one_le_pow₀ (by exact_mod_cast cap))
    have dc : (P.comp (X^d)).natDegree ≤ P.natDegree*d := by
      simpa only [natDegree_X_pow] using (natDegree_comp_le (p:=P) (q:=X^d))
    have aux := (natDegree_pow_le (p:=shift (P.comp (X^d)) w) (n:=J+1)).trans
      (Nat.mul_le_mul_left _ ((shift_degree _ _).trans dc))
    have dd : (((shift (P.comp (X^d)) w)^(J+1)).natDegree:ℝ) ≤
        (J+1:ℝ)*((P.natDegree:ℝ)*d) := by exact_mod_cast aux
    have step := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right deg'
      (Nat.cast_nonneg d : 0 ≤ (d:ℝ))) (show 0 ≤ (J+1:ℝ) by positivity)
    have last := mul_le_mul_of_nonneg_left upper
      (show 0 ≤ 4*(J+1:ℝ)*(1+Real.log ((T:ℝ)^2)) by positivity)
    change _ ≤ 4*(J+1:ℝ)*L*A*(1+Real.log ((T:ℝ)^2))
    linarith only [dd,step,last]
  · intro s sp sl g sm z zs
    have d' : d ∣ s := g ▸ Nat.gcd_dvd_right r s
    have hz := quotient_order sp sl zs d' lo sm
    apply pow_dvd_pow_of_dvd
    rw [dvd_iff_isRoot,IsRoot.def,lift_power]
    exact k _ hz (separated h zs g lo off)

end Growth.ScalarGrid.Farey

end

/-! Powers in a shortened average avoid both the zero and the exceptional half-order. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Farey

variable {I : Type} [Fintype I] {z : I → ℂ} {s r B A a b : ℕ} {ε : ℝ}

/-- A list on the s-grid with a bound for the unnormalized power sums. -/
structure Controlled (s : ℕ) (z : I → ℂ) (ε : ℝ) : Prop where
  pos : 0 < s
  root : ∀ i, (z i)^s = 1
  nonneg : 0 ≤ ε
  moments : ∀ j : ℕ, 0 < j → j < s → 2*j ≠ s → ‖∑ i, z i ^ j‖ ≤ ε

theorem Controlled.unit (c : Controlled s z ε) (i : I) : ‖z i‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (c.root i) c.pos.ne'

theorem Controlled.modulo (c : Controlled s z ε) (i : I) (u : ℕ) :
    z i ^ (u % s) = z i ^ u := by
  conv => rhs;rw [← Nat.mod_add_div u s,pow_add,pow_mul,c.root i,one_pow,mul_one]

theorem Controlled.bound (c : Controlled s z ε) (j : ℕ) (skip : ¬ s ∣ 2*j) :
    ‖∑ i, z i ^ j‖ ≤ ε := by
  have a := Nat.mod_add_div j s
  have pos : 0 < j % s := by
    by_contra! h
    exact skip (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _)
  have half : 2*(j%s) ≠ s := by
    intro h
    apply skip
    refine ⟨1+2*(j/s),?_⟩
    rw [mul_add,mul_one,← mul_assoc,mul_comm s 2,mul_assoc]
    omega
  rw [← show ∑ i, z i ^ (j%s) = ∑ i, z i ^ j from sum_congr rfl (fun i _ => c.modulo i j)]
  exact c.moments _ pos (Nat.mod_lt _ c.pos) half

theorem avoid_half (sp : 0 < s) (free : A < s / Nat.gcd s r)
    (pos : 0 < a) (small : 2*a ≤ A) : ¬ s ∣ 2*(r*a) := by
  let d := Nat.gcd s r
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ sp
  have pair : (s/d).Coprime (r/d) := Nat.coprime_div_gcd_div_gcd dp
  intro h
  have h' : d*(s/d) ∣ d*((r/d)*(2*a)) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),mul_left_comm]
    exact h
  have dv : s/d ∣ 2*a := pair.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left dp h')
  have l := Nat.le_of_dvd (by omega : 0 < 2*a) dv
  exact (not_le.mpr free) (l.trans small)

def correlation (z : I → ℂ) (r a b : ℕ) : ℝ :=
  ∑ i, ((z i ^ r)^a * starRingEnd ℂ ((z i ^ r)^b)).re

theorem corr_sym (z : I → ℂ) (r a b : ℕ) :
    correlation z r a b = correlation z r b a := by
  apply sum_congr rfl
  intro i _
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem Controlled.diag (c : Controlled s z ε) (r a : ℕ) :
    correlation z r a a = Fintype.card I := by
  unfold correlation
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,c.unit]
  simp

theorem Controlled.offdiag (c : Controlled s z ε) (free : A < s / Nat.gcd s r)
    (lt : b < a) (small : 2*(a-b) ≤ A) : correlation z r a b ≤ ε := by
  have eq : ∀ i, (z i ^ r)^a * starRingEnd ℂ ((z i ^ r)^b) = (z i)^(r*(a-b)) := by
    intro i
    rw [pow_mul,← pow_sub_mul_pow (z i ^ r) lt.le,mul_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,norm_pow,norm_pow,c.unit,one_pow,one_pow,one_pow,
      Complex.ofReal_one,mul_one]
  unfold correlation
  simp only [eq,← Complex.re_sum]
  exact (Complex.re_le_norm _).trans (c.bound _ (avoid_half c.pos free (by omega) small))

end Growth.ScalarGrid.Farey

end

/-! Energy of the short geometric sum on the full list. The half-order is never used. -/

@[expose] public noncomputable section
open Finset
namespace Growth.ScalarGrid.Farey

variable {I : Type} [Fintype I] {z : I → ℂ} {s r B A a b : ℕ} {ε : ℝ}

def geom (B : ℕ) (w : ℂ) := ∑ j ∈ range B, w^j

theorem energy_eq (z : I → ℂ) (r B : ℕ) :
    ∑ i, ‖geom B (z i ^ r)‖^2 = ∑ a ∈ range B, ∑ b ∈ range B, correlation z r a b := by
  let f := fun (i : I) (a b : ℕ) => ((z i ^ r)^a * starRingEnd ℂ ((z i ^ r)^b)).re
  have term : ∀ i, ‖geom B (z i ^ r)‖^2 = ∑ a ∈ range B, ∑ b ∈ range B, f i a b := by
    intro i
    rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj]
    unfold geom f
    rw [map_sum,sum_mul_sum,Complex.re_sum]
    simp only [Complex.re_sum]
  simp only [term]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_comm

theorem Controlled.row (c : Controlled s z ε) (free : A < s / Nat.gcd s r)
    (short : 2*B ≤ A+1) (ha : a ∈ range B) :
    ∑ b ∈ range B, correlation z r a b ≤ (Fintype.card I : ℝ)+B*ε := by
  calc
    _ ≤ ∑ b ∈ range B, ((if a=b then (Fintype.card I:ℝ) else 0)+ε) := by
      apply sum_le_sum
      intro b hb
      rcases lt_trichotomy a b with l|m|g
      · rw [ite_eq_right l.ne,zero_add,corr_sym]
        exact c.offdiag free l (by have h := mem_range.mp hb;omega)
      · rw [ite_eq_left m,← m,c.diag]
        exact le_add_of_nonneg_right c.nonneg
      · rw [ite_eq_right g.ne',zero_add]
        exact c.offdiag free g (by have h := mem_range.mp ha;omega)
    _ = _ := by rw [sum_add_distrib];simp [ha]

theorem Controlled.energy (c : Controlled s z ε) (free : A < s / Nat.gcd s r)
    (short : 2*B ≤ A+1) :
    ∑ i, ‖geom B (z i ^ r)‖^2 ≤ (B:ℝ)*((Fintype.card I : ℝ)+B*ε) := by
  rw [energy_eq]
  exact (sum_le_sum (fun _ h => c.row free short h)).trans_eq (by simp [mul_add])

theorem telescope (w : ℂ) (unit : ‖w‖ = 1) (j : ℕ) : ‖w^j-1‖ ≤ j*‖w-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,show w^j*w-1 = (w^j-1)*w+(w-1) by ring]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul,unit,mul_one,Nat.cast_succ,add_mul,one_mul]
    linarith only [ih]

theorem geom_lower (w : ℂ) (unit : ‖w‖ = 1) (close : A*‖w-1‖ ≤ 1)
    (short : 2*B ≤ A+1) : (B:ℝ)/2 ≤ ‖geom B w‖ := by
  have term : ∀ j ∈ range B, (1:ℝ)/2 ≤ (w^j).re := by
    intro j hj
    have h : 2*j ≤ A := by have k := mem_range.mp hj; omega
    have u := mul_le_mul_of_nonneg_right
      (show 2*(j:ℝ) ≤ A by exact_mod_cast h) (norm_nonneg (w-1))
    have k := Complex.re_le_norm (1-w^j)
    rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at k
    linarith only [k,telescope w unit j,close,u]
  refine le_trans ?_ (Complex.re_le_norm _)
  unfold geom
  rw [Complex.re_sum]
  have sum := sum_le_sum term
  simpa [div_eq_mul_inv] using sum

end Growth.ScalarGrid.Farey

end
