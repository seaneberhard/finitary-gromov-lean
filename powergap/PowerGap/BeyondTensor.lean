/- Growth project. Distinguish the partners of an output slot in
   the two different copies of a covariance. Apache-2.0. -/
module
public import PowerGap.BeyondNested

@[expose] public noncomputable section
namespace Growth.Opposite
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open FirstApprox
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 480000

variable {E F D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {P Q : Submodule ℝ E} {T Z : E ⊗[ℝ] F} {S : Finset (Rot E)}
  {J K : E →L[ℝ] E} {r : ℕ} {ε η δ u Δ τ B a h n e : ℝ} {s : Finset I}

def part (s : Finset I) (X : Pieces I D J K) : Pieces I D J K :=
  fun p => if p.1 ∈ s then X p else 0

def Tests (J K : E →L[ℝ] E) (s : Finset I) (T : E ⊗[ℝ] F) (a : ℝ) :=
  ∀ (j : I), j ∈ s → ∀ (v : UnitIndex J K) (X : Tail j D),
    |⟪T,insertPair b c j (unitTensor J K v) X⟫| ≤ a*‖X‖

omit [DecidableEq D] [FiniteDimensional ℝ F] in
theorem test (X : Pieces I D J K) (ha : 0 ≤ a) (f : Tests b c J K s T a)
    (lim : ∀ p, ‖part s X p‖ ≤ h)
    (hn : 0 ≤ h) (hn' : (Fintype.card (I × UnitIndex J K):ℝ) ≤ n) :
    |⟪T,assemble b c J K (part s X)⟫| ≤ n*(a*h) := by
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk,inner_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ _p : I × UnitIndex J K, a*h)
  · refine sum_le_sum fun p _ => ?_
    by_cases t : p.1 ∈ s
    · exact (f p.1 t p.2 (part s X p)).trans (mul_le_mul_of_nonneg_left (lim p) ha)
    simp [part,t,mul_nonneg ha hn]
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn' (mul_nonneg ha hn)

omit [DecidableEq D] [FiniteDimensional ℝ F] in
theorem split (s : Finset I) (X : Pieces I D J K) :
    assemble b c J K X = assemble b c J K (part s X) + assemble b c J K (part sᶜ X) := by
  rw [← map_add]
  congr 1
  funext p
  by_cases t : p.1 ∈ s <;> simp [part,t]

omit [DecidableEq D] in
theorem expand (P : Submodule ℝ E) (X : Pieces I D J K) :
    firstOp P.starProjection (assemble b c J K X) =
      ∑ p,firstOp P.starProjection (insertPair b c p.1 (unitTensor J K p.2) (X p)) := by
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk,← OutputProjection.star,map_sum]

omit [DecidableEq D] in
theorem interaction (jk : ScalarList J K) (dp : 0 < finrank ℝ E)
    (P : Submodule ℝ E) (s : Finset I) (X : Pieces I D J K)
    (x : ∀ p, ‖part s X p‖ ≤ h) (y : ∀ p, ‖X p‖ ≤ 6)
    (hp : 0 ≤ h) (hn : (Fintype.card (I × UnitIndex J K):ℝ) ≤ n) :
    |⟪firstOp P.starProjection (assemble b c J K (part s X)),
      firstOp P.starProjection (assemble b c J K (part sᶜ X))⟫| ≤ n*(n*(h*6/(finrank ℝ E))) := by
  rw [expand,expand,sum_inner]
  have dd : (0:ℝ) < finrank ℝ E := by positivity
  have hp' : 0 ≤ h*6/(finrank ℝ E) := by positivity
  have pos : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ _p : I × UnitIndex J K, n*(h*6/(finrank ℝ E)))
  · refine sum_le_sum fun p _ => ?_
    rw [inner_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans (b:=∑ _q : I × UnitIndex J K, h*6/(finrank ℝ E))
    · refine sum_le_sum fun q _ => ?_
      by_cases t : p.1 ∈ s
      · by_cases v : q.1 ∈ s
        · rw [show part sᶜ X q = 0 by simp [part,v],map_zero,← OutputProjection.star P 0,
            map_zero,inner_zero_right,abs_zero]
          exact hp'
        have ne : q.1 ≠ p.1 := fun eq => v (eq.symm ▸ t)
        rw [show part sᶜ X q = X q by simp [part,v]]
        apply (le_div_iff₀' dd).mpr
        exact (projected_piece b c dp ne jk P p.2 q.2 (part s X p) (X q)).trans
          (mul_le_mul (x p) (y q) (norm_nonneg _) hp)
      rw [show part s X p = 0 by simp [part,t],map_zero,← OutputProjection.star P 0,
        map_zero,inner_zero_left,abs_zero]
      exact hp'
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn hp'
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn (mul_nonneg pos hp')

omit [DecidableEq D] in
theorem retain (jk : ScalarList J K) (dp : 0 < finrank ℝ E)
    (count : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ Real.sqrt (finrank ℝ E))
    (rk : finrank ℝ P ≤ r)
    (size : 8*(4*(r:ℝ)+Fintype.card (I × UnitIndex J K)) ≤ finrank ℝ E)
    (X : Pieces I D J K) :
    ‖assemble b c J K X‖ ≤ 2*‖firstOp Pᗮ.starProjection (assemble b c J K X)‖ := by
  let R := assemble b c J K X
  have u := OutputProjection.loss b c jk dp count rk size R ⟨X,rfl⟩
  rw [first_orth]
  change ‖R‖ ≤ 2*‖R-firstOp P.starProjection R‖
  linarith only [u,norm_sub_norm_le R (firstOp P.starProjection R)]

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] in
theorem dominate {R W : E ⊗[ℝ] F}
    (ha : 0 ≤ a) (hn : 0 ≤ n)
    (hold : ‖R‖ ≤ 2*‖firstOp Q.starProjection R‖)
    (read : |⟪firstOp Q.starProjection T,R⟫| ≤ n*(a*(2*‖R‖)))
    (cross : |⟪firstOp Q.starProjection R,firstOp Q.starProjection W⟫| ≤
      n*(n*(2*‖R‖*6/(finrank ℝ E))))
    (err : ‖firstOp Q.starProjection (T-(R+W))‖ ≤ e) :
    ‖R‖ ≤ 4*(2*n*a+12*n^2/(finrank ℝ E)+e) := by
  have ep : 0 ≤ e := (norm_nonneg _).trans err
  let V := firstOp Q.starProjection R
  let Z := firstOp Q.starProjection T
  let Y := firstOp Q.starProjection W
  have vr : ‖V‖ ≤ ‖R‖ := first_contract _ _
  have aux : ⟪Z,V⟫ = ⟪Z,R⟫ := by
    have d : firstOp Q.starProjection Z = Z := by
      unfold Z
      simp only [← OutputProjection.star,starProjection_eq_self_iff.mpr
        ((OutputProjection.output Q F).starProjection_apply_mem _)]
    exact (first_move Q Z R).symm.trans (congrArg (fun X => ⟪X,R⟫) d)
  rw [first_sub,first_sum] at err
  have low := real_inner_le_norm (-(Z-(V+Y))) V
  rw [inner_neg_left,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq,
    real_inner_comm V Y,aux,norm_neg] at low
  have l := low.trans (mul_le_mul err vr (norm_nonneg _) ep)
  have hr : ‖V‖^2 ≤ (2*n*a+12*n^2/(finrank ℝ E)+e)*‖R‖ := by
    change |⟪Z,R⟫| ≤ _ at read
    change |⟪V,Y⟫| ≤ _ at cross
    simp only [div_eq_mul_inv] at cross ⊢
    linarith only [l,(abs_le.mp read).2,(abs_le.mp cross).1]
  have v := pow_le_pow_left₀ (norm_nonneg R) hold 2
  by_cases z : ‖R‖ = 0
  · rw [z]
    positivity
  apply le_of_mul_le_mul_right _ ((norm_nonneg R).lt_of_ne (Ne.symm z))
  change ‖R‖^2 ≤ (2*‖V‖)^2 at v
  linarith only [v,hr]

def loss (d n a e : ℝ) := e+n*(a*(2*(4*(2*n*a+12*n^2/d+e))))

omit [DecidableEq D] in
theorem compare {R W : E ⊗[ℝ] F}
    (norm : ‖Z‖ ≤ 1) (sup : firstOp Q.starProjection Z = Z)
    (same : ⟪Z,W⟫ = 0) (other : |⟪Z,R⟫| ≤ n*(a*(2*‖R‖)))
    (err : ‖firstOp Q.starProjection (T-(R+W))‖ ≤ e)
    (ha : 0 ≤ a) (hn : 0 ≤ n)
    (bound : ‖R‖ ≤ 4*(2*n*a+12*n^2/(finrank ℝ E)+e)) :
    ⟪Z,T⟫ ≤ loss (finrank ℝ E) n a e := by
  have u := (real_inner_le_norm Z (firstOp Q.starProjection (T-(R+W)))).trans
    (mul_le_mul norm err (norm_nonneg _) zero_le_one)
  rw [← first_move,sup,inner_sub_right,inner_add_right,same,one_mul] at u
  have h := (abs_le.mp other).2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound zero_le_two) ha) hn)
  unfold loss
  linarith only [u,h]

theorem estimate (g : Plan b c S J K Q r u Δ τ η δ B) (rk : finrank ℝ Q ≤ r)
    (norm : ‖T‖ ≤ 1) (fix : Moves b c S T ε) (p : 0 ≤ ε) (q : ℕ)
    (cost : B^q*ε ≤ η) (err : 3*δ+(2/3)^q ≤ e)
    (zn : ‖Z‖ ≤ 1) (sup : firstOp Qᗮ.starProjection Z = Z)
    (ha : 0 ≤ a) (hn : (Fintype.card (I × UnitIndex J K):ℝ) ≤ n)
    (first : Tests b c J K s (firstOp Qᗮ.starProjection T) a)
    (other : Tests b c J K s Z a) (same : Tests b c J K sᶜ Z 0) :
    ⟪Z,T⟫ ≤ loss (finrank ℝ E) n a e := by
  obtain ⟨X,o,k⟩ := resolution b c g norm fix p q cost
  rw [split b c s X] at o
  let R := assemble b c J K (part s X)
  have h (i) : ‖part s X i‖ ≤ 2*‖R‖ := part_norm b c g.jk _ g.dim g.count i
  have cap (i) : ‖X i‖ ≤ 6 := (k i).1
  have size : 8*(4*(r:ℝ)+Fintype.card (I × UnitIndex J K)) ≤ finrank ℝ E :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 8192) (by positivity)) g.size
  have m : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have u' := test b c X ha first h (by positivity) hn
  have v' := interaction b c g.jk g.dim Qᗮ s X h cap (by positivity) hn
  have z := dominate ha m (retain b c g.jk g.dim g.count rk size (part s X)) u' v' (o.trans err)
  refine compare zn sup ?_ (test b c X ha other h (by positivity) hn) (o.trans err) ha m z
  have j (i) : ‖part sᶜ X i‖ ≤ 6 := by
    by_cases l : i.1 ∈ s <;> simp [part,l,cap i]
  have t := test b c X le_rfl same j (by norm_num) hn
  simpa using t


end Growth.Opposite
end
@[expose] public noncomputable section
namespace Growth.Opposite
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open FirstApprox
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 480000

variable {E F D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {P Q : Submodule ℝ E} {T Z : E ⊗[ℝ] F} {S : Finset (Rot E)}
  {J K : E →L[ℝ] E} {r : ℕ} {ε η δ u Δ τ B a h n e : ℝ} {s : Finset I}

theorem scale {d : ℝ} (hd : 1 ≤ d) (hn : 0 ≤ n) (hn' : n ≤ Real.sqrt d) :
    loss d n (1/Real.sqrt d) (1/d) ≤ 121*(n+1)^2/d := by
  have dp : 0 < d := by linarith
  have x := Real.sq_sqrt dp.le
  have y : 1 ≤ Real.sqrt d := (Real.one_le_sqrt.mpr hd)
  have sd : 0 < Real.sqrt d := by linarith
  have eq : 1/d = (1/Real.sqrt d)*(1/Real.sqrt d) := by
    rw [← mul_div_mul_comm,← sq,← sq,x,one_pow]
  have u : 1/d ≤ 1/Real.sqrt d := by
    rw [eq]
    exact mul_le_of_le_one_right (by positivity) (one_div_le_one_div_of_le zero_lt_one y |>.trans (by simp))
  have v : n^2/d ≤ n*(1/Real.sqrt d) := by
    calc
      _ ≤ n*Real.sqrt d/d := div_le_div_of_nonneg_right
        (by rw [sq];gcongr) dp.le
      _ = n*(1/Real.sqrt d) := by
        rw [← x]
        simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
        field_simp
  have w : 2*n*(1/Real.sqrt d)+12*n^2/d+1/d ≤ (14*n+1)*(1/Real.sqrt d) := by
    rw [mul_div_assoc]
    linarith only [u,v]
  unfold loss
  calc
    _ ≤ 1/d+n*(1/Real.sqrt d*(2*(4*((14*n+1)*(1/Real.sqrt d))))) := by gcongr
    _ = (1+8*n*(14*n+1))/d := by
      rw [show (1+8*n*(14*n+1))/d = (1+8*n*(14*n+1))*(1/d) by ring,eq]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) dp.le

theorem covariance (g : Plan b c S J K Q r u Δ τ η δ B) (rk : finrank ℝ Q ≤ r)
    (norm : ‖T‖ ≤ 1) (fix : Moves b c S T ε) (p : 0 ≤ ε) (q : ℕ)
    (cost : B^q*ε ≤ η) (err : 3*δ+(2/3)^q ≤ 1/(finrank ℝ E))
    (zn : ‖Z‖ ≤ 1) (sup : firstOp Qᗮ.starProjection Z = Z)
    (first : Tests b c J K s (firstOp Qᗮ.starProjection T) (1/Real.sqrt (finrank ℝ E)))
    (other : Tests b c J K s Z (1/Real.sqrt (finrank ℝ E))) (same : Tests b c J K sᶜ Z 0) :
    ⟪Z,T⟫ ≤ 121*(Fintype.card (I × UnitIndex J K)+1:ℝ)^2/(finrank ℝ E) := by
  refine (estimate b c g rk norm fix p q cost err zn sup (by positivity) le_rfl
    first other same).trans (scale ?_ (by positivity) ?_)
  · exact_mod_cast g.dim
  linarith only [g.count,Nat.cast_nonneg (α:=ℝ) (Fintype.card (I × UnitIndex J K))]


end Growth.Opposite
end
@[expose] public noncomputable section
namespace Growth.Opposite
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open FirstApprox
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 480000

variable {E F D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {P Q : Submodule ℝ E} {T Z : E ⊗[ℝ] F} {S : Finset (Rot E)}
  {J K : E →L[ℝ] E} {r : ℕ} {ε η δ u Δ τ B a h n e : ℝ} {s : Finset I}

variable {ℓ : ℝ}

omit [DecidableEq D] in
theorem total (jk : ScalarList J K) (dp : 0 < finrank ℝ E)
    (count : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ Real.sqrt (finrank ℝ E))
    (lp : 0 < ℓ) (size : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ ℓ^2)
    (X : Pieces I D J K) :
    ∑ i, ‖X i‖ ≤ ℓ*‖assemble b c J K X‖ := by
  let Y : I × UnitIndex J K → E ⊗[ℝ] F := fun p =>
    insertPair b c p.1 (unitTensor J K p.2) (X p)
  have n (a) : ‖Y a‖ = ‖X a‖ := by
    rw [show Y a = insertPair _ _ _ _ _ from rfl,insert_norm,unit_norm,mul_one]
  simp only [← n]
  exact incoherent_energy (X:=Y) (by positivity) count lp size
    (fun i j h => by rw [n,n];exact piece_cross b c jk X i j h)

open OutputProjection (output)

structure Clean (J K : E →L[ℝ] E) (Q : Submodule ℝ E) (ℓ : ℝ) (T Z : E ⊗[ℝ] F) : Prop where
  bound : ‖Z‖ ≤ 1
  gap : ‖T-Z‖ ≤ 1/16
  small : Z ∈ (inserts b c J K)ᗮ
  away : Z ∈ (output Q F)ᗮ
  change : ∃ (X : Pieces I D J K) (W : E ⊗[ℝ] F), W ∈ output Q F ∧
    T-Z = assemble b c J K X+W ∧ ∑ i, ‖X i‖ ≤ 2*ℓ

theorem clean (jk : ScalarList J K)
    (cj : ∀ U ∈ S, J * op U = op U * J) (ck : ∀ U ∈ S, K * op U = op U * K)
    (dp : 0 < finrank ℝ E)
    (count : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ Real.sqrt (finrank ℝ E))
    (rk : finrank ℝ Q ≤ r)
    (size : 8*(4*(r:ℝ)+Fintype.card (I × UnitIndex J K)) ≤ finrank ℝ E)
    (lp : 0 < ℓ) (cap : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ ℓ^2)
    (fq : Fixed S id Q.starProjection η)
    (n : ‖T‖ ≤ 1) (flat : Real.sqrt r*‖mat T‖ ≤ 1/64)
    (near : ‖(inserts b c J K).starProjection T‖ ≤ 1/64) (fix : Moves b c S T ε) :
    ∃ Z, Clean b c J K Q ℓ T Z ∧ Moves b c S Z (ε+4*η) := by
  let L := inserts b c J K
  let H := L ⊔ output Q F
  let Z := Hᗮ.starProjection T
  have v := OutputProjection.loss b c jk dp count rk size
  have z (X) (x : X ∈ L) : ‖(output Q F).starProjection X‖ ≤ (1/2)*‖X‖ := by
    rw [OutputProjection.star];exact v X x
  have l : Real.sqrt (finrank ℝ Q)*‖mat T‖ ≤ 1/64 :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr rk)) (norm_nonneg _)).trans flat
  obtain ⟨a₁,a₂,a₃,a₄,_⟩ := OutputProjection.remove v T ℓ
    (assembly_energy_spread b c jk dp count lp cap) lp.le
  refine ⟨Z,⟨a₃.trans n,?_,a₁,a₂,?_⟩,fun V hV =>
    OutputProjection.stable b c jk dp count rk size V (cj V hV) (ck V hV) (fq V hV)
      (fix V hV) n⟩
  · change ‖T-Z‖ ≤ _ at a₄
    change ‖L.starProjection T‖ ≤ _ at near
    change ‖T-Z‖ ≤ 2*(‖L.starProjection T‖+_) at a₄
    linarith only [a₄,l,near]
  have e : T-Z = H.starProjection T := by
    unfold Z
    rw [H.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,sub_sub_cancel]
  obtain ⟨_,⟨X,rfl⟩,W,h,e₀,n₀,_⟩ := OutputProjection.pieces z _ (H.starProjection_apply_mem T)
  refine ⟨X,W,h,e.trans e₀,(total b c jk dp count lp cap X).trans ?_⟩
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (n₀.trans
    (mul_le_of_le_one_right (by norm_num) ((H.norm_starProjection_apply_le _).trans n))) lp.le

omit [DecidableEq D] in
theorem lower (z : Clean b c J K Q ℓ T Z) (low : 2/3 < ‖T‖)
    (flat : Real.sqrt r*‖mat T‖ ≤ 1/64) (rk : finrank ℝ P ≤ r) :
    1/2 ≤ ‖firstOp Pᗮ.starProjection Z‖ := by
  have a := (first_rank P T).trans ((mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr rk)) (norm_nonneg _)).trans flat)
  have f := (first_contract Pᗮ (T-Z)).trans z.gap
  rw [first_sub,first_orth P T] at f
  have u := norm_sub_norm_le (T-firstOp P.starProjection T) (firstOp Pᗮ.starProjection Z)
  linarith only [a,low,f,u,norm_sub_norm_le T (firstOp P.starProjection T)]

theorem rescale (hard : Rigid S (fun U => op U) r τ) (dp : 0 < finrank ℝ E)
    (room : 2*r ≤ finrank ℝ E) (z : Clean b c J K Q ℓ T Z)
    (low : 2/3 < ‖T‖) (flat : Real.sqrt r*‖mat T‖ ≤ 1/64) (fix : Moves b c S Z ε)
    (ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ τ) :
    ∃ (P : Submodule ℝ E) (w : ℝ), 0 ≤ w ∧ w ≤ 2 ∧
      let X := w • firstOp P.starProjection Z
      ‖X‖ = 1 ∧ Real.sqrt (finrank ℝ E)*‖mat X‖ ≤ 3 ∧
      Moves b c S X (2*((1+8*(finrank ℝ E:ℝ)^4)*ε)) := by
  obtain ⟨P,rk,_,sp,fx⟩ := peel_move (U:=id) (V:=liftRot b c) z.bound hard dp room fix ok
  let W := firstOp Pᗮ.starProjection Z
  have w : 1/2 ≤ ‖W‖ := lower b c z low flat rk.le
  have p : 0 < ‖W‖ := by linarith
  have u : ‖W‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ p).mpr (by linarith)
  refine ⟨Pᗮ,‖W‖⁻¹,by positivity,u,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ p.ne'
  · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖W‖⁻¹),mul_left_comm]
    exact (mul_le_mul u sp (by positivity) (by norm_num)).trans (by norm_num)
  intro V v
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖W‖⁻¹)]
  exact mul_le_mul u (fx V v) (norm_nonneg _) zero_le_two


end Growth.Opposite
end


/- Growth project. Consecutive projections for the growing-order
   comparison. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SoftStep
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open FirstApprox OutputProjection _root_.Growth.Opposite
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 480000


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C R : Submodule ℝ V} {x : V} {δ β : ℝ}

theorem orthogonal (y : V) (h : y ∈ C) : Cᗮ.starProjection y = 0 := by
  rw [starProjection_apply_eq_zero_iff,orthogonal_orthogonal]
  exact h

theorem side {A B : Submodule ℝ V}
    (small : ∀ y ∈ C, ‖A.starProjection y‖ ≤ (1/2)*‖y‖)
    (next : ∀ z ∈ A, ‖Bᗮ.starProjection z‖ ≤ δ*‖z‖)
    (n : ‖x‖ ≤ 1) (p : 0 ≤ δ) :
    ‖(C ⊔ B : Submodule ℝ V)ᗮ.starProjection
      ((C ⊔ A : Submodule ℝ V).starProjection x)‖ ≤ 2*δ := by
  let H := C ⊔ A
  let H' := C ⊔ B
  obtain ⟨y,hy,z,hz,e,_,t⟩ := pieces small _ (H.starProjection_apply_mem x)
  have y' : y ∈ H' := (show C ≤ H' from le_sup_left) hy
  have z' : B.starProjection z ∈ H' :=
    (show B ≤ H' from le_sup_right) (B.starProjection_apply_mem z)
  have w : H'ᗮ.starProjection (Bᗮ.starProjection z) = H'ᗮ.starProjection z := by
    rw [B.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,map_sub,orthogonal _ z',sub_zero]
  change ‖H'ᗮ.starProjection (H.starProjection x)‖ ≤ _
  rw [e,map_add,orthogonal _ y',zero_add,← w]
  exact (H'ᗮ.norm_starProjection_apply_le _).trans ((next z hz).trans
    ((mul_le_mul_of_nonneg_left
      (t.trans (mul_le_of_le_one_right (by norm_num)
        ((H.norm_starProjection_apply_le x).trans n))) p).trans_eq (mul_comm _ _)))

theorem energy (h : ‖Rᗮ.starProjection (C.starProjection x)‖ ≤ 2*δ)
    (n : ‖x‖ ≤ 1) (p : 0 ≤ δ) :
    ‖R.starProjection (Cᗮ.starProjection x)‖^2 + ‖Rᗮ.starProjection x‖^2 ≤
      ‖Cᗮ.starProjection x‖^2+4*δ := by
  let u := Rᗮ.starProjection x
  let v := Rᗮ.starProjection (Cᗮ.starProjection x)
  have a : ‖u‖-‖v‖ ≤ 2*δ := by
    apply (norm_sub_norm_le _ _).trans
    unfold u v
    rw [← map_sub,C.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,
      sub_sub_cancel]
    exact h
  have b : ‖u‖+‖v‖ ≤ 2 := by
    have e : ‖u‖ ≤ 1 := (Rᗮ.norm_starProjection_apply_le _).trans n
    have f : ‖v‖ ≤ 1 := (Rᗮ.norm_starProjection_apply_le _).trans
      ((Cᗮ.norm_starProjection_apply_le _).trans n)
    linarith only [e,f]
  have w := mul_le_mul a b (by positivity) (by positivity)
  have t : ‖u‖^2 ≤ ‖v‖^2 + 4*δ := by linarith only [w]
  unfold u v at t
  linarith only [t,norm_sq_eq_add_norm_sq_starProjection (Cᗮ.starProjection x) R]

theorem choose (A : ℕ → Submodule ℝ V) (k : ℕ)
    (gap : ∀ i < k, ‖(A (i+1))ᗮ.starProjection ((A i).starProjection x)‖ ≤ 2*δ)
    (n : ‖x‖ ≤ 1) (p : 0 ≤ δ) (b : 0 ≤ β) (large : 1 < k*(β^2-4*δ)) :
    ∃ i < k, ‖(A (i+1)).starProjection ((A i)ᗮ.starProjection x)‖ ≤ β := by
  by_contra! w
  have l (i : ℕ) (hi : i ≤ k) :
      ‖(A i)ᗮ.starProjection x‖^2+i*(β^2-4*δ) ≤ 1 := by
    induction i with
    | zero =>
      have v := (A 0)ᗮ.norm_starProjection_apply_le x
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact (pow_le_pow_left₀ (norm_nonneg _) (v.trans n) 2).trans_eq (one_pow 2)
    | succ i ih =>
      have v := energy (gap i hi) n p
      have u := pow_le_pow_left₀ b (w i hi).le 2
      rw [Nat.cast_succ]
      linarith only [u,v,ih (Nat.le_of_succ_le hi)]
  linarith only [large,l k le_rfl,sq_nonneg ‖(A k)ᗮ.starProjection x‖]

end Growth.SoftStep
end
@[expose] public noncomputable section
namespace Growth.SoftStep
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open FirstApprox OutputProjection _root_.Growth.Opposite
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 480000

variable {E F D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {P Q : Submodule ℝ E} {T Z : E ⊗[ℝ] F} {S : Finset (Rot E)}
  {J K : E →L[ℝ] E} {r : ℕ} {ε η δ u Δ τ B a h n e : ℝ} {s : Finset I}

variable {L : ℕ} {ℓ β : ℝ}

def spanAt (J K : E →L[ℝ] E) (P : Submodule ℝ E) :=
  inserts b c J K ⊔ output P F

structure Budget (I : Type) [Fintype I] (J K : E →L[ℝ] E) (r : ℕ) (ℓ : ℝ) : Prop where
  jk : ScalarList J K
  dim : 0 < finrank ℝ E
  count : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ Real.sqrt (finrank ℝ E)
  room : 8*(4*(r:ℝ)+Fintype.card (I × UnitIndex J K)) ≤ finrank ℝ E
  pos : 0 < ℓ
  scale : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ ℓ^2

omit [DecidableEq D] in
theorem thin (g : Budget (I := I) J K r ℓ) (rk : finrank ℝ P ≤ r)
    (Y : E ⊗[ℝ] F) (h : Y ∈ inserts b c J K) :
    ‖(output P F).starProjection Y‖ ≤ (1/2)*‖Y‖ := by
  rw [OutputProjection.star]
  exact OutputProjection.loss b c g.jk g.dim g.count rk g.room Y h

omit [DecidableEq D] in
theorem capture (g : Budget (I := I) J K r ℓ) (n : ‖T‖ ≤ 1)
    (rk : finrank ℝ P ≤ r) (f : Fixed S id P.starProjection η)
    (cap : Captures S id r η δ Q) (p : 0 ≤ δ) :
    ‖(spanAt b c J K Q)ᗮ.starProjection ((spanAt b c J K P).starProjection T)‖ ≤
      2*δ := by
  refine side (thin b c g rk) (fun x hx => ?_) n p
  have v : firstOp P.starProjection x = x := by
    rw [← OutputProjection.star]; exact starProjection_eq_self_iff.mpr hx
  have e := first_capture cap rk f p x
  rw [v,first_orth] at e
  rw [(output Q F).starProjection_orthogonal,sub_apply,
    ContinuousLinearMap.id_apply,OutputProjection.star]
  exact e

structure Ladder (S : Finset (Rot E)) (r L : ℕ) (δ : ℝ)
    (U : ℕ → Submodule ℝ E) (t w : ℕ → ℝ) : Prop where
  rank : ∀ i, i ≤ L → finrank ℝ (U i) ≤ r
  fixed : ∀ i, i ≤ L → Fixed S id (U i).starProjection (t i)
  next : ∀ i, i < L → t i ≤ w (i+1)
  use : ∀ i, i < L → Captures S id r (w (i+1)) δ (U (i+1))
  price : 0 ≤ δ

omit [DecidableEq D] in
theorem find (U : ℕ → Submodule ℝ E) {t w : ℕ → ℝ}
    (g : Budget (I := I) J K r ℓ) (d : Ladder S r L δ U t w)
    (n : ‖T‖ ≤ 1) (p : 0 ≤ β) (large : 1 < L*(β^2-4*δ)) :
    ∃ i < L, ‖(spanAt b c J K (U (i+1))).starProjection
      ((spanAt b c J K (U i))ᗮ.starProjection T)‖ ≤ β :=
  choose (fun i => spanAt b c J K (U i)) L
    (fun i hi => capture b c g n (d.rank i hi.le)
      (fun V hv => (d.fixed i hi.le V hv).trans (d.next i hi))
      (d.use i hi) d.price) n d.price p large


end Growth.SoftStep
end
@[expose] public noncomputable section
namespace Growth.SoftStep
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open FirstApprox OutputProjection _root_.Growth.Opposite
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 480000

variable {E F D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {P Q : Submodule ℝ E} {T Z : E ⊗[ℝ] F} {S : Finset (Rot E)}
  {J K : E →L[ℝ] E} {r : ℕ} {ε η δ u Δ τ B a h n e : ℝ} {s : Finset I}

variable {L : ℕ} {ℓ β : ℝ}

theorem first {t : ℝ} (g : Budget (I := I) J K r ℓ)
    (cj : ∀ U ∈ S, J * op U = op U * J) (ck : ∀ U ∈ S, K * op U = op U * K)
    (f : Fixed S id P.starProjection t) (rk : finrank ℝ P ≤ r)
    (n : ‖T‖ ≤ 1) (flat : Real.sqrt r*‖mat T‖ ≤ 1/64)
    (near : ‖(inserts b c J K).starProjection T‖ ≤ 1/64) (fix : Moves b c S T ε) :
    let Y := (spanAt b c J K P)ᗮ.starProjection T
    ‖Y‖ ≤ 1 ∧ ‖T-Y‖ ≤ 1/16 ∧ Moves b c S Y (ε+4*t) := by
  have h := OutputProjection.loss b c g.jk g.dim g.count rk g.room
  obtain ⟨_,_,n₀,n₁,_⟩ := OutputProjection.remove h T ℓ
    (assembly_energy_spread b c g.jk g.dim g.count g.pos g.scale) g.pos.le
  have f₀ := (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr rk)) (norm_nonneg (mat T))).trans flat
  refine ⟨n₀.trans n,n₁.trans ?_,fun V v =>
    OutputProjection.stable b c g.jk g.dim g.count rk g.room V (cj V v) (ck V v)
      (f V v) (fix V v) n⟩
  linarith only [near,f₀]

theorem second {t : ℝ} (g : Budget (I := I) J K r ℓ)
    (cj : ∀ U ∈ S, J * op U = op U * J) (ck : ∀ U ∈ S, K * op U = op U * K)
    (f : Fixed S id Q.starProjection t) (rk : finrank ℝ Q ≤ r)
    (n : ‖T‖ ≤ 1) (fix : Moves b c S T ε)
    (short : ‖(spanAt b c J K Q).starProjection T‖ ≤ β)
    (small : β ≤ 1/16) (cost : 2*ℓ*β ≤ 1) :
    let Z := (spanAt b c J K Q)ᗮ.starProjection T
    Clean b c J K Q (1/2) T Z ∧ Moves b c S Z (ε+4*t) := by
  let H := spanAt b c J K Q
  have h := OutputProjection.loss b c g.jk g.dim g.count rk g.room
  obtain ⟨a₁,a₂,n₀,_,_⟩ := OutputProjection.remove h T ℓ
    (assembly_energy_spread b c g.jk g.dim g.count g.pos g.scale) g.pos.le
  have e : T-Hᗮ.starProjection T = H.starProjection T := by
    rw [H.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,sub_sub_cancel]
  refine ⟨⟨n₀.trans n,?_,a₁,a₂,?_⟩,fun V v =>
    OutputProjection.stable b c g.jk g.dim g.count rk g.room V (cj V v) (ck V v)
      (f V v) (fix V v) n⟩
  · change ‖T-Hᗮ.starProjection T‖ ≤ _
    rw [e]; exact short.trans small
  obtain ⟨_,⟨X,rfl⟩,W,w,e₀,n₁,_⟩ :=
      OutputProjection.pieces (thin b c g rk) _ (H.starProjection_apply_mem T)
  refine ⟨X,W,w,e.trans e₀,(total b c g.jk g.dim g.count g.pos g.scale X).trans ?_⟩
  have h₀ : ‖assemble b c J K X‖ ≤ 2*β :=
    n₁.trans (mul_le_mul_of_nonneg_left short (by norm_num))
  linarith only [cost,mul_le_mul_of_nonneg_left h₀ g.pos.le]

end Growth.SoftStep
end
@[expose] public noncomputable section
namespace Growth.SoftStep
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open FirstApprox OutputProjection _root_.Growth.Opposite
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 480000

variable {E F D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {P Q : Submodule ℝ E} {T Z : E ⊗[ℝ] F} {S : Finset (Rot E)}
  {J K : E →L[ℝ] E} {r : ℕ} {ε η δ u Δ τ B a h n e : ℝ} {s : Finset I}

variable {L : ℕ} {ℓ β : ℝ}

theorem comparison (U : ℕ → Submodule ℝ E) {t w : ℕ → ℝ}
    (g : Budget (I := I) J K r ℓ) (d : Ladder S r L δ U t w)
    (p : 0 ≤ β) (large : 1 < L*(β^2-4*δ)) (small : β ≤ 1/16) (cost : 2*ℓ*β ≤ 1)
    (cj : ∀ U ∈ S, J * op U = op U * J) (ck : ∀ U ∈ S, K * op U = op U * K)
    (n : ‖T‖ ≤ 1) (flat : Real.sqrt r*‖mat T‖ ≤ 1/64)
    (near : ‖(inserts b c J K).starProjection T‖ ≤ 1/64) (fix : Moves b c S T ε) :
    ∃ i < L, ∃ Y Z, ‖Y‖ ≤ 1 ∧ ‖T-Y‖ ≤ 1/16 ∧ Moves b c S Y (ε+4*t i) ∧
      Clean b c J K (U (i+1)) (1/2) Y Z ∧ Moves b c S Z (ε+4*t i+4*t (i+1)) := by
  obtain ⟨i,hi,h⟩ := find b c U g d n p large
  obtain ⟨w₀,w₁,w₂⟩ := first b c g cj ck (d.fixed i hi.le) (d.rank i hi.le) n flat near fix
  exact ⟨i,hi,_,_,w₀,w₁,w₂,second b c g cj ck (d.fixed _ hi) (d.rank _ hi)
    w₀ w₂ h small cost⟩

theorem retained (z : ‖T-Z‖ ≤ 1/8) (low : 2/3 < ‖T‖)
    (flat : Real.sqrt r*‖mat T‖ ≤ 1/64) (rk : finrank ℝ P ≤ r) :
    1/2 ≤ ‖firstOp Pᗮ.starProjection Z‖ := by
  have a := (first_rank P T).trans ((mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr rk)) (norm_nonneg _)).trans flat)
  have f := (first_contract Pᗮ (T-Z)).trans z
  rw [first_sub,first_orth P T] at f
  have u := norm_sub_norm_le (T-firstOp P.starProjection T) (firstOp Pᗮ.starProjection Z)
  linarith only [a,low,f,u,norm_sub_norm_le T (firstOp P.starProjection T)]

theorem normalize (hard : Rigid S (fun U => op U) r τ) (dp : 0 < finrank ℝ E)
    (room : 2*r ≤ finrank ℝ E) (n : ‖Z‖ ≤ 1) (z : ‖T-Z‖ ≤ 1/8)
    (low : 2/3 < ‖T‖) (flat : Real.sqrt r*‖mat T‖ ≤ 1/64) (fix : Moves b c S Z ε)
    (ok : 8*(finrank ℝ E:ℝ)^4*ε ≤ τ) :
    ∃ (P : Submodule ℝ E) (w : ℝ), 0 ≤ w ∧ w ≤ 2 ∧
      let X := w • firstOp P.starProjection Z
      ‖X‖ = 1 ∧ Real.sqrt (finrank ℝ E)*‖mat X‖ ≤ 3 ∧
      Moves b c S X (2*((1+8*(finrank ℝ E:ℝ)^4)*ε)) := by
  obtain ⟨P,rk,_,sp,fx⟩ := peel_move (U:=id) (V:=liftRot b c) n hard dp room fix ok
  let W := firstOp Pᗮ.starProjection Z
  have w : 1/2 ≤ ‖W‖ := retained z low flat rk.le
  have p : 0 < ‖W‖ := by linarith
  have u : ‖W‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ p).mpr (by linarith)
  refine ⟨Pᗮ,‖W‖⁻¹,by positivity,u,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ p.ne'
  · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖W‖⁻¹),mul_left_comm]
    exact (mul_le_mul u sp (by positivity) (by norm_num)).trans (by norm_num)
  intro V v
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖W‖⁻¹)]
  exact mul_le_mul u (fx V v) (norm_nonneg _) zero_le_two



end Growth.SoftStep
end
@[expose] public noncomputable section
namespace Growth.SoftStep
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open FirstApprox OutputProjection _root_.Growth.Opposite
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 480000

variable {E F D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {P Q : Submodule ℝ E} {T Z : E ⊗[ℝ] F} {S : Finset (Rot E)}
  {J K : E →L[ℝ] E} {r : ℕ} {ε η δ u Δ τ B a h n e : ℝ} {s : Finset I}

variable {L : ℕ} {ℓ β : ℝ}

theorem prepare (U : ℕ → Submodule ℝ E) {t w : ℕ → ℝ}
    (g : Budget (I := I) J K r ℓ) (d : Ladder S r L δ U t w)
    (p : 0 ≤ β) (large : 1 < L*(β^2-4*δ)) (small : β ≤ 1/16) (cost : 2*ℓ*β ≤ 1)
    (hard : Rigid S (fun V => op V) r τ) (room : 2*r ≤ finrank ℝ E)
    (cj : ∀ U ∈ S, J * op U = op U * J) (ck : ∀ U ∈ S, K * op U = op U * K)
    (n : ‖T‖ ≤ 1) (low : 2/3 < ‖T‖) (flat : Real.sqrt r*‖mat T‖ ≤ 1/64)
    (near : ‖(inserts b c J K).starProjection T‖ ≤ 1/64) (fix : Moves b c S T ε)
    (ok : ∀ i < L, 8*(finrank ℝ E:ℝ)^4*(ε+4*t i+4*t (i+1)) ≤ τ) :
    ∃ i < L, ∃ Y Z, ‖Y‖ ≤ 1 ∧ Moves b c S Y (ε+4*t i) ∧
      Clean b c J K (U (i+1)) (1/2) Y Z ∧
      ∃ (P : Submodule ℝ E) (a : ℝ), 0 ≤ a ∧ a ≤ 2 ∧
        let X := a • firstOp P.starProjection Z
        ‖X‖ = 1 ∧ Real.sqrt (finrank ℝ E)*‖mat X‖ ≤ 3 ∧
        Moves b c S X (2*((1+8*(finrank ℝ E:ℝ)^4)*(ε+4*t i+4*t (i+1)))) := by
  obtain ⟨i,hi,Y,Z,v,y,f,z,zf⟩ := comparison b c U g d p large small cost cj ck n flat near fix
  have h : ‖T-Z‖ ≤ 1/8 := by
    refine (norm_sub_le_norm_sub_add_norm_sub T Y Z).trans ?_
    linarith only [y,z.gap]
  exact ⟨i,hi,Y,Z,v,f,z,normalize b c hard g.dim room z.bound h low flat zf (ok i hi)⟩

end Growth.SoftStep
end

/- Growth project. Contraction with a partner on the opposite
   side, with a free auxiliary index. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CrossMatrix
open Finset Module Submodule TensorProduct ContinuousLinearMap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 420000

variable {A B R Z D E : Type} [Fintype D] [Fintype A] [Fintype B] [Fintype R] [Fintype Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v w : ℝ}

def form (X Y : A → B → ℝ) := ∑ i, ∑ j, X i j * Y i j

def cross (X : A → R → ℝ) (Y : B → R → ℝ) (i : A) (j : B) :=
  ∑ r, X i r * Y j r

theorem form_sq (X Y : A → B → ℝ) : form X Y ^2 ≤ mass X * mass Y := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i : A × B => X i.1 i.2)
    (fun i : A × B => Y i.1 i.2)
  simpa only [form,mass,Fintype.sum_prod_type] using h

theorem cross_mass (X : A → R → ℝ) (Y : B → R → ℝ) :
    mass (cross X Y) ≤ mass X * mass Y := by
  rw [mass,mass,mass,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq _ (X i) (Y j)

theorem price {X Y : A → B → ℝ} (x : mass X ≤ u^2) (y : mass Y ≤ v^2)
    (p : 0 ≤ u) (q : 0 ≤ v) : |form X Y| ≤ u*v := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact (form_sq X Y).trans (mul_le_mul x y (mass_pos _) (sq_nonneg _))

theorem dual {X : A → B → ℝ} (p : 0 ≤ u) (h : ∀ Y, |form X Y| ≤ u * Real.sqrt (mass Y)) :
    Real.sqrt (mass X) ≤ u := by
  have a := h X
  have e : form X X = mass X := by simp only [form,mass,sq]
  rw [e,abs_of_nonneg (mass_pos _)] at a
  rcases (mass_pos X).eq_or_lt with f|f
  · rw [← f,Real.sqrt_zero]
    exact p
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr f)
  rw [← sq,Real.sq_sqrt (mass_pos _)]
  exact a


end Growth.CrossMatrix
end
@[expose] public noncomputable section
namespace Growth.CrossMatrix
open Finset Module Submodule TensorProduct ContinuousLinearMap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 420000

variable {A B R Z D E : Type} [Fintype D] [Fintype A] [Fintype B] [Fintype R] [Fintype Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v w : ℝ}

variable [FiniteDimensional ℝ E]
    (b : OrthonormalBasis D ℝ E)

def entries (M : E →L[ℝ] E) (X : R → Z → E) (i : R) (j : D × Z) :=
  ⟪X i j.2,M (b j.1)⟫

theorem row (M : E →L[ℝ] E) (x : E) :
    (∑ i, ⟪x,M (b i)⟫^2) ≤ ‖M‖^2 * ‖x‖^2 := by
  have e (i) : ⟪x,M (b i)⟫ = ⟪b i,adjoint M x⟫ := by
    rw [real_inner_comm,adjoint_inner_right]
  simp only [e,Coordinates.parseval,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by simpa using (adjoint M).le_opNorm x) _

theorem entries_mass (M : E →L[ℝ] E) (X : R → Z → E)
    (h : (∑ i, ∑ z, ‖X i z‖^2) ≤ 1) : mass (entries b M X) ≤ ‖M‖^2 := by
  apply le_trans (b:=‖M‖^2 * (∑ i, ∑ z, ‖X i z‖^2))
  · simp only [mass,entries,Fintype.sum_prod_type,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun z _ => row b M (X i z)
  exact mul_le_of_le_one_right (sq_nonneg _) h

theorem contract (M : E →L[ℝ] E) (X : R → Z → E)
    (Y : A → (D × Z) → ℝ) (W : R → A → ℝ)
    (h : (∑ i, ∑ z, ‖X i z‖^2) ≤ 1) (small : ‖M‖ ≤ u)
    (c : mass Y ≤ v^2) (d : mass W ≤ w^2) (p : 0 ≤ v) (q : 0 ≤ w) :
    |∑ r, ∑ a, (∑ i, ∑ z, ⟪X r z,M (b i)⟫ * Y a (i,z)) * W r a| ≤ (u*v)*w := by
  have um := (norm_nonneg M).trans small
  have e : mass (cross (entries b M X) Y) ≤ (u*v)^2 := by
    rw [mul_pow]
    exact (cross_mass _ _).trans (mul_le_mul ((entries_mass b M X h).trans
      (pow_le_pow_left₀ (norm_nonneg _) small _)) c (mass_pos _) (sq_nonneg _))
  simpa only [form,cross,entries,Fintype.sum_prod_type] using price e d (mul_nonneg um p) q


end Growth.CrossMatrix
end
@[expose] public noncomputable section
namespace Growth.CrossMatrix
open Finset Module Submodule TensorProduct ContinuousLinearMap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 420000

variable {A B R Z D E : Type} [Fintype D] [Fintype A] [Fintype B] [Fintype R] [Fintype Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v w : ℝ}

variable [FiniteDimensional ℝ E]
    (b : OrthonormalBasis D ℝ E)

def outer (M : E →L[ℝ] E) (X : R → Z → E) (W : R → A → ℝ)
    (z : Z) (t : D × A) := ∑ r, ⟪X r z,M (b t.1)⟫ * W r t.2

theorem outer_mass (M : E →L[ℝ] E) (X : R → Z → E) (W : R → A → ℝ)
    (h : (∑ i, ∑ z, ‖X i z‖^2) ≤ 1) (small : ‖M‖ ≤ u)
    (d : mass W ≤ w^2) (q : 0 ≤ w) :
    Real.sqrt (mass (outer b M X W)) ≤ u*w := by
  refine dual (mul_nonneg ((norm_nonneg _).trans small) q) ?_
  intro H
  let Y : A → (D × Z) → ℝ := fun a t => H t.2 (t.1,a)
  have f : mass Y ≤ Real.sqrt (mass H)^2 := by
    rw [Real.sq_sqrt (mass_pos _)]
    apply le_of_eq
    simp only [mass,Y,Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext a
      rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_comm
  have t := contract b M X Y W h small f d (Real.sqrt_nonneg _) q
  rw [mul_right_comm] at t
  refine le_trans (le_of_eq ?_) t
  congr 1
  simp only [form,outer,Fintype.sum_prod_type,sum_mul,Y]
  conv_lhs =>
    arg 2; ext z
    arg 2; ext i
    rw [sum_comm]
  conv_lhs =>
    arg 2; ext z
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  conv_lhs =>
    arg 2; ext z
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => mul_right_comm _ _ _


end Growth.CrossMatrix
end
@[expose] public noncomputable section
namespace Growth.CrossMatrix
open Finset Module Submodule TensorProduct ContinuousLinearMap
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 420000

variable {A B R Z D E : Type} [Fintype D] [Fintype A] [Fintype B] [Fintype R] [Fintype Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v w : ℝ}

theorem exchange (X Y : R → Z → ℝ) :
    form (Join.gram X) (Join.gram Y) = mass (cross (fun z i => X i z) (fun z i => Y i z)) := by
  simp only [mass,form,cross,Join.gram,sq,sum_mul,mul_sum]
  conv_lhs =>
    arg 2; ext r
    rw [sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  conv_lhs =>
    arg 2; ext r
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun r _ => sum_congr rfl fun t _ => by ring

theorem norm_price (X Y : A → B → ℝ) :
    |form X Y| ≤ Real.sqrt (mass X)*Real.sqrt (mass Y) :=
  price (Real.sq_sqrt (mass_pos _)).symm.le (Real.sq_sqrt (mass_pos _)).symm.le
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem triangle (X Y : A → B → ℝ) :
    Real.sqrt (mass (fun i j => X i j-Y i j)) ≤ Real.sqrt (mass X)+Real.sqrt (mass Y) := by
  refine dual (by positivity) fun V => ?_
  rw [show form (fun i j => X i j-Y i j) V = form X V-form Y V by
    simp only [form,sub_mul,sum_sub_distrib],add_mul]
  exact (abs_sub _ _).trans (add_le_add (norm_price X V) (norm_price Y V))

theorem series (X : R → A → B → ℝ) :
    Real.sqrt (mass (fun i j => ∑ r, X r i j)) ≤ ∑ r, Real.sqrt (mass (X r)) := by
  refine dual (by positivity) fun V => ?_
  have e : form (fun i j => ∑ r, X r i j) V = ∑ r, form (X r) V := by
    simp only [form,sum_mul]
    conv_lhs =>
      arg 2; ext i
      rw [sum_comm]
    rw [sum_comm]
  rw [e,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => norm_price (X r) V)

theorem moved (X Y : R → Z → ℝ) (x : mass X ≤ 1) (y : mass Y ≤ 1) :
    mass (fun i j => Join.gram X i j-Join.gram Y i j) ≤
      4*mass (fun i j => X i j-Y i j) := by
  let V := fun i j => X i j-Y i j
  have e : (fun i j => Join.gram X i j-Join.gram Y i j) =
      fun i j => cross V X i j-cross Y (fun i j => -V i j) i j := by
    funext i j
    simp only [Join.gram,cross,← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by unfold V;ring
  have a := (cross_mass V X).trans (mul_le_of_le_one_right (mass_pos _) x)
  have g : mass (fun i j => -V i j) = mass V := by simp [mass]
  have d := (cross_mass Y (fun i j => -V i j)).trans
    ((mul_le_of_le_one_left (mass_pos _) y).trans_eq g)
  have h := (triangle (cross V X) (cross Y fun i j => -V i j)).trans
    (add_le_add (Real.sqrt_le_sqrt a) (Real.sqrt_le_sqrt d))
  rw [e]
  have z := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (mass_pos _),← two_mul,mul_pow,Real.sq_sqrt (mass_pos _)] at z
  norm_num at z
  exact z


end Growth.CrossMatrix
end

/- Growth project. A single scalar insertion in a flattened tensor.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.SplitPartner
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 450000

variable {R H I D E F : Type} [Fintype I] [DecidableEq I]
  [Fintype R] [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {s : Finset I}
  {e : R × (H → D) ≃ (I → D)} {f : I} {j : H}

abbrev Rest (j : H) (D : Type) := {k // k ≠ j} → D

def fill (j : H) (D : Type) : D × Rest j D ≃ (H → D) :=
  (splitAt j D).symm

structure Slot (e : R × (H → D) ≃ (I → D)) (f : I) (j : H) : Prop where
  at_slot : ∀ r t, e (r,t) f = t j
  apart : ∀ r t v, (∀ k, k ≠ j → t k = v k) → ∀ i, i ≠ f → e (r,t) i = e (r,v) i

omit [Fintype H] [Fintype D] [DecidableEq D] in
theorem head (i : D) (v : Rest j D) : fill j D (i,v) j = i :=
  congrArg Prod.fst ((splitAt j D).apply_symm_apply (i,v))

omit [Fintype H] [Fintype D] [DecidableEq D] in
theorem rest (i : D) (v : Rest j D) (k : H) (h : k ≠ j) :
    fill j D (i,v) k = v ⟨k,h⟩ :=
  congrFun (congrArg Prod.snd ((splitAt j D).apply_symm_apply (i,v))) ⟨k,h⟩

omit [Fintype R] [Fintype I] [Fintype H] [Fintype D] [DecidableEq D] in
theorem separate (h : Slot e f j) (r : R) (v : Rest j D) (d i : D) :
    e (r,fill j D (i,v)) =
    (splitAt f D).symm (i,(splitAt f D (e (r,fill j D (d,v)))).2) := by
  apply (splitAt f D).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · exact (h.at_slot _ _).trans (head i v)
  funext k
  exact h.apart _ _ _ (fun x hx => (rest i v x hx).trans (rest d v x hx).symm) k.val k.property


end Growth.SplitPartner
end
@[expose] public noncomputable section
namespace Growth.SplitPartner
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 450000

variable {R H I D E F : Type} [Fintype I] [DecidableEq I]
  [Fintype R] [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {s : Finset I}
  {e : R × (H → D) ≃ (I → D)} {f : I} {j : H}

omit [DecidableEq D] in
theorem weights [Nonempty D] (h : Slot e f j) (M : E ⊗[ℝ] E) (X : Tail f D) :
    ∃ W : R → Rest j D → ℝ, mass W = ‖X‖^2 ∧
      ∀ r i a, mat (insertPair b c f M X) (c (e (r,fill j D (i,a)))) =
        W r a • mat M (b i) := by
  obtain ⟨d⟩ := ‹Nonempty D›
  let p := fun r a => (splitAt f D (e (r,fill j D (d,a)))).2
  have sec (r : R) (i : D) (a : Rest j D) :
      (splitAt f D (e (r,fill j D (i,a)))).2 = p r a := by
    rw [separate h r a d i,Equiv.apply_symm_apply]
  let W := fun r a => ⟪X,tails f D (p r a)⟫
  refine ⟨W,?_,fun r i a => ?_⟩
  · let g := fun x => ⟪X,tails f D (splitAt f D x).2⟫^2
    have u (r : R) : (∑ t, g (e (r,t))) = Fintype.card D • ∑ a, W r a ^2 := by
      rw [← Equiv.sum_comp (fill j D),Fintype.sum_prod_type]
      simp only [g,sec,W,sum_const,card_univ]
    have v : ∑ a, ⟪X,tails f D a⟫^2 = ‖X‖^2 := by
      simpa only [real_inner_comm X] using Coordinates.parseval (tails f D) X
    have t : (∑ x, g x) = Fintype.card D • ‖X‖^2 := by
      rw [← Equiv.sum_comp (splitAt f D).symm,Fintype.sum_prod_type]
      simp only [g,Equiv.apply_symm_apply,v,sum_const,card_univ]
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type] at t
    simp only [u,nsmul_eq_mul,← mul_sum] at t
    exact mul_left_cancel₀ (by positivity : (Fintype.card D : ℝ) ≠ 0) t
  rw [insert_entry,h.at_slot,head,sec]


end Growth.SplitPartner
end
@[expose] public noncomputable section
namespace Growth.SplitPartner
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 450000

variable {R H I D E F : Type} [Fintype I] [DecidableEq I]
  [Fintype R] [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {s : Finset I}
  {e : R × (H → D) ≃ (I → D)} {f : I} {j : H}

omit [DecidableEq D] [Fintype R] [Fintype H] in
theorem zero [Nonempty D] (h : Slot e f j) (z : Z ∈ (inserts b c J K)ᗮ)
    (u : UnitIndex J K) (r : R) (a : Rest j D) :
    (∑ i, ⟪mat Z (c (e (r,fill j D (i,a)))),mat (unitTensor J K u) (b i)⟫) = 0 := by
  obtain ⟨d⟩ := ‹Nonempty D›
  let p := (splitAt f D (e (r,fill j D (d,a)))).2
  have t := (Submodule.mem_orthogonal _ _).mp z _
    (insert_mem b c f u (tails f D p))
  rw [insert_test,pair_inner b] at t
  refine (sum_congr rfl ?_).trans t
  intro i _
  rw [separate h r a d i,real_inner_comm,reframe,pack_at]

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem outside {f : I} (u : f ∉ s) :
    Slot (merge s D) f (⟨f,u⟩ : {i // i ∉ s}) := by
  constructor
  · intro r t
    exact dite_eq_right u
  intro r t v p i n
  by_cases a : i ∈ s
  · simp [merge,a]
  simp only [merge,Equiv.coe_fn_mk,dite_eq_right a]
  exact p ⟨i,a⟩ (fun eq => n (congrArg Subtype.val eq))

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem inside {f : I} (u : f ∈ s) :
    Slot ((Equiv.prodComm _ _).trans (merge s D)) f (⟨f,u⟩ : s) := by
  constructor
  · intro r t
    exact dite_eq_left u
  intro r t v p i n
  by_cases a : i ∈ s
  · change merge s D (t,r) i = merge s D (v,r) i
    simp only [merge,Equiv.coe_fn_mk,dite_eq_left a]
    exact p ⟨i,a⟩ (fun eq => n (congrArg Subtype.val eq))
  simp [merge,a]


end Growth.SplitPartner
end
@[expose] public noncomputable section
namespace Growth.SplitPartner
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 450000

variable {R H I D E F : Type} [Fintype I] [DecidableEq I]
  [Fintype R] [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {s : Finset I}
  {e : R × (H → D) ≃ (I → D)} {f : I} {j : H}

def combine (I H D : Type) : ((I → D) × (H → D)) ≃ (I ⊕ H → D) where
  toFun p := Sum.elim p.1 p.2
  invFun x := (fun i => x (.inl i), fun i => x (.inr i))
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

omit [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] [Fintype D] [DecidableEq D] in
theorem right (j : H) : Slot (combine I H D) (.inr j) j := by
  constructor
  · exact fun _ _ => rfl
  rintro _ t v p (i|i) n
  · rfl
  exact p i fun g => n (congrArg Sum.inr g)

omit [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] [Fintype D] [DecidableEq D] in
theorem left (i : I) : Slot ((Equiv.prodComm _ _).trans (combine I H D)) (.inl i) i := by
  constructor
  · exact fun _ _ => rfl
  rintro _ t v p (j|j) n
  · exact p j fun g => n (congrArg Sum.inl g)
  rfl


end Growth.SplitPartner
end
@[expose] public noncomputable section
namespace Growth.SplitPartner
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 450000

variable {R H I D E F : Type} [Fintype I] [DecidableEq I]
  [Fintype R] [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {s : Finset I}
  {e : R × (H → D) ≃ (I → D)} {f : I} {j : H}

omit [DecidableEq D] in
theorem opposite [Nonempty D] {A : Type} [Fintype A] {u : ℝ} (h : Slot e f j)
    (M : E ⊗[ℝ] E) (X : R → A → E) (Y : (H → D) → A → ℝ)
    (eq : ∀ r t, mat T (c (e (r,t))) = ∑ z, Y t z • X r z)
    (small : ‖mat M‖ ≤ u) (x : (∑ r, ∑ z, ‖X r z‖^2) ≤ 1) (y : mass Y ≤ 1)
    (W : Tail f D) : |⟪T,insertPair b c f M W⟫| ≤ u*‖W‖ := by
  obtain ⟨V,p,t⟩ := weights b c h M W
  let B := fun a (q : D × A) => Y (fill j D (q.1,a)) q.2
  have g : mass B ≤ (1:ℝ)^2 := by
    rw [one_pow]
    refine le_trans (le_of_eq ?_) y
    simp only [mass,B,Fintype.sum_prod_type]
    conv_rhs => rw [← Equiv.sum_comp (fill j D),Fintype.sum_prod_type]
    rw [sum_comm]
  have z := contract b (mat M) X B V x small g p.le zero_le_one (norm_nonneg _)
  rw [mul_one] at z
  refine le_trans (le_of_eq ?_) z
  congr 1
  rw [pair_inner c,← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp (fill j D),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [t,eq,real_inner_smul_right,sum_inner,mul_sum,sum_mul]
  exact sum_congr rfl fun k _ => by rw [real_inner_smul_left];unfold B;ring


end Growth.SplitPartner
end
@[expose] public noncomputable section
namespace Growth.SplitPartner
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 450000

variable {R H I D E F : Type} [Fintype I] [DecidableEq I]
  [Fintype R] [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {s : Finset I}
  {e : R × (H → D) ≃ (I → D)} {f : I} {j : H}

omit [DecidableEq D] in
theorem parallel [Nonempty D] (h : Slot e f j) (M : E ⊗[ℝ] E)
    (g : ∀ r a, (∑ i, ⟪mat T (c (e (r,fill j D (i,a)))),mat M (b i)⟫) = 0)
    (W : Tail f D) : ⟪T,insertPair b c f M W⟫ = 0 := by
  obtain ⟨V,_,t⟩ := weights b c h M W
  rw [pair_inner c,← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_eq_zero fun r _ => ?_
  rw [← Equiv.sum_comp (fill j D),Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun a _ => ?_
  simp only [t,real_inner_smul_right,← mul_sum,g,mul_zero]


end Growth.SplitPartner
end
@[expose] public noncomputable section
namespace Growth.SplitPartner
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 450000

variable {R H I D E F : Type} [Fintype I] [DecidableEq I]
  [Fintype R] [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {s : Finset I}
  {e : R × (H → D) ≃ (I → D)} {f : I} {j : H}

def columns {A : Type} (e : R × A ≃ (I → D)) (T : E ⊗[ℝ] F) (r : R) (z : A) :=
  mat T (c (e (r,z)))

omit [DecidableEq D] in
theorem energy {A : Type} [Fintype A] (e : R × A ≃ (I → D)) (T : E ⊗[ℝ] F) :
    (∑ r, ∑ z, ‖columns c e T r z‖^2) = ‖T‖^2 := by
  rw [pair_norm c,← Equiv.sum_comp e,Fintype.sum_prod_type]
  rfl

def overlap {A : Type} (e : R × A ≃ (I → D)) (Z T : E ⊗[ℝ] F)
    (z w : A) := ∑ r, ⟪columns c e Z r z,columns c e T r w⟫

omit [DecidableEq D] in
theorem exterior [Nonempty D] {u : ℝ} (h : Slot e f j) (M : E ⊗[ℝ] E)
    (X : Tail f D) (x : ‖Z‖ ≤ 1) (v : ‖mat M‖ ≤ u) :
    Real.sqrt (mass (overlap c e Z (insertPair b c f M X))) ≤ u*‖X‖ := by
  obtain ⟨W,p,t⟩ := weights b c h M X
  have g : (∑ r, ∑ z, ‖columns c e Z r z‖^2) ≤ 1 := by
    rw [energy]
    exact (pow_le_pow_left₀ (norm_nonneg _) x _).trans_eq (one_pow _)
  refine le_trans (le_of_eq ?_) (outer_mass b (mat M) (columns c e Z) W g v p.le (norm_nonneg _))
  congr 1
  rw [mass,mass]
  refine sum_congr rfl fun z _ => ?_
  rw [← Equiv.sum_comp (fill j D)]
  refine sum_congr rfl fun w _ => ?_
  simp only [overlap,CrossMatrix.outer,columns,t,real_inner_smul_right]
  exact congrArg (fun a : ℝ => a^2) (sum_congr rfl fun r _ => mul_comm _ _)

omit [DecidableEq D] in
theorem interior [Nonempty D] {A : Type} [Fintype A] {e : (H → D) × A ≃ (I → D)}
    (h : Slot ((Equiv.prodComm _ _).trans e) f j)
    (z : Z ∈ (inserts b c J K)ᗮ) (u : UnitIndex J K) (X : Tail f D) :
    overlap c e Z (insertPair b c f (unitTensor J K u) X) = 0 := by
  obtain ⟨W,_,t⟩ := weights b c h (unitTensor J K u) X
  funext v w
  change (∑ r, ⟪mat Z (c (e (r,v))),mat (insertPair b c f (unitTensor J K u) X)
    (c (e (r,w)))⟫) = 0
  rw [← Equiv.sum_comp (fill j D),Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun a _ => ?_
  have g := zero b c h z u v a
  have t' (i : D) : mat (insertPair b c f (unitTensor J K u) X)
      (c (e (fill j D (i,a),w))) = W w a • mat (unitTensor J K u) (b i) := t w i a
  change (∑ i, ⟪mat Z (c (e (fill j D (i,a),v))),mat (unitTensor J K u) (b i)⟫) = 0 at g
  simp only [t',real_inner_smul_right,← mul_sum,g,mul_zero]


end Growth.SplitPartner
end
@[expose] public noncomputable section
namespace Growth.SplitPartner
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 450000

variable {R H I D E F : Type} [Fintype I] [DecidableEq I]
  [Fintype R] [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {s : Finset I}
  {e : R × (H → D) ≃ (I → D)} {f : I} {j : H}

variable {Q : Submodule ℝ E} {W : E ⊗[ℝ] F}

omit [DecidableEq D] in
theorem no_output (s : Finset I) (z : Z ∈ (OutputProjection.output Q F)ᗮ)
    (w : W ∈ OutputProjection.output Q F) :
    overlap c (merge s D) Z W = 0 := by
  funext v y
  refine sum_eq_zero fun r _ => ?_
  rw [columns,columns,← OutputProjection.orth z,first_apply,real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp (Qᗮ.starProjection_apply_mem _) _ (w _)

omit [DecidableEq D] in
theorem cost [Nonempty D] (s : Finset I) (jk : ScalarList J K)
    (dp : 0 < finrank ℝ E) (z : Z ∈ (inserts b c J K)ᗮ) (n : ‖Z‖ ≤ 1)
    (f : I) (u : UnitIndex J K) (X : Tail f D) :
    Real.sqrt (mass (overlap c (merge s D) Z (insertPair b c f (unitTensor J K u) X))) ≤
      (1/Real.sqrt (finrank ℝ E))*‖X‖ := by
  by_cases h : f ∈ s
  · rw [interior b c (inside h) z u X]
    simp [mass]
    positivity
  refine exterior b c (outside h) _ X n ?_
  rw [le_div_iff₀ (by positivity : 0 < Real.sqrt (finrank ℝ E)),mul_comm]
  exact unit_flat jk u

omit [DecidableEq D] in
theorem transfer [Nonempty D] (s : Finset I) (jk : ScalarList J K)
    (dp : 0 < finrank ℝ E) (p : Opposite.Clean b c J K Q (1/2) T Z) :
    Real.sqrt (mass (overlap c (merge s D) Z Z)) ≤
      Real.sqrt (mass (overlap c (merge s D) Z T)) + 1/Real.sqrt (finrank ℝ E) := by
  obtain ⟨X,W,w,t,a⟩ := p.change
  let V := fun i : I × UnitIndex J K => insertPair b c i.1 (unitTensor J K i.2) (X i)
  let M := fun i => overlap c (merge s D) Z (V i)
  have g : (∑ i, Real.sqrt (mass (M i))) ≤ 1/Real.sqrt (finrank ℝ E) := by
    refine (sum_le_sum (fun i _ => cost b c s jk dp p.small p.bound i.1 i.2 (X i))).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [a])
  have e : overlap c (merge s D) Z Z =
      (fun v y => overlap c (merge s D) Z T v y - ∑ i, M i v y) := by
    have q : Z = T-((∑ i, V i)+W) := by
      have f : T-Z = (∑ i, V i)+W := t
      rw [← f,sub_sub_cancel]
    conv_lhs => arg 4; rw [q]
    funext v y
    have u : overlap c (merge s D) Z W v y = 0 := by rw [no_output c s p.away w];rfl
    simp only [M,overlap,columns,map_sub,sub_apply,map_add,add_apply,map_sum,_root_.sum_apply,
      inner_sub_right,inner_add_right,inner_sum,sum_sub_distrib,sum_add_distrib]
    simp only [overlap,columns] at u
    rw [u,add_zero]
    exact congrArg _ sum_comm
  rw [e]
  exact (CrossMatrix.triangle _ _).trans (add_le_add le_rfl ((CrossMatrix.series M).trans g))


end Growth.SplitPartner
end

/- Growth project. A covariance as a tensor with one distinguished
   output. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CutCovariance
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion SplitPartner Doubling RepeatedInput
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 600000

variable {I D E F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (s : Finset I) (d : OrthonormalBasis ((s ⊕ Option s) → D) ℝ G)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E}

def slab (T : E ⊗[ℝ] F) :=
  RepeatedInput.array (TensorCoordinates.data b c b T) s

def column (T : E ⊗[ℝ] F) (t : Option s → D) (z : Back s D) :=
  slab b c s T ((extra s D).symm t) z

def cov (T : E ⊗[ℝ] F) :=
  pack d (fun x => ∑ z, column b c s T (x ∘ Sum.inr) z •
      columns c (merge s D) T (x ∘ Sum.inl) z)

theorem row (T : E ⊗[ℝ] F) (r : (s → D) × D) (z : Back s D) :
    slab b c s T r z = ⟪b r.2,columns c (merge s D) T r.1 z⟫ := by
  change ⟪b r.2,mat T (TensorCoordinates.tail b c b (merge s D (r.1,z)))⟫ = _
  rw [TensorCoordinates.read,mono_basis]
  rfl

theorem slab_mass (T : E ⊗[ℝ] F) : mass (slab b c s T) = ‖T‖^2 := by
  rw [slab,as_mass,TensorCoordinates.norm]

theorem column_mass (T : E ⊗[ℝ] F) : mass (column b c s T) = ‖T‖^2 := by
  rw [← slab_mass b c s T,mass,mass,← Equiv.sum_comp (extra s D)]
  simp only [column,Equiv.symm_apply_apply]

theorem entry (T : E ⊗[ℝ] F) (r : s → D) (t : Option s → D) :
    mat (cov b c s d T) (d (combine s (Option s) D (r,t))) =
      ∑ z, column b c s T t z • columns c (merge s D) T r z := by
  rw [cov,pack_at]
  rfl

theorem read (T : E ⊗[ℝ] F) (r t : (s → D) × D) :
    ⟪b r.2,mat (cov b c s d T) (d (combine s (Option s) D (r.1,extra s D t)))⟫ =
      Join.gram (slab b c s T) r t := by
  rw [entry,inner_sum,Join.gram]
  refine sum_congr rfl fun z _ => ?_
  rw [real_inner_smul_right, column,Equiv.symm_apply_apply,← row b c s T r,mul_comm]


end Growth.CutCovariance
end
@[expose] public noncomputable section
namespace Growth.CutCovariance
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion SplitPartner Doubling RepeatedInput
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 600000

variable {I D E F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (s : Finset I) (d : OrthonormalBasis ((s ⊕ Option s) → D) ℝ G)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E}

def value (U : E ⊗[ℝ] G) (r t : (s → D) × D) :=
  ⟪b r.2,mat U (d (combine s (Option s) D (r.1,extra s D t)))⟫

theorem matrix (T : E ⊗[ℝ] F) : value b s d (cov b c s d T) = Join.gram (slab b c s T) :=
  funext fun r => funext fun t => read b c s d T r t

omit [Fintype I] [DecidableEq D] in
theorem pairing (U V : E ⊗[ℝ] G) :
    ⟪U,V⟫ = CrossMatrix.form (value b s d U) (value b s d V) := by
  rw [pair_inner d,← Equiv.sum_comp (combine s (Option s) D),Fintype.sum_prod_type,
    CrossMatrix.form,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp (extra s D),sum_comm (f:=fun i t => value b s d U (r,i) t *
    value b s d V (r,i) t)]
  refine sum_congr rfl fun t _ => ?_
  rw [← b.sum_inner_mul_inner]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm (b i) _];rfl

omit [Fintype I] [DecidableEq D] in
theorem value_norm (U : E ⊗[ℝ] G) : ‖U‖^2 = mass (value b s d U) := by
  rw [← real_inner_self_eq_norm_sq,pairing b s d]
  simp only [CrossMatrix.form,mass,sq]

theorem cov_norm (T : E ⊗[ℝ] F) : ‖cov b c s d T‖^2 = mass (Join.gram (slab b c s T)) := by
  rw [value_norm b s d,matrix]

theorem bound (h : ‖T‖ ≤ 1) : ‖cov b c s d T‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [cov_norm,one_pow]
  have p : mass (slab b c s T) ≤ 1 :=
    (slab_mass b c s T).trans_le ((pow_le_pow_left₀ (norm_nonneg _) h _).trans_eq (one_pow _))
  exact (cross_mass (slab b c s T) (slab b c s T)).trans ((mul_le_of_le_one_right (mass_pos _) p).trans p)


end Growth.CutCovariance
end
@[expose] public noncomputable section
namespace Growth.CutCovariance
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion SplitPartner Doubling RepeatedInput
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 600000

variable {I D E F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (s : Finset I) (d : OrthonormalBasis ((s ⊕ Option s) → D) ℝ G)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E}

theorem mixed (Z T : E ⊗[ℝ] F) :
    ⟪cov b c s d Z,cov b c s d T⟫ = mass (overlap c (merge s D) Z T) := by
  rw [pairing b s d,matrix,matrix,CrossMatrix.exchange]
  congr 1
  funext v w
  rw [cross,overlap,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [← b.sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [row,row,real_inner_comm _ (b i)]

theorem norm_overlap (T : E ⊗[ℝ] F) :
    mass (Join.gram (slab b c s T)) = mass (overlap c (merge s D) T T) := by
  have eq : Join.other (slab b c s T) = overlap c (merge s D) T T := by
    funext v w
    rw [Join.other,overlap,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [← b.sum_inner_mul_inner]
    exact sum_congr rfl fun i _ => by rw [row,row,real_inner_comm _ (b i)]
  exact (Join.swap _).trans (congrArg mass eq)

theorem subtract (T Z : E ⊗[ℝ] F) :
    slab b c s (T-Z) = (fun i j => slab b c s T i j-slab b c s Z i j) := by
  funext i j
  rw [row,row,row,SplitPartner.columns,SplitPartner.columns,SplitPartner.columns,map_sub,sub_apply,inner_sub_right]

theorem lipschitz (t : ‖T‖ ≤ 1) (z : ‖Z‖ ≤ 1) :
    ‖cov b c s d T-cov b c s d Z‖ ≤ 2*‖T-Z‖ := by
  have e : value b s d (cov b c s d T-cov b c s d Z) =
      (fun i j => Join.gram (slab b c s T) i j-Join.gram (slab b c s Z) i j) := by
    rw [← matrix b c s d,← matrix b c s d]
    funext i j
    simp only [value,map_sub,sub_apply,inner_sub_right]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [value_norm b s d,e,mul_pow,← slab_mass b c s (T-Z),subtract,show (2:ℝ)^2 = 4 by norm_num]
  apply CrossMatrix.moved
  · rw [slab_mass]
    exact (pow_le_pow_left₀ (norm_nonneg _) t _).trans_eq (one_pow _)
  rw [slab_mass]
  exact (pow_le_pow_left₀ (norm_nonneg _) z _).trans_eq (one_pow _)


end Growth.CutCovariance
end
@[expose] public noncomputable section
namespace Growth.CutCovariance
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion SplitPartner Doubling RepeatedInput
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 600000

variable {I D E F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (s : Finset I) (d : OrthonormalBasis ((s ⊕ Option s) → D) ℝ G)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E}

def back (s : Finset I) : Finset (s ⊕ Option s) := univ.image Sum.inr

theorem project (P : Submodule ℝ E) (T : E ⊗[ℝ] F) (r : s → D) (t : Option s → D) :
    mat (firstOp P.starProjection (cov b c s d T)) (d (combine s (Option s) D (r,t))) =
      ∑ z, column b c s T t z • SplitPartner.columns c (merge s D)
        (firstOp P.starProjection T) r z := by
  rw [first_apply,entry,map_sum]
  simp only [SplitPartner.columns,first_apply,map_smul]

theorem support (w : Z ∈ (OutputProjection.output P F)ᗮ) :
    firstOp Pᗮ.starProjection (cov b c s d Z) = cov b c s d Z := by
  apply mat_injective
  apply ContinuousLinearMap.ext
  intro x
  rw [← d.sum_repr' x,map_sum,map_sum]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨⟨r,t⟩,rfl⟩ := (combine s (Option s) D).surjective y
  rw [map_smul,map_smul,project,OutputProjection.orth w,entry]

theorem other [Nonempty D] (P : Submodule ℝ E) (jk : ScalarList J K)
    (dp : 0 < finrank ℝ E) (t : ‖T‖ ≤ 1) :
    Opposite.Tests b d J K (back s) (firstOp P.starProjection (cov b c s d T))
      (1/Real.sqrt (finrank ℝ E)) := by
  intro j f u W
  obtain ⟨i,_,rfl⟩ := mem_image.mp f
  refine SplitPartner.opposite b d (SplitPartner.right i) _
    (SplitPartner.columns c (merge s D) (firstOp P.starProjection T))
    (column b c s T) (project b c s d P T) ?_ ?_ ?_ W
  · rw [le_div_iff₀ (by positivity : 0 < Real.sqrt (finrank ℝ E)),mul_comm]
    exact unit_flat jk u
  · rw [SplitPartner.energy]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((first_contract P T).trans t) _).trans_eq (one_pow _)
  rw [column_mass]
  exact (pow_le_pow_left₀ (norm_nonneg _) t _).trans_eq (one_pow _)

theorem same [Nonempty D] (p : Z ∈ (inserts b c J K)ᗮ) :
    Opposite.Tests b d J K (back s)ᶜ (cov b c s d Z) 0 := by
  rintro (i|i) f u W
  · have e : ⟪cov b c s d Z,insertPair b d (.inl i) (unitTensor J K u) W⟫ = 0 := by
      refine SplitPartner.parallel b d (SplitPartner.left i) _ ?_ W
      intro t a
      change (∑ k, ⟪mat (cov b c s d Z) (d (combine s (Option s) D
        (SplitPartner.fill i D (k,a),t))),mat (unitTensor J K u) (b k)⟫) = 0
      simp only [entry,sum_inner,real_inner_smul_left]
      rw [sum_comm]
      refine sum_eq_zero fun z _ => ?_
      rw [← mul_sum]
      have v := SplitPartner.zero b c (inside i.property) p u z a
      exact mul_eq_zero_of_right _ v
    simp only [e,abs_zero,zero_mul,le_refl]
  exact (mem_compl.mp f (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).elim


end Growth.CutCovariance
end
@[expose] public noncomputable section
namespace Growth.CutCovariance
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion SplitPartner Doubling RepeatedInput
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 600000

variable {I D E F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (s : Finset I) (d : OrthonormalBasis ((s ⊕ Option s) → D) ℝ G)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E}

theorem cross_norm (T Z : E ⊗[ℝ] F) :
    mass (cross (slab b c s T) (slab b c s Z)) =
      ∑ r, ∑ t, ‖∑ z, slab b c s Z t z • SplitPartner.columns c (merge s D) T r z‖^2 := by
  rw [mass,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← Coordinates.parseval b]
  refine sum_congr rfl fun i _ => ?_
  rw [cross,inner_sum]
  congr 1
  exact sum_congr rfl fun z _ => by rw [row b c s T,real_inner_smul_right,mul_comm]

theorem cross_project (P : Submodule ℝ E) (T Z : E ⊗[ℝ] F) :
    mass (cross (slab b c s (firstOp P.starProjection T)) (slab b c s Z)) ≤
      mass (cross (slab b c s T) (slab b c s Z)) := by
  rw [cross_norm,cross_norm]
  refine sum_le_sum fun r _ => sum_le_sum fun t _ => ?_
  simp only [SplitPartner.columns,first_apply,← map_smul,← map_sum]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_starProjection_apply_le _) _

theorem project_gram (P : Submodule ℝ E) (T : E ⊗[ℝ] F) :
    mass (Join.gram (slab b c s (firstOp P.starProjection T))) ≤
      mass (Join.gram (slab b c s T)) := by
  let U := firstOp P.starProjection T
  refine (cross_project b c s P T U).trans ?_
  refine le_trans (le_of_eq ?_) (cross_project b c s P T T)
  rw [mass,mass,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  exact sum_congr rfl fun z _ => mul_comm _ _

theorem scale_gram (T : E ⊗[ℝ] F) (a : ℝ) :
    mass (Join.gram (slab b c s (a • T))) = a^4 * mass (Join.gram (slab b c s T)) := by
  have e (i j) : slab b c s (a • T) i j = a * slab b c s T i j := by
    rw [row,row,SplitPartner.columns,SplitPartner.columns,map_smul,smul_apply,
      real_inner_smul_right]
  rw [mass,mass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have g : Join.gram (slab b c s (a • T)) i j = a^2 * Join.gram (slab b c s T) i j := by
    rw [Join.gram,Join.gram,mul_sum]
    exact sum_congr rfl fun z _ => by rw [e,e];ring
  rw [g]
  ring

theorem rescale (T : E ⊗[ℝ] F) (P : Submodule ℝ E) {a : ℝ} (p : 0 ≤ a) (q : a ≤ 2) :
    mass (Join.gram (slab b c s (a • firstOp P.starProjection T))) ≤
      16 * mass (Join.gram (slab b c s T)) := by
  rw [scale_gram]
  exact mul_le_mul ((pow_le_pow_left₀ p q _).trans (by norm_num)) (project_gram b c s P T)
    (mass_pos _) (by norm_num)


end Growth.CutCovariance
end
@[expose] public noncomputable section
namespace Growth.CutCovariance
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CrossMatrix SamplingExpansion SplitPartner Doubling RepeatedInput
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 600000

variable {I D E F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (s : Finset I) (d : OrthonormalBasis ((s ⊕ Option s) → D) ℝ G)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E}

variable {S : Finset (Rot E)} {r q : ℕ} {u Δ τ η δ B ε : ℝ}

theorem comparison [Nonempty D] (plan : FirstApprox.Plan b d S J K P r u Δ τ η δ B)
    (rk : finrank ℝ P ≤ r) (t : ‖T‖ ≤ 1) (c₀ : Opposite.Clean b c J K P (1/2) T Z)
    (move : FirstApprox.Moves b d S (cov b c s d T) ε) (p : 0 ≤ ε)
    (cost : B^q*ε ≤ η) (err : 3*δ+(2/3)^q ≤ 1/(finrank ℝ E)) :
    mass (overlap c (merge s D) Z T) ≤
      121*(Fintype.card ((s ⊕ Option s) × UnitIndex J K)+1:ℝ)^2/(finrank ℝ E) := by
  rw [← mixed b c s d]
  have z := support b c s d c₀.away
  have a := other b c s d Pᗮ plan.jk plan.dim c₀.bound
  rw [z] at a
  exact Opposite.covariance b d plan rk (bound b c s d t) move p q cost err
    (bound b c s d c₀.bound) z (other b c s d Pᗮ plan.jk plan.dim t) a
    (same b c s d c₀.small)

omit [Fintype I] [DecidableEq I] in
theorem count (k : s.card ≤ 31) :
    Fintype.card ((s ⊕ Option s) × UnitIndex J K) ≤ 252 := by
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_option,Fintype.card_coe,
    UnitIndex,Fintype.card_fin]
  exact (Nat.mul_le_mul (show s.card+(s.card+1) ≤ 63 by omega) (pair_dim J K)).trans (by decide)

theorem arithmetic {d v m : ℝ} (p : 0 < d) (n : 0 ≤ m) (k : m ≤ 252)
    (a : v ≤ 121*(m+1)^2/d) :
    Real.sqrt v + 1/Real.sqrt d ≤ 2784/Real.sqrt d := by
  have h : Real.sqrt v ≤ (11*253)/Real.sqrt d := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,a.trans ?_⟩
    rw [div_pow,Real.sq_sqrt p.le]
    apply div_le_div_of_nonneg_right _ p.le
    calc
      _ ≤ 121 * (253:ℝ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)
      _ = _ := by norm_num
  refine le_trans (add_le_add h le_rfl) ?_
  rw [← add_div]
  norm_num

theorem local_bound [Nonempty D] (k : s.card ≤ 31)
    (plan : FirstApprox.Plan b d S J K P r u Δ τ η δ B)
    (rk : finrank ℝ P ≤ r) (t : ‖T‖ ≤ 1) (c₀ : Opposite.Clean b c J K P (1/2) T Z)
    (move : FirstApprox.Moves b d S (cov b c s d T) ε) (p : 0 ≤ ε)
    (cost : B^q*ε ≤ η) (err : 3*δ+(2/3)^q ≤ 1/(finrank ℝ E))
    (U : Submodule ℝ E) {a : ℝ} (x : 0 ≤ a) (y : a ≤ 2) :
    mass (Join.gram (slab b c s (a • firstOp U.starProjection Z))) ≤
      16*(2784^2/(finrank ℝ E)) := by
  refine (rescale b c s Z U x y).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [norm_overlap]
  have dp : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast plan.dim
  have g := comparison b c s d plan rk t c₀ move p cost err
  have h := (SplitPartner.transfer b c s plan.jk plan.dim c₀).trans
    (arithmetic dp (by positivity) (by exact_mod_cast count (J:=J) (K:=K) s k) g)
  have z := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt (mass_pos _),div_pow,Real.sq_sqrt dp.le] at z


end Growth.CutCovariance
end

/- Growth project. Equivariance of the covariance after a cut, and
   the simultaneous local bounds. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CutMotion
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join SamplingExpansion SlotAction Doubling CutCovariance TensorCoordinates LinkRotation
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 600000

variable {I D E F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (s : Finset I) (d : OrthonormalBasis ((s ⊕ Option s) → D) ℝ G)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E}

abbrev Row (s : Finset I) (D : Type) := (s → D) × D

def action (R : D → D → ℝ) (x y : Row s D) := box s R x.1 y.1 * R x.2 y.2

def sides (s : Finset I) (D : Type) :
    Row s D × Row s D ≃ (Option (s ⊕ Option s) → D) :=
  Doubling.right ((Equiv.prodCongr (Equiv.refl _) (extra s D)).trans
    (SplitPartner.combine s (Option s) D))

omit [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] in
theorem split (R : D → D → ℝ) (x y z w : Row s D) :
    box (Option (s ⊕ Option s)) R (sides s D (x,y)) (sides s D (z,w)) =
      action s R x z * action s R y w := by
  change box _ R (extra _ D (SplitPartner.combine _ _ _ (x.1,extra s D y),x.2))
    (extra _ D (SplitPartner.combine _ _ _ (z.1,extra s D w),z.2)) = _
  have g : box (s ⊕ Option s) R
      (SplitPartner.combine _ _ _ (x.1,extra s D y))
      (SplitPartner.combine _ _ _ (z.1,extra s D w)) =
      box s R x.1 z.1 * box (Option s) R (extra s D y) (extra s D w) := by
    rw [box,Fintype.prod_sum_type];rfl
  rw [box_more,g,box_more]
  unfold action
  ring

omit [Fintype D] [DecidableEq D] in
theorem box_cut (R : D → D → ℝ) (x : Row s D) (y : Back s D) (z : Row s D) (w : Back s D) :
    box (Option I) R (Doubling.right (merge s D) (x,y)) (Doubling.right (merge s D) (z,w)) =
      action s R x z * box (SlotSpectrum.TailSlot s) R y w := by
  change box _ R (extra I D (merge s D (x.1,y),x.2)) (extra I D (merge s D (z.1,w),z.2)) = _
  rw [box_more,SlotSpectrum.box_merge]
  unfold action
  ring

theorem slab_rotation (U : Rot E) (T : E ⊗[ℝ] F) :
    slab b c s (rotateFirst b c U T) =
      LinkRotation.rotate (action s (TwoFrames.matrix b U))
        (box (SlotSpectrum.TailSlot s) (TwoFrames.matrix b U)) (slab b c s T) := by
  funext x y
  change data b c b (rotateFirst b c U T) (Doubling.right (merge s D) (x,y)) = _
  rw [← TensorCoordinates.turn,SlotAction.factor _ _ _ _ (box_cut s (TwoFrames.matrix b U))]
  rfl


end Growth.CutMotion
end
@[expose] public noncomputable section
namespace Growth.CutMotion
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join SamplingExpansion SlotAction Doubling CutCovariance TensorCoordinates LinkRotation
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 600000

variable {I D E F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (s : Finset I) (d : OrthonormalBasis ((s ⊕ Option s) → D) ℝ G)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E}

omit [Fintype I] in
theorem eye (V : E ⊗[ℝ] G) (r t : Row s D) :
    data b d b V (sides s D (r,t)) = value b s d V r t := by
  change ⟪b r.2,mat V (TensorCoordinates.tail b d b
    (SplitPartner.combine _ _ _ (r.1,extra s D t)))⟫ = _
  rw [TensorCoordinates.read,mono_basis]
  rfl

omit [Fintype I] in
theorem view (U : Rot E) (V : E ⊗[ℝ] G) :
    value b s d (rotateFirst b d U V) =
      LinkRotation.rotate (action s (TwoFrames.matrix b U)) (action s (TwoFrames.matrix b U))
        (value b s d V) := by
  funext x y
  rw [← eye,← TensorCoordinates.turn,SlotAction.factor _ _ _ _ (split s (TwoFrames.matrix b U))]
  simp only [eye]

omit [Fintype I] [DecidableEq D] in
theorem determined {V W : E ⊗[ℝ] G} (h : value b s d V = value b s d W) : V = W := by
  have e : value b s d (V-W) = 0 := by
    funext x y
    have p := congrFun (congrFun h x) y
    simp only [value] at p
    simp only [value,map_sub,sub_apply,inner_sub_right,p,sub_self,Pi.zero_apply]
  have f : ‖V-W‖^2 = 0 := by rw [value_norm b s d,e];simp [mass]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp f))

theorem commute (U : Rot E) (T : E ⊗[ℝ] F) :
    cov b c s d (rotateFirst b c U T) = rotateFirst b d U (cov b c s d T) := by
  apply determined b s d
  rw [view,CutCovariance.matrix,CutCovariance.matrix,slab_rotation]
  exact LinkRotation.contraction (action s (TwoFrames.matrix b U))
    (SlotSpectrum.box_iso (SlotSpectrum.TailSlot s) (TwoFrames.orthogonal b b U)) (slab b c s T)

theorem moves {S : Finset (Rot E)} {ε : ℝ} (t : ‖T‖ ≤ 1)
    (move : FirstApprox.Moves b c S T ε) :
    FirstApprox.Moves b d S (cov b c s d T) (2*ε) := by
  intro U h
  rw [← commute]
  have n : ‖rotateFirst b c U T‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact t
  exact (lipschitz b c s d t n).trans (mul_le_mul_of_nonneg_left (move U h) zero_le_two)


end Growth.CutMotion
end
@[expose] public noncomputable section
namespace Growth.CutMotion
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join SamplingExpansion SlotAction Doubling CutCovariance TensorCoordinates LinkRotation
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 600000

variable {I D E F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (s : Finset I) (d : OrthonormalBasis ((s ⊕ Option s) → D) ℝ G)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E}

variable {S : Finset (Rot E)} {r q L : ℕ} {τ ℓ β B ε δ u Δ h : ℝ}
    {U : ℕ → Submodule ℝ E} {t w : ℕ → ℝ}

def frame (s : Finset I) (D : Type) [Fintype D] :
    OrthonormalBasis ((s ⊕ Option s) → D) ℝ (EuclideanSpace ℝ ((s ⊕ Option s) → D)) :=
  EuclideanSpace.basisFun _ _

structure Window (b : OrthonormalBasis D ℝ E) (I : Type) [Fintype I] [DecidableEq I]
    (S : Finset (Rot E)) (J K : E →L[ℝ] E) (r q L : ℕ)
    (τ ℓ β B ε δ u Δ h : ℝ) (U : ℕ → Submodule ℝ E) (t w : ℕ → ℝ) : Prop where
  budget : SoftStep.Budget (I:=I) J K r ℓ
  ladder : SoftStep.Ladder S r L δ U t w
  pos : 0 ≤ β
  large : 1 < L*(β^2-4*δ)
  small : β ≤ 1/16
  cost : 2*ℓ*β ≤ 1
  hard : Rigid S (fun V => op V) r τ
  room : 2*r ≤ finrank ℝ E
  cj : ∀ U ∈ S, J * op U = op U * J
  ck : ∀ U ∈ S, K * op U = op U * K
  peel : ∀ i < L, 8*(finrank ℝ E:ℝ)^4*(ε+4*t i+4*t (i+1)) ≤ τ
  error : ∀ i < L, 0 ≤ ε+4*t i
  paid : ∀ i < L, B^q*(2*(ε+4*t i)) ≤ w (i+1)
  out : ∀ i < L, 2*((1+8*(finrank ℝ E:ℝ)^4)*(ε+4*t i+4*t (i+1))) ≤ h
  next : ∀ i < L, w (i+1) ≤ τ
  within : ∀ i < L, w (i+1) ≤ Δ
  err : 3*δ+(2/3)^q ≤ 1/(finrank ℝ E)
  count : 2*(252:ℝ) ≤ Real.sqrt (finrank ℝ E)
  size : 8192*(4*(r:ℝ)+252) ≤ finrank ℝ E
  flat : 3/2 ≤ Real.sqrt (finrank ℝ E)*u
  factor : 4*(1+8*(finrank ℝ E:ℝ)^4) ≤ B
  result : ∀ s : Finset I, s.card ≤ 31 →
    TensorCoordinates.Bound b (frame s D) S J K u Δ

theorem plan (g : Window b I S J K r q L τ ℓ β B ε δ u Δ h U t w)
    (k : s.card ≤ 31) {i : ℕ} (a : i < L) :
    FirstApprox.Plan b (frame s D) S J K (U (i+1)) r u Δ τ (w (i+1)) δ B := by
  have z : (Fintype.card ((s ⊕ Option s) × UnitIndex J K):ℝ) ≤ 252 := by
    exact_mod_cast CutCovariance.count (J:=J) (K:=K) s k
  exact ⟨g.budget.jk,g.cj,g.ck,g.hard,g.budget.dim,g.room,
    by linarith only [z,g.count],by linarith only [z,g.size],g.flat,g.factor,g.ladder.price,
    g.next i a,g.within i a,g.ladder.use i a,g.result s k⟩


end Growth.CutMotion
end
@[expose] public noncomputable section
namespace Growth.CutMotion
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join SamplingExpansion SlotAction Doubling CutCovariance TensorCoordinates LinkRotation
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 600000

variable {I D E F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (s : Finset I) (d : OrthonormalBasis ((s ⊕ Option s) → D) ℝ G)
  {J K : E →L[ℝ] E} {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E}

variable {S : Finset (Rot E)} {r q L : ℕ} {τ ℓ β B ε δ u Δ h : ℝ}
    {U : ℕ → Submodule ℝ E} {t w : ℕ → ℝ}

theorem simultaneous [Nonempty D] (g : Window b I S J K r q L τ ℓ β B ε δ u Δ h U t w)
    (n : ‖T‖ ≤ 1) (low : 2/3 < ‖T‖) (flat : Real.sqrt r*‖mat T‖ ≤ 1/64)
    (near : ‖(inserts b c J K).starProjection T‖ ≤ 1/64)
    (fix : FirstApprox.Moves b c S T ε) :
    ∃ X : E ⊗[ℝ] F, ‖X‖ = 1 ∧ Real.sqrt (finrank ℝ E)*‖mat X‖ ≤ 3 ∧
      FirstApprox.Moves b c S X h ∧ ∀ s : Finset I, s.card ≤ 31 →
      mass (Join.gram (slab b c s X)) ≤ 16*(2784^2/(finrank ℝ E)) := by
  obtain ⟨i,hi,Y,Z,y,s₁,j,Q,a,x,z,p,f,m⟩ := SoftStep.prepare b c U g.budget g.ladder
    g.pos g.large g.small g.cost g.hard g.room g.cj g.ck n low flat near fix g.peel
  refine ⟨_,p,f,fun V v => (m V v).trans (g.out i hi),?_⟩
  intro s k
  exact CutCovariance.local_bound b c s (frame s D) k (plan b s g k hi)
    (g.ladder.rank _ hi) y j (moves b c s (frame s D) y s₁)
    (mul_nonneg zero_le_two (g.error i hi)) (g.paid i hi) g.err Q x z

theorem array [Nonempty D] (g : Window b I S J K r q L τ ℓ β B ε δ u Δ h U t w)
    (n : ‖T‖ ≤ 1) (low : 2/3 < ‖T‖) (flat : Real.sqrt r*‖mat T‖ ≤ 1/64)
    (near : ‖(inserts b c J K).starProjection T‖ ≤ 1/64)
    (fix : FirstApprox.Moves b c S T ε) :
    ∃ X : (Option I → D) → ℝ, CutSlots.normSq X = 1 ∧
      CutSlots.Holds X (RepeatedInput.slots ∅) (9/(finrank ℝ E)) ∧
      (∀ V ∈ S, SlotAction.Shift (TwoFrames.matrix b V) X h) ∧
      ∀ s : Finset I, s.card ≤ 31 →
        mass (Join.gram (RepeatedInput.array X s)) ≤ 16*(2784^2/(finrank ℝ E)) := by
  obtain ⟨X,p,f,m,z⟩ := simultaneous b c g n low flat near fix
  refine ⟨data b c b X,by rw [TensorCoordinates.norm,p,one_pow],?_,
    fun V v => TensorCoordinates.shift b c b V (m V v),z⟩
  have d₀ : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast g.budget.dim
  have t : ‖mat X‖ ≤ 3/Real.sqrt (finrank ℝ E) := by
    rwa [le_div_iff₀ (by positivity),mul_comm]
  have e : (3/Real.sqrt (finrank ℝ E))^2 = 9/finrank ℝ E := by
    rw [div_pow,Real.sq_sqrt d₀.le];norm_num
  rw [← e]
  exact TensorCoordinates.first b c b t


end Growth.CutMotion
end

/- Growth project. Sum the sampling losses using a covariance
   estimate on small cuts only. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.CutSample
open Finset CutSlots SamplingExpansion MixedCost DirectSumList RepeatedInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open LinkRotation LostVariance Join ProperCuts SubsetNoise
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 370000

variable {I D : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Nonempty D] {a v b w r t η : ℝ}

theorem geometric (n : ℕ) (v : ℝ) (h : 0 ≤ v) :
    (1+v)^n * (1-n*v) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [show 0 ≤ ((n:ℝ)+1)*v^2 by positivity]

theorem series (I : Type) [Fintype I] [DecidableEq I]
    (p : 0 ≤ v) (q : (Fintype.card I:ℝ)*v ≤ 1/2) :
    (∑ s ∈ nonvoid I, v^s.card) ≤ 1 := by
  rw [binomial]
  have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-(Fintype.card I:ℝ)*v by linarith)
    (show 0 ≤ (1+v)^Fintype.card I by positivity)
  linarith only [a,geometric (Fintype.card I) v p]

omit [DecidableEq D] [Nonempty D] in
theorem estimate {T : (Option I → D) → ℝ} {q : D → ℝ} (s : Finset I) (hq : Block q) :
    (∑ p, Nuclear.sq (cuts (view T) q s p)) ≤ mass (Join.gram (array T s)) := by

  let e : (D × D) × Cell s D ≃ ((s → D) × D) × ((s → D) × D) :=
    (Equiv.prodComm _ _).trans (Equiv.prodProdProdComm _ _ _ _)
  let f := fun p : ((s → D) × D) × ((s → D) × D) =>
    (Join.gram (array T s) p.1 p.2)^2
  have m : mass (Join.gram (array T s)) = ∑ p, ∑ x, f (e (p,x)) := by
    rw [← Fintype.sum_prod_type (f:=fun p => f (e p)),e.sum_comp,Fintype.sum_prod_type]
    rfl
  rw [m]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => compare _ hq _ _ _





end Growth.CutSample
end
@[expose] public noncomputable section
namespace Growth.CutSample
open Finset CutSlots SamplingExpansion MixedCost DirectSumList RepeatedInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open LinkRotation LostVariance Join ProperCuts SubsetNoise
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 370000

variable {I D : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Nonempty D] {a v b w r t η : ℝ}

theorem fee {k : ℕ} {x : ℝ} (hp : 0 ≤ v) (p : 0 ≤ b) (q : b ≤ 1)
    (g : 0 ≤ w) (h : w ≤ v*b) (a₀ : 0 ≤ a) (n : 1 ≤ k)
    (hu : 0 ≤ x) (hl : x ≤ 1) (hh : k ≤ 31 → x ≤ a) :
    w^k*x ≤ v^k*(b*a+b^32) := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ g h k) hu).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases j : k ≤ 31
  · have d := pow_le_pow_of_le_one p q n
    rw [pow_one] at d
    exact (mul_le_mul d (hh j) hu p).trans (le_add_of_nonneg_right (by positivity))
  exact ((mul_le_of_le_one_right (by positivity) hl).trans
    (pow_le_pow_of_le_one p q (show 32 ≤ k by omega))).trans (le_add_of_nonneg_left (by positivity))

omit [DecidableEq D] in
theorem all_terms (M : Type) [Fintype M] {T : (Option I → D) → ℝ} {q : D → ℝ}
    (hq : Block q) (n : normSq T = 1)
    (small : ∀ s : Finset I, s.card ≤ 31 → mass (Join.gram (array T s)) ≤ a)
    (av : 0 ≤ a) (hp : 0 ≤ v) (p : 0 ≤ b) (l : b ≤ 1)
    (size : (Fintype.card I:ℝ)*v ≤ 1/2) (pay : 2/(Fintype.card M:ℝ) ≤ v*b) :
    varianceFee M (nonvoid I) (cuts (view T) q) ≤ b*a+b^32 := by
  have h : varianceFee M (nonvoid I) (cuts (view T) q) ≤
      ∑ s ∈ nonvoid I, v^s.card*(b*a+b^32) := by
    refine sum_le_sum fun s hs => ?_
    have g : s ≠ ∅ := (mem_erase.mp hs).1
    refine fee hp p l (by positivity) pay av (card_pos.mpr (nonempty_iff_ne_empty.mpr g))
      ?_ (universal T s hq n) (fun j => (estimate s hq).trans (small s j))
    unfold Nuclear.sq
    positivity
  rw [← sum_mul] at h
  exact h.trans (mul_le_of_le_one_left (by positivity) (series I hp size))


end Growth.CutSample
end
@[expose] public noncomputable section
namespace Growth.CutSample
open Finset CutSlots SamplingExpansion MixedCost DirectSumList RepeatedInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open LinkRotation LostVariance Join ProperCuts SubsetNoise
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 370000

variable {I D : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Nonempty D] {a v b w r t η : ℝ}

theorem sample (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {T : (Option I → D) → ℝ} {q : D → ℝ}
    (hq : Block q) (n : normSq T = 1)
    (small : ∀ s : Finset I, s.card ≤ 31 → mass (Join.gram (array T s)) ≤ a)
    (av : 0 ≤ a) (hp : 0 ≤ v) (p : 0 ≤ b) (l : b ≤ 1)
    (size : (Fintype.card I:ℝ)*v ≤ 1/2) (pay : 2/(Fintype.card M:ℝ) ≤ v*b)
    (hr : 0 < r) (ht : 0 < t)
    (room : (Fintype.card D:ℝ)*(b*a+b^32) ≤ r^2)
    (pad : (1+η^2)^Fintype.card I ≤ t) :
    Good M T q η r t := by
  refine large_sample M (view T) (view T) hq η (vacant I D) (vacant I D)
    (cuts (view T) q) ?_ hr ht ?_ ?_
  · intros; simp [Nuclear.terms]
  · rw [budget,no_fee,zero_add,Real.sqrt_le_iff]
    exact ⟨hr.le,(mul_le_mul_of_nonneg_left
      (all_terms M hq n small av hp p l size pay) (Nat.cast_nonneg _)).trans room⟩
  rwa [view_energy,n,mul_one]


end Growth.CutSample
end
@[expose] public noncomputable section
namespace Growth.CutSample
open Finset CutSlots SamplingExpansion MixedCost DirectSumList RepeatedInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open LinkRotation LostVariance Join ProperCuts SubsetNoise
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 370000

variable {I D : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Nonempty D] {a v b w r t η : ℝ}

open Module Submodule

variable {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (d : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    {S : Finset (Rot E)} {J K : E →L[ℝ] E} {m j L : ℕ} {τ ℓ β B ε δ u Δ h ξ y : ℝ}
    {U : ℕ → Submodule ℝ E} {τ₁ w₁ : ℕ → ℝ}

structure Price (I M D : Type) [Fintype I] [Fintype M] [Fintype D]
    (n : ℕ) (v b r t η : ℝ) : Prop where
  pos : 0 ≤ v
  paid : 0 ≤ b
  limit : b ≤ 1
  size : (Fintype.card I:ℝ)*v ≤ 1/2
  width : 2/(Fintype.card M:ℝ) ≤ v*b
  rp : 0 < r
  tp : 0 < t
  room : (Fintype.card D:ℝ)*(b*(16*(2784^2/(n:ℝ)))+b^32) ≤ r^2
  pad : (1+η^2)^Fintype.card I ≤ t

theorem result (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (g : CutMotion.Window d I S J K m j L τ ℓ β B ε δ u Δ h U τ₁ w₁)
    (p : Price I M D (finrank ℝ E) v b r t η)
    (z : 0 ≤ ξ) (test : SampleExit.Test I M D S m ξ h (9/(finrank ℝ E)) r t η)
    (f : Real.sqrt m*y ≤ 1/64) :
    TensorCoordinates.Bound d c S J K y ε := by
  intro T n l near fix
  by_contra! low
  have flat := (mul_le_mul_of_nonneg_left l (Real.sqrt_nonneg _)).trans f
  obtain ⟨X,x,cap,s,a⟩ := CutMotion.array d c g n low flat near fix
  have good := sample M (SampleExit.full d).1 x a (by positivity)
    p.pos p.paid p.limit p.size p.width p.rp p.tp p.room p.pad
  exact FixedOrder.output test (SampleExit.full d) (by simp) (SampleExit.empty _ z) s x cap
    (SpectralSample.unmasked d good)


end Growth.CutSample
end
@[expose] public noncomputable section
namespace Growth.CutSample
open Finset CutSlots SamplingExpansion MixedCost DirectSumList RepeatedInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open LinkRotation LostVariance Join ProperCuts SubsetNoise
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 370000

variable {I D : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Nonempty D] {a v b w r t η : ℝ}

open Module Submodule

variable {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (d : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    {S : Finset (Rot E)} {J K : E →L[ℝ] E} {m j L : ℕ} {τ ℓ β B ε δ u Δ h ξ y : ℝ}
    {U : ℕ → Submodule ℝ E} {τ₁ w₁ : ℕ → ℝ}

theorem ladder {a : ℕ}
    (jk : ScalarList J K) (cj : ∀ V ∈ S, J*op V = op V*J) (ck : ∀ V ∈ S, K*op V = op V*K)
    (hard : Rigid S (fun V => op V) m τ) (rank : 5*m ≤ finrank ℝ E)
    (big : 80000 ≤ (a:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ a)
    (ep : ∀ i ≤ L, 0 ≤ w₁ i) (small : ∀ i ≤ L, (a:ℝ)^30*w₁ i ≤ τ)
    (next : ∀ i < L, (a:ℝ)^30*w₁ i ≤ w₁ (i+1)) :
    ∃ U, SoftStep.Ladder S m L ((a:ℝ)⁻¹+(a:ℝ)⁻¹) U (fun i => (a:ℝ)^30*w₁ i) w₁ := by
  have p (i : ℕ) (hi : i ≤ L) :
      ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ m ∧
      Fixed S id Q.starProjection ((a:ℝ)^30*w₁ i) ∧
      Captures S id m (w₁ i) ((a:ℝ)⁻¹+(a:ℝ)⁻¹) Q := by
    obtain ⟨Q,q,_,f,c⟩ := Front.field_capture jk cj ck hard rank big dim (ep i hi) (small i hi)
    exact ⟨Q,q,f,c⟩
  choose! V e f g using p
  exact ⟨V,e,f,next,fun i hi => g _ hi,by positivity⟩


end Growth.CutSample
end
@[expose] public noncomputable section
namespace Growth.CutSample
open Finset CutSlots SamplingExpansion MixedCost DirectSumList RepeatedInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open LinkRotation LostVariance Join ProperCuts SubsetNoise
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 370000

variable {I D : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Nonempty D] {a v b w r t η : ℝ}

open Module Submodule

variable {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (d : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    {S : Finset (Rot E)} {J K : E →L[ℝ] E} {m j L : ℕ} {τ ℓ β B ε δ u Δ h ξ y : ℝ}
    {U : ℕ → Submodule ℝ E} {τ₁ w₁ : ℕ → ℝ}

structure Steps (n m j L a k : ℕ)
    (τ ℓ β B ε u Δ h : ℝ) (w : ℕ → ℝ) : Prop where
  dim : 0 < n
  total : 2*(k:ℝ) ≤ Real.sqrt n
  both : 8*(4*(m:ℝ)+k) ≤ n
  lp : 0 < ℓ
  scale : 2*(k:ℝ) ≤ ℓ^2
  pos : 0 ≤ β
  large : 1 < L*(β^2-4*((a:ℝ)⁻¹+(a:ℝ)⁻¹))
  small : β ≤ 1/16
  cost : 2*ℓ*β ≤ 1
  rank : 5*m ≤ n
  big : 80000 ≤ (a:ℝ)
  length : (n:ℝ) ≤ a
  ep : ∀ i ≤ L, 0 ≤ w i
  fits : ∀ i ≤ L, (a:ℝ)^30*w i ≤ τ
  step : ∀ i < L, (a:ℝ)^30*w i ≤ w (i+1)
  peel : ∀ i < L, 8*(n:ℝ)^4*(ε+4*((a:ℝ)^30*w i)+4*((a:ℝ)^30*w (i+1))) ≤ τ
  error : ∀ i < L, 0 ≤ ε+4*((a:ℝ)^30*w i)
  paid : ∀ i < L, B^j*(2*(ε+4*((a:ℝ)^30*w i))) ≤ w (i+1)
  out : ∀ i < L, 2*((1+8*(n:ℝ)^4)*(ε+4*((a:ℝ)^30*w i)+4*((a:ℝ)^30*w (i+1)))) ≤ h
  next : ∀ i < L, w (i+1) ≤ τ
  within : ∀ i < L, w (i+1) ≤ Δ
  err : 3*((a:ℝ)⁻¹+(a:ℝ)⁻¹)+(2/3)^j ≤ 1/(n:ℝ)
  count : 2*(252:ℝ) ≤ Real.sqrt n
  size : 8192*(4*(m:ℝ)+252) ≤ n
  flat : 3/2 ≤ Real.sqrt n*u
  factor : 4*(1+8*(n:ℝ)^4) ≤ B

omit [Nonempty D] in
theorem build {a : ℕ}
    (jk : ScalarList J K) (cj : ∀ V ∈ S, J*op V = op V*J) (ck : ∀ V ∈ S, K*op V = op V*K)
    (hard : Rigid S (fun V => op V) m τ)
    (g : Steps (finrank ℝ E) m j L a (Fintype.card (I × UnitIndex J K)) τ ℓ β B ε u Δ h w₁)
    (res : ∀ s : Finset I, s.card ≤ 31 →
      TensorCoordinates.Bound d (CutMotion.frame s D) S J K u Δ) :
    ∃ V, CutMotion.Window d I S J K m j L τ ℓ β B ε ((a:ℝ)⁻¹+(a:ℝ)⁻¹)
      u Δ h V (fun i => (a:ℝ)^30*w₁ i) w₁ := by
  obtain ⟨V,v⟩ := ladder jk cj ck hard g.rank g.big g.length g.ep g.fits g.step
  have e := g.rank
  exact ⟨V,⟨jk,g.dim,g.total,g.both,g.lp,g.scale⟩,v,g.pos,g.large,g.small,g.cost,hard,
    by omega,cj,ck,g.peel,g.error,g.paid,g.out,g.next,g.within,g.err,g.count,g.size,
    g.flat,g.factor,res⟩


end Growth.CutSample
end
@[expose] public noncomputable section
namespace Growth.CutSample
open Finset CutSlots SamplingExpansion MixedCost DirectSumList RepeatedInput
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open LinkRotation LostVariance Join ProperCuts SubsetNoise
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 370000

variable {I D : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Nonempty D] {a v b w r t η : ℝ}

open Module Submodule

variable {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (d : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    {S : Finset (Rot E)} {J K : E →L[ℝ] E} {m j L : ℕ} {τ ℓ β B ε δ u Δ h ξ y : ℝ}
    {U : ℕ → Submodule ℝ E} {τ₁ w₁ : ℕ → ℝ}

theorem assemble (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] {a : ℕ}
    (jk : ScalarList J K) (cj : ∀ V ∈ S, J*op V = op V*J) (ck : ∀ V ∈ S, K*op V = op V*K)
    (hard : Rigid S (fun V => op V) m τ)
    (g : Steps (finrank ℝ E) m j L a (Fintype.card (I × UnitIndex J K)) τ ℓ β B ε u Δ h w₁)
    (res : ∀ s : Finset I, s.card ≤ 31 →
      TensorCoordinates.Bound d (CutMotion.frame s D) S J K u Δ)
    (p : Price I M D (finrank ℝ E) v b r t η)
    (z : 0 ≤ ξ) (test : SampleExit.Test I M D S m ξ h (9/(finrank ℝ E)) r t η)
    (f : Real.sqrt m*y ≤ 1/64) :
    TensorCoordinates.Bound d c S J K y ε := by
  obtain ⟨_,win⟩ := build d jk cj ck hard g res
  exact result d c M win p z test f


end Growth.CutSample
end
