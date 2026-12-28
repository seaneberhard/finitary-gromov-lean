/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhPairSlots

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Weighted spectral vectors give the covariance and every partial sum exactly. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

def weighted (f : OrthonormalBasis ι ℝ E) (w : ι → ℝ) (i : ι) := √(w i) • f i

def packet (u : Finset ι) (y : ι → E) : E →L[ℝ] E :=
  ∑ i ∈ u, rankOne ℝ (y i) (y i)

omit [FiniteDimensional ℝ E] in
theorem weighted_norm (f : OrthonormalBasis ι ℝ E) (nn : ∀ i, 0 ≤ w₀ i) (i : ι) :
    ‖weighted f w₀ i‖^2 = w₀ i := by
  rw [weighted,norm_smul,f.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (nn i)]

omit [FiniteDimensional ℝ E] in
theorem weighted_at [DecidableEq ι] (f : OrthonormalBasis ι ℝ E)
    (nn : ∀ i, 0 ≤ w₀ i) (u : Finset ι) (i : ι) :
    packet u (weighted f w₀) (f i) = if i ∈ u then w₀ i • f i else 0 := by
  rw [packet,_root_.sum_apply]
  have off (j : ι) (_ : j ∈ u) (ne : j ≠ i) :
      rankOne ℝ (weighted f w₀ j) (weighted f w₀ j) (f i) = 0 := by
    rw [weighted,rankOne_apply,real_inner_smul_left,f.orthonormal.inner_eq_zero ne,
      mul_zero,zero_smul]
  by_cases h : i ∈ u
  · rw [ite_eq_left h,sum_eq_single_of_mem i h off,weighted,rankOne_apply,
      real_inner_smul_left,real_inner_self_eq_norm_sq,f.orthonormal.norm_eq_one,
      one_pow,mul_one,smul_smul,← sq,Real.sq_sqrt (nn i)]
  rw [ite_eq_right h]
  exact sum_eq_zero fun j hj => off j hj (by rintro rfl; contradiction)

end

/-! Second moment of the lower spectral piece and mass of the compressed upper piece. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

omit [FiniteDimensional ℝ E] in
theorem decomp_diag (diag : Diagonal f W w₀) (nn : ∀ i, 0 ≤ w₀ i) :
    Decomposes W univ (weighted f w₀) := by
  classical
  have e : W = packet univ (weighted f w₀) := by
    apply basis_ext f
    intro i
    rw [diag.eval,weighted_at f nn,ite_eq_left (mem_univ _)]
  rw [e]
  intro x y
  rw [packet,_root_.sum_apply,sum_inner]
  exact sum_congr rfl fun i _ => by rw [rankOne_apply,real_inner_smul_left]

theorem packet_low (diag : Diagonal f W w₀) (nn : ∀ i, 0 ≤ w₀ i)
    (lo : ∀ i ∉ u, w₀ i ≤ θ) (tp : 0 ≤ θ) (tr : ∑ i, w₀ i ≤ 1) :
    ‖vec (W-packet u (weighted f w₀))‖^2 ≤ θ := by
  classical
  rw [vec_norm f]
  refine le_trans ?_ (mul_le_of_le_one_right tp tr)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [sub_apply,diag.eval,weighted_at f nn]
  by_cases h : i ∈ u
  · rw [ite_eq_left h,sub_self,norm_zero]
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg tp (nn i)
  rw [ite_eq_right h,sub_zero,norm_smul,f.orthonormal.norm_eq_one,mul_one,
    Real.norm_eq_abs,sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (lo i h) (nn i)

theorem vec_dyad (x : E) : ‖vec (rankOne ℝ x x)‖ = ‖x‖^2 := by
  rw [← mat_pure,vec_mat,norm_tmul,sq]

omit [Fintype ι] in
theorem packet_upper (u : Finset ι) (y : ι → E) :
    ‖vec (packet u y)‖ ≤ ∑ i ∈ u, ‖y i‖^2 := by
  rw [packet,vec_total]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => vec_dyad _)

end

/-! Contraction of spectral packets on both sides. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

omit [Fintype ι] in
theorem packet_image (T : E →L[ℝ] E) (u : Finset ι) (y : ι → E) :
    T * packet u y * adjoint T = packet u (fun i => T (y i)) := by
  rw [packet,packet,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  ext x
  change T (rankOne ℝ (y i) (y i) (adjoint T x)) =
    rankOne ℝ (T (y i)) (T (y i)) x
  rw [rankOne_apply,rankOne_apply,adjoint_inner_right,map_smul]

omit [Fintype ι] in
theorem compress_packet {y : ι → E} (con : ‖T‖ ≤ 1)
    (lo : ‖vec (W-packet u y)‖^2 ≤ θ)
    (mass : ∑ i ∈ u, ‖T (y i)‖^2 ≤ μ) :
    ‖vec (T*W*adjoint T)‖^2 ≤ 2*μ^2 + 2*θ := by
  have k := packet_image T u y
  have h : T*W*adjoint T = packet u (fun i => T (y i)) + T*(W-packet u y)*adjoint T := by
    rw [mul_sub,sub_mul,k]
    abel
  have l := (vec_right_contraction (T*(W-packet u y)) ((adjoint.norm_map T).le.trans con)).trans
    (vec_left_contraction con _)
  rw [h,vec_add]
  refine (norm_pair_sq _ _).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((packet_upper u _).trans mass) _) (by norm_num)) (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) l 2).trans lo) (by norm_num))

end

/-! The spectral cut used for a covariance, retaining the positive lower bound on the selected eigenvalues. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

-- Refine PowerGap.SpectralPeak.cut_top with a lower endpoint, so its range lies in that of W.
omit [FiniteDimensional ℝ E] in
theorem cut_positive (gp : 0 < g) (p : 0 < θ) (pay : 1 ≤ n*θ)
    (nn : ∀ i, 0 ≤ w₀ i) (trace : ∑ i, w₀ i ≤ 1) :
    ∃ u : Finset ι, u.card ≤ n ∧ Separated u w₀ g ∧ (∀ i ∈ u, θ < w₀ i) ∧
      ∀ i ∉ u, w₀ i ≤ θ+(Fintype.card ι:ℝ)*g := by
  classical
  obtain ⟨x,xp,bound,gap⟩ := empty_bin (fun i => w₀ i-θ) gp
  let u : Finset ι := {i | θ+x < w₀ i}
  have low (i) (hi : i ∉ u) : w₀ i ≤ θ+x :=
    le_of_not_gt (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  have high (i) (hi : i ∈ u) : θ+x+g ≤ w₀ i := by
    have e := (mem_filter.mp hi).2
    rcases gap i with h|h <;> linarith
  refine ⟨u,?_,?_,fun i hi => by linarith [high i hi],fun i hi => (low _ hi).trans (by linarith)⟩
  · have c : u.card*θ ≤ n*θ := by
      calc
        _ = ∑ _ ∈ u, θ := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ i ∈ u, w₀ i := sum_le_sum fun i hi => by linarith [high _ hi]
        _ ≤ ∑ i, w₀ i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)
        _ ≤ _ := trace.trans pay
    exact_mod_cast (le_of_mul_le_mul_right c p)
  intro i hi j hj
  exact le_trans (by linarith [high i hi,low j hj] : g ≤ w₀ i-w₀ j) (le_abs_self _)

end

/-! Cut a positive covariance into a low-mass remainder and a small nearly invariant subspace of its range. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

variable {ι : Type} [Fintype ι] {f : OrthonormalBasis ι ℝ E}
  {w₀ : ι → ℝ} {u : Finset ι} {g θ τ : ℝ} {A₀ : I → Rot E}

theorem packet_cut (c : Covariance W) (fixed : Fixed s A₀ W ε)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ σ) :
    ∃ (L : Submodule ℝ E) (u : Finset (Fin (finrank ℝ E))) (y : Fin (finrank ℝ E) → E),
      finrank ℝ L ≤ n ∧ L ≤ W.toLinearMap.range ∧ Fixed s A₀ L.starProjection σ ∧
      Decomposes W univ y ∧ (∑ i, ‖y i‖^2 ≤ 1) ∧ (∀ i ∈ u, y i ∈ L) ∧
      ‖vec (W-packet u y)‖^2 ≤ θ+(finrank ℝ E:ℝ)*g := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,_⟩ := diag_data c d
  obtain ⟨u,sz,sep,hi,lo⟩ := cut_positive gp pos pay nn tr
  rw [Fintype.card_fin] at lo
  refine ⟨axis f u,u,weighted f l,(axis_rank _ _).le.trans sz,?_,?_,decomp_diag d nn,
    ?_,?_,packet_low d nn lo (by positivity) tr⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi'⟩,rfl⟩
    refine ⟨(l i)⁻¹ • f i,?_⟩
    change W _ = f i
    rw [map_smul,d.eval,inv_smul_smul₀ (pos.trans (hi _ hi')).ne']
  · intro i hi'
    have h := d.cut (X:=op (A₀ i)) sep gp (fixed i hi')
    rw [Fintype.card_fin] at h
    exact h.trans fit
  · simp only [weighted_norm f nn]
    exact tr
  intro i h
  exact (axis f u).smul_mem _ (subset_span ⟨(⟨i,h⟩:u),rfl⟩)

end

/-! Orthogonal compression of both slots as a single contraction on the tensor product. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}

def clip (Q : Submodule ℝ E) : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E) :=
  (show (E ⊗[ℝ] E) →ₗ[ℝ] (E ⊗[ℝ] E) from
    { toFun := fun x => vec (squash Q x)
      map_add' := fun _ _ => by rw [map_add,vec_add]
      map_smul' := fun _ _ => by rw [map_smul,vec_smul,RingHom.id_apply] }).toContinuousLinearMap

theorem clip_apply (Q : Submodule ℝ E) (x : E ⊗[ℝ] E) :
    clip Q x = vec (squash Q x) := rfl

theorem clip_norm (Q : Submodule ℝ E) : ‖clip Q‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,clip_apply]
  change ‖vec (Q.starProjection*mat x*Q.starProjection)‖ ≤ _
  exact (vec_right_contraction _ Q.starProjection_norm_le).trans
    ((left_hs Q _).trans_eq (by rw [vec_mat]))

theorem clip_adjoint (Q : Submodule ℝ E) : adjoint (clip Q) = clip Q := by
  apply isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪clip Q x,y⟫ = ⟪x,clip Q y⟫
  rw [clip_apply,clip_apply]
  conv => lhs; rhs; rw [← vec_mat y]
  conv => rhs; lhs; rw [← vec_mat x]
  rw [vec_trace,vec_trace]
  change realTr (adjoint (Q.starProjection*mat x*Q.starProjection)*mat y) =
    realTr (adjoint (mat x)*(Q.starProjection*mat y*Q.starProjection))
  rw [transpose_mul,transpose_mul,proj_adj,mul_assoc,realTr_comm Q.starProjection]
  simp only [mul_assoc]

end

/-! Compression of a supported harmonic covariance. No assumptions about its partial traces are needed. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

variable [Finite I] {g θ : ℝ}

theorem Selected.compress_pair (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (cov : Covariance S)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S ε)
    (harm : ∀ y, PairHarmonic J K (S y))
    (supp : ∀ y, Pᗮ.starProjection * mat (S y) = mat (S y))
    (fee : (finrank ℝ E:ℝ)*ε ≤ (testScale t)^4*rankTime t k η i)
    (pos : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (↑(t^44354700:ℕ):ℝ)*θ)
    (fit : ((finrank ℝ E:ℝ)^2)^2*(g⁻¹*ε) ≤ σ)
    (sp : 0 ≤ σ) (small : 4*σ ≤ testScale t * rankTime t k η i) :
    ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤
      2*(171*((power t 11700000)⁻¹)^2)^2 + 2*(θ+(finrank ℝ E:ℝ)^2*g) := by
  have dim : (finrank ℝ (E ⊗[ℝ] E):ℝ) = (finrank ℝ E:ℝ)^2 := by
    rw [finrank_tensorProduct,Nat.cast_mul,sq]
  obtain ⟨L,q,y,rk,ran,near,dec,size,mem,low⟩ :=
    packet_cut cov fix pos gp pay (σ:=σ) (by rwa [dim])
  have h : ∀ x ∈ L, PairHarmonic J K x := by
    intro x hx
    obtain ⟨w,rfl⟩ := ran hx
    exact harm w
  have m : ∀ x ∈ L, Pᗮ.starProjection * mat x = mat x := by
    intro x hx
    obtain ⟨w,rfl⟩ := ran hx
    exact supp w
  have price : ∑ i ∈ q, ‖y i‖^2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ q) (fun _ _ _ => sq_nonneg _)).trans size
  obtain ⟨left,right⟩ := d.pair_slots z le_rfl stop ext dec size fix fee (subset_univ q)
  rw [dim] at low
  have u₀ := d.pair_mass z stop rk near sp small h m mem price zero_lt_one Cᗮ
    (by rwa [mul_one]) (by rwa [mul_one])
  rw [mul_one] at u₀
  have w := compress_packet (clip_norm Cᗮ) low u₀
  rwa [clip_adjoint] at w

end

/-! The exponential tolerance for the two-slot covariance leaves room for the spectral cut. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t : ℕ} {d a m h θ : ℝ}

def pairScale (t : ℕ) := tower t 100

theorem pair_room (big : 120000000 ≤ t) :
    80000 ≤ pairScale t ∧ power t 71300000 ≤ pairScale t ∧
      (pairScale t)^11 ≤ testScale t := by
  have b : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  refine ⟨tower_big b _ (by decide),?_,tower_raise b (by decide) (by omega)⟩
  have e : t^71300000 ≤ 2^(t^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  unfold power pairScale tower
  exact_mod_cast e.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right tp (by decide : 2 ≤ (100:ℕ))))

theorem pair_budget (big : 80000 ≤ a) (dim : d ≤ a) (hi : a^11 ≤ m)
    (price : 0 < h) (room : h ≤ d) (time : 0 ≤ θ) :
    d*(a*θ) ≤ m^4*θ ∧ (d^2)^2*(((a^5)⁻¹)⁻¹*(a*θ)) ≤ a^10*θ ∧
      4*(a^10*θ) ≤ m*θ ∧ d^2*(a^5)⁻¹ ≤ h⁻¹ := by
  have one : 1 ≤ a := by linarith
  have ap : 0 < a := by linarith
  have low : a ≤ m := (le_self_pow₀ one (by decide : 11 ≠ (0:ℕ))).trans hi
  have p := price.trans_le room
  have am := room.trans dim
  rw [inv_inv]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ time
    exact (mul_le_mul dim low ap.le (by linarith)).trans
      ((mul_le_mul_of_nonneg_right low (by linarith)).trans
        ((sq m).symm.le.trans (pow_le_pow_right₀ (one.trans low) (by decide))))
  · calc
      _ ≤ (a^2)^2*(a^5*(a*θ)) := by gcongr
      _ = _ := by ring
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (by linarith : 4 ≤ a)
      (by positivity : 0 ≤ a^10)).trans ((pow_succ' a 10).symm.le.trans hi)) time
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) price,one_mul]
  calc
    _ ≤ a^2*a := by gcongr
    _ = a^3 := by ring
    _ ≤ a^5 := pow_le_pow_right₀ one (by decide)

end

/-! Comparison of the fourth-moment loss with the spectral threshold. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t : ℕ}

theorem pair_save (big : 120000000 ≤ t) :
    2*(171*((power t 11700000)⁻¹)^2)^2 +
      2*((power t 44354700)⁻¹ + (power t 44354700)⁻¹) ≤ (power t 44354699)⁻¹ := by
  have b : 6000001 ≤ t := by omega
  have tp : 0 < t := by omega
  have low := power_pos b 44354699
  have p := power_pos b 44354700
  have z : (2*(171:ℝ)^2) * power t 44354700 ≤ (power t 11700000)^4 := by
    have fit : (2*(171:ℝ)^2) ≤ t := by exact_mod_cast (by omega : 2*171^2 ≤ t)
    refine (mul_le_mul_of_nonneg_right fit p.le).trans ?_
    unfold power
    rw [← Nat.cast_mul,← Nat.cast_pow,← pow_mul,← pow_succ']
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right tp (by decide))
  have q : 5*power t 44354699 ≤ power t 44354700 := by
    unfold power
    rw [pow_succ' _ 44354699,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 5 ≤ t)) low.le
  have a : 2*(171*((power t 11700000)⁻¹)^2)^2 ≤ (power t 44354700)⁻¹ := by
    rw [mul_pow,← pow_mul,inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ (pow_pos (power_pos b _) _) p,one_mul]
    exact z
  have c : 5*(power t 44354700)⁻¹ ≤ (power t 44354699)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ p low,one_mul]
    exact q
  linarith only [a,c]

end

/-! Uniform two-slot purity from the scalar data. One projection serves every eligible harmonic covariance. -/

section
open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}

variable {Ω : Type} {o q₀ : Finset Ω} {y : Ω → E ⊗[ℝ] E}
    {S : (E ⊗[ℝ] E) →L[ℝ] (E ⊗[ℝ] E)} {ε α : ℝ}

variable [Finite I]

theorem Selected.pair_purity (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (cov : Covariance S)
    (fix : Fixed (relatives u B) (fun U => congrIsometry U U) S
      (pairScale t * rankTime t k η i))
    (harm : ∀ y, PairHarmonic J K (S y))
    (supp : ∀ y, Pᗮ.starProjection * mat (S y) = mat (S y)) :
    ‖vec (clip Cᗮ * S * clip Cᗮ)‖^2 ≤ (power t 44354699)⁻¹ := by
  obtain ⟨big,dim,hi⟩ := pair_room z.big
  have h := z.big
  have b : 6000001 ≤ t := by omega
  have p := power_pos b 44354700
  have ap : 0 < pairScale t := by linarith
  have room := (power_mono b (by decide : 44354700 ≤ (70479000:ℕ))).trans
    (show power t 70479000 ≤ (finrank ℝ E:ℝ) from Nat.cast_le.mpr z.high.le)
  have time := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  obtain ⟨fee,fit,small,le⟩ := pair_budget big
    ((Nat.cast_le.mpr z.dim).trans dim) hi p room time
  have r := d.compress_pair z stop ext cov fix harm supp fee (inv_pos.mpr p)
    (inv_pos.mpr (pow_pos ap 5)) (mul_inv_cancel₀ p.ne').ge fit (by positivity) small
  exact r.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl le)
    (by norm_num : (0:ℝ) ≤ 2))).trans (pair_save z.big))

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
