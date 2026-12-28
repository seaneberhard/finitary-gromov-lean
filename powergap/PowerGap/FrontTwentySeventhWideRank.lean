/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhLowOrders

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Transport of covariance, harmonicity and row support from a tensor to its marginal. -/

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

variable {Ω : Type} [Fintype Ω] {y : Ω → E ⊗[ℝ] E} {J K : E →L[ℝ] E}

theorem raw_transport [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (x : Ω → E) :
    mat (raw (A ∘ x)) = (A.comp (mat (raw x))).comp (adjoint A) := by
  ext z
  change mat (raw (A ∘ x)) z = A (mat (raw x) (adjoint A z))
  simp only [raw_at,Function.comp_apply,map_sum,map_smul,adjoint_inner_right]

theorem raw_clip (Q : Submodule ℝ E) (y : Ω → E ⊗[ℝ] E) :
    raw (clip Q ∘ y) = vec (clip Q * mat (raw y) * clip Q) := by
  conv_lhs => rw [← vec_mat (raw _)]
  rw [raw_transport,clip_adjoint]
  rfl

theorem raw_harmonic (h : ∀ i, PairHarmonic J K (y i)) (z : E ⊗[ℝ] E) :
    PairHarmonic J K (mat (raw y) z) := by
  intro a b c d
  rw [raw_at,inner_sum]
  exact sum_eq_zero fun i _ => by rw [real_inner_smul_right,h i a b c d,mul_zero]

theorem raw_rows (h : ∀ i, Pᗮ.starProjection * mat (y i) = mat (y i)) (z : E ⊗[ℝ] E) :
    Pᗮ.starProjection * mat (mat (raw y) z) = mat (mat (raw y) z) := by
  simp only [raw_at,map_sum,map_smul,mul_sum,mul_smul_comm,h]

end

/-! The Walsh mask on one input and the output is precisely the two-slot projection. -/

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

open CutGram
variable {Ω D₀ : Type} [Fintype Ω] [Fintype D₀] [DecidableEq Ω] [DecidableEq D₀]
    {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {z₀ : Finset D₀}
    {J K : E →L[ℝ] E}

omit [DecidableEq D₀] [Fintype Ω] in
theorem reframe_rows_off (support : ∀ i, x i ∈ Pᗮ) (b₀ : OrthonormalBasis D₀ ℝ E)
    (a : Ω) (y : {i // i ≠ a} → D₀) :
    Pᗮ.starProjection * mat (reframe (Sketch.splitAt a D₀) b₀ x y) =
      mat (reframe (Sketch.splitAt a D₀) b₀ x y) := by
  ext z
  change Pᗮ.starProjection (mat (reframe (Sketch.splitAt a D₀) b₀ x y) z) = _
  rw [← b₀.sum_repr' z]
  simp only [map_sum,map_smul,reframe,pack_at,starProjection_eq_self_iff.mpr (support _)]

omit [Fintype Ω] in
theorem one_mask (al : Aligned b₀ z₀ C) (x : (Ω → D₀) → E) (a : Ω) :
    reframe (Sketch.splitAt a D₀) b₀ (screened z₀ {a} (Cᗮ.starProjection ∘ x)) =
      clip Cᗮ ∘ reframe (Sketch.splitAt a D₀) b₀ x := by
  funext y
  rw [Function.comp_apply,← rebuild b₀ (clip _ _)]
  unfold reframe
  apply congrArg (pack b₀)
  funext i
  have l : (Sketch.splitAt a D₀).symm (i,y) a = i :=
    congrArg Prod.fst ((Sketch.splitAt a D₀).apply_symm_apply (i,y))
  rw [clip_apply,mat_vec]
  change _ = Cᗮ.starProjection (mat (pack b₀ _) (Cᗮ.starProjection (b₀ i)))
  rw [al i,map_smul,pack_at,map_smul,screened,walshMask,prod_singleton,l]
  rfl

theorem one_purity (al : Aligned b₀ z₀ C) (x : (Ω → D₀) → E) (a : Ω) :
    purity (splitSet {a} D₀) (screened z₀ {a} (Cᗮ.starProjection ∘ x)) =
      ‖vec (clip Cᗮ * mat (raw (reframe (Sketch.splitAt a D₀) b₀ x)) * clip Cᗮ)‖^2 := by
  rw [block_purity (split_cooperates {a}),← block_purity (single_cooperates a),
    purity_eq _ b₀,one_mask al,raw_clip]

end

/-! Each one-input term in the sign variance is small on the same enlarged subspace. -/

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

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [Finite I]

omit [Nonempty D₀] in
theorem Selected.one_variance (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : ∀ a, moves (relatives u B) (fun U => congrIsometry U U)
      (reframe (Sketch.splitAt a D₀) b₀ x) (pairScale t * rankTime t k η i))
    (o : Finset Ω) (h : o.card = 1) :
    purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) ≤ invPower t 44354699 := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp h
  have n := (reframe_total (Sketch.splitAt a D₀) b₀ x).le.trans en
  rw [one_purity al]
  exact d.pair_purity z stop ext (raw_cov n) ((move a).comm n)
    (raw_harmonic (harm a)) (raw_rows (reframe_rows_off support b₀ a))

end

/-! A tensor meeting the sign and harmonicity conditions has a large three-slot marginal. -/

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

variable {R : Finset (Rot E)} {ε : ℝ}

variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}

variable [Nonempty D₀] [DecidableEq D₀] {z₀ : Finset D₀} {f : D₀ → WalshBits D₀ → Bool}

open CutGram
variable [DecidableEq Ω]

variable [Finite I]

theorem Selected.force_triple (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : ∀ a, moves (relatives u B) (fun U => congrIsometry U U)
      (reframe (Sketch.splitAt a D₀) b₀ x) (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (spread : Spread (t^70405000) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η (k+1)))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η (k+1))) :
    ∃ o : Finset Ω, o.card = 2 ∧ invPower t 17390000 <
      purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) := by
  have hi := (rank_range (k:=k) z.big z.room.2.1.le (Nat.succ_le_of_lt d.step)).2
  have fix : Fixed (relatives u B) id C.starProjection (clockAt t η (k+1)) :=
    fun _ h => (ext.fixed _ h).trans hi
  refine (z.low_orders (d.keep z.room.1 le_rfl d.same) (by omega : k+1+36 ≤ t) ord
    ext.rank fix al en spread first test).resolve_left ?_
  rintro ⟨o,h,lt⟩
  exact lt.not_ge (d.one_variance z (by omega) ext al en support harm move o h)

end

/-! Keep the actual tolerance of the enlarged projection for a second, weaker spectral test. -/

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

def tightTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  9*(rankStep t ^ 30*(rankStep t * rankTime t k η i))

theorem WindowAt.reduce (d : WindowAt s B J K r b N θ i u P) (hi : δ ≤ θ (i+1)) :
    WindowAt s B J K r b N (fun j => if j = i+1 then δ else θ j) i u P := by
  refine ⟨d.step,d.sub,d.rank,d.field,?_,?_⟩
  · simp only [show i ≠ i+1 by omega, ite_false]
    exact d.fixed
  intro v sub C rk fld fix
  simp only [ite_true] at fix
  exact d.next v sub C rk fld (fun _ h => (fix _ h).trans hi)

theorem Selected.tight (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t) :
    ∃ C, RetainedX t k i u B J K η P C ∧
      Fixed (relatives u B) id C.starProjection (tightTime t k η i) ∧
      finrank ℝ C ≤ finrank ℝ P + t^44355000 := by
  obtain ⟨tp,ep,room,dim⟩ := z.room
  obtain ⟨a,l,h,r⟩ := rank_adjacent z.big ep.le d.step stop
  have big := (rank_width z.big).1
  have x : ((2^(t^100000):ℕ):ℝ) = rankStep t := by
    rw [rankStep,tower,Nat.cast_pow,Nat.cast_ofNat]
  have w := d.reduce (show tightTime t k η i ≤ rankTime t k η (i+1) from h)
  have y := w.capture d.same z.units z.left z.right (z.rigid _ (d.keep tp cap d.same)) room
    (m:=2^(t^100000)) (by rw [x]; exact big) (by rw [x]; exact dim)
    (a.trans l) (by simpa using l) (by rw [x,ite_eq_left rfl]; exact le_rfl)
    (by rw [ite_eq_left rfl]; exact h.trans r)
  rw [x,ite_eq_left rfl] at y
  obtain ⟨C,c⟩ := y
  refine ⟨C,⟨c.le,c.rank,c.added,c.field,fun _ g => (c.fixed _ g).trans h,c.cap⟩,c.fixed,?_⟩
  exact (finrank_add_inf_finrank_orthogonal c.le).symm.le.trans
    (Nat.add_le_add_left (extra_count tp c.added) _)

end

/-! The remaining precision allows a second capture with a smaller accuracy parameter. -/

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

def wideTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  testScale t ^ 100 * tightTime t k η i

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem wide_budget (big : 120000000 ≤ t) (h : 0 ≤ rankTime t k η i) :
    rankStep t * rankTime t k η i ≤ tightTime t k η i ∧
    tightTime t k η i ≤ wideTime t k η i ∧
    wideTime t k η i ≤ 9*(testScale t ^ 30 * wideTime t k η i) ∧
    9*(testScale t ^ 30 * wideTime t k η i) ≤ rankTime t k η (i+1) := by
  have m := (rank_width big).1
  have b : 6000001 ≤ t := by omega
  have a : 80000 ≤ testScale t := tower_big b _ (by decide)
  have mp : 1 ≤ rankStep t := by linarith
  have ap : 1 ≤ testScale t := by linarith
  have p : 0 ≤ tightTime t k η i := by unfold tightTime; positivity
  have q : 0 ≤ wideTime t k η i := by unfold wideTime; positivity
  refine ⟨?_,le_mul_of_one_le_left p (one_le_pow₀ ap),?_,?_⟩
  · unfold tightTime
    linarith only [show 0 ≤ rankStep t * rankTime t k η i by positivity,
      le_mul_of_one_le_left (show 0 ≤ rankStep t * rankTime t k η i by positivity)
        (one_le_pow₀ mp (n:=30))]
  · linarith only [q,le_mul_of_one_le_left q (one_le_pow₀ ap (n:=30))]
  have f : 81 * testScale t ^ 130 ≤ rankStep t :=
    (mul_le_mul_of_nonneg_right (by linarith : 81 ≤ testScale t) (by positivity)).trans
      ((pow_succ' _ _).symm.le.trans (tower_raise b (by decide) (by omega)))
  have eq : rankTime t k η (i+1) = rankStep t ^ 32 * rankTime t k η i := by
    unfold rankTime
    rw [pow_succ _ i]
    ring
  rw [eq,wideTime,tightTime]
  linarith only [mul_le_mul_of_nonneg_right f
    (show 0 ≤ rankStep t ^ 31 * rankTime t k η i by positivity)]

end

/-! A bound on the extra rank for tests made after applying all three projections. -/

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

theorem Selected.wide_small (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (orth : T ≤ Pᗮ) (half : 2*finrank ℝ T ≤ finrank ℝ E)
    (fix : Fixed (relatives v B) id T.starProjection (wideTime t k η i)) :
    finrank ℝ T ≤ t^44355000 := by
  obtain ⟨tp,ep,room,_⟩ := z.room
  obtain ⟨a,l,_,r⟩ := rank_adjacent z.big ep.le d.step stop
  obtain ⟨big,dim,_⟩ := z.test_room
  obtain ⟨h,j,o,e⟩ := wide_budget z.big a
  have x : ((2^(t^1000):ℕ):ℝ) = testScale t := by
    rw [testScale,tower,Nat.cast_pow,Nat.cast_ofNat]
  have low := l.trans (h.trans j)
  have hard := z.rigid _ (d.keep tp cap sub)
  obtain ⟨C,c⟩ := d.capture sub z.units z.left z.right hard room
    (m:=2^(t^1000)) (by rw [x]; exact big) (by rw [x]; exact dim)
    (a.trans low) low (by rw [x]; exact e) r
  rw [x] at c
  have rank := small_fixed hard (o.trans (e.trans r)) half fix
  have num := inv_small big (by decide : 1 ≤ (1:ℕ))
  rw [pow_one] at num
  exact extra_count tp (c.residual_rank (by positivity) (by linarith only [num]) orth rank fix)

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
