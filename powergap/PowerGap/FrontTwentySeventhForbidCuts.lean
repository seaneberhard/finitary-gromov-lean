/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhWideRank

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Bound the trace on an arbitrary coordinate plane by the large eigenvalues and the cutoff. -/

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

variable {L : Type} [Fintype L] {f : OrthonormalBasis L ℝ E} {w : L → ℝ}
    {u : Finset L} {θ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem band_quad (d : Diagonal f W w) (p : 0 ≤ θ) (lo : ∀ i ∉ u, w i ≤ θ)
    (x : E) :
    ⟪W x,x⟫ ≤ θ*‖x‖^2 + ∑ i ∈ u, w i * ⟪f i,x⟫^2 := by
  classical
  rw [eval_quad d,norm_quad f,← sum_add_sum_compl u,← sum_add_sum_compl u
    (fun i => θ * ⟪f i,x⟫^2)]
  have h := sum_le_sum (s:=uᶜ) fun i hi => mul_le_mul_of_nonneg_right
    (lo i (mem_compl.mp hi)) (sq_nonneg ⟪f i,x⟫)
  linarith only [h,sum_nonneg (s:=u) (fun i _ => mul_nonneg p (sq_nonneg ⟪f i,x⟫))]

omit [FiniteDimensional ℝ E] in
theorem trace_band (d : Diagonal f W w) (p : 0 ≤ θ) (lo : ∀ i ∉ u, w i ≤ θ)
    (nn : ∀ i, 0 ≤ w i) (g : OrthonormalBasis L ℝ E) (v : Finset L) :
    ∑ j ∈ v, ⟪W (g j),g j⟫ ≤ v.card*θ + ∑ i ∈ u, w i := by
  classical
  refine (sum_le_sum (s:=v) (fun j _ => band_quad d p lo (g j))).trans ?_
  simp only [g.orthonormal.norm_eq_one,one_pow,mul_one,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right (nn i) ?_
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun j => ⟪f i,g j⟫^2)
    (subset_univ v) (fun _ _ _ => sq_nonneg _)
  rw [g.sum_sq_inner_left,f.orthonormal.norm_eq_one,one_pow] at h
  exact h

end

/-! A spectral band carrying positive covariance eigenvalues remains in the supported subspace. -/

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

variable {L : Type} [Fintype L] {f : OrthonormalBasis L ℝ E} {w : L → ℝ}
    {u : Finset L} {θ : ℝ} {Ω : Type} [Fintype Ω] {x : Ω → E}

theorem band_rank (d : Diagonal f (mat (raw x)) w)
    (sub : ∀ j, x j ∈ Pᗮ) (pos : 0 < θ) (hi : ∀ i ∈ u, θ < w i) :
    axis f u ≤ Pᗮ := by
  refine span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have h : mat (raw x) (f i) ∈ Pᗮ := by
    rw [raw_at]
    exact Pᗮ.sum_mem fun j _ => Pᗮ.smul_mem _ (sub j)
  rw [d.eval] at h
  have a := Pᗮ.smul_mem (w i)⁻¹ h
  rwa [inv_smul_smul₀ (pos.trans (hi _ i.prop)).ne'] at a

theorem band_spread {L₀ : ℕ}
    {f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E} {w : Fin (finrank ℝ E) → ℝ}
    {u : Finset (Fin (finrank ℝ E))}
    (d : Diagonal f (mat (raw x)) w) (nn : ∀ i, 0 ≤ w i)
    (mass : 1/2 ≤ ∑ j, ‖x j‖^2)
    (p : 0 ≤ θ) (lo : ∀ i ∉ u, w i ≤ θ)
    (limit : (r:ℝ)*θ ≤ 1/8) (few : u.card ≤ L₀)
    (flat : (L₀:ℝ)*‖mat (raw x)‖ ≤ 1/8) :
    Spread r (mat (raw x)) := by
  intro g v h
  have a := trace_band d p lo nn g v
  have e := (trace_little f u x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (norm_nonneg _)).trans flat)
  simp only [diag_entry d] at e
  have k := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) p).trans limit
  have t := raw_total x g
  rw [← sum_add_sum_compl v] at t
  linarith only [t,mass,a,e,k]

end

/-! Precision needed for a weakly flat tensor on the three previously projected slots. -/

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

def passTime (t k : ℕ) (η : ℝ) (i : ℕ) :=
  testScale t ^ 60 * tightTime t k η i

theorem pass_budget {i : ℕ} (big : 80000 ≤ testScale t)
    (dim : a ≤ testScale t) (p : 0 ≤ a) (q : 0 ≤ tightTime t k η i) :
    a^2 * (((testScale t ^ 4)⁻¹)⁻¹ * passTime t k η i) ≤ wideTime t k η i := by
  have h : 1 ≤ testScale t := by linarith
  rw [inv_inv,passTime,wideTime]
  calc
    _ ≤ testScale t ^ 2 * (testScale t ^ 4 * (testScale t ^ 60 * tightTime t k η i)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p dim _) (by positivity)
    _ = testScale t ^ 66 * tightTime t k η i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by decide)) q

theorem pass_room {d : ℕ} (p : 0 < (d:ℝ)) (room : 4*(8*r) ≤ d)
    (h : a ≤ 3/(d:ℝ)) : (r:ℝ)*a ≤ 1/8 := by
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ p]
  have u : (4:ℝ)*(8*r) ≤ d := by exact_mod_cast room
  linarith only [u,show 0 ≤ (r:ℝ) by positivity]

end

/-! A weak operator bound suffices for spread after either one or two tensor contractions. -/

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

variable {Ω : Type} [Fintype Ω] {x : Ω → E}

theorem Selected.wide_spread (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (supp : ∀ j, x j ∈ Pᗮ) (flat : power t 44355000 * ‖mat (raw x)‖ ≤ 1/8)
    (fix : Fixed (relatives v B) id (mat (raw x)) (passTime t k η i)) :
    Spread (t^70405000) (mat (raw x)) := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 70405000)).trans z.room.2.2.1
  have pos : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  obtain ⟨a,dim,step,_,room⟩ := z.test_room
  have ap : 0 < testScale t := by linarith
  obtain ⟨lo,ge,_,_⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  have time := lo.trans (ge.trans (wide_budget z.big lo).1)
  have budget := pass_budget a dim pos.le time
  have pay := (peak_budget a pos dim step lo).2
  obtain ⟨f,l,e⟩ := exists_diagonal (raw_cov en).symm
  obtain ⟨nn,tr,_⟩ := diag_data (raw_cov en) e
  obtain ⟨o,sz,sep,hi,low⟩ := cut_positive (inv_pos.mpr (pow_pos ap 4))
    (show 0 < 5/(2*(finrank ℝ E:ℝ)) by positivity) (peak_half big) nn tr
  rw [Fintype.card_fin] at low
  have stable : Fixed (relatives v B) id (axis f o).starProjection (wideTime t k η i) := by
    intro U h
    have m := e.cut (X:=op U) sep (inv_pos.mpr (pow_pos ap 4)) (fix U h)
    rw [Fintype.card_fin] at m
    exact m.trans budget
  have rank := d.wide_small z cap stop sub (band_rank e supp (by positivity) hi)
    (by rw [axis_rank];omega) stable
  rw [axis_rank] at rank
  have a₀ := (le_add_of_nonneg_right (sq_nonneg _)).trans pay
  exact band_spread e nn mass (by positivity) low (pass_room pos room a₀) rank flat

end

/-! A basis-independent displacement test for the joint rotation of all the array slots. -/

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

variable {D : Finset (Rot E)}

abbrev rowBasis (Ω D₀ : Type) [Fintype Ω] [Fintype D₀] [DecidableEq Ω] [DecidableEq D₀] :=
  EuclideanSpace.basisFun (Ω → D₀) ℝ

def motion (b₀ : OrthonormalBasis D₀ ℝ E) (x : (Ω → D₀) → E) (U : Rot E) :=
  ‖pack (rowBasis Ω D₀) x - rotateFirst b₀ (rowBasis Ω D₀) U (pack (rowBasis Ω D₀) x)‖

def Steady (D : Finset (Rot E)) (b₀ : OrthonormalBasis D₀ ℝ E) (x : (Ω → D₀) → E)
    (δ : ℝ) := ∀ U ∈ D, 2*motion b₀ x U ≤ δ

omit [FiniteDimensional ℝ E] in
theorem Steady.relax (h : Steady D b₀ x δ) (e : δ ≤ ε) : Steady D b₀ x ε :=
  fun V hv => (h V hv).trans e

theorem Steady.tracks (h : Steady D b₀ x δ) (U : Rot E) (hu : U ∈ D) :
    TracksTest b₀ x U δ := tracked b₀ (rowBasis Ω D₀) x U (h U hu)

theorem Steady.first (h : Steady D b₀ x δ) (en : ∑ j, ‖x j‖^2 ≤ 1) :
    Fixed D id (mat (raw x)) δ := by
  have m : moves D id x δ :=
    ⟨EuclideanSpace ℝ (Ω → D₀),inferInstance,inferInstance,inferInstance,rowBasis Ω D₀,
      fun V hv => ⟨liftRot b₀ (rowBasis Ω D₀) V,h V hv⟩⟩
  exact m.comm en

theorem Steady.pairs (h : Steady D b₀ x δ) (j : Ω) :
    moves D (fun U => congrIsometry U U) (reframe (Sketch.splitAt j D₀) b₀ x) δ :=
  regroup_moves b₀ (rowBasis Ω D₀) D h j

theorem Steady.twin (h : Steady D b₀ x δ) (en : ∑ j, ‖x j‖^2 ≤ 1) (o : Finset Ω) :
    Steady D b₀ (twinRows b₀ o x) (2*δ) := by
  intro U hu
  exact mul_le_mul_of_nonneg_left ((twin_motion b₀ o x (rowBasis Ω D₀)
    (rowBasis (Twin o) D₀) U en).trans (h U hu)) (by norm_num)

end

/-! The displacement tests fit below a single step of the outer clock. -/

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

theorem Selected.time_cost (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    0 ≤ rankTime t k η i ∧
    pairScale t * rankTime t k η i ≤ (testScale t)^4 * rankTime t k η i ∧
    (testScale t)^4 * rankTime t k η i ≤ tightTime t k η i ∧
    tightTime t k η i ≤ passTime t k η i ∧
    passTime t k η i ≤ clockAt t η (k+1) := by
  obtain ⟨n,h,_,_⟩ := rank_adjacent z.big z.room.2.1.le d.step stop
  obtain ⟨l,_,m,r⟩ := wide_budget z.big n
  obtain ⟨a,_,hi,_⟩ := z.test_room
  obtain ⟨p,_,f⟩ := pair_room z.big
  have x : 1 ≤ testScale t := by linarith
  have y : 1 ≤ pairScale t := by linarith
  have id := n.trans (h.trans l)
  refine ⟨n,mul_le_mul_of_nonneg_right ?_ n,?_,le_mul_of_one_le_left id (one_le_pow₀ x),?_⟩
  · exact (le_self_pow₀ y (by decide : 11 ≠ (0:ℕ))).trans
      (f.trans (le_self_pow₀ x (by decide)))
  · exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ x
      (by decide : 4 ≤ (12:ℕ))).trans hi) n).trans l
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ x
    (by decide : 60 ≤ (100:ℕ))) id).trans (m.trans (r.trans
      (rank_range z.big z.room.2.1.le (Nat.succ_le_of_lt d.step)).2))

end

/-! A nearly invariant harmonic tensor forces a large compressed three-slot covariance. -/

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

theorem Selected.steady_triple (d : Selected t k (t^71542700) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (spread : Spread (t^70405000) (mat (raw x))) :
    ∃ o : Finset Ω, o.card = 2 ∧ invPower t 17390000 <
      purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) := by
  obtain ⟨_,a,b,c,f⟩ := d.time_cost z (by omega)
  have g := move.relax (a.trans (b.trans (c.trans f)))
  exact d.force_triple z stop ext al en support harm move.pairs ord spread
    (g.first en) g.tracks

end

/-! The second sign test needs no harmonicity assumption and uses the identity projection. -/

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

omit [FiniteDimensional ℝ E] [DecidableEq Ω] [DecidableEq (Rot E)] [Nonempty D₀] [Fintype Ω] in
theorem full_screen (x : (Ω → D₀) → E) (o : Finset Ω) :
    screened univ o ((⊥ : Submodule ℝ E)ᗮ.starProjection ∘ x) = x := by
  ext i
  simp [screened,walshMask,gate,starProjection_eq_self_iff]

theorem Selected.forbid_cuts (d : Selected t k b s B J K η i u P)
    (z : FieldData t p s B J K η) (cap : b ≤ t^71542700) (stop : k+37 ≤ t)
    (sub : Shrink u v (2^b))
    (en : ∑ j, ‖x j‖^2 = 1)
    (supp : ∀ j, x j ∈ Pᗮ)
    (move : Steady (relatives v B) b₀ x (passTime t k η i))
    (ord : Fintype.card Ω ≤ t^100000)
    (flat : power t 44355000 * ‖mat (raw x)‖ ≤ 1/8)
    (cuts : ∀ o : Finset Ω, o.card = 1 ∨ o.card = 2 →
      purity (splitSet o D₀) x ≤ invPower t 44354699) : False := by
  have stop₀ : k+1 ≤ t := by omega
  have h := d.wide_spread z cap stop₀ sub (by rw [en];norm_num) en.le supp flat (move.first en.le)
  have e := move.relax (d.time_cost z stop₀).2.2.2.2
  have al : Aligned b₀ univ ⊥ := by intro i;simp [gate,starProjection_eq_self_iff]
  have a : Fixed (relatives v B) id (⊥ : Submodule ℝ E).starProjection (clockAt t η (k+1)) := by
    intro U _
    simp only [commError,starProjection_bot,zero_mul,mul_zero,sub_self,norm_zero]
    exact (z.positive _).le
  rcases z.low_orders (d.keep z.room.1 cap sub) (by omega : k+1+36 ≤ t)
    ord (by simp) a al en.le h (e.first en.le) e.tracks with ⟨o,k₀,f⟩|⟨o,k₀,f⟩
  · rw [full_screen] at f
    exact f.not_ge (cuts o (.inl k₀))
  rw [full_screen] at f
  exact f.not_ge ((cuts o (.inr k₀)).trans
    (invPower_mono (by have := z.big;omega) (by decide)))

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
