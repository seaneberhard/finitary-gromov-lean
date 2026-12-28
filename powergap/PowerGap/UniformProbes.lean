/- Growth project. Moments at the variable indices. Apache-2.0. -/
module
public import PowerGap.UniformSlots

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

/- The per-coordinate charge stays at base t. Only the error for the entire
tensor sees the number of slots. -/
namespace Moving.Sample
open Sketch
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4000000000
variable {t j d m N e r : ℕ}

theorem width (_tp : 0 < t) (wide : e ≤ t) (dim : d ≤ t^e) :
    (d:ℝ) ≤ tower t 2 := by
  have h : d ≤ 2^(t^2) := by
    refine dim.trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_)
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left t wide)
  unfold tower
  exact_mod_cast h

theorem tensor (tp : 0 < t) (wide : e ≤ t) (dim : d ≤ t^e) (ord : j ≤ t^r) :
    (d:ℝ)^j ≤ tower t (r+2) := by
  refine (pow_le_pow_left₀ (by positivity) (width tp wide dim) j).trans ?_
  refine (pow_le_pow_right₀ (tower_one _ _) ord).trans ?_
  unfold tower
  rw [← pow_mul,← pow_add,Nat.add_comm 2 r]

theorem labels (M D : Type) [Fintype M] [Fintype D] [Nonempty D]
    (dim : Fintype.card D ≤ N) (bound : Fintype.card M ≤ N) :
    Fintype.card (M × (WalshBits D → Bool)) ≤ N * (2*N) := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul bound ((bits_small D).trans (Nat.mul_le_mul_left _ dim))

theorem charge (big : 6000001 ≤ t) (x : (N:ℝ) ≤ tower t 6) (size : m ≤ N * (2*N))
    (dim : d ≤ N) :
    (m:ℝ)*(d*(2*(tower t 9)⁻¹)) ≤ (tower t 6)⁻¹ := by
  rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have y := (Nat.cast_le.mpr dim).trans x
  have l : 2 ≤ tower t 6 := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big 6 (by decide))
  have u : (m:ℝ) ≤ (↑(N : ℕ):ℝ) * (2*↑(N : ℕ)) := by exact_mod_cast size
  refine le_trans ?_ (tower_raise big (by decide : 6 < 9) (by omega : 6 ≤ t))
  have v := u.trans (mul_le_mul x (mul_le_mul l x (by positivity) (tower_pos _ _).le)
    (by positivity) (tower_pos _ _).le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul v y
    (by positivity) (by positivity)) l (by norm_num) (by positivity)) (tower_pos _ _).le).trans ?_
  exact le_of_eq (by ring)

theorem fit (big : 6000001 ≤ t) (ord : (j:ℝ) ≤ tower t 4) :
    (j:ℝ)*(tower t 6)⁻¹ ≤ 1/2 := by
  rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num),one_mul]
  refine (mul_le_mul (ord)
    (le_trans (by norm_num : (2:ℝ) ≤ 80000) (tower_big big 4 (by decide)))
    (by norm_num) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise big (by decide) (by omega)

theorem total (big : 6000001 ≤ t) (ord : (j:ℝ) ≤ tower t 4)
    {x : ℝ} (test : x ≤ (tower t 6)⁻¹) :
    5*x+16*j*(tower t 6)⁻¹ ≤ (tower t 4)⁻¹ := by
  let w := tower t 4
  have k := ord
  have h : 80000 ≤ w := tower_big big 4 (by decide)
  refine (add_le_add (mul_le_mul_of_nonneg_left test (by norm_num : (0:ℝ) ≤ 5)) le_rfl).trans ?_
  rw [← add_mul,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have v : 5+16*(j:ℝ) ≤ w^2 := by
    change (j:ℝ) ≤ w at k
    nlinarith only [k,h,sq_nonneg (w-20)]
  refine (mul_le_mul_of_nonneg_right v (tower_pos _ _).le).trans ?_
  change w^2*w ≤ _
  rw [← pow_succ]
  exact tower_raise big (by decide : 4 < 6) (by omega)

end Moving.Sample

namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Rescale the padded probe estimate, preserving the cost of a linear record. -/

section
open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

variable {t d : ℕ}

theorem probe_large (big : 120000000 ≤ t) : 6000001 ≤ t := by omega

theorem probe_fee (big : 120000000 ≤ t) (fee : n ≤ t^(220000*Θ.v-1000*Θ.u)) (d : ℕ) :
    (t^9+3)*(n*d) ≤ d*t^(220000*Θ.v-4*Θ.u-1) := by
  have h : 3 ≤ t^9 := (by omega : 3 ≤ t).trans (Nat.le_self_pow (by decide) _)
  have c : t^9+3 ≤ t^10 := by
    rw [pow_succ' t 9]
    exact (Nat.add_le_add_left h _).trans ((two_mul _).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega)))
  rw [mul_comm n,mul_left_comm _ d]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul c fee).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by have := Θ.shape;omega)

theorem probe_margin (big : 120000000 ≤ t) :
    14*(tower t (220000*Θ.v-1360*Θ.u))⁻¹ ≤ (tower t (99000*Θ.v+4))⁻¹ ∧
    (tower t (99000*Θ.v+4))⁻¹ ≤ (tower t 9)⁻¹ := by
  have z := Θ.shape
  have b := probe_large big
  refine ⟨?_,inv_anti₀ (tower_pos _ _) (tower_mono b (by omega))⟩
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  refine (mul_le_mul_of_nonneg_right ((by norm_num : (14:ℝ) ≤ 80000).trans
    (tower_big b (99000*Θ.v+4) (by omega))) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise b (by omega) (by omega)

end

/-! Account for both occurrences of each word in a test of a conjugated difference. -/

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

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probes_short (large : tower t (220000*Θ.v-1360*Θ.u) ≤ (p:ℝ))
    (small : δ ≤ ((p:ℝ)^24)⁻¹) :
    (↑(p^4:ℕ):ℝ)*δ ≤ (tower t (220000*Θ.v-1360*Θ.u))⁻¹ := by
  have a := (tower_one _ _).trans large
  have b := (tower_pos _ _).trans_le large
  rw [Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left small (by positivity)).trans ?_
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ (p:ℝ)^4)).trans
    ((pow_succ _ _).symm.le.trans (pow_le_pow_right₀ a (by decide)))

variable [DecidableEq Ω]

theorem Turning.tracks (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (large : tower t (220000*Θ.v-1360*Θ.u) ≤ (p:ℝ)) (small : δ ≤ ((p:ℝ)^24)⁻¹)
    (test : ∀ U ∈ D, TracksTest b₀ x U δ) (w : Z ∈ D^q) (l : X ∈ R) (r : Y ∈ R) :
    TracksTest b₀ x ((X*Z)⁻¹*(Y*Z)) ((tower t (99000*Θ.v+4))⁻¹) := by
  have v := test_power test w
  have s := probes_short large small
  have a := (test_power test (h.inWords l)).product v
  have b := (test_power test (h.inWords r)).product v
  intro u hu
  refine (a.inverse.product b u hu).trans (mul_le_mul_of_nonneg_right
    (le_trans ?_ (probe_margin big).1) (by positivity))
  linarith only [s,h.budget,tower_pos t (220000*Θ.v-1360*Θ.u),inv_pos.mpr (tower_pos t (220000*Θ.v-1360*Θ.u))]

end

/-! Pay only for the untagged probes on good coordinates. -/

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

theorem Turning.probe_cell (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (fix : Fixed D id P.starProjection δ)
    (b₀ : OrthonormalBasis D₀ ℝ E) (tag : GoodTag z₀ f)
    (bad : ∀ x ∉ z₀, b₀ x ∈ P) (u₀ : Ω → Table M₀ D₀)
    (w : Z ∈ D^q) {r : Finset ↥R} (ne : r.Nonempty) :
    ∃ s, Shrink r s (2^((t^9+3)*(Fintype.card (Ω × M₀)*finrank ℝ E))) ∧
      ∀ a ∈ s, ∀ c ∈ s, ∀ i j,
        ‖((a.val*Z)⁻¹*(c.val*Z)) (probe b₀ (tagged f (u₀ i)) j)-
          probe b₀ (tagged f (u₀ i)) j‖ ≤ 2*(tower t 9)⁻¹ := by
  let T := Ω × M₀
  let e := Fintype.equivFin T
  let v : T → E := fun p => goodProbe b₀ z₀ (u₀ p.1) p.2
  have vn (p : T) : ‖v p‖ ≤ 1 := good_probe_norm _ _ _ _
  obtain ⟨s,sub,_,keep,rec⟩ := fix_tuple ne Subtype.val (fun x => Z (v (e.symm x)))
    (fun x => (Z.norm_map _).le.trans (vn _)) (t^9) (-1)
  refine ⟨s,labels_keep ne sub keep,fun a ha c hc i j => ?_⟩
  have m (p : T) : ‖((a.val*Z)⁻¹*(c.val*Z)) (v p)-v p‖ ≤ (tower t 9)⁻¹ := by
    have d := rec c hc a ha (e p)
    rw [e.symm_apply_apply] at d
    rw [← (a.val*Z).norm_map,map_sub]
    change ‖(a.val*Z) ((a.val*Z).symm ((c.val*Z) (v p)))-(a.val*Z) (v p)‖ ≤ _
    rwa [LinearIsometryEquiv.apply_symm_apply]
  refine tagged_probe_change b₀ _ tag (inv_nonneg.mpr (tower_pos _ _).le)
    j.1 j.2 (m (i,j.1)) (fun x hx => ?_)
  have l := h.rotated rk fix w a.property c.property _ (bad _ (mem_compl.mp hx))
  rw [b₀.orthonormal.norm_eq_one,mul_one] at l
  exact l.trans ((probe_margin big).1.trans (probe_margin big).2)

end

/-! From fixed padded probes to a common output covariance. -/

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

variable [Nonempty M₀] [DecidableEq M₀] [DecidableEq Ω]

omit [DecidableEq (Rot E)] in
theorem probe_output (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : finrank ℝ E ≤ t^indexDim)
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v)) (sz : Fintype.card M₀ ≤ t^(220000*Θ.v-1000*Θ.u))
    (tr : TracksTest b₀ x X ((tower t (99000*Θ.v+4))⁻¹))
    (fix : ∀ i j, ‖X (probe b₀ (tagged f (u₀ i)) j)-
          probe b₀ (tagged f (u₀ i)) j‖ ≤ 2*(tower t 9)⁻¹)
    (energy : padEnergy (taggedRows f u₀) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool))) :
    ‖op X * mat (sampled (taggedRows f u₀) x)-mat (sampled (taggedRows f u₀) x)‖ ≤
      (tower t 4)⁻¹ := by
  have tp : 0 < t := by omega
  have b := probe_large big
  have z := Θ.shape
  have d : Fintype.card D₀ ≤ t^indexDim :=
    (Module.finrank_eq_card_basis b₀.toBasis).ge.trans dim
  have m := sz.trans (Nat.pow_le_pow_right tp (by omega : (220000*Θ.v-1000*Θ.u) ≤ indexDim))
  have hj := ord.trans (Nat.pow_le_pow_right tp (by omega : (99000*Θ.v) ≤ indexDim))
  have hj' := (Sample.width tp (Nat.le_of_succ_le wide) hj).trans (tower_mono b (by decide : 2 ≤ 4))
  have L := (Sample.width tp (Nat.le_of_succ_le wide) (le_refl (t^indexDim))).trans
    (tower_mono b (by decide : 2 ≤ 6))
  have all := Sample.labels _ _ d m
  have ds : Fintype.card D₀ ≤ (t^indexDim) * (2*t^indexDim) :=
    d.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have e := padded_motion (u:=taggedRows f u₀) b₀ (inv_nonneg.mpr (tower_pos _ _).le)
    tr fix (Sample.charge b L ds d) (Sample.charge b L all d)
    (inv_nonneg.mpr (tower_pos _ _).le) (Sample.fit b hj') energy
  exact e.trans (Sample.total b hj' (pad_test b (by omega : 6 ≤ (99000*Θ.v)+2)
    (by omega : (99000*Θ.v)+2 < (99000*Θ.v+4)) le_rfl (by positivity)
    (Sample.tensor tp (Nat.le_of_succ_le wide) d ord)))

end

/-! The image of any well-conditioned restriction provides a common recovery projection. -/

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

def Visible (t : ℕ) (W : E →L[ℝ] E) : Prop :=
  ∃ G : Submodule ℝ E, finrank ℝ Gᗮ*t^2 ≤ finrank ℝ E ∧
    ∀ x ∈ G, ‖x‖ ≤ tower t 3 * ‖W x‖

omit [DecidableEq (Rot E)] in
theorem Visible.image (v : Visible t W) :
    ∃ P : Submodule ℝ E, finrank ℝ P*t^2 ≤ finrank ℝ E ∧
      ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ tower t 3 * ‖x‖ := by
  obtain ⟨G,n,g⟩ := v
  let L := G.map W.toLinearMap
  let f : G →ₗ[ℝ] L := LinearMap.codRestrict L (W.toLinearMap.comp G.subtype)
    (fun x => ⟨x,x.property,rfl⟩)
  have inj : Function.Injective f := by
    intro x y e
    have a : W (x:E) = W (y:E) := congrArg Subtype.val e
    have b := g ((x:E)-(y:E)) (G.sub_mem x.property y.property)
    rw [map_sub,a,sub_self,norm_zero,mul_zero] at b
    exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp b))
  have r : finrank ℝ G ≤ finrank ℝ L := LinearMap.finrank_le_finrank_of_injective inj
  refine ⟨Lᗮ,(Nat.mul_le_mul_right _ ?_).trans n,?_⟩
  · have := L.finrank_add_finrank_orthogonal
    have := G.finrank_add_finrank_orthogonal
    omega
  rw [orthogonal_orthogonal]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨y,rfl,g _ hy⟩

omit [DecidableEq (Rot E)] in
theorem image_record (h : ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ ε*‖x‖)
    (a : ‖M*W‖ ≤ δ) (p : 0 ≤ δ) (e : δ*ε ≤ σ) (s : 0 ≤ σ) :
    ‖M*Pᗮ.starProjection‖ ≤ σ := by
  refine opNorm_le_bound _ s (fun x => ?_)
  obtain ⟨y,g,b⟩ := h _ (proj_mem Pᗮ x)
  change ‖M (Pᗮ.starProjection x)‖ ≤ _
  rw [← g]
  exact ((M*W).le_opNorm y).trans ((mul_le_mul a b (norm_nonneg _) p).trans
    (by rw [← mul_assoc]; exact mul_le_mul e (Pᗮ.norm_starProjection_apply_le x) (norm_nonneg _) s))

end

/-! Recover the letter difference on the rotated image of a sample. -/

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

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_resolution (big : 120000000 ≤ t) :
    (tower t 4)⁻¹*tower t 3 ≤ ((t:ℝ)^2)⁻¹ := by
  have h := probe_large big
  have tp : 0 < t := by omega
  have l : (t:ℝ)^2 ≤ tower t 3 := by
    rw [← Nat.cast_pow]
    apply strong_dim h _ _ (by decide)
    exact Nat.pow_le_pow_right tp (by decide)
  rw [mul_comm,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left l (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))

variable {Z : Rot E}

omit [DecidableEq (Rot E)] in
theorem probe_factor (big : 120000000 ≤ t)
    (pre : ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ tower t 3 * ‖x‖)
    (near : ‖(op (X*Z)-op (Y*Z))*W‖ ≤ (tower t 4)⁻¹) :
    ‖(op X-op Y)-(op X-op Y)*tilted P Z‖ ≤ ((t:ℝ)^2)⁻¹ := by
  have h := image_record pre near (inv_nonneg.mpr (tower_pos _ _).le)
    (probe_resolution big) (by positivity)
  rw [← op_right Z,sub_mul,mul_assoc _ (tilted P Z),tilted,mul_assoc _ (op Z⁻¹),← map_mul,
    inv_mul_cancel,map_one,mul_one,← mul_assoc]
  rw [map_mul,map_mul,← sub_mul,show Pᗮ.starProjection = 1-P.starProjection from
    P.starProjection_orthogonal,mul_sub,mul_one] at h
  exact h

end

/-! A single successful inexpensive sample is incompatible with the separated words. -/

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

variable [Nonempty M₀] [DecidableEq M₀] [DecidableEq Ω]

theorem Turning.no_sample (h : Turning t p q D R C δ) (big : 120000000 ≤ t)
    (wide : indexDim+1 ≤ t) (dim : finrank ℝ E ≤ t^indexDim) (large : tower t (220000*Θ.v-1360*Θ.u) ≤ (p:ℝ))
    (small : δ ≤ ((p:ℝ)^24)⁻¹)
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v)) (sz : Fintype.card M₀ ≤ t^(220000*Θ.v-1000*Θ.u))
    (fee : Fintype.card Ω * Fintype.card M₀ ≤ t^(220000*Θ.v-1000*Θ.u))
    (rk : 2*finrank ℝ P ≤ finrank ℝ E) (fix : Fixed D id P.starProjection δ)
    (b₀ : OrthonormalBasis D₀ ℝ E) (tag : GoodTag z₀ f)
    (bad : ∀ x ∉ z₀, b₀ x ∈ P) (test : ∀ U ∈ D, TracksTest b₀ x U δ)
    (energy : padEnergy (taggedRows f u₀) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool))) :
    ¬ Visible t (mat (sampled (taggedRows f u₀) x)) := by
  intro v
  obtain ⟨H,r,pre⟩ := v.image
  have m : (t:ℝ) ≤ p :=
    (strong_dim (t:=t) (by omega) (Nat.le_self_pow (by decide : 3000001 ≠ (0:ℕ)) t) (220000*Θ.v-1360*Θ.u) (by have := Θ.shape;omega)).trans large
  rw [← Fintype.card_prod] at fee
  refine h.no_records big wide dim m r (probe_fee big fee _) ?_
  intro W w r₀ _ ne
  obtain ⟨s,k,rec⟩ := h.probe_cell big rk fix b₀ tag bad u₀ w ne
  refine ⟨s,k,fun a ha c hc => probe_factor big pre ?_⟩
  have tr := h.tracks big large small test w c.property a.property
  have near := probe_output big wide dim ord sz tr (rec _ hc _ ha) energy
  rw [← op_left (c.val*W)⁻¹,← mul_assoc,mul_sub,← map_mul,← map_mul,
    inv_mul_cancel,map_one,sub_mul,one_mul]
  exact near

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A lower trace outside small spaces forces a lower spectral edge by rigidity. -/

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

def Spread (r : ℕ) (W : E →L[ℝ] E) : Prop :=
  ∀ f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E, ∀ u : Finset (Fin (finrank ℝ E)),
    u.card ≤ r → 1/8 ≤ ∑ i ∈ uᶜ, ⟪W (f i),f i⟫

variable {g θ τ : ℝ}

theorem Spread.lower (h : Spread r W) (c : Covariance W)
    (hard : Rigid s (fun i => op (B i)) r τ)
    (fix : Fixed s B W ε) (p : 0 < θ) (gp : 0 < g) (pay : 1 ≤ (n:ℝ)*θ)
    (small : (finrank ℝ E:ℝ)*(θ+(finrank ℝ E:ℝ)*g) < 1/8)
    (fit : (finrank ℝ E:ℝ)^2*(g⁻¹*ε) ≤ τ) :
    ∃ P : Submodule ℝ E, finrank ℝ Pᗮ < r ∧ ∀ x ∈ P, θ*‖x‖^2 ≤ ⟪W x,x⟫ := by
  obtain ⟨f,l,d⟩ := exists_diagonal c.symm
  obtain ⟨nn,tr,_⟩ := diag_data c d
  obtain ⟨u,_,sep,hi,lo⟩ := cut_positive gp p pay nn tr
  refine ⟨axis f u,?_,fun _ hx => high_quad d (fun i hi' => (hi i hi').le) hx⟩
  have stable : Fixed s B (axis f u).starProjection τ := by
    intro i hi'
    have j := d.cut (X:=op (B i)) sep gp (fix i hi')
    rw [Fintype.card_fin] at j
    exact j.trans fit
  rcases hard (axis f u) stable with a|b
  · rw [axis_rank] at a
    rw [Fintype.card_fin] at lo
    have z := h f u a.le
    simp only [diag_entry d] at z
    have e := z.trans (sum_le_sum (fun i hi' => lo i (mem_compl.mp hi')))
    rw [sum_const,nsmul_eq_mul] at e
    have k := card_le_univ uᶜ
    rw [Fintype.card_fin] at k
    exact False.elim (small.not_ge (e.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr k) (by positivity))))
  exact b

end

/-! The projection gap uses a single reserved interval of the clock. -/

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

theorem FieldData.spectral_room (z : FieldData t p s B J K η) (stop : k+1 ≤ t) :
    (finrank ℝ E:ℝ)^2 * ((1/(32*(finrank ℝ E:ℝ)^2))⁻¹*clockAt t η k) ≤
      η*tower t (220000*Θ.v-1340*Θ.u) := by
  obtain ⟨a,b,_⟩ := z.test_room
  have j := z.big
  have h : 32*(finrank ℝ E:ℝ)^4 ≤ tower t (220000*Θ.v-1360*Θ.u) := by
    have m : 32 ≤ testScale t := by linarith
    refine (mul_le_mul m (pow_le_pow_left₀ (by positivity) b 4)
      (by positivity) (by linarith)).trans ?_
    rw [← pow_succ']
    exact tower_raise (by omega) (by have := Θ.shape;omega) (by omega)
  have q := (z.later stop).2.1
  rw [clock_add,pow_one] at q
  refine le_trans ?_ q
  rw [one_div,inv_inv]
  linarith only [mul_le_mul_of_nonneg_left h (z.positive k).le]

theorem FieldData.spread_lower (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) (stop : k+1 ≤ t)
    (c : Covariance W) (h : Spread (t^(indexDim-360*Θ.u)) W)
    (fix : Fixed (relatives u B) id W (clockAt t η k)) :
    ∃ H : Submodule ℝ E, finrank ℝ Hᗮ < t^(indexDim-360*Θ.u) ∧
      ∀ x ∈ H, 1/(32*(finrank ℝ E:ℝ))*‖x‖^2 ≤ ⟪W x,x⟫ := by
  have p : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  refine h.lower (n:=32*finrank ℝ E) c (z.rigid _ keep) fix (by positivity)
    (by positivity) ?_ ?_ (z.spectral_room stop)
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_one_div_cancel (by positivity : (32:ℝ)*finrank ℝ E ≠ 0)).ge
  field_simp
  linarith

end

/-! Three exceptional spaces still leave room for the rotated probes. -/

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

variable {d m h : ℕ}

theorem sample_fit (big : 120000000 ≤ t) (high : t^(indexDim-160*Θ.u) < d)
    (a : n ≤ t^(indexDim-360*Θ.u)) (b : m ≤ t^(indexDim-360*Θ.u)) (c : h*t^488 ≤ d) :
    (n+m+h)*t^2 ≤ d := by
  have p : 0 < t := by omega
  have l : t^(indexDim-360*Θ.u)*t^3 ≤ d := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right p (by have := Θ.shape;omega)).trans high.le
  have u := (Nat.mul_le_mul_right _ a).trans l
  have v := (Nat.mul_le_mul_right _ b).trans l
  have w := (Nat.mul_le_mul_left h (Nat.pow_le_pow_right p (by decide : 3 ≤ (488:ℕ)))).trans c
  rw [pow_succ t 2,← mul_assoc] at u v w
  have u' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans u
  have v' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans v
  have w' := (Nat.mul_le_mul_left _ (show 3 ≤ t by omega)).trans w
  rw [add_mul,add_mul]
  omega

omit Θ in
theorem probe_headroom (big : 120000000 ≤ t) (wide : indexDim+1 ≤ t) (dim : d ≤ t^indexDim) :
    64*(d:ℝ) ≤ tower t 3 := by
  rw [← Nat.cast_ofNat (n:=64) (R:=ℝ),← Nat.cast_mul]
  have h := (Nat.mul_le_mul (show 64 ≤ t by omega) dim).trans (pow_succ' _ _).symm.le
  exact (Sample.width (by omega) wide h).trans (tower_mono (by omega) (by decide))

end

/-! On the intersection of three large subspaces the sample has a quantitative lower bound. -/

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

variable {x : E}

omit [FiniteDimensional ℝ E] in
theorem lower_displacement {d : ℝ} (p : 0 < d)
    (lo : 1/(32*d)*‖x‖^2 ≤ ⟪W x,x⟫)
    (err : ⟪O x,x⟫ = d*(⟪W x,x⟫-⟪M x,x⟫))
    (h : ‖O x‖ ≤ 1/100000*‖x‖) :
    ‖x‖ ≤ 64*d*‖M x‖ := by
  by_cases nz : x = 0
  · simp [nz]
  have f := (real_inner_le_norm (O x) x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have g := mul_le_mul_of_nonneg_left (real_inner_le_norm (M x) x) p.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at lo
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr nz)
  linarith only [lo,f,g,err,sq_nonneg ‖x‖]

theorem sample_lower {d : ℝ} (p : 0 < d)
    (lo : 1/(32*d)*‖x‖^2 ≤ ⟪W x,x⟫)
    (hx : x ∈ Q) (hc : x ∈ Cᗮ)
    (h : ‖O*Cᗮ.starProjection‖ ≤ 1/100000)
    (e : O = d • (Q.starProjection*(W-M)*Q.starProjection)) :
    ‖x‖ ≤ 64*d*‖M x‖ := by
  have l := ((O*Cᗮ.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr hc] at l
  refine lower_displacement p lo ?_ l
  rw [e,smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,starProjection_eq_self_iff.mpr hx,
    real_inner_smul_left,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hx,
    sub_apply,inner_sub_left]

end

/-! Control the codimension of the space on which a sample is visible. -/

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

variable {O : E →L[ℝ] E}

theorem FieldData.visible (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) (stop : k+1 ≤ t)
    (c : Covariance W) (h : Spread (t^(indexDim-360*Θ.u)) W)
    (fix : Fixed (relatives u B) id W (clockAt t η k))
    (rk : finrank ℝ P ≤ t^(indexDim-360*Θ.u))
    (sym : O.toLinearMap.IsSymmetric)
    (sm : ‖vec O‖^2 * power t 516 ≤ (finrank ℝ E:ℝ))
    (eq : O = (finrank ℝ E:ℝ) • (Pᗮ.starProjection*(W-M)*Pᗮ.starProjection)) :
    Visible t M := by
  have b := z.big
  have p : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  obtain ⟨H,dim,lo⟩ := z.spread_lower keep stop c h fix
  obtain ⟨C,a,g⟩ := discarded (by omega : 6000001 ≤ t) sym sm
  let F := Hᗮ ⊔ P ⊔ C
  refine ⟨Fᗮ,?_,fun x hx => ?_⟩
  · rw [orthogonal_orthogonal]
    have m := (add_rank_bound (Hᗮ ⊔ P) C).trans
      (Nat.add_le_add_right (add_rank_bound Hᗮ P) _)
    exact (Nat.mul_le_mul_right _ m).trans (sample_fit b z.high dim.le rk a)
  have le : Hᗮ ≤ F := le_sup_left.trans le_sup_left
  have hl := orthogonal_le le hx
  rw [orthogonal_orthogonal] at hl
  have hp := orthogonal_le (show P ≤ F from le_sup_right.trans le_sup_left) hx
  have hc := orthogonal_le (show C ≤ F from le_sup_right) hx
  exact (sample_lower p (lo _ hl) hp hc g eq).trans
    (mul_le_mul_of_nonneg_right (probe_headroom b z.wide z.dim) (norm_nonneg _))

end

/-! Only the error after compressing the output slot is charged to the sample. -/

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

variable [DecidableEq Ω]

omit [DecidableEq (Rot E)] in
theorem sample_error (P : Submodule ℝ E) (u₀ : Ω → Table M₀ D₀)
    (x : (Ω → D₀) → E) (dp : 0 < (finrank ℝ E:ℝ)) (tp : 6000001 ≤ t)
    (small : ‖sampled u₀ (Pᗮ.starProjection ∘ x) - raw (Pᗮ.starProjection ∘ x)‖^2 ≤
      ((finrank ℝ E:ℝ)*power t 516)⁻¹) :
    ∃ O : E →L[ℝ] E, O.toLinearMap.IsSymmetric ∧
      ‖vec O‖^2 * power t 516 ≤ (finrank ℝ E:ℝ) ∧
      O = (finrank ℝ E:ℝ) • (Pᗮ.starProjection*(mat (raw x)-mat (sampled u₀ x))*Pᗮ.starProjection) := by
  let y := Pᗮ.starProjection ∘ x
  refine ⟨(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y),?_,?_,?_⟩
  · intro z w
    have a : ⟪mat (raw y) z,w⟫ = ⟪z,mat (raw y) w⟫ := raw_symm _ z w
    have b : ⟪mat (sampled u₀ y) z,w⟫ = ⟪z,mat (sampled u₀ y) w⟫ := sample_symm _ _ z w
    change ⟪(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y) z,w⟫ =
      ⟪z,(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y) w⟫
    rw [real_inner_smul_left,real_inner_smul_right,map_sub,sub_apply,sub_apply,
      inner_sub_left,inner_sub_right,a,b]
  · rw [vec_smul,vec_mat,norm_smul,Real.norm_of_nonneg dp.le,norm_sub_rev,mul_pow]
    have h := power_pos tp 516
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small (sq_nonneg _)) h.le).trans ?_
    exact le_of_eq (by field_simp)
  dsimp only [y]
  rw [← neg_sub, map_neg,projected_sample,map_sub,← neg_sub (mat (sampled u₀ x))
    (mat (raw x)),mul_neg,neg_mul]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A single table controls the compressed variance and the padded energy. -/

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

variable [Nonempty M₀] [DecidableEq M₀] [DecidableEq Ω]

def signLoss (a : ℝ) (z : Finset D₀) (y : (Ω → D₀) → E) : ℝ :=
  ∑ s ∈ (univ : Finset Ω).powerset.erase ∅, (2/a)^s.card *
    purity (splitSet s D₀) (screened z s y)

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] [Nonempty D₀] in
theorem sign_list {a : ℝ} {y : (Ω → D₀) → E} (tag : GoodTag z₀ f)
    (en : ∑ i, ‖x i‖^2 ≤ 1) (p : 0 < a)
    (fee : 4*Fintype.card Ω ≤ Fintype.card M₀)
    (low : signLoss (Fintype.card M₀) z₀ y ≤ a/2) :
    ∃ u : Ω → Table M₀ D₀,
      ‖sampled (taggedRows f u) y - raw y‖^2 ≤ a ∧
      padEnergy (taggedRows f u) x ≤ 4*Fintype.card (Ω → M₀ × (WalshBits D₀ → Bool)) := by
  have size : 4*Fintype.card Ω ≤ Fintype.card (M₀ × (WalshBits D₀ → Bool)) := by
    rw [Fintype.card_prod]
    exact fee.trans (Nat.le_mul_of_pos_right _ (Fintype.card_pos))
  have fit : (Fintype.card Ω:ℝ)*(2 / Fintype.card (M₀ × (WalshBits D₀ → Bool))) ≤ 1/2 := by
    have e : (↑(4*Fintype.card Ω:ℕ):ℝ) ≤ Fintype.card (M₀ × (WalshBits D₀ → Bool)) :=
      Nat.cast_le.mpr size
    push_cast at e
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [e]
  have w := (screened_variance M₀ tag y).trans low
  have b := walsh_pad_bound M₀ tag en fit
  obtain ⟨u,r,s⟩ := joint_budget _ _ (half_pos p) (by positivity)
    (fun _ => sq_nonneg _) (fun u => padEnergy_nonneg (taggedRows f u) x) w b
  exact ⟨u,r.trans_eq (mul_div_cancel₀ _ (by norm_num)),s.trans_eq (by ring)⟩

end

/-! The first marginal has the original mass. Set the joint variance target. -/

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

variable {Ω : Type} [Fintype Ω]

theorem raw_total (v : Ω → E) {D : Type} [Fintype D] (f : OrthonormalBasis D ℝ E) :
    ∑ i, ⟪mat (raw v) (f i),f i⟫ = ∑ j, ‖v j‖^2 := by
  simp only [raw_energy]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e := (norm_quad f (v j) 1).symm
  simp only [one_mul] at e
  exact (sum_congr rfl fun i _ => congrArg (fun z : ℝ => z^2)
    (real_inner_comm (f i) (v j))).trans e

theorem raw_cov {v : Ω → E} (en : ∑ j, ‖v j‖^2 ≤ 1) : Covariance (mat (raw v)) := by
  refine ⟨raw_symm _,fun x => ?_,fun f => (raw_total v f).le.trans en⟩
  rw [raw_energy]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem variance_budget (big : 120000000 ≤ t) (dp : 0 < a) (loss : a*b ≤ (power t 517)⁻¹) :
    b ≤ (a*power t 516)⁻¹/2 := by
  have h : 6000001 ≤ t := by omega
  have cp := power_pos h 516
  have m : 2*power t 516 ≤ power t 517 := by
    rw [power,power,pow_succ' t 516,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ t)) (by positivity)
  have u := loss.trans (inv_anti₀ (by positivity) m)
  rw [← one_div,le_div_iff₀ (by positivity)] at u
  rw [le_div_iff₀ (by norm_num),← one_div,le_div_iff₀ (by positivity)]
  linarith only [u]

end

/-! A necessary variance cost for every admissible tensor, charging one vector per probe. -/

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

theorem FieldData.sign_criterion (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) (stop : k+36 ≤ t)
    (ord : Fintype.card Ω ≤ t^(99000*Θ.v))
    (np : 0 < n) (sz : n ≤ t^(220000*Θ.v-1000*Θ.u)) (fee : Fintype.card Ω*n ≤ t^(220000*Θ.v-1000*Θ.u))
    (pad : 4*Fintype.card Ω ≤ n)
    (rk : finrank ℝ P ≤ t^(indexDim-360*Θ.u))
    (fix : Fixed (relatives u B) id P.starProjection (clockAt t η k))
    (al : Aligned b₀ z₀ P)
    (en : ∑ i, ‖x i‖^2 ≤ 1)
    (spread : Spread (t^(indexDim-360*Θ.u)) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η k))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η k)) :
    (power t 517)⁻¹ < (finrank ℝ E:ℝ)*signLoss n z₀ (Pᗮ.starProjection ∘ x) := by
  by_contra! h
  have g := z.big
  have tp : 6000001 ≤ t := by omega
  have dp : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt z.high
  have : NeZero n := ⟨np.ne'⟩
  obtain ⟨f,tag⟩ := some_tag z₀
  have m := variance_budget z.big dp h
  have r := inv_pos.mpr (mul_pos dp (power_pos tp 516))
  obtain ⟨u₀,a,e⟩ := sign_list (M₀:=Fin n) (y:=Pᗮ.starProjection ∘ x) tag en r
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  obtain ⟨O,sym,sm,eq⟩ := sample_error P (taggedRows f u₀) x dp tp a
  have v := z.visible keep (by omega : k+1 ≤ t) (raw_cov en) spread first rk sym sm eq
  obtain ⟨q,T,C,d⟩ := z.turning keep stop
  have rank : 2*finrank ℝ P ≤ finrank ℝ E := by
    have := z.room.2.2.1
    omega
  exact d.no_sample z.big z.wide z.dim z.large (z.later (by omega : k ≤ t)).2.2.1 ord
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) rank fix b₀ tag al.right test e v

end

/-! Flatness bounds the trace on any small collection of basis vectors. -/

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

variable {Ω : Type} [Fintype Ω] {x y : Ω → E}
  {f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E} {u : Finset (Fin (finrank ℝ E))}

theorem trace_little (f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (u : Finset (Fin (finrank ℝ E))) (x : Ω → E) :
    ∑ i ∈ u, ⟪mat (raw x) (f i),f i⟫ ≤ (u.card:ℝ)*‖mat (raw x)‖ := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  have r := (real_inner_le_norm (mat (raw x) (f i)) (f i)).trans
    (mul_le_mul_of_nonneg_right ((mat (raw x)).le_opNorm (f i)) (norm_nonneg _))
  simpa only [f.orthonormal.norm_eq_one,mul_one] using r

theorem flat_spread (mass : 1/2 ≤ ∑ i, ‖x i‖^2)
    (flat : (r:ℝ)*‖mat (raw x)‖ ≤ 1/4) : Spread r (mat (raw x)) := by
  intro f u h
  have a := (trace_little f u x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _)).trans flat)
  have b := raw_total x f
  rw [← sum_add_sum_compl u] at b
  linarith only [a,b,mass]

theorem trace_shift (f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (u : Finset (Fin (finrank ℝ E))) (x y : Ω → E) :
    ∑ i ∈ u, ⟪mat (raw x) (f i),f i⟫ ≤
      2*(∑ i ∈ u, ⟪mat (raw y) (f i),f i⟫)+2*∑ j, ‖x j-y j‖^2 := by
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun i =>
    ⟪mat (raw (fun j => x j-y j)) (f i),f i⟫) (subset_univ u)
      (fun i _ _ => by rw [raw_energy]; exact sum_nonneg fun _ _ => sq_nonneg _)
  rw [raw_total] at a
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [raw_energy,raw_energy,raw_energy,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [inner_sub_left]
  nlinarith only [sq_nonneg (⟪x j,f i⟫ - 2*⟪y j,f i⟫)]

end

/-! Only the original tensor needs a flat marginal. The correction is paid in Hilbert norm. -/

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

variable {Ω : Type} [Fintype Ω] {x y : Ω → E}
  {f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E} {u : Finset (Fin (finrank ℝ E))}

theorem nearby_spread (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (flat : (r:ℝ)*‖mat (raw x)‖ ≤ 1/8)
    (err : ∑ j, ‖x j-y j‖^2 ≤ 1/16) :
    Spread r (mat (raw y)) := by
  intro f u h
  have a := (trace_little f u x).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (norm_nonneg _)).trans flat)
  have b := raw_total x f
  rw [← sum_add_sum_compl u] at b
  linarith only [a,b,mass,err,trace_shift f uᶜ x y]

theorem flat_room {d : ℕ} (big : 120000000 ≤ t) (high : t^(indexDim-160*Θ.u) < d)
    (p : 0 ≤ a) (flat : (d:ℝ)*a ≤ 100) : (↑(t^(indexDim-360*Θ.u):ℕ):ℝ)*a ≤ 1/8 := by
  have h : 800*t^(indexDim-360*Θ.u) ≤ d :=
    (Nat.mul_le_mul_right _ (by omega : 800 ≤ t)).trans ((pow_succ' t _).symm.le.trans
      ((Nat.pow_le_pow_right (by omega) (by have := Θ.shape;omega)).trans high.le))
  have l : (800:ℝ)*(↑(t^(indexDim-360*Θ.u):ℕ):ℝ) ≤ d := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right l p,flat]

theorem shift_flat (big : 120000000 ≤ t) (high : t^(indexDim-160*Θ.u) < finrank ℝ E)
    (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (flat : (finrank ℝ E:ℝ)*‖mat (raw x)‖ ≤ 100)
    (err : ∑ j, ‖x j-y j‖^2 ≤ 1/16) :
    Spread (t^(indexDim-360*Θ.u)) (mat (raw y)) :=
  nearby_spread mass (flat_room big high (norm_nonneg _) flat) err

end

/-! Separate the first two levels of the variance and sum the geometric remainder. -/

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

def levelCost (a b z : ℝ) (k : ℕ) :=
  if k = 0 then 0 else if k = 1 then a*b else if k = 2 then a^2*z else a^k

theorem level_nonneg (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ μ) (k : ℕ) :
    0 ≤ levelCost a b μ k := by
  unfold levelCost
  split_ifs <;> positivity

theorem level_series (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ μ) (s : (n:ℝ)*a ≤ 1/2) :
    ∑ k ∈ range (n+1), n.choose k • levelCost a b μ k ≤
      (n:ℝ)*a*b+((n:ℝ)*a)^2*μ+2*((n:ℝ)*a)^3 := by
  have e (k : ℕ) (_ : k ∈ range n) :
      n.choose (k+1+1+1) • levelCost a b μ (k+1+1+1) ≤
        ((n:ℝ)*a)^3*((n:ℝ)*a)^k := by
    rw [nsmul_eq_mul,show levelCost a b μ (k+1+1+1) = a^(k+1+1+1) by
      unfold levelCost; rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)],
      ← pow_add,show 3+k = k+1+1+1 by omega,mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
  have w := sum_le_sum e
  rw [← mul_sum] at w
  have l := w.trans (mul_le_mul_of_nonneg_left (partial_bound _ (by positivity) s)
    (by positivity))
  have c : n.choose 2 • levelCost a b μ 2 ≤ ((n:ℝ)*a)^2*μ := by
    rw [nsmul_eq_mul,show levelCost a b μ 2 = a^2*μ by simp [levelCost],mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (sq_nonneg _)) r
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n+1 ≤ n+1+1+1))
    (fun k _ _ => by rw [nsmul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (level_nonneg p q r k))).trans ?_
  rw [sum_range_succ',sum_range_succ',sum_range_succ',
    show levelCost a b μ 0 = 0 by simp [levelCost],smul_zero,add_zero,
    show levelCost a b μ (0+1) = a*b by simp [levelCost],
    show n.choose (0+1) = n by simp]
  simp only [nsmul_eq_mul,Nat.reduceAdd] at l c ⊢
  linarith only [l,c]

end

/-! The variance on a compressed tensor only needs pair and triple estimates. -/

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

variable [DecidableEq D₀] [DecidableEq Ω] {z₀ : Finset D₀} {α β a : ℝ}

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] [DecidableEq Ω] [Fintype Ω] [Fintype D₀] in
theorem screen_norm (z₀ : Finset D₀) (s : Finset Ω) (x : (Ω → D₀) → E) (i : Ω → D₀) :
    ‖screened z₀ s x i‖ ≤ ‖x i‖ := by
  rw [screened,norm_smul,walshMask,norm_prod]
  refine mul_le_of_le_one_left (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
  intro j _
  unfold gate
  split <;> simp

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem sign_sum (en : ∑ i, ‖x i‖^2 ≤ 1)
    (ap : 0 ≤ a) (lo : 0 ≤ α) (hi : 0 ≤ β) (fit : (Fintype.card Ω:ℝ)*(2/a) ≤ 1/2)
    (pair : ∀ s : Finset Ω, s.card = 1 → purity (splitSet s D₀) (screened z₀ s x) ≤ α)
    (triple : ∀ s : Finset Ω, s.card = 2 → purity (splitSet s D₀) (screened z₀ s x) ≤ β) :
    signLoss a z₀ x ≤
        (Fintype.card Ω:ℝ)*(2/a)*α + ((Fintype.card Ω:ℝ)*(2/a))^2*β +
         2*((Fintype.card Ω:ℝ)*(2/a))^3 := by
  let f := levelCost (2/a) α β
  have b (s : Finset Ω) (h : s ∈ univ.powerset.erase ∅) :
      (2/a)^s.card * purity (splitSet s D₀) (screened z₀ s x) ≤ f s.card := by
    have u : s.card ≠ 0 := fun hu => (mem_erase.mp h).1 (card_eq_zero.mp hu)
    unfold f levelCost
    rw [ite_eq_right u]
    split
    next e => rw [e,pow_one]; exact mul_le_mul_of_nonneg_left (pair s e) (by positivity)
    split
    next e => rw [e]; exact mul_le_mul_of_nonneg_left (triple s e) (by positivity)
    refine mul_le_of_le_one_right (by positivity) ((purity_le _ _).trans ?_)
    have w := (sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (screen_norm z₀ s x i) 2)).trans en
    exact pow_le_one₀ (sum_nonneg fun i _ => sq_nonneg _) w
  refine (sum_le_sum b).trans ?_
  rw [sum_erase_eq_sub (by simp),card_empty,show f 0 = 0 by simp [f,levelCost],sub_zero,
    sum_powerset_apply_card f,card_univ]
  exact level_series (by positivity) lo hi fit

end

/-! Range for the probe count, and the three contributions to variance at low order. -/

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

variable {d : ℕ}

theorem few_probes (big : 120000000 ≤ t) (ord : j ≤ t^(100*Θ.u)) :
    4*j ≤ t^(220000*Θ.v-2000*Θ.u) ∧ j*t^(220000*Θ.v-2000*Θ.u) ≤ t^(220000*Θ.v-1000*Θ.u) ∧
    (j:ℝ)*(2/power t (220000*Θ.v-2000*Θ.u)) ≤ invPower t (220000*Θ.v-3800*Θ.u) := by
  have tp : 0 < t := by omega
  refine ⟨?_,?_,?_⟩
  · refine (Nat.mul_le_mul (by omega : 4 ≤ t) ord).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right tp (by have := Θ.shape;omega)
  · refine (Nat.mul_le_mul_right _ ord).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right tp (by have := Θ.shape;omega)
  · rw [div_eq_mul_inv,← mul_assoc,mul_comm (j:ℝ)]
    have o : (j:ℝ) ≤ power t (100*Θ.u) := Nat.cast_le.mpr ord
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left o (by norm_num : (0:ℝ) ≤ 2))
      (invPower_pos (by omega) (220000*Θ.v-2000*Θ.u)).le).trans
      (power_inv_gain (by omega) (by have := Θ.shape;omega) (by norm_num))

theorem few_budget (big : 120000000 ≤ t) (dim : d ≤ t^indexDim)
    (pos : 0 ≤ a) (sm : a ≤ invPower t (220000*Θ.v-3800*Θ.u)) :
    (d:ℝ)*(a*invPower t (indexDim-220000*Θ.v+3992*Θ.u-1)+a^2*invPower t (indexDim-440000*Θ.v+8000*Θ.u)+2*a^3) ≤ invPower t 517 := by
  have h : 6000001 ≤ t := by omega
  have e : (d:ℝ) ≤ power t indexDim := Nat.cast_le.mpr dim
  have u : (d:ℝ)*(a*invPower t (indexDim-220000*Θ.v+3992*Θ.u-1)) ≤ invPower t 518 := by
    refine (mul_le_mul e (mul_le_mul_of_nonneg_right sm (invPower_pos h _).le)
      (mul_nonneg pos (invPower_pos h _).le) (power_pos h _).le).trans ?_
    rw [invPower_mul]
    exact power_inv_bound h (by have := Θ.shape;omega)
  have v : (d:ℝ)*(a^2*invPower t (indexDim-440000*Θ.v+8000*Θ.u)) ≤ invPower t 518 := by
    refine (mul_le_mul e (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos sm 2)
      (invPower_pos h _).le) (mul_nonneg (sq_nonneg _) (invPower_pos h _).le)
      (power_pos h _).le).trans ?_
    rw [invPower_pow,invPower_mul]
    exact power_inv_bound h (by have := Θ.shape;omega)
  have w : (d:ℝ)*a^3 ≤ invPower t 518 := by
    refine (mul_le_mul e (pow_le_pow_left₀ pos sm 3) (by positivity)
      (power_pos h _).le).trans ?_
    rw [invPower_pow]
    exact power_inv_bound h (by have := Θ.shape;omega)
  linarith only [u,v,w,invPower_gain h (by decide : 517 < 518) (by norm_num : (4:ℝ) ≤ 6000001)]

end

/-! Low-order variance must be visible on a pair or on a triple. -/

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

theorem FieldData.low_orders (z : FieldData t p s B J K η)
    (keep : Shrink s u (2^(t^(indexDim-360*Θ.u+220000*Θ.v-6*Θ.u)))) (stop : k+36 ≤ t)
    (ord : Fintype.card Ω ≤ t^(100*Θ.u))
    (rk : finrank ℝ P ≤ t^(indexDim-360*Θ.u))
    (fix : Fixed (relatives u B) id P.starProjection (clockAt t η k))
    (al : Aligned b₀ z₀ P)
    (en : ∑ i, ‖x i‖^2 ≤ 1)
    (spread : Spread (t^(indexDim-360*Θ.u)) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η k))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η k)) :
    (∃ o : Finset Ω, o.card = 1 ∧ invPower t (indexDim-220000*Θ.v+3992*Θ.u-1) <
      purity (splitSet o D₀) (screened z₀ o (Pᗮ.starProjection ∘ x))) ∨
    (∃ o : Finset Ω, o.card = 2 ∧ invPower t (indexDim-440000*Θ.v+8000*Θ.u) <
      purity (splitSet o D₀) (screened z₀ o (Pᗮ.starProjection ∘ x))) := by
  by_contra! h
  have g := z.big
  have tp : 6000001 ≤ t := by omega
  have hp : 0 < t := by omega
  obtain ⟨pad,fee,e⟩ := few_probes z.big ord
  have hi := z.sign_criterion keep stop (ord.trans (Nat.pow_le_pow_right hp (by have := Θ.shape;omega)))
    (pow_pos hp _) (Nat.pow_le_pow_right hp (by have := Θ.shape;omega)) fee pad rk fix al en spread first test
  have fit := e.trans ((invPower_tiny tp (by have := Θ.shape;omega : 1 ≤ (220000*Θ.v-3800*Θ.u))).trans
    (by norm_num : (1:ℝ)/6000001 ≤ 1/2))
  have py := power_pos tp (220000*Θ.v-2000*Θ.u)
  have en' : ∑ i, ‖(Pᗮ.starProjection ∘ x) i‖^2 ≤ 1 :=
    (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (Pᗮ.norm_starProjection_apply_le (x i)) 2).trans en
  have u := sign_sum en' py.le (invPower_pos tp (indexDim-220000*Θ.v+3992*Θ.u-1)).le (invPower_pos tp (indexDim-440000*Θ.v+8000*Θ.u)).le
    fit h.1 h.2
  exact hi.not_ge ((mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans
    (few_budget g z.dim (by positivity) e))

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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
theorem Selected.one_variance (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : ∀ a, moves (relatives u B) (fun U => congrIsometry U U)
      (reframe (Sketch.splitAt a D₀) b₀ x) (pairScale t * rankTime t k η i))
    (o : Finset Ω) (h : o.card = 1) :
    purity (splitSet o D₀) (screened z₀ o (Cᗮ.starProjection ∘ x)) ≤ invPower t (indexDim-220000*Θ.v+3992*Θ.u-1) := by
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

theorem Selected.force_triple (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : ∀ a, moves (relatives u B) (fun U => congrIsometry U U)
      (reframe (Sketch.splitAt a D₀) b₀ x) (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^(100*Θ.u))
    (spread : Spread (t^(indexDim-360*Θ.u)) (mat (raw x)))
    (first : Fixed (relatives u B) id (mat (raw x)) (clockAt t η (k+1)))
    (test : ∀ U ∈ relatives u B, TracksTest b₀ x U (clockAt t η (k+1))) :
    ∃ o : Finset Ω, o.card = 2 ∧ invPower t (indexDim-440000*Θ.v+8000*Θ.u) <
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
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t) :
    ∃ C, RetainedX t k i u B J K η P C ∧
      Fixed (relatives u B) id C.starProjection (tightTime t k η i) ∧
      finrank ℝ C ≤ finrank ℝ P + t^(indexDim-220000*Θ.v+4000*Θ.u) := by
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
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (orth : T ≤ Pᗮ) (half : 2*finrank ℝ T ≤ finrank ℝ E)
    (fix : Fixed (relatives v B) id T.starProjection (wideTime t k η i)) :
    finrank ℝ T ≤ t^(indexDim-220000*Θ.v+4000*Θ.u) := by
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

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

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
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+1 ≤ t)
    (sub : Shrink u v (2^b)) (mass : 1/2 ≤ ∑ j, ‖x j‖^2) (en : ∑ j, ‖x j‖^2 ≤ 1)
    (supp : ∀ j, x j ∈ Pᗮ) (flat : power t (indexDim-220000*Θ.v+4000*Θ.u) * ‖mat (raw x)‖ ≤ 1/8)
    (fix : Fixed (relatives v B) id (mat (raw x)) (passTime t k η i)) :
    Spread (t^(indexDim-360*Θ.u)) (mat (raw x)) := by
  have big : 5 ≤ finrank ℝ E :=
    (Nat.le_mul_of_pos_right _ (pow_pos z.room.1 (indexDim-360*Θ.u))).trans z.room.2.2.1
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
  obtain ⟨p,_,f⟩ := pair_room z.big z.wide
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

theorem Selected.steady_triple (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+37 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (al : Aligned b₀ z₀ C)
    (en : ∑ j, ‖x j‖^2 ≤ 1)
    (support : ∀ j, x j ∈ Pᗮ)
    (harm : ∀ a y, PairHarmonic J K (reframe (Sketch.splitAt a D₀) b₀ x y))
    (move : Steady (relatives u B) b₀ x (pairScale t * rankTime t k η i))
    (ord : Fintype.card Ω ≤ t^(100*Θ.u))
    (spread : Spread (t^(indexDim-360*Θ.u)) (mat (raw x))) :
    ∃ o : Finset Ω, o.card = 2 ∧ invPower t (indexDim-440000*Θ.v+8000*Θ.u) <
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
    (z : FieldData t p s B J K η) (cap : b ≤ t^(indexDim+3992*Θ.u)) (stop : k+37 ≤ t)
    (sub : Shrink u v (2^b))
    (en : ∑ j, ‖x j‖^2 = 1)
    (supp : ∀ j, x j ∈ Pᗮ)
    (move : Steady (relatives v B) b₀ x (passTime t k η i))
    (ord : Fintype.card Ω ≤ t^(100*Θ.u))
    (flat : power t (indexDim-220000*Θ.v+4000*Θ.u) * ‖mat (raw x)‖ ≤ 1/8)
    (cuts : ∀ o : Finset Ω, o.card = 1 ∨ o.card = 2 →
      purity (splitSet o D₀) x ≤ invPower t (indexDim-220000*Θ.v+3992*Θ.u-1)) : False := by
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
    (invPower_mono (by have := z.big;omega) (by have := Θ.shape;omega)))

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A Hilbert--Schmidt bound for the energy of arbitrary mixtures with unit weight. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

theorem raw_gram (x : A₀ → E) :
    ‖raw x‖^2 = ∑ i, ∑ j, ⟪x j,x i⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,raw_inner]
  exact sum_congr rfl fun _ _ => raw_energy _ _

theorem raw_unit {x : A₀ → E} (en : ∑ i, ‖x i‖^2 ≤ 1) :
    ‖raw x‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow]
  exact (raw_sq x).trans ((mul_le_of_le_one_right (norm_nonneg _) en).trans (raw_small x en))

theorem weighted_energy {x : A₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ → E}
    (ex : ∑ i, ‖x i‖^2 ≤ 1) (ec : ∑ j, ∑ i, c j i ^ 2 ≤ 1)
    (form : ∀ j, y j = ∑ i, c j i • x i) :
    (∑ j, ‖y j‖^2)^2 ≤ ‖raw y‖ := by
  have eq : ∑ j, ‖y j‖^2 = ∑ p : B₀ × A₀, c p.1 p.2 * ⟪x p.2,y p.1⟫ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [form j]
    simp only [sum_inner,real_inner_smul_left]
  rw [eq]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun p : B₀ × A₀ => c p.1 p.2)
    (fun p => ⟪x p.2,y p.1⟫)).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine (mul_le_of_le_one_left (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) ec).trans ?_
  simp_rw [← raw_energy,← raw_inner]
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (raw_unit ex))

end

/-! Tracing out one coordinate costs at most its dimension in squared Hilbert--Schmidt norm. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

theorem trace_loss (y : B₀ × C₀ → E) :
    ‖raw (fun j => (WithLp.toLp 2 fun k => y (j,k) : Rows C₀ E))‖^2 ≤
    (Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  classical
  rw [raw_gram,raw_gram,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [PiLp.inner_apply,Fintype.sum_prod_type]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun k j => ∑ l, ⟪y (j,l),y (i,k)⟫^2),mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : C₀ => (1:ℝ)) (fun k => ⟪y (j,k),y (i,k)⟫)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
  exact single_le_sum (f:=fun l => ⟪y (j,l),y (i,k)⟫^2)
    (fun _ _ => sq_nonneg _) (mem_univ k)

omit [FiniteDimensional ℝ E] in
theorem tuple_energy (y : B₀ × C₀ → E) :
    ∑ j, ‖(WithLp.toLp 2 fun k => y (j,k) : Rows C₀ E)‖^2 =
      ∑ p, ‖y p‖^2 := by
  rw [Fintype.sum_prod_type]
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply]

end

/-! The lower bound for the twice-contracted tensor uses only two energy estimates. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

structure Mixing (x : A₀ × C₀ → E) (c : B₀ → A₀ → ℝ) (y : B₀ × C₀ → E) : Prop where
  source : ∑ i, ‖x i‖^2 ≤ 1
  weights : ∑ j, ∑ i, c j i ^ 2 ≤ 1
  formula : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)

theorem Mixing.lower {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (h : Mixing x c y) :
    (∑ p, ‖y p‖^2)^4 ≤ (Fintype.card C₀:ℝ)*‖raw y‖^2 := by
  let v (i : A₀) : Rows C₀ E := WithLp.toLp 2 fun k => x (i,k)
  let w (j : B₀) : Rows C₀ E := WithLp.toLp 2 fun k => y (j,k)
  have ex : ∑ i, ‖v i‖^2 ≤ 1 := (tuple_energy x).le.trans h.source
  have e : ∀ j, w j = ∑ i, c j i • v i := by
    intro j
    ext k
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    exact h.formula j k
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,← tuple_energy y]
  exact (pow_le_pow_left₀ (sq_nonneg _) (weighted_energy ex h.weights e) 2).trans (trace_loss y)

end

/-! Cauchy--Schwarz for the source and coefficient arrays, with the unnormalized energy retained. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

omit [FiniteDimensional ℝ E] in
theorem weight_vector (c : A₀ → ℝ) (x : A₀ → E) :
    ‖∑ i, c i • x i‖^2 ≤ (∑ i, c i^2)*(∑ i, ‖x i‖^2) := by
  have h := norm_sum_le (s:=univ) (fun i => c i • x i)
  have e := (pow_le_pow_left₀ (norm_nonneg _) h 2)
  simp only [norm_smul] at e
  refine e.trans ?_
  simpa only [Real.norm_eq_abs,sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => ‖c i‖) (fun i => ‖x i‖)

omit [FiniteDimensional ℝ E] in
theorem mixture_mono {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (cost : ∑ j, ∑ i, c j i^2 ≤ 1) (mix : ∀ j k, y (j,k) = ∑ i, c j i • x (i,k)) :
    ∑ j, ‖y j‖^2 ≤ ∑ i, ‖x i‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine le_trans (b:=(∑ j, ∑ i, c j i^2)*(∑ i, ∑ k, ‖x (i,k)‖^2)) ?_
    (mul_le_of_le_one_left (by positivity) cost)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm (f:=fun i k => ‖x (i,k)‖^2),mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mix]
  exact weight_vector (c j) (fun i => x (i,k))

omit [FiniteDimensional ℝ E] in
theorem Mixing.linear {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}
    (h : Mixing x c y) (L : E →ₗ[ℝ] F) :
    ∑ j, ‖L (y j)‖^2 ≤ ∑ i, ‖L (x i)‖^2 := by
  exact mixture_mono (x:=L ∘ x) (y:=L ∘ y) h.weights
    (fun j k => by simp only [Function.comp_apply,h.formula,map_sum,map_smul])

end

/-! Equivalent forms of a covariance norm bound, used for flattening a tensor. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

def FrameBound (x : A₀ → E) (a : ℝ) : Prop :=
  ∀ u, ∑ i, ⟪x i,u⟫^2 ≤ a*‖u‖^2

omit [FiniteDimensional ℝ E] in
theorem sq_inner_bound (u v : E) :
    ⟪u,v⟫^2 ≤ ‖u‖^2 * ‖v‖^2 := by
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) u v) 2

omit [FiniteDimensional ℝ E] in
theorem FrameBound.of_sum {x : A₀ → E} (p : 0 ≤ a)
    (op : ∀ f : A₀ → ℝ, ‖∑ i, f i • x i‖^2 ≤ a * ∑ i, f i^2) : FrameBound x a := by
  intro u
  let f := fun i => ⟪x i,u⟫
  change (∑ i, f i ^ 2) ≤ a*‖u‖^2
  have e : ⟪∑ i, f i • x i,u⟫ = ∑ i, f i^2 := by
    simp only [f,sum_inner,real_inner_smul_left,sq]
  have h := (sq_inner_bound _ u).trans (mul_le_mul_of_nonneg_right (op f) (sq_nonneg _))
  rw [e,sq (∑ i, f i^2),mul_right_comm a] at h
  by_cases q : ∑ i, f i^2 = 0
  · rw [q];positivity
  exact le_of_mul_le_mul_right h
    (lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm q))

theorem FrameBound.op {x : A₀ → E} (h : FrameBound x a) (p : 0 ≤ a) :
    ‖mat (raw x)‖ ≤ a := by
  apply bilinear_cap _ p
  intro f g
  rw [raw_at,sum_inner,mul_sum,mul_add]
  refine (sum_le_sum (g:=fun i => ⟪x i,f⟫^2 + ⟪x i,g⟫^2) fun i _ => ?_).trans ?_
  · rw [real_inner_smul_left]
    linarith only [sq_nonneg (⟪x i,f⟫-⟪x i,g⟫)]
  rw [sum_add_distrib]
  exact add_le_add (h f) (h g)

end

/-! A bound on a single source slot controls the joint covariance of the mixed rows. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

def Across (x : A₀ × C₀ → E) (a : ℝ) := ∀ f : C₀ → ℝ,
  ∑ i, ‖∑ k, f k • x (i,k)‖^2 ≤ a * ∑ k, f k^2

variable {x : A₀ × C₀ → E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E}

omit [FiniteDimensional ℝ E] in
theorem Mixing.slices (h : Mixing x c y) (p : 0 ≤ a) (g : Across x a) (j : B₀) :
    FrameBound (fun k => y (j,k)) ((∑ i, c j i ^2)*a) := by
  refine FrameBound.of_sum (by positivity) fun f => ?_
  have u : ∑ k, f k • y (j,k) = ∑ i, c j i • ∑ k, f k • x (i,k) := by
    simp only [h.formula,smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => smul_comm _ _ _
  rw [u,mul_assoc]
  exact (weight_vector (c j) (fun i => ∑ k, f k • x (i,k))).trans
    (mul_le_mul_of_nonneg_left (g f) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem Mixing.frame (h : Mixing x c y) (p : 0 ≤ a) (g : Across x a) :
    FrameBound y a := by
  intro z
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun j _ => h.slices p g j z).trans ?_
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left p h.weights) (sq_nonneg _)

end

/-! The three operator estimates for an array after mixing its columns. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

structure SliceFlat (z : A₀ → E ⊗[ℝ] E) (a : ℝ) : Prop where
  left : ∀ u, ∑ i, ‖adjoint (mat (z i)) u‖^2 ≤ a*‖u‖^2
  right : ∀ u, ∑ i, ‖mat (z i) u‖^2 ≤ a*‖u‖^2

structure TripleFlat (z : A₀ → E ⊗[ℝ] E) (a : ℝ) : Prop extends SliceFlat z a where
  pos : 0 ≤ a
  joint : FrameBound z a

theorem Mixing.slots (h : Mixing x c y) (p : 0 ≤ a) (bound : SliceFlat x a)
    (g : Across x a) : TripleFlat y a := by
  refine ⟨⟨fun u => ?_,fun u => ?_⟩,p,h.frame p g⟩
  · refine le_trans (mixture_mono (x:=fun i => adjoint (mat (x i)) u)
      (y:=fun j => adjoint (mat (y j)) u) h.weights ?_) (bound.left u)
    intro j k
    simp [h.formula,map_sum,map_smul,_root_.sum_apply]
  refine le_trans (mixture_mono (x:=fun i => mat (x i) u)
    (y:=fun j => mat (y j) u) h.weights ?_) (bound.right u)
  intro j k
  simp only [h.formula,map_sum,map_smul,_root_.sum_apply,smul_apply]

end

/-! The row-operator inequality that controls the two crossed flattenings. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

omit [FiniteDimensional ℝ E] in
theorem sum_inner_square (v w : A₀ → E) :
    (∑ i, ⟪v i,w i⟫)^2 ≤ (∑ i, ‖v i‖^2)*(∑ i, ‖w i‖^2) := by
  have h := sq_inner_bound (WithLp.toLp 2 v : Rows A₀ E) (WithLp.toLp 2 w)
  simpa only [← real_inner_self_eq_norm_sq,PiLp.inner_apply] using h

theorem operator_sum (M : A₀ → E →L[ℝ] E) (p : 0 ≤ a)
    (h : ∀ u, ∑ i, ‖adjoint (M i) u‖^2 ≤ a*‖u‖^2) (v : A₀ → E) :
    ‖∑ i, M i (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 := by
  let y := ∑ i, M i (v i)
  have e : ∑ i, ⟪v i,adjoint (M i) y⟫ = ‖y‖^2 := by
    simp only [adjoint_inner_right,← sum_inner]
    exact real_inner_self_eq_norm_sq _
  have b := (sum_inner_square v (fun i => adjoint (M i) y)).trans
    (mul_le_mul_of_nonneg_left (h y) (by positivity))
  rw [e,sq (‖y‖^2),← mul_assoc,mul_comm _ a] at b
  change ‖y‖^2 ≤ _
  by_cases f : ‖y‖ = 0
  · rw [f,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg p (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_right b (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm f)) _)

theorem TripleFlat.row (t : TripleFlat z a) (v : A₀ → E) :
    ‖∑ i, mat (z i) (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 :=
  operator_sum (fun i => mat (z i)) t.pos t.left v

theorem TripleFlat.column (t : TripleFlat z a) (v : A₀ → E) :
    ‖∑ i, adjoint (mat (z i)) (v i)‖^2 ≤ a*∑ i, ‖v i‖^2 := by
  apply operator_sum _ t.pos
  simpa only [adjoint_adjoint] using t.right

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! A four-slot tensor given by the covariance of the matrix slices. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

def doubleRow (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (i j k : D₀) :=
  ∑ l, ⟪mat (z l) (b₀ j),b₀ k⟫ • mat (z l) (b₀ i)

variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E)

theorem double_pairing (i j k l : D₀) :
    ⟪doubleRow b₀ z i j k,b₀ l⟫ = ⟪doubleRow b₀ z j i l,b₀ k⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem double_vector (i j k : D₀) :
    doubleRow b₀ z i j k = mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j)) (b₀ i) := by
  simp only [doubleRow,raw_at,map_sum,map_smul,_root_.sum_apply,smul_apply,mat_inner]

theorem double_left (v : D₀ → E) (j k : D₀) :
    ∑ i, ⟪doubleRow b₀ z i j k,v i⟫ = ⟪mat (mat (raw z) (pack b₀ v)) (b₀ j),b₀ k⟫ := by
  simp only [double_vector,← pack_at b₀ v]
  rw [← pair_inner b₀]
  have h : ⟪mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j),pack b₀ v⟫ =
      ⟪b₀ k ⊗ₜ[ℝ] b₀ j,mat (raw z) (pack b₀ v)⟫ := raw_symm z _ _
  rw [h,mat_inner]
  exact real_inner_comm (mat (raw z) (pack b₀ v)) (b₀ k ⊗ₜ[ℝ] b₀ j)

end

/-! The mass and the first two-by-two flattening of the order-four tensor. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

theorem double_mass (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) :
    ∑ i, ∑ j, ∑ k, ‖doubleRow b₀ z i j k‖^2 = ‖raw z‖^2 := by
  rw [sum_comm,pair_norm (b₀.tensorProduct b₀),Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply',pair_norm b₀]
  simp only [double_vector]

theorem TripleFlat.direct (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ j, ∑ k, (∑ i, ⟪doubleRow b₀ z i j k,v i⟫)^2 ≤ a^2 * ∑ i, ‖v i‖^2 := by
  simp only [double_left,b₀.sum_sq_inner_left]
  rw [← pair_norm b₀,← pack_norm b₀,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((mat (raw z)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (t.joint.op t.pos) (norm_nonneg _))) 2

end

/-! Coordinate formulas for the two crossed pairings of the four slots. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (v : D₀ → E)

def hit (i : D₀) (l : A₀) :=
  adjoint (mat (pack b₀ v)) (mat (z l) (b₀ i))

omit [Fintype A₀] in
theorem hit_eval (i j : D₀) (l : A₀) :
    ⟪b₀ j,hit b₀ z v i l⟫ = ⟪mat (z l) (b₀ i),v j⟫ := by
  rw [hit,adjoint_inner_right,pack_at,real_inner_comm]

theorem double_middle (i k : D₀) :
    ∑ j, ⟪doubleRow b₀ z i j k,v j⟫ =
    ⟪∑ l, mat (z l) (hit b₀ z v i l),b₀ k⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← b₀.sum_repr' (hit b₀ z v i l)]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,hit_eval]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem double_last (i j : D₀) :
    ∑ k, ⟪doubleRow b₀ z i j k,v k⟫ =
    ⟪∑ l, adjoint (mat (z l)) (hit b₀ z v i l),b₀ j⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [adjoint_inner_left,real_inner_comm (mat (z l) (b₀ j)) (hit b₀ z v i l)]
  rw [← b₀.sum_inner_mul_inner (mat (z l) (b₀ j)) (hit b₀ z v i l)]
  simp only [hit_eval]

end

/-! Both crossed flattenings have norm at most the single-slot bound. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

theorem TripleFlat.hit_total (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ l, ‖hit b₀ z v i l‖^2 ≤ a * ∑ i, ‖v i‖^2 := by
  have e (i l) : ‖hit b₀ z v i l‖^2 =
      ∑ j, ⟪b₀ i,adjoint (mat (z l)) (v j)⟫^2 := by
    rw [← b₀.sum_sq_inner_right (hit b₀ z v i l)]
    simp only [hit_eval,adjoint_inner_right]
  simp only [e]
  rw [sum_comm,mul_sum]
  conv_lhs =>
    arg 2; ext l; rw [sum_comm]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_right]
  exact sum_le_sum fun j _ => t.left (v j)

theorem TripleFlat.middle (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ k, (∑ j, ⟪doubleRow b₀ z i j k,v j⟫)^2 ≤ a^2 * ∑ j, ‖v j‖^2 := by
  simp only [double_middle,b₀.sum_sq_inner_left]
  refine (sum_le_sum fun i _ => t.row (hit b₀ z v i)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.hit_total b₀ v) t.pos

theorem TripleFlat.last (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ j, (∑ k, ⟪doubleRow b₀ z i j k,v k⟫)^2 ≤ a^2 * ∑ k, ‖v k‖^2 := by
  simp only [double_last,b₀.sum_sq_inner_left]
  refine (sum_le_sum fun i _ => t.column (hit b₀ z v i)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.hit_total b₀ v) t.pos

end

/-! Each marginal of the squared two-slot covariance is bounded by the square of the slot bound. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

theorem TripleFlat.first_sq (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : E) :
    ∑ i, ‖mat (raw z) (u ⊗ₜ[ℝ] b₀ i)‖^2 ≤ a^2*‖u‖^2 := by
  refine (sum_le_sum fun i _ => raw_square z (u ⊗ₜ[ℝ] b₀ i) (t.joint.op t.pos)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t.pos
  have h (l i) : ⟪z l,u ⊗ₜ[ℝ] b₀ i⟫ = ⟪b₀ i,adjoint (mat (z l)) u⟫ := by
    rw [adjoint_inner_right,mat_inner]
  simp only [raw_energy,h]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_right]
  exact t.left u

theorem TripleFlat.next_sq (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : E) :
    ∑ i, ‖mat (raw z) (b₀ i ⊗ₜ[ℝ] u)‖^2 ≤ a^2*‖u‖^2 := by
  refine (sum_le_sum fun i _ => raw_square z (b₀ i ⊗ₜ[ℝ] u) (t.joint.op t.pos)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t.pos
  have h (l i) : ⟪z l,b₀ i ⊗ₜ[ℝ] u⟫ = ⟪mat (z l) u,b₀ i⟫ := (mat_inner _ _ _).symm
  simp only [raw_energy,h]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_left]
  exact t.right u

theorem double_flip (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (i j k : D₀) (u : E) :
    ⟪doubleRow b₀ z i j k,u⟫ = ⟪mat (mat (raw z) (u ⊗ₜ[ℝ] b₀ i)) (b₀ j),b₀ k⟫ := by
  rw [double_vector,mat_inner]
  conv_rhs => rw [mat_inner]
  have h : ⟪mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j),u ⊗ₜ[ℝ] b₀ i⟫ =
      ⟪b₀ k ⊗ₜ[ℝ] b₀ j,mat (raw z) (u ⊗ₜ[ℝ] b₀ i)⟫ := raw_symm z _ _
  rw [h]
  exact real_inner_comm (mat (raw z) (u ⊗ₜ[ℝ] b₀ i)) (b₀ k ⊗ₜ[ℝ] b₀ j)

theorem TripleFlat.output (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E) (u : E) :
    ∑ i, ∑ j, ∑ k, ⟪doubleRow b₀ z i j k,u⟫^2 ≤ a^2*‖u‖^2 := by
  simp only [double_flip,b₀.sum_sq_inner_left,← pair_norm b₀]
  exact t.first_sq b₀ u

end

/-! Synthesis in the three input coordinates of the double contraction. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (g : D₀ → ℝ)

def lin (b : OrthonormalBasis D₀ ℝ E) (f : D₀ → ℝ) := ∑ i, f i • b i

omit [FiniteDimensional ℝ E] in
theorem lin_entry (i : D₀) : ⟪b₀ i,lin b₀ g⟫ = g i := by
  classical
  rw [lin,inner_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,b₀.orthonormal.norm_eq_one,
      one_pow,mul_one]
  intro j _ h
  rw [real_inner_smul_right,b₀.orthonormal.2 (Ne.symm h),mul_zero]

omit [FiniteDimensional ℝ E] in
theorem lin_norm : ‖lin b₀ g‖^2 = ∑ i, g i^2 := by
  rw [← b₀.sum_sq_inner_right (lin b₀ g)]
  simp only [lin_entry]

theorem double_first_vector (j k : D₀) :
    ∑ i, g i • doubleRow b₀ z i j k =
      mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j)) (lin b₀ g) := by
  simp only [lin,map_sum,map_smul,double_vector]

theorem double_second_vector (i k : D₀) :
    ∑ j, g j • doubleRow b₀ z i j k =
      mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] lin b₀ g)) (b₀ i) := by
  simp only [lin,tmul_sum,tmul_smul,map_sum,map_smul,_root_.sum_apply,smul_apply,double_vector]

theorem double_third_vector (i j : D₀) :
    ∑ k, g k • doubleRow b₀ z i j k =
      mat (mat (raw z) (lin b₀ g ⊗ₜ[ℝ] b₀ j)) (b₀ i) := by
  simp only [lin,sum_tmul,TensorProduct.smul_tmul,tmul_smul,map_sum,map_smul,_root_.sum_apply,smul_apply,double_vector]

end

/-! All three input directions obey the same covariance bound as the output direction. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}

variable (b₀ : OrthonormalBasis D₀ ℝ E) (g : D₀ → ℝ)

theorem TripleFlat.first_vector (t : TripleFlat z a) :
    ∑ j, ∑ k, ‖∑ i, g i • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ i, g i^2 := by
  have h (j k l : D₀) :
      ⟪∑ i, g i • doubleRow b₀ z i j k,b₀ l⟫ =
      ⟪mat (mat (raw z) (b₀ l ⊗ₜ[ℝ] lin b₀ g)) (b₀ j),b₀ k⟫ := by
    rw [← double_second_vector]
    simp only [sum_inner,real_inner_smul_left]
    exact sum_congr rfl fun i _ => congrArg (fun w => g i*w) (double_pairing b₀ z i j k l)
  have m (j k) :
      ‖∑ i, g i • doubleRow b₀ z i j k‖^2 =
      ∑ l, ⟪mat (mat (raw z) (b₀ l ⊗ₜ[ℝ] lin b₀ g)) (b₀ j),b₀ k⟫^2 := by
    rw [← b₀.sum_sq_inner_left (∑ i, g i • doubleRow b₀ z i j k)]
    simp only [h]
  simp only [m]
  conv_lhs =>
    arg 2; ext j; rw [sum_comm]
  rw [sum_comm,← lin_norm b₀ g]
  simp only [b₀.sum_sq_inner_left,← pair_norm b₀]
  exact t.next_sq b₀ _

theorem TripleFlat.middle_vector (t : TripleFlat z a) :
    ∑ i, ∑ k, ‖∑ j, g j • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ j, g j^2 := by
  rw [sum_comm,← lin_norm b₀ g]
  simp only [double_second_vector,← pair_norm b₀]
  exact t.next_sq b₀ _

theorem TripleFlat.last_vector (t : TripleFlat z a) :
    ∑ i, ∑ j, ‖∑ k, g k • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ k, g k^2 := by
  rw [sum_comm,← lin_norm b₀ g]
  simp only [double_third_vector,← pair_norm b₀]
  exact t.first_sq b₀ _

end

/-! Bound a selected purity using a norm estimate tested against an arbitrary row of vectors. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

theorem tile_bound [FiniteDimensional ℝ F] {e : (Ω → D₀) ≃ A₀ × B₀}
    (fit : Cooperates o e) (b : OrthonormalBasis A₀ ℝ F) (p : 0 ≤ a)
    (h : FrameBound (tile e b u) a) :
    purity (splitSet o D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  rw [block_purity (split_cooperates o),← block_purity fit,tile_purity e b]
  exact (raw_sq _).trans ((mul_le_mul_of_nonneg_right (h.op p)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by rw [tile_total]))

theorem vector_cut (fit : Cooperates o e) (p : 0 ≤ a)
    (eq : ∀ i, u i = g (e i).1 (e i).2)
    (test : ∀ v : A₀ → E, ∑ j, (∑ i, ⟪g i j,v i⟫)^2 ≤ a*∑ i, ‖v i‖^2) :
    purity (splitSet o D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  classical
  let b := EuclideanSpace.basisFun A₀ ℝ
  apply tile_bound fit b p
  intro Y
  have h (j) : ⟪tile e b u j,Y⟫ = ∑ i, ⟪g i j,mat Y (b i)⟫ := by
    rw [pair_inner b]
    simp only [tile,pack_at,eq,Equiv.apply_symm_apply]
  simp only [h]
  rw [pair_norm b]
  exact test (fun i => mat Y (b i))

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The complementary purity is controlled by the norm of scalar combinations of those same rows. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

omit [Fintype D₀] [Fintype A₀] [Fintype B₀] in
theorem reverse_frame (fit : Cooperates o e) :
    Cooperates oᶜ (e.trans (Equiv.prodComm _ _)) := by
  intro x y
  change exchange oᶜ x y = e.symm ((e x).1,(e y).2)
  rw [← fit y x]
  funext i
  by_cases h : i ∈ o <;> simp [exchange,h]

theorem scalar_cut (fit : Cooperates o e) (p : 0 ≤ a)
    (eq : ∀ i, u i = g (e i).1 (e i).2)
    (test : ∀ f : A₀ → ℝ, ∑ j, ‖∑ i, f i • g i j‖^2 ≤ a*∑ i, f i^2) :
    purity (splitSet oᶜ D₀) u ≤ a*∑ i, ‖u i‖^2 := by
  classical
  let b := EuclideanSpace.basisFun B₀ ℝ
  apply tile_bound (reverse_frame fit) b p
  apply FrameBound.of_sum p
  intro f
  rw [pair_norm b]
  have m (i j) : mat (tile (e.trans (Equiv.prodComm _ _)) b u i) (b j) = g i j := by
    rw [tile,pack_at]
    change u (e.symm (i,j)) = g i j
    rw [eq,Equiv.apply_symm_apply]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,m]
  exact test f

end

/-! Coordinates for three input slots in the sampling test. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

structure ThreeIndex (i j k : Ω) : Prop where
  ab : i ≠ j
  ac : i ≠ k
  bc : j ≠ k
  all : ∀ l : Ω, l = i ∨ l = j ∨ l = k

variable {i₀ j₀ k₀ : Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem ThreeIndex.swap (w : ThreeIndex i₀ j₀ k₀) : ThreeIndex j₀ i₀ k₀ :=
  ⟨Ne.symm w.ab,w.bc,w.ac,fun l => by have := w.all l;tauto⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem ThreeIndex.last (w : ThreeIndex i₀ j₀ k₀) : ThreeIndex k₀ i₀ j₀ :=
  ⟨Ne.symm w.ac,Ne.symm w.bc,w.ab,fun l => by have := w.all l;tauto⟩

def ThreeIndex.coords (w : ThreeIndex i₀ j₀ k₀) (D₀ : Type) :
    (Ω → D₀) ≃ D₀ × D₀ × D₀ where
  toFun x := (x i₀,x j₀,x k₀)
  invFun v l := if l = i₀ then v.1 else if l = j₀ then v.2.1 else v.2.2
  left_inv x := by
    funext l
    rcases w.all l with h|h|h <;> rw [h] <;>
      simp [Ne.symm w.ab,Ne.symm w.ac,Ne.symm w.bc]
  right_inv v := by simp [Ne.symm w.ab,Ne.symm w.ac,Ne.symm w.bc]

omit [Fintype Ω] [Fintype D₀] in
theorem ThreeIndex.coop (w : ThreeIndex i₀ j₀ k₀) (D₀ : Type) :
    Cooperates {i₀} (w.coords D₀) := by
  intro x y
  apply (w.coords D₀).injective
  rw [Equiv.apply_symm_apply]
  change (exchange {i₀} x y i₀,exchange {i₀} x y j₀,exchange {i₀} x y k₀) =
    (y i₀,x j₀,x k₀)
  simp [exchange,Ne.symm w.ab,Ne.symm w.ac]

end

/-! A vector and scalar estimate for each slot suffice for every proper cut. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

def BothCuts (u : (Ω → D₀) → E) (i : Ω) (a : ℝ) :=
  ∀ o : Finset Ω, o = {i} ∨ o = ({i} : Finset Ω)ᶜ →
    purity (splitSet o D₀) u ≤ a*∑ x, ‖u x‖^2

theorem ThreeIndex.bounds (w : ThreeIndex i₀ j₀ k₀) (p : 0 ≤ a)
    (h : D₀ → D₀ → D₀ → E)
    (eq : ∀ x, u x = h (x i₀) (x j₀) (x k₀))
    (test : ∀ v : D₀ → E, ∑ j, ∑ k, (∑ i, ⟪h i j k,v i⟫)^2 ≤ a*∑ i, ‖v i‖^2)
    (dual : ∀ g : D₀ → ℝ, ∑ j, ∑ k, ‖∑ i, g i • h i j k‖^2 ≤ a*∑ i, g i^2) :
    BothCuts u i₀ a := by
  let f := fun i (v : D₀×D₀) => h i v.1 v.2
  rintro o (rfl|rfl)
  · apply vector_cut (g:=f) (w.coop D₀) p eq
    intro v
    rw [Fintype.sum_prod_type]
    exact test v
  apply scalar_cut (g:=f) (w.coop D₀) p eq
  intro g
  rw [Fintype.sum_prod_type]
  exact dual g

end

/-! All six proper cuts of the four-slot tensor, in the slot order used by the sign test. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

omit [Fintype D₀] in
theorem ThreeIndex.index (w : ThreeIndex i₀ j₀ k₀) (o : Finset Ω)
    (h : o.card = 1 ∨ o.card = 2) :
    ∃ i : Ω, o = {i} ∨ o = ({i} : Finset Ω)ᶜ := by
  rcases h with h|h
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    exact ⟨i,.inl hi⟩
  have e : (univ : Finset Ω) = {i₀,j₀,k₀} := by
    ext l
    simpa only [mem_univ,true_iff,mem_insert,mem_singleton] using w.all l
  have a : Fintype.card Ω = 3 := by
    rw [← card_univ,e]
    simp [w.ab,w.ac,w.bc]
  obtain ⟨i,hi⟩ := card_eq_one.mp (show oᶜ.card = 1 by rw [card_compl,a,h])
  exact ⟨i,.inr (by rw [← hi,compl_compl])⟩

theorem TripleFlat.cuts (t : TripleFlat z a) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) (o : Finset Ω)
    (h : o.card = 1 ∨ o.card = 2) :
    purity (splitSet o D₀) u ≤ a^2 * ∑ x, ‖u x‖^2 := by
  obtain ⟨i,m⟩ := w.index o h
  rcases w.all i with rfl|rfl|rfl
  · exact w.bounds (sq_nonneg _) (doubleRow b₀ z) eq
      (t.direct b₀) (t.first_vector b₀) o m
  · exact w.swap.bounds (sq_nonneg _) (fun i j k => doubleRow b₀ z j i k) eq
      (t.middle b₀) (t.middle_vector b₀) o m
  exact w.last.bounds (sq_nonneg _) (fun i j k => doubleRow b₀ z j k i) eq
    (t.last b₀) (t.last_vector b₀) o m

end

/-! The contraction preserves a quantitative amount of mass and has a bounded output covariance. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

theorem ThreeIndex.sum (w : ThreeIndex i₀ j₀ k₀)
    (g : D₀ → D₀ → D₀ → ℝ) :
    (∑ x : Ω → D₀, g (x i₀) (x j₀) (x k₀)) = ∑ i, ∑ j, ∑ k, g i j k := by
  have a := (w.coords D₀).sum_comp (fun y => g y.1 y.2.1 y.2.2)
  simp only [Fintype.sum_prod_type] at a
  exact a

theorem ThreeIndex.energy (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) :
    ∑ x, ‖u x‖^2 = ‖raw z‖^2 := by
  simp only [eq]
  exact (w.sum (fun i j k => ‖doubleRow b₀ z i j k‖^2)).trans (double_mass b₀ z)

theorem TripleFlat.first_bound (t : TripleFlat z a) (w : ThreeIndex i₀ j₀ k₀)
    (eq : ∀ x, u x = doubleRow b₀ z (x i₀) (x j₀) (x k₀)) :
    FrameBound u (a^2) := by
  intro y
  simp only [eq]
  exact (w.sum (fun i j k => ⟪doubleRow b₀ z i j k,y⟫^2)).le.trans (t.output b₀ y)

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! Exact scaling of the variance terms, the first covariance and the displacement. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {v : C₀ → E}

omit [FiniteDimensional ℝ E] in
theorem scale_energy (r : ℝ) (v : C₀ → E) :
    ∑ i, ‖r • v i‖^2 = r^2 * ∑ i, ‖v i‖^2 := by
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_sum]

omit [FiniteDimensional ℝ E] in
theorem FrameBound.scale (h : FrameBound v a) (r : ℝ) :
    FrameBound (fun i => r • v i) (r^2*a) := by
  intro y
  simp only [real_inner_smul_left,mul_pow,← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h y) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [Fintype C₀] in
theorem scale_purity (e : C₀ ≃ A₀ × B₀) (v : C₀ → E) (r : ℝ) :
    purity e (fun i => r • v i) = (r^2)^2 * purity e v := by
  let w : C₀ → E := fun i => r • v i
  have a (j : A₀ × A₀) : mixedRows e w w j = r^2 • mixedRows e v v j := by
    rw [mixedRows,mixedRows,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w,TensorProduct.smul_tmul,tmul_smul,smul_smul,sq]
  rw [← mixedMass_self,← mixedMass_self e v,mixedMass,mixedMass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [a,norm_smul,mul_pow,Real.norm_of_nonneg (sq_nonneg _)]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq D₀]
    {b₀ : OrthonormalBasis D₀ ℝ E} {u : (Ω → D₀) → E} {D : Finset (Rot E)}

omit [FiniteDimensional ℝ E] in
theorem Steady.scale (h : Steady D b₀ u δ) (p : 0 ≤ a) :
    Steady D b₀ (fun i => a • u i) (a*δ) := by
  have e : pack (rowBasis Ω D₀) (fun i => a • u i) = a • pack (rowBasis Ω D₀) u := by
    simp only [pack,TensorProduct.smul_tmul,tmul_smul,smul_sum]
  intro U hu
  rw [motion,e,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg p,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h U hu) p

end

/-! Renormalization after the two contractions, with explicit allowance for the mass lost. -/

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

theorem normalization {m c : ℝ} (p : 0 < c) (h : 1 ≤ c*m) :
    ∃ r : ℝ, 0 < r ∧ r^2*m = 1 ∧ r^2 ≤ c := by
  have mp : 0 < m := pos_of_mul_pos_right (zero_lt_one.trans_le h) p.le
  refine ⟨(Real.sqrt m)⁻¹,by positivity,?_,?_⟩
  · rw [inv_pow,Real.sq_sqrt mp.le,inv_mul_cancel₀ mp.ne']
  rw [inv_pow,Real.sq_sqrt mp.le,← one_div,div_le_iff₀ mp]
  exact h

theorem normalization_margin (big : 120000000 ≤ t) :
    power t (indexDim-220000*Θ.v+4000*Θ.u) * invPower t (indexDim-220000*Θ.v+4500*Θ.u) ≤ 1/8 ∧
    invPower t (indexDim-220000*Θ.v+4500*Θ.u) ≤ invPower t (indexDim-220000*Θ.v+3992*Θ.u-1) := by
  have b : 6000001 ≤ t := by omega
  exact ⟨(power_inv_bound b (by have := Θ.shape;omega : (indexDim-220000*Θ.v+4000*Θ.u)+1 ≤ (indexDim-220000*Θ.v+4500*Θ.u))).trans
    ((invPower_tiny b le_rfl).trans (by norm_num)),invPower_mono b (by have := Θ.shape;omega)⟩

end

/-! Cardinality of a three-slot index set. -/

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

variable {A₀ : Type} [Fintype A₀] {i₀ j₀ k₀ : Ω} {y : A₀ → E ⊗[ℝ] E}

theorem ThreeIndex.card (w : ThreeIndex i₀ j₀ k₀) : Fintype.card Ω = 3 := by
  have e : univ = ({i₀,j₀,k₀} : Finset Ω) := by
    ext x
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact w.all x
  rw [← card_univ,e]
  simp [w.ab,w.ac,w.bc]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! An explicit coordinate chart on the complement of one input. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

abbrev lone (w : Ω) : ↥({w} : Finset Ω) := ⟨w,by simp⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem lone_eq (j : ↥({tag} : Finset Ω)) : j = lone tag :=
  Subtype.ext (mem_singleton.mp j.property)

def singleCoord (w : Ω) (D₀ : Type) : (↥({w} : Finset Ω) → D₀) ≃ D₀ where
  toFun f := f (lone w)
  invFun d _ := d
  left_inv f := by funext j;exact congrArg f (lone_eq j).symm
  right_inv _ := rfl

def loneChart (w : Ω) (D₀ : Type) : (Ω → D₀) ≃ D₀ × (Vacant {w} → D₀) :=
  (splitSet {w} D₀).trans (Equiv.prodCongr (singleCoord w D₀) (Equiv.refl _))

omit [Fintype Ω] [Fintype D₀] in
theorem lone_chart (f : ↥({tag} : Finset Ω) → D₀) (g : Vacant {tag} → D₀) :
    loneChart tag D₀ ((splitSet {tag} D₀).symm (f,g)) = (f (lone tag),g) := by
  simp only [loneChart,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def Listed (tag : Ω) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (L : (Vacant {tag} → D₀) ≃ A₀) (z : A₀ → E ⊗[ℝ] E) : Prop :=
  ∀ f, u f = mat (z (L ((loneChart tag D₀ f).2))) (b₀ (loneChart tag D₀ f).1)

end

/-! Tracing out all but two slots of a listed tensor gives its four-slot contraction. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

omit [Fintype Ω] [Fintype A₀] in
theorem Listed.coord (h : Listed tag b₀ u L z)
    (f : ↥({tag} : Finset Ω) → D₀) (g : Vacant {tag} → D₀) :
    u ((splitSet {tag} D₀).symm (f,g)) = mat (z (L g)) (b₀ (f (lone tag))) := by
  rw [h _,lone_chart]

theorem Listed.energy (h : Listed tag b₀ u L z) :
    ∑ i, ‖u i‖^2 = ∑ i, ‖z i‖^2 := by
  rw [← (loneChart tag D₀).symm.sum_comp,Fintype.sum_prod_type,sum_comm,← L.sum_comp]
  simp only [h _,Equiv.apply_symm_apply,pair_norm b₀]

abbrev leftSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inl (.inl (lone tag))
abbrev rightSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inl (.inr (lone tag))
abbrev lastSlot (tag : Ω) : Twin ({tag} : Finset Ω) := .inr ()

omit [Fintype Ω] [DecidableEq Ω] in
theorem lone_three (tag : Ω) : ThreeIndex (leftSlot tag) (rightSlot tag) (lastSlot tag) := by
  refine ⟨by simp [leftSlot,rightSlot],by simp [leftSlot,lastSlot],
    by simp [rightSlot,lastSlot],?_⟩
  rintro ((i|j)|⟨⟩)
  · rw [lone_eq i];exact Or.inl rfl
  · rw [lone_eq j];exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem Listed.twin (h : Listed tag b₀ u L z) (x : Twin ({tag} : Finset Ω) → D₀) :
    twinRows b₀ {tag} u x =
      doubleRow b₀ z (x (leftSlot tag)) (x (rightSlot tag)) (x (lastSlot tag)) := by
  rw [twinRows,mixedRows_basis,doubleRow,← L.sum_comp]
  simp only [h.coord]
  rfl

end

/-! The partial trace of the squared covariance cannot meet the three marginal bounds. -/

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

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

omit [DecidableEq (Rot E)] [Nonempty D₀] [DecidableEq D₀] in
theorem twin_support (supp : ∀ j, x j ∈ P) (b₀ : OrthonormalBasis D₀ ℝ E)
    (o : Finset Ω) (f : Twin o → D₀) : twinRows b₀ o x f ∈ P := by
  rw [twinRows,mixedRows_basis]
  exact P.sum_mem fun j _ => P.smul_mem _ (supp _)

end

/-! Splitting two inputs into ordered coordinates, and removing one of them from a reduced covariance. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

structure TwoIndex (i j : Ω) : Prop where
  ne : i ≠ j
  all : ∀ k, k = i ∨ k = j

omit [Fintype Ω] in
theorem choose_pair (q : o.card = 2) : ∃ i j : ↥o, TwoIndex i j := by
  obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp q
  refine ⟨⟨i,by simp⟩,⟨j,by simp⟩,fun e => n (congrArg Subtype.val e),?_⟩
  intro k
  rcases mem_insert.mp k.property with h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (mem_singleton.mp h))

variable {i j : Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem TwoIndex.swap (h : TwoIndex i j) : TwoIndex j i :=
  ⟨Ne.symm h.ne,fun k => (h.all k).symm⟩

def TwoIndex.coords (h : TwoIndex i j) (D₀ : Type) : (Ω → D₀) ≃ D₀ × D₀ where
  toFun f := (f i,f j)
  invFun x k := if k = i then x.1 else x.2
  left_inv f := by funext k;rcases h.all k with e|e <;> simp [e,Ne.symm h.ne]
  right_inv x := by simp [Ne.symm h.ne]

abbrev leading (i : Ω) : Twin Ω := .inl (.inl i)

def TwoIndex.rest (h : TwoIndex i j) (D₀ : Type) :
    (Vacant {leading i} → D₀) ≃ ((Ω → D₀) × D₀) × D₀ where
  toFun g :=
    ((fun k => g ⟨.inl (.inr k),by simp [leading]⟩,g ⟨.inr (),by simp [leading]⟩),
      g ⟨leading j,by simp [leading,Ne.symm h.ne]⟩)
  invFun x a := match a.val with
    | .inl (.inl _) => x.2
    | .inl (.inr k) => x.1.1 k
    | .inr _ => x.1.2
  left_inv g := by
    funext a
    rcases a with ⟨((k|k)|⟨⟩),p⟩
    · rcases h.all k with rfl|rfl
      · exact (p (mem_singleton_self _)).elim
      · rfl
    · rfl
    · rfl
  right_inv _ := rfl

end

/-! Flatten the original array along two of its inputs and expand the covariance using its remaining columns. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

def TwoIndex.chart (h : TwoIndex i j) (D₀ : Type) :
    (Ω → D₀) ≃ (D₀ × D₀) × (Vacant o → D₀) :=
  (splitSet o D₀).trans (Equiv.prodCongr (h.coords D₀) (Equiv.refl _))

omit [Fintype Ω] [Fintype D₀] in
theorem TwoIndex.read (h : TwoIndex i j) (x : Ω → D₀) :
    h.chart D₀ x = ((x i,x j),(splitSet o D₀ x).2) := rfl

def TwoIndex.source (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (l : (Vacant o → D₀) × D₀) :=
  pack b₀ fun a => u ((h.chart D₀).symm ((a,l.2),l.1))

def columns (o : Finset Ω) (b₀ : OrthonormalBasis D₀ ℝ E) (u : (Ω → D₀) → E)
    (l : (↥o → D₀) × D₀) (r : Vacant o → D₀) :=
  ⟪u ((splitSet o D₀).symm (l.1,r)),b₀ l.2⟫

def TwoIndex.combo (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (l : ((↥o → D₀) × D₀) × D₀) :=
  ∑ r, columns o b₀ u l.1 r • h.source b₀ u (r,l.2)

theorem TwoIndex.listed (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    Listed (leading i) b₀ (twinRows b₀ o u) (h.rest D₀) (h.combo b₀ u) := by
  intro f
  rw [twinRows,mixedRows_basis,combo,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul,smul_apply,source,pack_at]
  have eq : (h.coords D₀).symm (f (leading i),f (leading j)) =
      fun k => f (leading k) := (h.coords D₀).symm_apply_eq.mpr rfl
  change columns o b₀ u ((fun k => f (.inl (.inr k))),f (.inr ())) r •
      u ((splitSet o D₀).symm ((fun k => f (leading k)),r)) =
    columns o b₀ u ((fun k => f (.inl (.inr k))),f (.inr ())) r •
      u ((splitSet o D₀).symm ((h.coords D₀).symm (f (leading i),f (leading j)),r))
  rw [eq]

end

/-! The source and the weights have exactly the squared norm of the original tensor. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

theorem TwoIndex.source_energy (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ∑ l, ‖h.source b₀ u l‖^2 = ∑ l, ‖u l‖^2 := by
  rw [← (h.chart D₀).symm.sum_comp]
  simp only [Fintype.sum_prod_type,source,pack_norm]
  rw [sum_comm (s:=univ) (f:=fun a : D₀ => fun b : D₀ =>
    ∑ r, ‖u ((h.chart D₀).symm ((a,b),r))‖^2)]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

omit [FiniteDimensional ℝ E] in
theorem columns_energy (o : Finset Ω) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ∑ l, ∑ r, columns o b₀ u l r ^ 2 = ∑ l, ‖u l‖^2 := by
  rw [← (splitSet o D₀).symm.sum_comp]
  simp only [Fintype.sum_prod_type,columns]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r _ => b₀.sum_sq_inner_left _

theorem TwoIndex.mixing (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (en : ∑ l, ‖u l‖^2 ≤ 1) :
    Mixing (h.source b₀ u) (columns o b₀ u) (h.combo b₀ u) :=
  ⟨(h.source_energy b₀ u).le.trans en,(columns_energy o b₀ u).le.trans en,fun _ _ => rfl⟩

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! In the actual contraction the grouped source has the exact purity charged by its columns. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

def groupedRows (x : A₀ × C₀ → E) (i : A₀) : Rows C₀ E := WithLp.toLp 2 fun k => x (i,k)

theorem TwoIndex.retained (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) :
    ‖raw (groupedRows (h.source b₀ u))‖^2 = purity (splitSet o D₀) u := by
  have he (r s : Vacant o → D₀) :
      ⟪groupedRows (h.source b₀ u) r,groupedRows (h.source b₀ u) s⟫ =
        ∑ a, ⟪u ((splitSet o D₀).symm (a,r)),u ((splitSet o D₀).symm (a,s))⟫ := by
    simp only [groupedRows, PiLp.inner_apply, source, pack_inner]
    rw [sum_comm,← (h.coords D₀).symm.sum_comp,Fintype.sum_prod_type]
    rfl
  rw [raw_gram,purity,Fintype.sum_prod_type]
  simp only [he,← real_inner_self_eq_norm_sq,part,sum_inner,inner_sum,pairs,join,
    inner_tmul]
  simp only [sq,sum_mul_sum]
  symm
  exact swap_sums (fun a c z y =>
    ⟪u ((splitSet o D₀).symm (a,y)),u ((splitSet o D₀).symm (a,z))⟫ *
    ⟪u ((splitSet o D₀).symm (c,y)),u ((splitSet o D₀).symm (c,z))⟫)

end

/-! Match the two-input chart with the standard reframe at each one of its inputs. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

omit [Fintype Ω] [DecidableEq Ω] in
theorem TwoIndex.diff (h : TwoIndex i j) : j.val ≠ i.val :=
  fun e => h.ne (Subtype.ext e.symm)

omit [Fintype Ω] [DecidableEq Ω] in
theorem vacant_ne (r : Vacant o) (i : ↥o) : r.val ≠ i.val :=
  fun e => r.prop (e.symm ▸ i.prop)

def TwoIndex.tail (h : TwoIndex i j) (D₀ : Type) :
    ({l // l ≠ i.val} → D₀) ≃ (Vacant o → D₀) × D₀ where
  toFun g := (fun r => g ⟨r.val,vacant_ne r i⟩,g ⟨j.val,h.diff⟩)
  invFun f k := if e : k.val ∈ o then f.2 else f.1 ⟨k.val,e⟩
  left_inv g := by
    funext k
    by_cases e : k.val ∈ o
    · simp only [dite_eq_left e]
      rcases h.all ⟨k.val,e⟩ with a|a
      · exact (k.prop (congrArg Subtype.val a)).elim
      · exact congrArg g (Subtype.ext (congrArg (fun x : ↥o => x.val) a.symm))
    · exact dite_eq_right e
  right_inv f := by
    apply Prod.ext
    · funext r
      exact dite_eq_right r.prop
    · exact dite_eq_left j.prop

omit [Fintype Ω] [Fintype D₀] in
theorem TwoIndex.combine (h : TwoIndex i j) (a : D₀) (g : {l // l ≠ i.val} → D₀) :
    (h.chart D₀).symm ((a,(h.tail D₀ g).2),(h.tail D₀ g).1) =
      (Sketch.splitAt i.val D₀).symm (a,g) := by
  apply (h.chart D₀).symm_apply_eq.mpr
  have eq (x : Ω → D₀) : h.chart D₀ x =
      (((Sketch.splitAt i.val D₀ x).1,(h.tail D₀ (Sketch.splitAt i.val D₀ x).2).2),
        (h.tail D₀ (Sketch.splitAt i.val D₀ x).2).1) := rfl
  rw [eq,Equiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [Fintype Ω] in
theorem TwoIndex.single (h : TwoIndex i j) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (g : {l // l ≠ i.val} → D₀) :
    h.source b₀ u (h.tail D₀ g) = reframe (Sketch.splitAt i.val D₀) b₀ u g := by
  simp only [source,reframe,h.combine]

end

/-! The unused input can be bounded by reversing the two-input chart. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

omit [Fintype Ω] [Fintype D₀] in
theorem TwoIndex.flip (h : TwoIndex i j) (a b : D₀) (r : Vacant o → D₀) :
    (h.chart D₀).symm ((a,b),r) = (h.swap.chart D₀).symm ((b,a),r) := by
  have e (x : Ω → D₀) : h.chart D₀ x =
      (((h.swap.chart D₀ x).1.2,(h.swap.chart D₀ x).1.1),(h.swap.chart D₀ x).2) := rfl
  apply (h.chart D₀).symm_apply_eq.mpr
  rw [e,Equiv.apply_symm_apply]

theorem TwoIndex.across (h : TwoIndex i j)
    (flat : SliceFlat (h.swap.source b₀ u) a) : Across (h.source b₀ u) a := by
  intro f
  have r := flat.right (lin b₀ f)
  rw [lin_norm,Fintype.sum_prod_type] at r
  refine le_trans (le_of_eq ?_) r
  refine sum_congr rfl fun y _ => ?_
  rw [pair_norm b₀]
  refine sum_congr rfl fun k _ => ?_
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,source,lin,pack_at,h.flip]

end

end Moving
end Front
end BGT.Gap.Power.Rotations

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace Moving
set_option maxHeartbeats 1150000
set_option maxRecDepth 3400
variable {indexDim : ℕ} [Θ : Zone indexDim]

/-! The one-slot operator bounds apply directly to any moving family on two slots. -/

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

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

variable {y : A₀ → E ⊗[ℝ] E}

omit [DecidableEq (Rot E)] in
theorem slot_acts {g : A₀ → E →L[ℝ] E} (dp : 0 < (finrank ℝ E:ℝ))
    (h : (finrank ℝ E:ℝ) * ‖slotCov univ g‖ ≤ 3) (w : E) :
    ∑ j, ‖g j w‖^2 ≤ (3/(finrank ℝ E:ℝ))*‖w‖^2 := by
  rw [← slot_sq,sq]
  rw [mul_comm] at h
  refine (real_inner_le_norm _ _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ dp).mpr h) (norm_nonneg _))) (norm_nonneg _)

theorem Selected.moving_slots (d : Selected t k (t^(indexDim+3992*Θ.u)) s B J K η i u P)
    (z : FieldData t p s B J K η) (stop : k+1 ≤ t)
    (ext : RetainedX t k i u B J K η P C)
    (size : ∑ j, ‖y j‖^2 ≤ 1)
    (move : moves (relatives u B) (fun U => congrIsometry U U) y
      (pairScale t * rankTime t k η i)) :
    SliceFlat (clip Cᗮ ∘ y) (3/(finrank ℝ E:ℝ)) := by
  have dec : Decomposes (mat (raw y)) univ y := by
    intro v w
    rw [raw_at,sum_inner]
    simp only [real_inner_smul_left]
  obtain ⟨big,dim,hi⟩ := pair_room z.big z.wide
  have h := z.big
  have b : 6000001 ≤ t := by omega
  have p := power_pos b (indexDim-220000*Θ.v+3992*Θ.u)
  have room := (power_mono b (by have := Θ.shape;omega : (indexDim-220000*Θ.v+3992*Θ.u) ≤ ((indexDim-160*Θ.u):ℕ))).trans
    (show power t (indexDim-160*Θ.u) ≤ (finrank ℝ E:ℝ) from Nat.cast_le.mpr z.high.le)
  have dp := p.trans_le room
  have time := (rank_adjacent z.big z.room.2.1.le d.step stop).1
  have fee := (pair_budget big ((Nat.cast_le.mpr z.dim).trans dim) hi p room time).1
  obtain ⟨l,r⟩ := d.pair_slots z le_rfl stop ext dec size (move.comm size) fee (subset_refl _)
  rw [← slot_lg univ (fun j => squash Cᗮ (y j))] at l
  rw [← slot_rg univ (fun j => squash Cᗮ (y j))] at r
  constructor
  · intro w
    simp only [Function.comp_apply,clip_apply,mat_vec]
    exact slot_acts dp l w
  intro w
  simp only [Function.comp_apply,clip_apply,mat_vec]
  exact slot_acts dp r w

end

/-! Masking both inputs amounts to retaining a subset of the already projected slices. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {z₀ : Finset D₀}

omit [Fintype Ω] in
theorem TwoIndex.pair (h : TwoIndex i j) : o = {j.val,i.val} := by
  ext l
  rw [mem_insert,mem_singleton]
  constructor
  · intro l₀
    rcases h.all ⟨l,l₀⟩ with e|e
    · exact Or.inr (congrArg Subtype.val e)
    · exact Or.inl (congrArg Subtype.val e)
  rintro (rfl|rfl)
  · exact j.prop
  exact i.prop

omit [Fintype Ω] [Fintype D₀] [FiniteDimensional ℝ E] in
theorem TwoIndex.gate (h : TwoIndex i j) (z₀ : Finset D₀) (v : (Ω → D₀) → E)
    (x : Ω → D₀) :
    screened z₀ o v x = Sketch.gate z₀ (x j) • screened z₀ {i.val} v x := by
  have a : j.val ∉ ({i.val} : Finset Ω) := by simp [h.diff]
  have e : walshMask z₀ o x = Sketch.gate z₀ (x j) * walshMask z₀ {i.val} x := by
    unfold walshMask
    exact (congrArg (fun l : Finset Ω => ∏ k ∈ l, Sketch.gate z₀ (x k)) h.pair).trans
      (prod_insert a)
  rw [screened,e,mul_smul]
  rfl

omit [Fintype Ω] [FiniteDimensional ℝ E] in
theorem TwoIndex.masked (h : TwoIndex i j) (z₀ : Finset D₀) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : (Ω → D₀) → E) (g : {l // l ≠ i.val} → D₀) :
    h.source b₀ (screened z₀ o u) (h.tail D₀ g) =
      Sketch.gate z₀ (g ⟨j.val,h.diff⟩) •
        reframe (Sketch.splitAt i.val D₀) b₀ (screened z₀ {i.val} u) g := by
  have a (l : D₀) : (Sketch.splitAt i.val D₀).symm (l,g) j.val = g ⟨j.val,h.diff⟩ :=
    congrArg (fun e => e.2 ⟨j.val,h.diff⟩) ((Sketch.splitAt i.val D₀).apply_symm_apply (l,g))
  rw [h.single]
  simp only [reframe,pack,h.gate z₀ u,a,smul_sum,TensorProduct.smul_tmul,tmul_smul]

end

/-! The marginal operator bounds persist after compressing the other input. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {z₀ : Finset D₀}

theorem TwoIndex.project (h : TwoIndex i j) (al : Aligned b₀ z₀ C)
    (flat : SliceFlat (clip Cᗮ ∘ reframe (Sketch.splitAt i.val D₀) b₀ u) a) :
    SliceFlat (h.source b₀ (screened z₀ o (Cᗮ.starProjection ∘ u))) a := by
  have sub (g : {l // l ≠ i.val} → D₀) :
      h.source b₀ (screened z₀ o (Cᗮ.starProjection ∘ u)) (h.tail D₀ g) =
        Sketch.gate z₀ (g ⟨j.val,h.diff⟩) •
          (clip Cᗮ ∘ reframe (Sketch.splitAt i.val D₀) b₀ u) g := by
    rw [h.masked,one_mask al]
  constructor
  · intro v
    rw [← (h.tail D₀).sum_comp]
    refine le_trans (sum_le_sum fun g _ => ?_) (flat.left v)
    rw [sub,Sketch.gate]
    split
    · rw [one_smul]
    simp
  intro v
  rw [← (h.tail D₀).sum_comp]
  refine le_trans (sum_le_sum fun g _ => ?_) (flat.right v)
  rw [sub,Sketch.gate]
  split
  · rw [one_smul]
  simp

end

/-! Move a projection through the two tensor factors without any loss depending on dimension. -/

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

variable [FiniteDimensional ℝ F]

theorem front_error (A : E →L[ℝ] E) (h : ‖A‖ ≤ 1) (V : Rot E) (U : Rot F)
    (X Y : E ⊗[ℝ] F) :
    ‖firstOp A X - congrIsometry V U (firstOp A Y)‖ ≤
      ‖X-congrIsometry V U Y‖ + commError A V * ‖Y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (firstOp A (congrIsometry V U Y)) _).trans ?_
  rw [← first_sub,first_interchange]
  exact add_le_add ((first_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h))
    ((first_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map];rfl))

omit [FiniteDimensional ℝ E] in
theorem swap_action (V : Rot E) (v : E ⊗[ℝ] E) :
    commIsometry ℝ E E (congrIsometry V V v) =
      congrIsometry V V (commIsometry ℝ E E v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]

theorem clip_sides (Q : Submodule ℝ E) (v : E ⊗[ℝ] E) :
    clip Q v = firstOp Q.starProjection
      (commIsometry ℝ E E (firstOp Q.starProjection (commIsometry ℝ E E v))) := by
  apply mat_injective
  rw [clip_apply,mat_vec]
  ext x
  rw [first_apply,mat_swap,first_adjoint,mat_swap,adjoint_adjoint]
  rfl

theorem clip_error (Q : Submodule ℝ E) (V : Rot E) (v : E ⊗[ℝ] E) :
    ‖clip Q (congrIsometry V V v)-congrIsometry V V (clip Q v)‖ ≤
      2*commError Q.starProjection V * ‖v‖ := by
  rw [clip_sides,clip_sides]
  refine (front_error _ Q.starProjection_norm_le _ _ _ _).trans ?_
  rw [← swap_action,← map_sub,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,two_mul,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    ((first_contract _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)) (commError_nonneg _ _))
  rw [swap_action,first_interchange]
  exact (first_norm _ _).trans_eq (by
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    rfl)

end

/-! A one-slot screen costs twice the original commutator in operator norm on matrix space. -/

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

theorem clip_comm (Q : Submodule ℝ E) (V : Rot E) :
    commError (clip Qᗮ) (congrIsometry V V) ≤ 2*commError Q.starProjection V := by
  have e : commError Qᗮ.starProjection V = commError Q.starProjection V := by
    rw [commError,commError,show Qᗮ.starProjection = 1-Q.starProjection from
      Q.starProjection_orthogonal,sub_mul,one_mul,mul_sub,mul_one]
    rw [show (op V-Q.starProjection*op V)-(op V-op V*Q.starProjection) =
      -(Q.starProjection*op V-op V*Q.starProjection) by abel,norm_neg]
  refine opNorm_le_bound _ (mul_nonneg (by norm_num) (commError_nonneg _ _)) ?_
  intro x
  rw [← e]
  exact clip_error Qᗮ V x

theorem first_packed [FiniteDimensional ℝ F] {Y : Type} [Fintype Y]
    (c : OrthonormalBasis Y ℝ F) (A : E →L[ℝ] E) (x : Y → E) :
    pack c (A ∘ x) = firstOp A (pack c x) := by
  apply mat_injective
  ext y
  rw [first_apply,← c.sum_repr' y]
  simp only [map_sum,map_smul,pack_at,Function.comp_apply]

end

/-! One full reframe gives the motion of the screened tensor with the original number of inputs. -/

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

variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {o : Finset Ω} {u : (Ω → D₀) → E} {e : (Ω → D₀) ≃ A₀ × B₀}
    {g : A₀ → B₀ → E}

variable {i₀ j₀ k₀ : Ω} {z : A₀ → E ⊗[ℝ] E}
    {b₀ : OrthonormalBasis D₀ ℝ E}

open CutGram
variable {tag : Ω} {L : (Vacant {tag} → D₀) ≃ A₀}

variable {i j : ↥o}

variable [DecidableEq D₀] {z₀ : Finset D₀}

variable [FiniteDimensional ℝ F]

theorem motion_regroup (b₀ : OrthonormalBasis D₀ ℝ E) (u : (Ω → D₀) → E)
    (V : Rot E) (k : Ω) (c : OrthonormalBasis ({l // l ≠ k} → D₀) ℝ F) :
    motion b₀ u V = ‖slice (Sketch.splitAt k D₀) b₀ c u -
      congrIsometry (congrIsometry V V) (liftRot b₀ c V) (slice (Sketch.splitAt k D₀) b₀ c u)‖ := by
  unfold motion
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((displacement b₀ (rowBasis Ω D₀) u V).trans (slice_displacement k b₀ c u V).symm)

theorem motion_mask (al : Aligned b₀ z₀ C) (en : ∑ j, ‖u j‖^2 ≤ 1)
    (V : Rot E) (k : Ω) (c : OrthonormalBasis ({l // l ≠ k} → D₀) ℝ F) :
    motion b₀ (screened z₀ {k} (Cᗮ.starProjection ∘ u)) V ≤
      motion b₀ u V + 2*commError C.starProjection V := by
  have p : ‖pack c (reframe (Sketch.splitAt k D₀) b₀ u)‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow,pack_norm,reframe_total]
    exact en
  rw [motion_regroup b₀ _ V k c,motion_regroup b₀ u V k c,slice,one_mask al,
    first_packed,slice]
  refine (front_error _ (clip_norm _) _ _ _ _).trans (add_le_add le_rfl ?_)
  exact (mul_le_of_le_one_right (commError_nonneg _ _) p).trans (clip_comm C V)

end

/-! Two successive one-input projections realize the screen on three slots. -/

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

variable {A₀ B₀ : Type} [Fintype A₀] [Fintype B₀] {tag : Ω} {o : Finset Ω}
  {L₀ : (Vacant {tag} → D₀) ≃ A₀} {z₁ : A₀ → E ⊗[ℝ] E}

omit [DecidableEq (Rot E)] [Nonempty D₀] in
theorem Steady.mask (mov : Steady D b₀ x δ) (en : ∑ l, ‖x l‖^2 ≤ 1)
    (al : Aligned b₀ z₀ C) (fix : Fixed D id C.starProjection ε) (k : Ω) :
    Steady D b₀ (screened z₀ {k} (Cᗮ.starProjection ∘ x)) (δ+4*ε) := by
  intro V hv
  have a := motion_mask al en V k (rowBasis {l // l ≠ k} D₀)
  have d : commError C.starProjection V ≤ ε := fix V hv
  linarith only [a,d,mov V hv]

omit [DecidableEq (Rot E)] [Nonempty D₀] in
theorem masked_energy (C : Submodule ℝ E) (o : Finset Ω) (z₀ : Finset D₀)
    (x : (Ω → D₀) → E) :
    ∑ l, ‖screened z₀ o (Cᗮ.starProjection ∘ x) l‖^2 ≤ ∑ l, ‖x l‖^2 := by
  refine sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [screened,norm_smul,Function.comp_apply]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (Cᗮ.norm_starProjection_apply_le _)
  rw [walshMask,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => by rw [gate];split <;> simp)

omit [DecidableEq (Rot E)] [Nonempty D₀] [Fintype Ω] [Fintype D₀] in
theorem two_masks (C : Submodule ℝ E) (z₀ : Finset D₀) (x : (Ω → D₀) → E)
    (a b : Ω) (n : a ≠ b) :
    screened z₀ {a,b} (Cᗮ.starProjection ∘ x) =
      screened z₀ {a} (Cᗮ.starProjection ∘ screened z₀ {b} (Cᗮ.starProjection ∘ x)) := by
  funext f
  simp only [screened,walshMask,prod_insert (show a ∉ ({b} : Finset Ω) by simp [n]),
    prod_singleton,Function.comp_apply,map_smul,mul_smul,
    starProjection_eq_self_iff.mpr (proj_mem Cᗮ (x f))]

omit [DecidableEq (Rot E)] [Nonempty D₀] in
theorem Steady.twice (mov : Steady D b₀ x δ) (en : ∑ l, ‖x l‖^2 ≤ 1)
    (al : Aligned b₀ z₀ C) (fix : Fixed D id C.starProjection ε)
    (size : o.card = 2) (le : δ ≤ ε) (p : 0 ≤ ε) :
    Steady D b₀ (screened z₀ o (Cᗮ.starProjection ∘ x)) (20*ε) := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp size
  rw [two_masks C z₀ x a b n]
  exact ((mov.mask en al fix b).mask ((masked_energy _ _ _ _).trans en) al fix a).relax
    (by linarith only [le,p])

end

end Moving
end Front
end BGT.Gap.Power.Rotations
