/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTwentySeventhMotionNorm

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
namespace TwentySeventh

/-! Lifting words and separated sets through an isometric representation. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}

omit [FiniteDimensional ℝ E]

theorem image_word [DecidableEq (Rot E)] (Φ : G →* Rot E) (h : 1 ∈ W₁)
    (s : ∀ g ∈ W₁, g⁻¹ ∈ W₁) (r : W₂ ⊆ W₁)
    (x : X ∈ (symmetric (W₂.image Φ))^p) : ∃ g ∈ W₁^p, Φ g = X := by
  induction p generalizing X with
  | zero =>
    simp only [pow_zero,Finset.mem_one] at x
    exact ⟨1,by simp,(map_one Φ).trans x.symm⟩
  | succ p ih =>
    rw [pow_succ] at x ⊢
    obtain ⟨Y,a,Z,b,rfl⟩ := mem_mul.mp x
    obtain ⟨g,u,rfl⟩ := ih a
    have w : ∃ k ∈ W₁, Φ k = Z := by
      rcases mem_insert.mp b with rfl|l
      · exact ⟨1,h,map_one _⟩
      rcases mem_union.mp l with l|l
      · obtain ⟨k,q,rfl⟩ := mem_image.mp l
        exact ⟨k,r q,rfl⟩
      obtain ⟨V,k,rfl⟩ := Finset.mem_inv.mp l
      obtain ⟨j,e,rfl⟩ := mem_image.mp k
      exact ⟨j⁻¹,s _ (r e),map_inv _ _⟩
    obtain ⟨k,t,rfl⟩ := w
    exact ⟨g*k,mul_mem_mul u t,map_mul _ _ _⟩

omit [DecidableEq G] in
theorem image_apart [DecidableEq (Rot E)]
    (e : ∀ g h, D₀.d g h = ‖op (Φ g)-op (Φ h)‖)
    (p : 0 ≤ δ) (w : Phases.Apart D₀ δ W₂) :
    (W₂.image Φ).card = W₂.card ∧ UDSeparated (W₂.image Φ) δ := by
  constructor
  · apply card_image_of_injOn
    intro g a h b z
    by_contra ne
    have r := w g a h b ne
    rw [e,z,sub_self,norm_zero] at r
    exact p.not_gt r
  intro X x Y y ne
  obtain ⟨g,a,rfl⟩ := mem_image.mp x
  obtain ⟨h,b,rfl⟩ := mem_image.mp y
  exact (w g a h b (fun c => ne (congrArg Φ c))).trans_eq (e g h)

end

/-! Obtain the one-band packing step from a bound on covered products. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}

theorem image_step {H q' : ℕ} (e : ∀ g h, D₀.d g h = ‖op (Φ g)-op (Φ h)‖)
    (g : CoveredProducts p n (2^H) q') (d : finrank ℝ E ≤ n)
    (v : δ ≤ ((p:ℝ)^100)⁻¹) :
    D₀.Step p δ H q' := by
  classical
  intro S h s net W sub sep
  obtain ⟨T,_,size,cov⟩ := net
  obtain ⟨card,ap⟩ := image_apart e (by norm_num) sep
  rw [← card]
  apply le_of_lt
  refine g _ (T.image (fun x => op (Φ x))) d (card_image_le.trans size) ap ?_
  intro X x
  obtain ⟨u,a,rfl⟩ := image_word Φ h s sub x
  obtain ⟨y,b,l⟩ := cov u a
  exact ⟨op (Φ y),mem_image_of_mem _ b, (e u y).symm.le.trans (l.trans v)⟩

theorem one_band_step [DecidableEq ι] [DecidableEq (BandGroup e π₀)]
    (b : κ) (g : CoveredProducts p n (2^H) q) (d : (bandSet π₀ b).card ≤ n)
    (v : δ ≤ ((p:ℝ)^100)⁻¹) :
    ((bandMotion e π₀).gauge (motion_stable e π₀ b)).Step p δ H q := by
  let F : BandGroup e π₀ →* Rot (axis e (bandSet π₀ b)) :=
    { toFun := fun h => h b, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact image_step (Φ:=F) (fun x y => motion_restrict x y b) g
    ((axis_rank _ _).le.trans d) v

end

/-! Numerical input to the finite counting theorem on an orthogonal direct sum. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

open Growth.Sieve.Phases
variable {G : Type} [Group G] [DecidableEq G] {W₁ W₂ : Finset G}
  {Φ : G →* Rot E} {D₀ : Gauge G}

structure BandPlan (d n : ℕ) where
  a : ℝ
  b : ℝ
  c : ℝ
  η : ℝ
  t : ℕ
  k : ℕ
  j : ℕ
  l : ℕ
  e : ℕ
  J : ℕ
  h : ℕ
  z : ℕ
  N : ℕ
  p : ℕ
  u : ℕ
  w : ℕ
  v : ℕ
  H : ℕ → ℕ
  K : ℕ → ℕ
  q : ℕ → ℕ
  hc : 0 < c
  ha : 0 ≤ a
  hb : 0 ≤ b
  small : 2*(b+2*a) < c^2
  many : 2 < (t:ℝ)*c^2
  budget : (d:ℝ) ≤ k*a
  jk : 0 < j
  scale : (k:ℝ) ≤ (j:ℝ)^2*c
  dyadic : l = 2^e
  dim : (d:ℝ)^2 ≤ 2^l
  enough : 128*(l:ℝ)^2 ≤ J*b^2
  eta : 0 ≤ η
  pos : 0 < J
  blocks : d ≤ 2^h
  fit : t*(1+4*(h+z)) ≤ N
  precision : (4^N*(2*η))^2 ≤ b/2
  depth : (2*Phases.pulse z)^2 ≤ c
  hp : 0 < p
  hw : 0 < w
  grid : (d:ℝ) ≤ (w:ℝ)^2 * (27*c)
  last : 2^(v*4)*(8*w+1)^(d^2) < 2^(q u)
  cost : ∀ i < u, 2*(2^(v*4)*(8*(k+1)*j+1)^k) < 2^(H i)
  price : ∀ i < u, K i ≤ H i
  saving : ∀ i < u, (2*J)^(2*t)*H i ≤ q i
  fine : η ≤ ((p:ℝ)^100)⁻¹
  step : ∀ i < u, CoveredProducts p n (2^(K i)) (q (i+1))

def BandPlan.span {d n : ℕ} (B : BandPlan d n) := (4^B.N*B.p)^B.u

theorem BandPlan.miss {d n r : ℕ} (B : BandPlan d n) (h : (r:ℝ) ≤ B.c*d) :
    (2*Phases.pulse B.z)^2*d + 4*r ≤ (27*B.c)*d := by
  linarith only [h,mul_le_mul_of_nonneg_right B.depth (Nat.cast_nonneg (α:=ℝ) d),
    Nat.cast_nonneg (α:=ℝ) r]

end

/-! Apply finite backward counting to the action on all the light bands. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

open Growth.Sieve RealBlocks Matrix
open scoped Matrix

variable [DecidableEq ι]

open Growth.Sieve.Phases
variable {s₁ s₂ : Finset (BandGroup e π₀)} {d : ℕ}

theorem BandPlan.ascend [DecidableEq (BandGroup e π₀)] [Nonempty ι]
    (plan : BandPlan d n) (dim : Fintype.card ι = d)
    (miss : ((bandLoss π₀ n).card:ℝ) ≤ plan.c*d)
    (one : 1 ∈ s₁) (sym : ∀ x ∈ s₁, x⁻¹ ∈ s₁)
    (loc : ∀ U ⊆ s₁^plan.span,
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖) →
      (∀ x ∈ U, ∀ y ∈ U, ‖vec (bandOp e π₀ x-bandOp e π₀ y)‖^2 ≤ (27*plan.c)*d) →
      U.card ≤ 2^(plan.v*4))
    (sub : s₂ ⊆ s₁)
    (sep : ∀ x ∈ s₂, ∀ y ∈ s₂, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖) :
    s₂.card < 2^(plan.q 0) := by
  subst d
  let F := bandMotion e π₀
  refine F.from_blocks (Q:=bandSet π₀) (r:=lightIds π₀ n)
    (q:=plan.q) (K:=plan.K) (H:=plan.H)
    one sym (motion_stable e π₀) plan.hc plan.ha plan.hb plan.small plan.many
    plan.budget plan.jk plan.scale plan.dyadic plan.dim plan.enough plan.eta plan.pos
    ((band_id_bound _ _).trans plan.blocks) plan.fit plan.precision
    (plan.miss miss) ?_ plan.hp plan.hw plan.grid plan.last plan.cost plan.price
    plan.saving ?_ sub ?_
  · intro U hu ap sm
    apply loc U hu
    · intro x hx y hy ne
      rw [← motion_norm];exact ap x hx y hy ne
    · intro x hx y hy
      rw [← motion_square];exact sm x hx y hy
  · intro i hi b hb
    exact one_band_step b (plan.step i hi) (mem_filter.mp hb).2 plan.fine
  · intro x hx y hy ne
    rw [motion_norm];exact sep _ hx _ hy ne

end

/-! Comparing corrected matrices in operator and Hilbert--Schmidt distance. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

theorem Tracks.norm (u : Tracks e π₀ X g₁ δ) (p : 0 ≤ δ) :
    ‖op X-bandOp e π₀ g₁‖ ≤ dR E^2 * δ := by
  unfold dR
  rw [finrank_eq_card_basis e.toBasis]
  apply entry_bound e _ p
  intro i j
  have z : ‖⟪e i,(op X-bandOp e π₀ g₁) (e j)⟫‖ ≤ ‖e i‖*‖(op X-bandOp e π₀ g₁) (e j)‖ :=
    norm_inner_le_norm _ _
  rw [Real.norm_eq_abs,e.orthonormal.norm_eq_one,one_mul] at z
  refine z.trans ?_
  let v : axis e (bandSet π₀ (π₀ j)) := ⟨e j,band_axis e π₀ j⟩
  change ‖op X (e j)-bandOp e π₀ g₁ (v:E)‖ ≤ _
  rw [band_op_on]
  have a := u (π₀ j) v
  exact a.trans_eq (by change δ*‖e j‖ = _;rw [e.orthonormal.norm_eq_one,mul_one])

omit [FiniteDimensional ℝ E] in
theorem matrix_compare {N₁ N₂ : E →L[ℝ] E} (h : ‖M-N₁‖ ≤ δ) (w : ‖N-N₂‖ ≤ δ) :
    ‖M-N‖ ≤ ‖N₁-N₂‖+2*δ := by
  have a := (norm_sub_le_norm_sub_add_norm_sub M N₁ N).trans
    (add_le_add h (norm_sub_le_norm_sub_add_norm_sub N₁ N₂ N))
  rw [norm_sub_rev N₂ N] at a
  linarith only [a,w]

theorem hs_compare {N₁ N₂ : E →L[ℝ] E} (h : ‖M-N₁‖ ≤ δ) (w : ‖N-N₂‖ ≤ δ) :
    ‖vec (M-N)‖^2 ≤ 2*‖vec (N₁-N₂)‖^2 + 8*dR E*δ^2 := by
  have e : M-N = (N₁-N₂) + ((M-N₁)-(N-N₂)) := by abel
  have a := (norm_sub_le (M-N₁) (N-N₂)).trans (add_le_add h w)
  rw [e,vec_add]
  refine (norm_pair_sq _ _).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left ((vec_bound _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a 2)
      (Nat.cast_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold dR
  exact le_of_eq (by ring)

end

/-! Lifting a whole product to a product of the original normal words. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

omit [DecidableEq (Rot E)]

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

def HasLifts (e : OrthonormalBasis ι ℝ E) (π₀ : ι → κ)
    (s : Finset (BandGroup e π₀)) (A T : Finset (Rot E)) (n : ℕ) (δ : ℝ) :=
  ∀ g ∈ s, ∃ X, AtMost A T n X ∧ Tracks e π₀ X g δ

omit [FiniteDimensional ℝ E]

theorem HasLifts.pow (h : HasLifts e π₀ s₁ A₁ T n δ) (l : ℕ) :
    HasLifts e π₀ (s₁^l) A₁ T (l*n) ((l:ℝ)*δ) := by
  induction l with
  | zero =>
    intro g x
    simp only [pow_zero,Finset.mem_one] at x
    subst g
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact ⟨1,AtMost.one _ _ _,Tracks.id _ _⟩
  | succ l ih =>
    intro g x
    rw [pow_succ] at x
    obtain ⟨f,a,g,b,rfl⟩ := mem_mul.mp x
    obtain ⟨X,i,j⟩ := ih _ a
    obtain ⟨Y,v,w⟩ := h _ b
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ⟨X*Y,i.mul v,j.mul w⟩

def withReverse {G : Type} [Group G] [DecidableEq G] (s : Finset G) :=
  insert 1 (s ∪ s⁻¹)

theorem HasLifts.sym (h : HasLifts e π₀ s₁ A₁ T n δ) (p : 0 ≤ δ) :
    HasLifts e π₀ (withReverse s₁) A₁ T n δ := by
  intro g x
  rcases mem_insert.mp x with rfl|x
  · exact ⟨1,AtMost.one _ _ _,(Tracks.id _ _).increase p⟩
  rcases mem_union.mp x with x|x
  · exact h _ x
  obtain ⟨f,y,rfl⟩ := Finset.mem_inv.mp x
  obtain ⟨X,u,w⟩ := h _ y
  exact ⟨X⁻¹,u.inv,w.inv⟩

end

/-! Uniform allowances for the local transfer through the full product length. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

def BandPlan.FitsCell (P : BandPlan d n) (t : ℕ) :=
  P.span ≤ heightN t 26231270 ∧ P.c ≤ 1/10^24 ∧
  P.η ≤ 1/10^12 ∧ 8*(tower t 26232603)⁻¹ ≤ P.η ∧ 10+P.η/2 ≤ 2^P.v*(P.η/2)

theorem BandPlan.span_pos (P : BandPlan d n) : 1 ≤ P.span := by
  have := P.hp
  exact pow_pos (mul_pos (by positivity) this) _

theorem cell_total_length (big : 120000000 ≤ t)
    (l : k ≤ heightN t 26231270) :
    k * (heightN t 26231270+heightN t 26231270) ≤ heightN t 26231937 := by
  have a := height_factor big (le_refl (heightN t 26231270)) (by decide)
    (by decide : 26231270 < 26231603) (by decide : 2 ≤ 80000)
  rw [← two_mul]
  refine (Nat.mul_le_mul (l.trans (height_le big (by decide : 26231270 ≤ 26231603))) a).trans ?_
  rw [← sq]
  exact height_raise big (by decide) (by omega)

theorem cell_correction (big : 120000000 ≤ t) (dim : d ≤ t^71300000)
    (l : k ≤ heightN t 26231270) :
    (d:ℝ)^2 * ((k:ℝ)*(2*(tower t 26235270)⁻¹)) ≤ (tower t 26232603)⁻¹ := by
  have a := inv_count big l (by decide) (by decide : 26231270 < 26233937)
    (by decide : 26233937 < 26235270) (by norm_num : (2:ℝ) ≤ 80000)
  rw [mul_comm 2 (k:ℝ),mul_assoc] at a
  refine (mul_le_mul_of_nonneg_left a (sq_nonneg (d:ℝ))).trans ?_
  refine inv_fee big (by decide) ?_
  simpa only [one_mul] using dim_fee big dim (by decide : 3 < 26232603)
    (by norm_num : (1:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)

end

/-! The local bound for families of corrected actions over every required length. -/

section
open Sketch
set_option exponentiation.threshold 4000000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}

open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}

variable {u : ℕ} {Q P : Submodule ℝ E} {T : Finset (Rot E)} {law : Law E}

open ContinuousLinearMap InnerProductSpace
variable {M N A₀ : E →L[ℝ] E} {x y v : E} {a b : ℝ}

variable {f g : I → E} {w₀ : I → ℝ} {V₁ V₂ : Rot E} {P₀ : E →L[ℝ] E}

variable {A₁ A₂ : Finset (Rot E)} {m L₁ L₂ : ℕ} {ε : ℝ}

open TensorProduct
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c₁ : ι → ℝ}

variable {κ : Type} [DecidableEq κ] {π₀ : ι → κ} {wt : ι → ℝ} {u₀ : κ}

variable {g₁ g₂ : BandGroup e π₀}

variable [DecidableEq (BandGroup e π₀)] {s₁ s₂ : Finset (BandGroup e π₀)}

variable {plan : BandPlan (finrank ℝ E) n}

omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E] in
theorem BandPlan.FitsCell.diameter (fit : plan.FitsCell t) (x : ℝ)
    (h : x ≤ 27*plan.c*(finrank ℝ E:ℝ)) :
    2*x+8*dR E*((tower t 26232603)⁻¹)^2 ≤ dR E/10^20 := by
  obtain ⟨_,a,b,l,_⟩ := fit
  have q := (inv_pos.mpr (tower_pos t 26232603)).le
  have u := pow_le_pow_left₀ q
    (show (tower t 26232603)⁻¹ ≤ 1/10^12 by linarith only [b,l]) 2
  change x ≤ 27*plan.c*dR E at h
  linarith only [h,mul_le_mul_of_nonneg_right a (dR_nonneg E),
    mul_le_mul_of_nonneg_left u (dR_nonneg E),dR_nonneg E]

theorem FieldDesign.band_cap (m : FieldDesign t p (relatives s B) T J K Q law η)
    (z : FieldData t p s B J K η) (fit : plan.FitsCell t)
    (w : HasLifts e π₀ s₁ ((relatives s B)^windowN t 26234603 η)
      T (heightN t 26231270+heightN t 26231270) (2*(tower t 26235270)⁻¹))
    (U : Finset (BandGroup e π₀)) (sub : U ⊆ s₁^plan.span)
    (sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → plan.η < ‖bandOp e π₀ x-bandOp e π₀ y‖)
    (small : ∀ x ∈ U, ∀ y ∈ U, ‖vec (bandOp e π₀ x-bandOp e π₀ y)‖^2 ≤
      (27*plan.c)*(finrank ℝ E:ℝ)) :
    U.card ≤ 2^(plan.v*4) := by
  have a := cell_correction z.big z.dim fit.1
  have l := cell_total_length z.big fit.1
  have g := w.pow plan.span
  have aux (x) (hx : x ∈ U) : ∃ Y, AtMost ((relatives s B)^windowN t 26234603 η)
      T (heightN t 26231937) Y ∧ ‖op Y-bandOp e π₀ x‖ ≤ (tower t 26232603)⁻¹ := by
    obtain ⟨Y,y,b⟩ := g x (sub hx)
    exact ⟨Y,y.weaken l (Subset.refl _), (b.norm (by
      have := tower_pos t 26235270;positivity)).trans a⟩
  choose! R c r using aux
  have h := fit.2.2.2.1
  refine m.local_count z U R c ?_ ?_ (by linarith only [h] :
    4*(tower t 26232603)⁻¹ ≤ plan.η/2) fit.2.2.2.2
  · intro x hx y hy
    exact (hs_compare (r x hx) (r y hy)).trans (fit.diameter _ (small _ hx _ hy))
  · intro x hx y hy ne
    have a := matrix_compare (M:=bandOp e π₀ x) (N:=bandOp e π₀ y)
      (N₁:=op (R x)) (N₂:=op (R y))
      ((norm_sub_rev _ _).le.trans (r x hx)) ((norm_sub_rev _ _).le.trans (r y hy))
    linarith only [a,h,sep _ hx _ hy ne,plan.eta]

end

end TwentySeventh
end Front
end BGT.Gap.Power.Rotations
