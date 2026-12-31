/- Growth project. Repeating the frame step on a decreasing sequence of conjugation radii.
   Apache-2.0. -/
module
public import PowerGap.BeyondMultiplicity

@[expose] public noncomputable section
namespace Growth.FrameIteration
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
open FrameImprovement
variable {B B₀ H F J : Submodule ℝ E} {η θ τ : ℝ}
open FrameSpace QuietBrackets
variable {T T₀ T₁ D M N H₀ H₁ d t b₀ : ℕ} {γ : ℝ}
theorem enlarge (l : Alphabet R) (e : i ≤ j) :
    ball R x₀ i ⊆ ball R x₀ j := by
  intro b h
  obtain ⟨g,hg,q⟩ := member.mp h
  exact member.mpr ⟨g,l.pad hg e,q⟩

theorem inside (l : Alphabet R)
    (h : x₀ ∈ (ball R y₀ i)^k) (e : j+i ≤ t) :
    ball R x₀ j ⊆ (ball R y₀ t)^k := by
  intro b m
  obtain ⟨g,hg,q⟩ := member.mp m
  rcases q with rfl|rfl|rfl
  · exact one_mem_pow (letters l).unit
  · exact rotate l hg e h
  exact ((letters l).power _).inv _ (rotate l hg e h)

theorem compose (l : Alphabet R)
    (h : x₀ ∈ (ball R y₀ i)^k) (e : j+i ≤ t) (b : g ∈ (ball R x₀ j)^n) :
    g ∈ (ball R y₀ t)^(k*n) := by
  rw [pow_mul]
  exact pow_subset_pow_left (inside l h e) b

theorem bound (l : Alphabet R) (h : x₀ ∈ R^i) (e : j+i+j ≤ t) :
    ball R x₀ j ⊆ R^t := by
  intro b m
  obtain ⟨g,hg,q⟩ := member.mp m
  rcases q with rfl|rfl|rfl
  · exact one_mem_pow l.unit
  · exact l.pad (spin_length l hg h) e
  exact (l.power _).inv _ (l.pad (spin_length l hg h) e)

omit [FiniteDimensional ℝ E] in
theorem weaken (h : Fit R U A B ε ρ) (l : X ⊆ R)
    (e : ε ≤ δ) (p : ρ ≤ τ) : Fit X U A B δ τ :=
  ⟨h.pos.trans e,fun _ u => (h.dev _ u).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _)),
    fun _ u _ y => (h.move _ (l u) _ y).trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))⟩

omit [FiniteDimensional ℝ E] in
theorem complete (h : Fit ((R^j).image (fun g => g*x₀*g⁻¹)) U A B ε ρ)
    (p : 0 ≤ ρ) : Fit (ball R x₀ j) U A B ε ρ := by
  refine ⟨h.pos,h.dev,?_⟩
  intro g u b y
  obtain ⟨z,hz,q⟩ := member.mp u
  have d := h.move _ (mem_image_of_mem _ hz) _ y
  rcases q with rfl|rfl|rfl
  · rw [map_one,map_one,sub_self,zero_apply,norm_zero]
    positivity
  · exact d
  let a := z*x₀*z⁻¹
  change ‖U a⁻¹ (A b)-A b‖ ≤ _
  rw [←(U a).norm_map,map_sub,double,mul_inv_cancel,map_one,norm_sub_rev]
  exact d
end Growth.FrameIteration
end
@[expose] public noncomputable section
namespace Growth.FrameIteration
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
open FrameImprovement
variable {B B₀ H F J : Submodule ℝ E} {η θ τ : ℝ}
open FrameSpace QuietBrackets
variable {T T₀ T₁ D M N H₀ H₁ d t b₀ : ℕ} {γ : ℝ}
def Depth (R : Finset Γ) (y : Γ) (j d i : ℕ) :=
  (ball R y (i*j))^(d^i)

structure Plan (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E)
    (y : Γ) (j d M D T : ℕ) (η τ δ γ : ℝ) : Prop where
  alpha : Alphabet R
  start : σ y ≠ 1
  many : 1 ≤ d
  rate : 0 ≤ γ ∧ γ ≤ 1
  pos : 0 ≤ δ
  nonneg : 0 ≤ η
  stop : 0 ≤ τ
  fast : η*γ^M ≤ τ
  safe : M*δ ≤ 1/4
  turn : ∀ i < M, ∀ x ∈ Depth R y j d i, σ x ≠ 1 →
    ∀ (B : Submodule ℝ E) (A : E →L[ℝ] E) (ε ρ : ℝ),
      ε ≤ 1 → τ < ρ → ρ ≤ η →
      Fit (ball R x (T+(M-i)*j)) U A B ε ρ →
      ∃ w ∈ (ball R x j)^d, σ w ≠ 1 ∧
        ∃ (C : E →L[ℝ] E) (B' : Submodule ℝ E), B' ≤ B ∧
          finrank ℝ B ≤ finrank ℝ B' + D ∧
          Fit (ball R w (T+(M-(i+1))*j)) U C B' (ε+δ) (ρ*γ)

theorem turn (h : Bank (ball R x₀ T₁) U π D₀ K W₀ ρ)
    (v : Limits c (finrank ℝ E) n k L₀ W₀ D₀.card)
    (f : Supply c (ball R x₀ T₁) (ball R x₀ t) (R^T₀) U σ p q j n m L₀ W₀)
    (o : 8 ≤ p) (r : (p:ℝ)^4 ≤ W₀)
    (a : Fit (ball R x₀ T₁) U A B ε ρ) (l : ε ≤ 1)
    (s : m*(4*k*finrank ℝ E) ≤ D*c.r) (y : ρ*W₀^3002000 ≤ δ) :
    ∃ w ∈ (ball R x₀ t)^(p^4), σ w ≠ 1 ∧
        ∃ (C : E →L[ℝ] E) (B' : Submodule ℝ E), B' ≤ B ∧
          finrank ℝ B ≤ finrank ℝ B'+D ∧
          Fit (ball R w T₀) U C B' (ε+δ) (ρ*(W₀^180)⁻¹) := by
  obtain ⟨w,u,d,C,B',z,e,b⟩ := FrameSpace.step h v f o r a l
  refine ⟨w,u,d,C,B',z,?_,?_⟩
  · apply (Nat.mul_le_mul_right_iff c.pos).mp
    rw [add_mul]
    exact e.trans (Nat.add_le_add_left s _)
  have p₀ := h.pos
  have u₀ := zero_lt_one.trans_le h.base.1
  exact weaken (complete b (by positivity)) (Finset.Subset.refl _) (add_le_add le_rfl y) le_rfl
end Growth.FrameIteration
end
@[expose] public noncomputable section
namespace Growth.FrameIteration
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
open FrameImprovement
variable {B B₀ H F J : Submodule ℝ E} {η θ τ : ℝ}
open FrameSpace QuietBrackets
variable {T T₀ T₁ D M N H₀ H₁ d t b₀ : ℕ} {γ : ℝ}
theorem iterate (h : Plan R σ U y₀ j d M D T η τ δ γ)
    (b : Quiet (ball R y₀ (T+M*j)) U B₀ η) (u : i ≤ M) :
    ∃ r ≤ i, ∃ x ∈ Depth R y₀ j d r, σ x ≠ 1 ∧
      ∃ B ≤ B₀, finrank ℝ B₀ ≤ finrank ℝ (B : Submodule ℝ E)+r*D ∧
        ∃ A : E →L[ℝ] E, Fit (ball R x (T+(M-r)*j)) U A B (r*δ) (η*γ^r) ∧
          (r = i ∨ η*γ^r ≤ τ) := by
  induction i with
  | zero =>
    refine ⟨0,le_rfl,y₀,?_,h.start,B₀,le_rfl,by simp,1,?_,.inl rfl⟩
    · rw [Depth,pow_zero,pow_one]
      exact QuietBrackets.base h.alpha
    simpa using b.first
  | succ i ih =>
    obtain ⟨r,t,x,z,n,B,f,s,A,e,o⟩ := ih (by omega)
    by_cases y : η*γ^r ≤ τ
    · exact ⟨r,by omega,x,z,n,B,f,s,A,e,.inr y⟩
    obtain rfl := o.resolve_right y
    have q : (r:ℝ)*δ ≤ 1 :=
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : r ≤ M)) h.pos).trans
        h.safe).trans (by norm_num)
    have l := h.turn r u x z n B A _ _ q (lt_of_not_ge y)
      (mul_le_of_le_one_right h.nonneg (pow_le_one₀ h.rate.1 h.rate.2)) e
    obtain ⟨w,m,d₀,C,B',g,v,k⟩ := l
    refine ⟨r+1,le_rfl,w,?_,d₀,B',g.trans f,?_,C,?_,.inl rfl⟩
    · rw [Depth,pow_succ,add_mul,one_mul]
      exact compose h.alpha z (by omega) m
    · rw [add_mul,one_mul]
      omega
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,←mul_assoc]
    exact k

theorem result (h : Plan R σ U y₀ j d M D T η τ δ γ)
    (b : Quiet (ball R y₀ (T+M*j)) U B₀ η) :
    ∃ x ∈ Depth R y₀ j d M, σ x ≠ 1 ∧ ∃ B ≤ B₀, finrank ℝ B₀ ≤
        finrank ℝ (B : Submodule ℝ E)+M*D ∧ ∃ (A : E →L[ℝ] E) (ε : ℝ),
          ε ≤ 1/4 ∧ Fit (ball R x T) U A B ε τ ∧ Quiet (ball R x T) U (output A B) (2*τ) := by
  obtain ⟨r,t,x,z,n,B,e,s,A,u,v⟩ := iterate h b le_rfl
  have a : (r:ℝ)*δ ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t) h.pos).trans h.safe
  have q : η*γ^r ≤ τ := v.elim (fun e => e.symm ▸ h.fast) id
  have g := weaken u (enlarge h.alpha (Nat.le_add_right ..)) le_rfl q
  refine ⟨x,?_,n,B,e,s.trans (Nat.add_le_add_left (Nat.mul_le_mul_right D t) _),A,_,a,
    g,g.result a h.stop⟩
  exact (letters h.alpha).pad (pow_subset_pow_left
    (enlarge h.alpha (Nat.mul_le_mul_right j t)) z) (Nat.pow_le_pow_right h.many t)
end Growth.FrameIteration
end


/- Growth project. Alternative between a good trial and a displaced vector.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FrameTrial
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
open FrameImprovement
variable {B B₀ H F J : Submodule ℝ E} {η θ τ : ℝ}
open FrameSpace QuietBrackets
variable {T T₀ T₁ D M N H₀ H₁ d t b₀ : ℕ} {γ : ℝ}
open FrameIteration
variable {T' : ℕ → ℕ} {η' : ℕ → ℝ}
 {Bad : Γ → ℕ → Submodule ℝ E → Prop}
def Obstruction (R : Finset Γ) (U : Γ →* Rot E) (y : Γ) (i : ℕ) (H : Submodule ℝ E)
    (θ : ℝ) : Prop :=
  ∃ g ∈ R^i, ∃ w : E, w ∈ frame U g H ∧ ‖w‖ ≤ 1 ∧ θ < ‖(op (U y)-1) w‖

theorem witness (p : 0 ≤ θ) (e : ¬Quiet (ball R y₀ i) U H θ) :
    Obstruction R U y₀ i H θ := by
  by_contra h
  apply e
  intro z hz
  obtain ⟨g,t,a⟩ := member.mp hz
  have k : ‖(op (U (g*y₀*g⁻¹))-1)*H.starProjection‖ ≤ θ := by
    rw [←QuietBrackets.action,←pull]
    apply opNorm_le_of_unit_norm p
    intro w q
    exact le_of_not_gt fun r => h ⟨g,t,_,(frame U g H).starProjection_apply_mem w,
      ((frame U g H).norm_starProjection_apply_le w).trans q.le,r⟩
  rcases a with rfl|rfl|rfl
  · simpa using p
  · exact k
  rw [CornerBounds.reverse]
  exact k

theorem cut_down (h : Quiet R U B ρ) (a : X ⊆ R) (b : H ≤ B) :
    Quiet X U H ρ := by
  intro g m
  have f := h g (a m)
  exact FrameSpace.quiet ((norm_nonneg _).trans f) (fun _ m' _ l => h.on (a m') (b l)) g m

structure Trial (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E) (y : Γ)
    (j d M D k l : ℕ) (T' : ℕ → ℕ) (η' : ℕ → ℝ)
    (τ δ γ θ : ℝ) (Bad : Γ → ℕ → Submodule ℝ E → Prop) : Prop where
  wide : finrank ℝ E < k*l
  positive : 0 ≤ θ
  price : ∀ i < k, 2*η' (i+1)+3*θ ≤ η' i
  space : ∀ i < k, 4*T' i+M*j ≤ T' (i+1)
  size : ∀ x i H, Bad x i H → M*D+l ≤ finrank ℝ H
  layer : ∀ i < k, FrameIteration.Plan R σ U y j d M D (4*T' i) (η' (i+1)) τ δ γ

def Done (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E) (y : Γ)
    (j d M k : ℕ) (T' : ℕ → ℕ) (τ θ : ℝ) (Bad : Γ → ℕ → Submodule ℝ E → Prop) :=
  ∃ i < k, ∃ x ∈ Depth R y j d M, σ x ≠ 1 ∧
    ∃ F : Submodule ℝ E, Quiet (ball R x (4*T' i)) U F (2*τ) ∧
      ∀ H ≤ Fᗮ, Bad x (4*T' i) H → Obstruction R U y (T' i) H θ
end Growth.FrameTrial
end
@[expose] public noncomputable section
namespace Growth.FrameTrial
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch
open Module Submodule Finset ContinuousLinearMap TensorProduct
open scoped RealInnerProductSpace Classical Pointwise
set_option maxHeartbeats 940000
set_option maxRecDepth 2400
set_option exponentiation.threshold 2000000000
variable {E Γ : Type} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Γ →* Rot E} {O : Rot E} {R : Finset Γ}
  {P : Submodule ℝ (E ⊗[ℝ] E)} {a b x y : E} {δ ε K s ρ : ℝ}
  {A C : E →L[ℝ] E} {z : E ⊗[ℝ] E} {g g' : Γ}
open MovingCenter AffineTracking FrameRows SteeringPrices
open Real (log)
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} {π : Γ → Λ} {D₀ : Finset Λ} {W₀ : ℝ}
open FramePrice WordReplacement ReplacementSeries CornerBounds
open ScaleCut TransportCuts
variable {G : Type} [Group G] {σ : Γ →* G} {X Y : Finset Γ}
  {Z : Submodule ℝ E} {p q j n m k i : ℕ} {L₀ : ℝ} {c : LeafPrices.Plan}
  {v w g₁ g₂ x₀ : Γ} {u z₀ : E}
open FrameMultiplicity MatrixDetection
variable {r l : ℕ} {a₁ b₁ y₀ : Γ}
open FrameImprovement
variable {B B₀ H F J : Submodule ℝ E} {η θ τ : ℝ}
open FrameSpace QuietBrackets
variable {T T₀ T₁ D M N H₀ H₁ d t b₀ : ℕ} {γ : ℝ}
open FrameIteration
variable {T' : ℕ → ℕ} {η' : ℕ → ℝ}
 {Bad : Γ → ℕ → Submodule ℝ E → Prop}
theorem Trial.next (h : Trial R σ U y₀ j d M D k l T' η' τ δ γ θ Bad)
    (u : i < k) (b : Quiet (ball R y₀ (T' (i+1))) U B₀ (η' (i+1))) :
    Done R σ U y₀ j d M k T' τ θ Bad ∨
      ∃ B : Submodule ℝ E, finrank ℝ B₀ + l ≤ finrank ℝ B ∧
        Quiet (ball R y₀ (T' i)) U B (η' i) := by
  have p := h.layer i u
  have d₀ := enlarge (x₀:=y₀) p.alpha (h.space i u)
  obtain ⟨x,m,e,B,g,r,A,ε,q,f,a⟩ := FrameIteration.result p
    (cut_down b d₀ le_rfl)
  by_cases j₀ : ∀ H ≤ (output A B)ᗮ, Bad x (4*T' i) H →
      Obstruction R U y₀ (T' i) H θ
  · exact .inl ⟨i,u,x,m,e,_,a,j₀⟩
  push Not at j₀
  obtain ⟨H,s,t,o⟩ := j₀
  have v := cut_down b (enlarge p.alpha (show T' i ≤ T' (i+1) by
    have := h.space i u
    omega)) g
  have w : Quiet (ball R y₀ (T' i)) U H θ :=
    of_not_not (fun e => o (witness h.positive e))
  obtain ⟨z,w⟩ := f.merge q s v w p.nonneg h.positive (h.price i u)
  have p₀ := h.size x _ H t
  exact .inr ⟨B ⊔ H,by rw [w];omega,z⟩

theorem Trial.run (h : Trial R σ U y₀ j d M D k l T' η' τ δ γ θ Bad)
    (p : 0 ≤ η' k) : Done R σ U y₀ j d M k T' τ θ Bad := by
  by_contra b
  have r (i : ℕ) (q : i ≤ k) :
      ∃ B : Submodule ℝ E, i*l ≤ finrank ℝ B ∧
        Quiet (ball R y₀ (T' (k-i))) U B (η' (k-i)) := by
    induction i with
    | zero =>
      refine ⟨⊥,by simp,?_⟩
      rw [Nat.sub_zero]
      apply FrameSpace.quiet p
      intro g hg x hx
      rw [show x = 0 from hx,map_zero,norm_zero,mul_zero]
    | succ i ih =>
      obtain ⟨B,t,a⟩ := ih (by omega)
      rw [show k-i=k-(i+1)+1 by omega] at a
      obtain ⟨H,z,v⟩ := (h.next (by omega) a).resolve_left b
      exact ⟨H,by rw [add_mul,one_mul];omega,v⟩
  obtain ⟨B,a,_⟩ := r k le_rfl
  exact h.wide.not_ge (a.trans B.finrank_le)
end Growth.FrameTrial
end

/- Growth project. Averaging a moved line and cutting off a previous space.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.AveragedLine
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
theorem through (l : HighCut C P B g) (e : ‖N*C‖ ≤ x) :
    ‖N*P.starProjection‖ ≤ x*g⁻¹*g⁻¹ := by
  have t := (norm_nonneg _).trans l.bound
  have p := (norm_nonneg _).trans e
  rw [←l.normalize,l.commutes (X:=C) rfl,←mul_assoc,←mul_assoc]
  exact (norm_mul_le ..).trans (mul_le_mul
    ((norm_mul_le ..).trans (mul_le_mul e l.bound (norm_nonneg _) p))
    l.bound (norm_nonneg _) (mul_nonneg p t))

omit [FiniteDimensional ℝ E] in
theorem line (I : Type) [Fintype I] [Nonempty I] (v : E) :
    cov (fun _ : I => v) = rankOne ℝ v v := by
  simp only [BottomTrace.cov,av,sum_const,card_univ,←Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (RotationMean.mass (I:=I)).ne']

theorem carry_line (c : Data (fun i => U (f i)) (fun _ : I => v) a g P C)
    (m : ∀ i, f i ∈ R) (o : (1:Γ) ∈ R) (l : ‖v‖ ≤ 1)
    (h : ‖N‖ ≤ 2) (p : 0 ≤ x) (q : ∀ y ∈ R^n, ‖N (U y v)‖ ≤ x) :
    ‖N*P.starProjection‖ ≤ (x+(1-a)^n*2)*g⁻¹*g⁻¹ := by
  obtain ⟨B,e⟩ := c.upper
  apply through e.toHighCut
  have t : (1:Rot E) ∈ R.image U := mem_image.mpr ⟨1,o,map_one U⟩
  have z := c.fixed
  rw [line] at z
  have y := carry (N:=N) (n:=n) z c.pos c.small (R.image U) t
    (fun i => mem_image_of_mem _ (m i)) p
  refine (y ?_).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (sub_nonneg.mpr c.small) _)))
  · intro O b
    rw [←image_pow] at b
    obtain ⟨u,r,rfl⟩ := mem_image.mp b
    rw [ContinuousLinearMap.mul_def,comp_rankOne,norm_rankOne]
    exact (mul_le_of_le_one_right (norm_nonneg _) l).trans (q u r)
  rw [norm_rankOne]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_of_le_one_right (norm_nonneg _) l).trans l)).trans h
end Growth.AveragedLine
end
@[expose] public noncomputable section
namespace Growth.AveragedLine
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
structure Price (d K a g δ η : ℝ) : Prop where
  number : 2*(d^2+d+1) ≤ K
  mass : 0 < a
  limit : a ≤ 1
  floor : 0 < g
  small : g ≤ 1
  high : 0 ≤ δ
  fit : 0 ≤ η
  turn : (d^2*g⁻¹)^2*(K*(4*d*a)) ≤ δ^2
  lost : K*(d^2*g) ≤ η^2

theorem average [Nontrivial E] (l : Alphabet R)
    (p : Price (finrank ℝ E) K a g δ η) (u : ‖v‖ ≤ 1) :
    ∃ H : Submodule ℝ E, ‖Hᗮ.starProjection v‖ ≤ η ∧
      Stays U H.starProjection R (K*δ) ∧
      ∀ (N : E →L[ℝ] E) (n : ℕ) (x : ℝ), ‖N‖ ≤ 2 → 0 ≤ x →
        (∀ y ∈ R^n, ‖N (U y v)‖ ≤ x) →
        ‖N*H.starProjection‖ ≤ (x+(1-a)^n*2)*g⁻¹*g⁻¹ := by
  obtain ⟨I,i,e,f,j,s⟩ := SampleBasis.sample (coeff U (fun _ => (0:E)))
    (show R.Nonempty from ⟨1,l.unit⟩) l.inv
  rw [MovingCenter.pair_rank] at j
  have t : (Fintype.card I:ℝ) ≤ K := le_trans (by exact_mod_cast j) p.number
  have w := MovingCenter.control s t 0
  obtain ⟨H,C,m⟩ := data (fun i => U (f i)) (fun _ : I => v) p.mass p.limit p.floor p.small
  refine ⟨H,?_,w.comm H.starProjection p.high ?_,fun _ _ _ h q r =>
    carry_line m s.mem l.unit u h q r⟩
  · let j := Classical.arbitrary I
    have := p.floor
    exact le_of_sq_le_sq ((m.jumps j).trans
      ((mul_le_mul_of_nonneg_right t (by positivity)).trans p.lost)) p.fit
  intro j
  have d := m.stays (fun _ => u) j
  simp only [one_pow,mul_one] at d
  have := p.mass
  exact le_of_sq_le_sq (d.trans (le_trans (by gcongr) p.turn)) p.high
end Growth.AveragedLine
end
@[expose] public noncomputable section
namespace Growth.AveragedLine
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
def residual (P H : Submodule ℝ E) := Pᗮ.starProjection * H.starProjection * Pᗮ.starProjection

theorem residual_quad (P H : Submodule ℝ E) (v : E) :
    quad v (residual P H) = ‖H.starProjection (Pᗮ.starProjection v)‖^2 := by
  change ⟪Pᗮ.starProjection (H.starProjection (Pᗮ.starProjection v)),v⟫ = _
  rw [inner_starProjection_left_eq_right,proj_sq]

theorem residual_cut (P H : Submodule ℝ E) (p : 0 < g) (q : g ≤ 1) :
    ∃ (W : Submodule ℝ E) (X : E →L[ℝ] E),
      Cut (residual P H) g W X ∧ W ≤ Pᗮ := by
  obtain ⟨W,X,c⟩ := cut
    (show adjoint (residual P H) = residual P H by
      rw [residual,transpose_mul,transpose_mul,proj_adj,proj_adj,mul_assoc]) p q
    (fun v => by rw [residual_quad];positivity)
  refine ⟨W,X,c,?_⟩
  have z (x : E) (h : x ∈ P) : W.starProjection x = 0 := by
    have a := c.floor x
    rw [residual_quad,starProjection_orthogonal_val,
      starProjection_eq_self_iff.mpr h,sub_self,map_zero,norm_zero,zero_pow (by decide)] at a
    exact norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq (by
      rw [zero_pow (by decide : 2 ≠ 0)]
      exact nonpos_of_mul_nonpos_right a p) le_rfl) (norm_nonneg _))
  intro w h
  rw [Submodule.mem_orthogonal']
  intro x hx
  nth_rw 1 [←starProjection_eq_self_iff.mpr h]
  rw [inner_starProjection_left_eq_right,z x hx,inner_zero_right]

theorem residual_bound (c : Cut (residual P H) g W X)
    (l : (finrank ℝ E:ℝ)*g ≤ t^2) (p : 0 ≤ t) :
    ‖Wᗮ.starProjection*Pᗮ.starProjection*H.starProjection‖ ≤ t := by
  rw [←adjoint.norm_map (Wᗮ.starProjection*Pᗮ.starProjection*H.starProjection),
    transpose_mul,transpose_mul,proj_adj,proj_adj,proj_adj]
  apply opNorm_le_of_unit_norm p
  intro x hx
  let z := Wᗮ.starProjection x
  change ‖H.starProjection (Pᗮ.starProjection z)‖ ≤ t
  apply le_of_sq_le_sq _ p
  rw [←residual_quad]
  change ⟪((residual P H)*Wᗮ.starProjection) x,z⟫ ≤ _
  apply (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  have a : ‖z‖ ≤ 1 := (Wᗮ.norm_starProjection_apply_le _).trans hx.le
  refine (mul_le_of_le_one_right (norm_nonneg _) a).trans ?_
  have u := ((residual P H)*Wᗮ.starProjection).le_of_opNorm_le c.lower x
  rw [hx,mul_one] at u
  exact u.trans l

theorem residual_lost (c : Cut (residual P H) g W X)
    (l : (finrank ℝ E:ℝ)*g ≤ t^2) (p : 0 ≤ t)
    (u : ‖v‖ ≤ 1) (e : ‖Hᗮ.starProjection v‖ ≤ η) :
    ‖Wᗮ.starProjection (Pᗮ.starProjection v)‖ ≤ t+η := by
  have r := (Wᗮ.starProjection*Pᗮ.starProjection*H.starProjection).le_of_opNorm_le
    (residual_bound c l p) v
  rw [←starProjection_add_starProjection_orthogonal (K:=H) v,map_add,map_add]
  exact (norm_add_le ..).trans (add_le_add (r.trans (mul_le_of_le_one_right p u))
    ((Wᗮ.norm_starProjection_apply_le _).trans ((Pᗮ.norm_starProjection_apply_le _).trans e)))
end Growth.AveragedLine
end
@[expose] public noncomputable section
namespace Growth.AveragedLine
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
theorem residual_comm (c : Cut (residual P H) g W X)
    (e : Stays U P.starProjection R ε) (h : Stays U H.starProjection R η) :
    Stays U W.starProjection R ((finrank ℝ E:ℝ)^2*(g⁻¹*(ε+(η+ε))) ) := by
  intro y m
  have t : commError Pᗮ.starProjection (U y) ≤ ε := by
    have z : Pᗮ.starProjection = 1-P.starProjection := by
      ext x
      exact starProjection_orthogonal_val x
    rw [z,commError,sub_mul,mul_sub,one_mul,mul_one,sub_sub_sub_comm,
      sub_self,zero_sub,norm_neg]
    exact e y m
  have r := Pᗮ.starProjection_norm_le
  have s := H.starProjection_norm_le
  have l := (norm_mul_le Pᗮ.starProjection H.starProjection).trans
    ((mul_le_of_le_one_left (norm_nonneg _) r).trans s)
  have b := commError_mul (commError_mul t (h y m) r s) t l r
  simp only [one_mul,mul_one] at b
  apply (c.proj _).trans
  have := (norm_nonneg _).trans c.bound
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b this) (sq_nonneg _)

theorem residual_moves (c : Cut (residual P H) g W X)
    (e : ‖N*P.starProjection‖ ≤ ε) (h : ‖N*H.starProjection‖ ≤ η) :
    ‖N*W.starProjection‖ ≤ (η+ε)*g⁻¹*g⁻¹ := by
  apply through c.toHighCut
  rw [residual,←mul_assoc,←mul_assoc]
  apply (norm_mul_le ..).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) Pᗮ.starProjection_norm_le).trans
  have z : Pᗮ.starProjection = 1-P.starProjection := by
    ext x
    exact starProjection_orthogonal_val x
  rw [z,mul_sub,mul_one,sub_mul]
  exact (norm_sub_le ..).trans (add_le_add h ((norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) H.starProjection_norm_le).trans e)))
end Growth.AveragedLine
end

/- Growth project. Every failed trial adds a large subspace.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TrialGain
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
open AveragedLine FrameSpace FrameTrial QuietBrackets FrameIteration
variable {σ₀ ξ₀ ω r₀ K₀ δ₀ ε₀ κ β : ℝ}
  {m k j l i p q T : ℕ}
  {G : Type} [Group G] {σ : Γ →* G} {y₀ y₁ x₀ z₀ b₀ : Γ}
theorem add (h : W ≤ Pᗮ) :
    (P ⊔ W : Submodule ℝ E).starProjection = P.starProjection + W.starProjection ∧
    finrank ℝ (P ⊔ W : Submodule ℝ E) = finrank ℝ P + finrank ℝ W := by
  have e : (P ⊔ W : Submodule ℝ E) ⊓ Pᗮ = W := by
    rw [sup_comm,sup_inf_assoc_of_le P h,P.inf_orthogonal_eq_bot,sup_bot_eq]
  have u : P ≤ (P ⊔ W : Submodule ℝ E) := le_sup_left
  have r := SplittingTimes.together u
  have t := Submodule.finrank_add_inf_finrank_orthogonal u
  rw [inf_comm] at e
  rw [e] at t
  exact ⟨by simpa only [e] using r.symm,t.symm⟩

theorem cover (u : ‖v‖ ≤ 1) (p : ‖N‖ ≤ 2)
    (b : ‖N*P.starProjection‖ ≤ ε) (h : ‖N*W.starProjection‖ ≤ κ)
    (e : ‖Wᗮ.starProjection (Pᗮ.starProjection v)‖ ≤ η) :
    ‖N v‖ ≤ ε+(κ+2*η) := by
  have q := (Pᗮ.norm_starProjection_apply_le v).trans u
  rw [←starProjection_add_starProjection_orthogonal (K:=P) v,
    ←starProjection_add_starProjection_orthogonal (K:=W) (Pᗮ.starProjection v),map_add,map_add]
  apply (norm_add_le ..).trans
  apply add_le_add (((N*P.starProjection).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) u).trans b))
  exact (norm_add_le ..).trans (add_le_add (((N*W.starProjection).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) q).trans h))
      ((N.le_opNorm _).trans (mul_le_mul p e (norm_nonneg _) (by norm_num))))

def Detects (R : Finset Γ) (U : Γ →* Rot E) (N : E →L[ℝ] E)
    (L ξ κ : ℝ) :=
  ∀ W : Submodule ℝ E, (finrank ℝ W:ℝ) ≤ L → Stays U W.starProjection R ξ →
    ‖N*W.starProjection‖ ≤ κ

def Tracks (R : Finset Γ) (U : Γ →* Rot E) (P : Submodule ℝ E)
    (N : E →L[ℝ] E) (ε : ℝ) :=
  Stays U P.starProjection R ε ∧ ‖N*P.starProjection‖ ≤ ε

structure Costs (d K a g δ η t x θ ξ κ ε ε₀ ω : ℝ) (n : ℕ) : Prop where
  price : Price d K a g δ η
  project : d*g ≤ t^2
  pos : 0 ≤ t
  small : ε+(κ+2*(t+η)) ≤ θ
  tail : (x+(1-a)^n*2)*g⁻¹*g⁻¹ ≤ ε
  comm : d^2*(g⁻¹*(ε+(K*δ+ε))) ≤ ξ
  next : ε+d^2*(g⁻¹*(ε+(K*δ+ε))) ≤ ω
  nextMove : ε₀+(ε+ε₀)*g⁻¹*g⁻¹ ≤ ω
end Growth.TrialGain
end
@[expose] public noncomputable section
namespace Growth.TrialGain
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
open AveragedLine FrameSpace FrameTrial QuietBrackets FrameIteration
variable {σ₀ ξ₀ ω r₀ K₀ δ₀ ε₀ κ β : ℝ}
  {m k j l i p q T : ℕ}
  {G : Type} [Group G] {σ : Γ →* G} {y₀ y₁ x₀ z₀ b₀ : Γ}
theorem grow [Nontrivial E] (l : Alphabet R)
    (h : Costs (finrank ℝ E) K a g δ η t x θ ξ κ ε ε₀ ω n)
    (p : Tracks R U P N ε) (y : Detects R U N L ξ κ)
    (o : ‖N‖ ≤ 2) (u : ‖v‖ ≤ 1) (r : θ < ‖N v‖)
    (b : ‖Y‖ ≤ 2) (e : ‖Y*P.starProjection‖ ≤ ε₀) (q : 0 ≤ x)
    (w : ∀ z ∈ R^n, ‖Y (U z v)‖ ≤ x) :
    ∃ W : Submodule ℝ E, (finrank ℝ P:ℝ)+L < finrank ℝ W ∧ Tracks R U W Y ω := by
  obtain ⟨H,c,d,f⟩ := average (U:=U) l h.price u
  obtain ⟨W,X,s,j⟩ := residual_cut P H h.price.floor h.price.small
  have m := residual_comm s p.1 d
  obtain ⟨z,i⟩ := add j
  refine ⟨P ⊔ W,?_,?_,?_⟩
  · rw [i,Nat.cast_add,add_lt_add_iff_left]
    by_contra! a
    have a₀ := y W a (QuietBrackets.Stays.up m h.comm)
    exact r.not_ge ((cover u o p.2 a₀ (residual_lost s h.project h.pos u c)).trans h.small)
  · rw [z]
    intro g₀ a
    exact (commError_add (p.1 _ a) (m _ a)).trans h.next
  rw [z,mul_add]
  have y₀ := residual_moves s e ((f Y n x b q w).trans h.tail)
  exact (norm_add_le ..).trans ((add_le_add e y₀).trans h.nextMove)

theorem orbit_test (l : Alphabet R) (h : x₀ ∈ R^i)
    (e : p+(n+i) ≤ k) (r : Stays U H.starProjection (ball R y₀ k) ξ)
    (u : (finrank ℝ H:ℝ) ≤ L) (w : v ∈ frame U x₀ H) (t : ‖v‖ ≤ 1)
    (d : Handles U (ball R y₀ p) z₀ L ξ ε m)
    (b : 0 ≤ ξ) (q : ε+12*(m*ξ) ≤ x) :
    ∀ z ∈ R^n, ‖(op (U z₀)-1) (U z v)‖ ≤ x := by
  intro z a
  let y := x₀*z⁻¹
  have g : y ∈ R^(i+n) := BGT.Walks.mem_power h ((l.power _).inv _ a)
  have m₀ := d.change (g:=y) u b le_rfl
    (fun _ s => r _ (shifted l g (by omega) s))
  rw [←QuietBrackets.action,←pull] at m₀
  have s : U z v ∈ frame U y H := by
    obtain ⟨v₀,j,rfl⟩ := w
    refine ⟨v₀,j,?_⟩
    change (U y).symm v₀ = U z ((U x₀).symm v₀)
    rw [show y = x₀*z⁻¹ from rfl,map_mul,map_inv]
    rfl
  have t₀ := ((op (U z₀)-1)*(frame U y H).starProjection).le_opNorm (U z v)
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr s,
    LinearIsometryEquiv.norm_map] at t₀
  exact t₀.trans ((mul_le_of_le_one_right (norm_nonneg _) t).trans (m₀.trans q))
end Growth.TrialGain
end
@[expose] public noncomputable section
namespace Growth.TrialGain
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
open AveragedLine FrameSpace FrameTrial QuietBrackets FrameIteration
variable {σ₀ ξ₀ ω r₀ K₀ δ₀ ε₀ κ β : ℝ}
  {m k j l i p q T : ℕ}
  {G : Type} [Group G] {σ : Γ →* G} {y₀ y₁ x₀ z₀ b₀ : Γ}
def fee (i k : ℕ) (x δ : ℝ) := k*(x+2*(i*δ))

theorem transfer (l : Alphabet R)
    (p : Stays U P.starProjection R δ)
    (u : ‖(op (U y₀)-1)*P.starProjection‖ ≤ ε)
    (e : z₀ ∈ (ball R y₀ i)^k) :
    ‖(op (U z₀)-1)*P.starProjection‖ ≤ fee i k ε δ := by
  have d := (norm_nonneg _).trans (p _ l.unit)
  have o := (norm_nonneg _).trans u
  have w (z) (m : z ∈ ball R y₀ i) :
      ‖(op (U z)-1)*P.starProjection‖ ≤ ε+2*(i*δ) := by
    obtain ⟨g,m,r⟩ := member.mp m
    have t := CornerBounds.shift (g:=g) u (p.letters l le_rfl
      ((l.power i).inv _ m) le_rfl)
    rcases r with rfl|rfl|rfl
    · rw [map_one,map_one,sub_self,zero_mul,norm_zero]
      positivity
    · exact t
    rw [CornerBounds.reverse]
    exact t
  unfold fee
  induction k generalizing z₀ with
  | zero =>
    rw [pow_zero,Finset.mem_one] at e
    simp [e]
  | succ k ih =>
    rw [pow_succ] at e
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp e
    have f : (op (U (x*y))-1)*P.starProjection =
        (op (U x)-1)*P.starProjection+op (U x)*((op (U y)-1)*P.starProjection) := by
      rw [map_mul,map_mul]
      noncomm_ring
    rw [f,Nat.cast_succ,add_mul,one_mul]
    apply (norm_add_le ..).trans
    rw [op_left]
    exact add_le_add (ih hx) (w y hy)

theorem inherited (l : Alphabet R)
    (p : Detects R U (op (U y₀)-1) L ξ κ)
    (e : z₀ ∈ (ball R y₀ i)^k) :
    Detects R U (op (U z₀)-1) L ξ (fee i k κ ξ) :=
  fun _ m t => transfer l t (p _ m t) e

theorem remain (l : Alphabet R)
    (p : Tracks R U P (op (U y₀)-1) ε)
    (e : z₀ ∈ (ball R y₀ i)^k) (f : ε ≤ ω) (q : fee i k ε ε ≤ ω) :
    Tracks R U P (op (U z₀)-1) ω :=
  ⟨QuietBrackets.Stays.up p.1 f,(transfer l p.1 p.2 e).trans q⟩
end Growth.TrialGain
end
@[expose] public noncomputable section
namespace Growth.TrialGain
open BGT.Gap.Power.Rotations
open BGT.Gap.Power.Rotations.Sketch hiding turn
open TransportCuts Finset Module ContinuousLinearMap
open scoped Classical Pointwise RealInnerProductSpace
set_option maxHeartbeats 940000
set_option maxRecDepth 2200
variable {I E : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : I → Rot E} {b : I → E} {A B C : E →L[ℝ] E} {a x y d ε : ℝ} {n : ℕ}
open RotationMean Filter Topology
variable {P : Submodule ℝ E} {v : E} {N : E →L[ℝ] E}
open MeanAction Submodule
variable {J : Type} [Fintype J] [DecidableEq J] {e : OrthonormalBasis J ℝ E}
  {r : J → ℝ} {s : Finset J} {g : ℝ}
open BGT.Gap BGT.Gap.Power
open SampleBasis MovingCenter BottomTrace InnerProductSpace CornerBounds
set_option maxRecDepth 2700
set_option exponentiation.threshold 2000000000
variable {Γ : Type} [Group Γ] {R : Finset Γ} {U : Γ →* Rot E}
  {f : I → Γ} {H W : Submodule ℝ E} {K L ξ δ θ η ρ t : ℝ}
  {X Y : E →L[ℝ] E} {w : E}
open AveragedLine FrameSpace FrameTrial QuietBrackets FrameIteration
variable {σ₀ ξ₀ ω r₀ K₀ δ₀ ε₀ κ β : ℝ}
  {m k j l i p q T : ℕ}
  {G : Type} [Group G] {σ : Γ →* G} {y₀ y₁ x₀ z₀ b₀ : Γ}
theorem retry [Nontrivial E] (l : Alphabet R)
    (h : Costs (finrank ℝ E) K a g δ η t x θ ξ κ ε ε₀ ω n)
    (p : Tracks R U P (op (U y₀)-1) ε)
    (y : Detects R U (op (U y₀)-1) L ξ κ)
    (r : Obstruction R U y₀ i H θ)
    (u : x₀ ∈ (ball R y₀ j)^k)
    (v : z₀ ∈ (ball R x₀ m)^q)
    (z : Handles U (ball R x₀ m) z₀ β ξ₀ r₀ q)
    (d : (finrank ℝ H:ℝ) ≤ β)
    (c : Stays U H.starProjection (ball R x₀ (4*i)) ξ₀)
    (s : 0 ≤ ξ₀) (b : m+(n+i) ≤ 4*i)
    (e : r₀+12*(q*ξ₀) ≤ x) (o : 0 ≤ x)
    (f : fee (m+j) (k*q) ε ε ≤ ε₀) :
    ∃ W : Submodule ℝ E, (finrank ℝ P:ℝ)+L < finrank ℝ W ∧
      Tracks R U W (op (U z₀)-1) ω := by
  obtain ⟨g₀,t,w,m₀,a₀,b₀⟩ := r
  exact grow l h p y (CornerBounds.crude _) a₀ b₀ (CornerBounds.crude _)
    ((transfer l p.1 p.2 (compose l u le_rfl v)).trans f) o
      (orbit_test l t b c d m₀ a₀ z s e)
end Growth.TrialGain
end

/- Growth project. Short tests in the marked group.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.MarkedTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 980000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t H κ u v α θ x y : ℝ} {a b T n j D m k e L w l : ℕ}
  {G Γ E F₀ : Type} [Group G] [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G} {V : Γ →* Rot F₀}
open ProjectionPrices QuietSupply SuccessiveOrbits SplittingTimes MinimalVolume
open scoped LabelledMotion
variable {A : Finset (Word G E)} {i r : ℕ} {ξ : ℕ → Γ} {W : Submodule ℝ E}
open MarkedWindows QuietBrackets
variable {g₀ y₀ x₀ : Γ} {c₀ : LeafPrices.Plan} {p q : ℕ}
def Check (c : Window) (R : Finset Γ) (σ : Γ →* G) (U : Γ →* Rot E) :=
  ∀ F, LocalSet c R σ F → ∀ r s : ℝ, 840000 ≤ r → r ≤ 999600 →
    s+1/10 ≤ r*(29999999/10^7) →
    Initial U σ F (stepCount c.t r) (scale c.t s)

structure Marked (c : Window) (S : Finset G) (D e L j : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Finset (Word G E)) : Prop where
  model : MarkedWindows.Model c S D e L j E A
  relative : log (S^D).card ≤ log S.card + scale c.t 4000100
  reach : (e:ℝ) ≤ scale c.t 1000000
  tests : Check c A (lab G E) (lin G E)

def Examples :=
  ∃ (c : Window) (G : Type) (_ : Group G) (S : Finset G) (D e L j : ℕ)
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (A : Finset (Word G E)), Marked c S D e L j E A

theorem probes (p : Paid c D a b T κ) (s : Strong S D m k e L j a b T H α)
    (av : ProjectionFailure.Available S D L a b κ)
    (v : Action c S L R σ U) (kp : 0 < κ)
    (l : 39999999/10^7 ≤ PackingIndex.power a b)
    (g : threshold κ a b T ≤ c.t) : Check c R σ U := by
  intro F f r d u m h
  have w : 100*1/κ ≤ c.t :=
    (div_le_div_of_nonneg_right (by norm_num : (100:ℝ)*1 ≤ 100*4) kp.le).trans
      ((le_max_right ..).trans ((le_max_left ..).trans g))
  have z : 29999999/10^7 ≤ (b:ℝ)/a := by unfold PackingIndex.power at l;linarith only [l]
  refine p.probe s v.alpha v.image av (v.testable (p.large s)) f ?_ ?_ ?_
  · rw [p.sized.small]
    exact order c.time u
  · apply le_trans _ c.base
    rw [p.sized.medium]
    exact order c.time m
  simpa only [one_mul] using pays c kp w
    ((by norm_num : (0:ℝ) ≤ 840000).trans u) (log_count c.t r) (by norm_num) z h
end Growth.MarkedTests
end
@[expose] public noncomputable section
namespace Growth.MarkedTests
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset StrongModel PackingIndex ShortProjections SimultaneousAction LabelledMotion
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 980000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t H κ u v α θ x y : ℝ} {a b T n j D m k e L w l : ℕ}
  {G Γ E F₀ : Type} [Group G] [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F₀]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G} {V : Γ →* Rot F₀}
open ProjectionPrices QuietSupply SuccessiveOrbits SplittingTimes MinimalVolume
open scoped LabelledMotion
variable {A : Finset (Word G E)} {i r : ℕ} {ξ : ℕ → Γ} {W : Submodule ℝ E}
open MarkedWindows QuietBrackets
variable {g₀ y₀ x₀ : Γ} {c₀ : LeafPrices.Plan} {p q : ℕ}
theorem examples
    (base : Growth.Uniform.Covers 27188000 74767000)
    (step : Growth.Uniform.Step) {w₀ : ℕ} (pilot : Growth.Uniform.Pilot w₀)
    (lo : 4 ≤ α) (hi : α ≤ 40000001/10^7)
    (bad : ¬∃ v, Good v α) : Examples := by
  obtain ⟨a,b,T,est,v,_⟩ := EarlierEstimate.near base step
  obtain ⟨κ,kp,ob⟩ := ProjectionFailure.examples pilot est lo hi bad
  obtain ⟨y,ry⟩ := ResistantSet.eventually base step
  let z := max y (ProjectionPrices.threshold κ a b T)
  obtain ⟨G,g,S,D,m,k,e,L,j,H,d,u,⟨E,w,i,f,A,s⟩,av⟩ := ob (scale z 1000000)
  obtain ⟨c,big,p⟩ := ProjectionPrices.choose kp v (le_max_right ..) d
  obtain ⟨y₀,h₀⟩ := max_le_iff.mp big
  have h := fromSystem p u hi s
  refine ⟨c,G,g,S,D,e,L,j,E,w,i,f,A,⟨p.sized,p.real,ry _ y₀,p.large u,s,h,
    fun _ _ _ _ _ test => ground p u av h test⟩,?_,?_,probes p u av h kp v h₀⟩
  · have cost := u.upper
    rw [←p.real,ProjectionPrices.power] at cost
    have c₀ := cost.trans (scale_mono (NumericalWindow.positive c.time).le
      (show 1000000*α ≤ 4000100 by linarith only [hi]))
    have b₀ := u.mass_le
    unfold BGT.Gap.Power.mass BGT.Gap.Power.volume at b₀
    linarith only [c₀,b₀]
  rw [p.real]
  exact ProjectionFailure.exponent u.toTerminal

theorem local_set (s : Ground c S D L R σ U U)
    (a : x₀ ∈ R^(c.z^80)) (e : σ x₀ ≠ 1)
    (u : moves c.t ≤ r) (v : r ≤ c.z^80) :
    LocalSet c R σ (ball R x₀ r) := by
  have j := normal s.marking s.reserve s.first s.image
    (pow_pos c.zp _) e (s.first.pad a (c.up (by decide))) u
  have t := c.top
  have p : 3*c.z^80 ≤ c.z^100 := (c.add (by omega : 3 ≤ c.z)).trans (c.up (by decide))
  exact ⟨letters s.first,QuietBrackets.inside s.first a (by omega),j.normal,j.active⟩

theorem whole (s : Ground c S D L R σ U U) :
    LocalSet c R σ R := by
  have j : R ⊆ R^(c.z^100) := fun _ h =>
    s.first.pad (show _ ∈ R^1 from by simpa using h) (pow_pos c.zp _)
  refine ⟨s.first,j,?_,?_⟩
  · rw [s.image,s.marking.full]
    infer_instance
  obtain ⟨x,h,m⟩ := s.seed
  intro b
  exact m (Subgroup.mem_bot.mp (b.le (BGT.Gap.letter (mem_image_of_mem _ h))))

theorem start (s : Ground c S D L R σ U U) (f : Check c R σ U) :
    ∃ y ∈ R^((stepCount c.t 999500)^2), σ y ≠ 1 ∧
      ∀ H : Submodule ℝ E, (Module.finrank ℝ H:ℝ) ≤ scale c.t 2997000 →
        CornerBounds.Stays U H.starProjection R (((stepCount c.t 999500:ℝ)^8)⁻¹) →
        ‖(op (U y)-1)*H.starProjection‖ ≤ (stepCount c.t 999500:ℝ)⁻¹ :=
  f R (whole s) _ _ (by norm_num) (by norm_num) (by norm_num)
end Growth.MarkedTests
end

/- Growth project. Prices of the frame steps.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FrameScales
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
abbrev poly (c : Window) (a : ℝ) := ⌈scale c.t a⌉₊
abbrev fast (c : Window) (a : ℝ) := stepCount c.t a
abbrev f (c : Window) (a : ℝ) : ℝ := fast c a

theorem pp (c : Window) (a : ℝ) : 0 < poly c a :=
  Nat.ceil_pos.mpr (scale_pos ..)
theorem fp (c : Window) (a : ℝ) : 0 < f c a :=
  Nat.cast_pos.mpr (WordScales.pos ..)
theorem fo (c : Window) (a : ℝ) : 1 ≤ f c a := by
  exact_mod_cast (Nat.succ_le_of_lt (WordScales.pos c.t a))

theorem ceiling (c : Window) (p : 0 ≤ a) :
    scale c.t a ≤ (poly c a:ℝ) ∧ (poly c a:ℝ) ≤ 2*scale c.t a := by
  have x := one_scale (NumericalWindow.positive c.time).le p
  exact ⟨Nat.le_ceil _,by unfold poly; linarith only [x,Nat.ceil_lt_add_one (scale_pos c.t a).le]⟩

theorem ps (h : Sized c) (u : 0 ≤ a) (v : a+1 ≤ b) : (poly c a:ℝ) ≤ scale c.t b :=
  (ceiling c u).2.trans (more h.high (by norm_num) v)

theorem low (c : Window) (a : ℝ) : scale c.t a ≤ (poly c a:ℝ) := Nat.le_ceil _

theorem fixed (c : Window) (p : 0 ≤ a) (d : a+1 ≤ b) (n : ℕ)
    (u : n ≤ 100000000000) : (f c a)^n ≤ f c b := by
  exact_mod_cast WordScales.power c.time p d n u

theorem tall (c : Window) (p : 2 ≤ a) : (10:ℝ)^12 ≤ f c a := by
  exact_mod_cast WordScales.huge c.time p

theorem largest (h : Sized c) (u : 2 ≤ a) : (10:ℝ)^90 ≤ f c a :=
  (large h.high (le_refl _)).trans (WordScales.bound c.time u (by norm_num))

theorem below (h : Sized c) (q : a ≤ 999600) :
    fast c a ≤ c.z :=
  (order c.time q).trans (h.medium ▸ c.base)

theorem log_hi (c : Window) (p : 0 ≤ a) : log (f c a) ≤ 2*scale c.t a := by
  have h := log_le_log (fp c a) (WordScales.hi c.time p)
  rwa [Real.log_exp] at h

theorem run (h : Sized c) (p : 0 ≤ a) (u : (n:ℝ) ≤ scale c.t b)
    (s : a+b+1 ≤ r) : (f c a)^n ≤ f c r := by
  rw [←log_le_log_iff (pow_pos (fp c a) _) (fp ..),Real.log_pow]
  refine (mul_le_mul u (log_hi c p) (Real.log_natCast_nonneg _) (scale_pos ..).le).trans ?_
  apply le_trans _ (log_count ..)
  rw [show scale c.t b*(2*scale c.t a) = 2*scale c.t (a+b) by rw [scale_add];ring]
  exact more h.high (by norm_num) s

theorem push (h : Sized c) (p : 0 ≤ r) (u : scale c.t b ≤ (n:ℝ))
    (s : r+1 ≤ a+b) (q : k ≤ 10^30) : (f c r)^k ≤ (f c a)^n := by
  rw [←log_le_log_iff (pow_pos (fp c r) _) (pow_pos (fp c a) _),Real.log_pow,Real.log_pow]
  apply le_trans _ (mul_le_mul u (log_count c.t a) (scale_pos ..).le (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left (log_hi c p) (Nat.cast_nonneg _)).trans ?_
  rw [←mul_assoc,mul_comm (scale c.t b),←scale_add]
  have v : (k:ℝ) ≤ (10:ℝ)^30 := by exact_mod_cast q
  exact more h.high (by linarith only [v]) s
end Growth.FrameScales
end
@[expose] public noncomputable section
namespace Growth.FrameScales
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
abbrev W (c : Window) := f c 985000
abbrev L₀ (c : Window) := f c 500000
abbrev short (c : Window) := fast c 920000
abbrev base (c : Window) := fast c 500000 ^ 40
abbrev count (c : Window) := poly c 486000
abbrev stages (c : Window) := poly c 270000
abbrev part (c : Window) := poly c 2740000
abbrev copies (c : Window) := poly c 1370000
abbrev turns (c : Window) := poly c 15100
abbrev loss (c : Window) := poly c 2200000

theorem last (h : Sized c) (p : 0 ≤ a) (u : a+1 ≤ 999600)
    (l : k ≤ 100000000000) : (f c a)^k ≤ (c.z:ℝ) :=
  (fixed c p u k l).trans (Nat.cast_le.mpr (below h le_rfl))

theorem depth_le (c : Window) : 8^(depth c.t) ≤ fast c 300000 := by
  have h := c.time
  have s : 0 < c.t := NumericalWindow.positive h
  have u : (depth c.t:ℝ) < 10000000*c.t+1 := Nat.ceil_lt_add_one (by positivity)
  have e : (8:ℝ)^depth c.t ≤ scale c.t 40000000 := by
    rw [scale,←Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    have v := mul_le_mul_of_nonneg_left unit_log_two (Nat.cast_nonneg (α:=ℝ) (depth c.t))
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith only [v,u,h]
  exact_mod_cast e.trans (WordScales.bound h (by norm_num : (2:ℝ) ≤ 300000) (by norm_num))

theorem repeated (h : Sized c) : (8^(depth c.t))^count c ≤ short c := by
  apply (Nat.pow_le_pow_left (depth_le c) _).trans
  exact_mod_cast (run h (by norm_num : (0:ℝ) ≤ 300000)
    (ps h (by norm_num : (0:ℝ) ≤ 486000) le_rfl)
    (by norm_num : (300000:ℝ)+(486000+1)+1 ≤ 920000))

theorem rounds (h : Sized c) : 2*W c^200 ≤ L₀ c^count c := by
  have q : 2 ≤ W c := by linarith only [tall c (by norm_num : (2:ℝ) ≤ 985000)]
  refine (mul_le_mul_of_nonneg_right q (pow_nonneg (fp ..).le _)).trans ?_
  rw [←pow_succ']
  exact push h (by norm_num) (low c 486000) (by norm_num) (by decide)

theorem first (h : Sized c) :
    (base c:ℝ)^(200000*(poly c 270000+1)) ≤ W c := by
  have r := ceiling c (by norm_num : (0:ℝ) ≤ 270000)
  have v : ((40*(200000*(poly c 270000+1)):ℕ):ℝ) ≤ scale c.t 270001 := by
    push_cast
    linarith only [r.2,one_scale (NumericalWindow.positive c.time).le
      (by norm_num : (0:ℝ) ≤ 270000),more h.high (by norm_num : (30000000:ℝ) ≤ 10^90)
      (by norm_num : (270000:ℝ)+1 ≤ 270001)]
  rw [base,Nat.cast_pow,←pow_mul]
  exact run h (by norm_num) v (by norm_num)
end Growth.FrameScales
end
@[expose] public noncomputable section
namespace Growth.FrameScales
open BGT.Gap BGT.Gap.Power BGT.Gap.Power.Rotations
open OrbitWindow ShortNormalTests LabelCaps LogCosts WordScales
open NumericalWindow Finset Module
open Real (exp log log_le_log log_le_log_iff exp_le_exp log_pos)
open scoped Classical Pointwise
set_option maxHeartbeats 1160000
set_option maxRecDepth 2600
set_option exponentiation.threshold 2000000000
variable {c : Window} {t κ u v α θ x y a b r s : ℝ} {n j D m k e L w l i p q : ℕ}
  {G Γ E : Type} [Group G] [Group Γ] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Finset G} {R F : Finset Γ} {U : Γ →* Rot E} {σ : Γ →* G}
theorem gate (h : Sized c) :
    (base c:ℝ)^100000 * (W c^1000)⁻¹ ≤ 1/10^12 := by
  have m := (first h)
  have u : (1:ℝ) ≤ base c := by
    rw [base,Nat.cast_pow]
    exact one_le_pow₀ (fo ..)
  have t := (pow_le_pow_right₀ u (by omega :
    100000 ≤ 200000*(poly c 270000+1))).trans m
  have a := fp c 985000
  have b : 1 ≤ W c := fo ..
  rw [mul_inv_le_iff₀ (pow_pos a _),one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num)]
  exact (mul_le_mul t (tall c (by norm_num : (2:ℝ) ≤ 985000)) (by norm_num) a.le).trans
    (by rw [←pow_two]; exact pow_le_pow_right₀ b (by decide))

def plan (h : Sized c) : LeafPrices.Plan where
  B := base c
  r := part c
  δ := (W c^1000)⁻¹
  big := by
    have y : 10^15 ≤ fast c 500000 := by
      exact_mod_cast (show (10:ℝ)^15 ≤ f c 500000 by
        linarith only [largest h (by norm_num : (2:ℝ) ≤ 500000)])
    exact y.trans (Nat.le_self_pow (by decide) _)
  pos := pp ..
  high := inv_pos.mpr (pow_pos (fp ..) _)
  tiny := gate h

theorem price (h : Sized c) :
    SplitMultiplicity.price (plan h) (stages c) ≤ (W c^999)⁻¹ := by
  change (base c:ℝ)^(200000*(poly c 270000+1))*(W c^1000)⁻¹ ≤ _
  have s := fp c 985000
  rw [mul_inv_le_iff₀ (pow_pos s _),inv_mul_eq_div,le_div_iff₀ (pow_pos s _)]
  exact (mul_le_mul_of_nonneg_right (first h) (pow_nonneg s.le _)).trans
    (by rw [←pow_succ'])

theorem between (c : Window) :
    (W c^999)⁻¹ ≤ WordReplacement.cost (short c) ∧
      WordReplacement.cost (short c) ≤ 1/10^12 := by
  have w : ((short c:ℝ)^8) ≤ W c :=
    fixed c (by norm_num) (by norm_num) _ (by decide)
  have u : 1 ≤ W c := fo ..
  have s : 1 ≤ (short c:ℝ) := fo ..
  constructor
  · exact inv_anti₀ (pow_pos (fp ..) _)
      (w.trans (le_self_pow₀ u (by decide)))
  rw [WordReplacement.cost,one_div]
  exact inv_anti₀ (by norm_num) ((tall c (by norm_num : (2:ℝ) ≤ 920000)).trans
    (le_self_pow₀ s (by decide)))
end Growth.FrameScales
end
