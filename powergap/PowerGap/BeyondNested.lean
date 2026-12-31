/- Changing coordinates and removing a small almost invariant space
   in all slots. Only singleton cuts are used to control the loss.
   Apache-2.0. -/
module
public import PowerGap.BeyondCoordinates

@[expose] public noncomputable section
namespace Growth.RemoveSpace
open Finset Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join LinkRotation SlotAction CutSlots TwoFrames SpectralList Doubling ChangeFrame
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 215000

variable {Ω A B E D : Type} [Fintype A] [Fintype B] [Fintype Ω] [Fintype D]
  {a z : ℝ} {n : ℕ}

theorem operator {U : A → A → ℝ} {V : B → B → ℝ} {X : A → B → ℝ}
    (l : Iso U) (r : Iso (swap V)) (t : Cut X a) :
    Cut (rotate U V X) a := by
  intro x
  change (∑ i, LinkRotation.act (rotate U V X) x i ^ 2) ≤ _
  have e : LinkRotation.act (rotate U V X) x =
      LinkRotation.act U (LinkRotation.act X (LinkRotation.act (swap V) x)) := by
    funext i
    simp only [LinkRotation.act,LinkRotation.form,SpectralList.swap,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e,FreezeList.energy l,← FreezeList.energy r x]
  exact t _

variable {U : D → D → ℝ} {s : Ω → Prop} {X : (Ω → D) → ℝ}

omit [Fintype D] in
theorem split (s : Ω → Prop) (i k : Front s D) (j l : Rear s D) :
    box Ω U (splice s D (i,j)) (splice s D (k,l)) =
      box (Subtype s) U i k * box {v // ¬s v} U j l := by
  let f := fun a => U (splice s D (i,j) a) (splice s D (k,l) a)
  have t := Fintype.prod_subtype_mul_prod_subtype s f
  have h : ∀ a : Subtype s, f a.val = U (i a) (k a) := by
    intro a
    simp [f,splice,a.property]
  have g : ∀ a : {a // ¬s a}, f a.val = U (j a) (l a) := by
    intro a
    simp [f,splice,a.property]
  unfold box
  rw [← t]
  simp only [h,g]

omit [Fintype D] in
theorem transpose (Ω : Type) [Fintype Ω] (U : D → D → ℝ) :
    SpectralList.swap (box Ω U) = box Ω (SpectralList.swap U) := by
  funext x y
  simp only [SpectralList.swap,box]

theorem change (l : Dot U) (r : Dot (swap U)) (t : Holds X s a) :
    Holds (turn U X) s a := by
  have e : (fun i j => turn U X (splice s D (i,j))) =
      rotate (box (Subtype s) U) (box {v // ¬s v} U)
        (fun i j => X (splice s D (i,j))) := by
    funext i j
    exact SlotAction.factor _ _ _ (splice s D) (fun i j k l => split s i k j l) X i j
  unfold Holds
  rw [e]
  refine operator (A:=Front s D) (B:=Rear s D)
    (U:=box (Subtype s) U) (V:=box {v // ¬s v} U) (SlotSpectrum.box_iso (Subtype s) l) ?_ t
  unfold Rear
  rw [transpose]
  exact SlotSpectrum.box_iso {v // ¬s v} r

theorem cuts (l : Dot U) (r : Dot (swap U)) (t : Sizes X n a) :
    Sizes (turn U X) n a := fun i h => change l r (t i h)


open SlotFilter TraceLoss
variable [Nonempty D] {p : D → ℝ} {β δ ξ : ℝ} {r : ℕ}

theorem marginal (h : Sizes X 1 a) (t : 0 ≤ a) :
    Marginal (fun _ => 1) (fun _ : Unit => 1) (fun _ => X) a := by
  intro i c _
  have k := h (fun j => j = i) (by simp [CutSlots.count])
  have b := Join.reverse (CutSlots.read (CaptureSlot.separated i D) k) t
    (fun d => if d = c then 1 else 0)
  simp only [TraceLoss.entry,Fintype.sum_unique,one_mul]
  rw [MarginalRows.select (fun x => X x ^ 2) i c]
  simpa using b

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P : Submodule ℝ E}

theorem loss (h : Sizes X 1 a) (t : 0 ≤ a) (u : Mask b p P) (m : finrank ℝ P ≤ r) :
    normSq X - normSq (SlotFilter.compress p X) ≤ (Fintype.card Ω:ℝ)*(r*a) := by
  have q := SampleExit.full b
  have w := TwoFrames.loss q u
  have z := TraceLoss.loss u.1 q.1 (fun _ _ => rfl) (fun _ => zero_le_one)
    (marginal h t) t (w.trans (Nat.cast_le.mpr m))
  have e : SlotFilter.compress (fun _ => 1) X = X := by funext x; simp [SlotFilter.compress,keep]
  simpa only [TraceLoss.trace,Fintype.sum_unique,one_mul,e] using z

variable {I : Type} [Fintype I] {T : (Option I → D) → ℝ}
  {L : Finset (Rot E)}

theorem project (u : Mask b p P) (m : finrank ℝ P ≤ r)
    (h : Sizes T 1 a) (t : 0 ≤ a) (c : Sizes T 2 z) (v : 0 ≤ z)
    (f : Fixed L id P.starProjection ξ) (o : 0 ≤ ξ)
    (move : ∀ R ∈ L, Shift (TwoFrames.matrix b R) T δ) (n : normSq T = 1)
    (pos : 0 < β) (fit : β+(Fintype.card (Option I):ℝ)*(r*a) ≤ 1) :
    ∃ Y : (Option I → D) → ℝ,
      normSq Y = 1 ∧ ThresholdCell.Support p Y ∧
      Sizes Y 1 (a/β) ∧ Sizes Y 2 (z/β) ∧
      ∀ R ∈ L, Shift (TwoFrames.matrix b R) Y
        (Real.sqrt (MovingMask.cost (Option I) D δ ξ/β)) := by
  have y : β ≤ normSq (SlotFilter.compress p T) := by
    have e := loss h t u m
    linarith
  refine ⟨_,SlotFilter.unit (pos.trans_le y),?_,
    SlotFilter.normalized (SlotFilter.sizes u.1 h t) t pos y,
    SlotFilter.normalized (SlotFilter.sizes u.1 c v) v pos y,?_⟩
  · intro x w
    simp [scaled,SlotFilter.compress,keep,Fintype.prod_option,w]
  · intro R j
    exact MovingMask.normalized_shift (TwoFrames.orthogonal b b R) u.1
      (almost u (f R j)) o n.le (move R j) pos y


theorem any_frame (c : OrthonormalBasis D ℝ E)
    (u : Mask b p P) (m : finrank ℝ P ≤ r)
    (h : Sizes T 1 a) (t : 0 ≤ a) (k : Sizes T 2 z) (v : 0 ≤ z)
    (f : Fixed L id P.starProjection ξ) (o : 0 ≤ ξ)
    (move : ∀ R ∈ L, Shift (TwoFrames.matrix c R) T δ) (n : normSq T = 1)
    (pos : 0 < β) (fit : β+(Fintype.card (Option I):ℝ)*(r*a) ≤ 1) :
    ∃ Y : (Option I → D) → ℝ,
      normSq Y = 1 ∧ ThresholdCell.Support p Y ∧
      Sizes Y 1 (a/β) ∧ Sizes Y 2 (z/β) ∧
      ∀ R ∈ L, Shift (TwoFrames.matrix b R) Y
        (Real.sqrt (MovingMask.cost (Option I) D δ ξ/β)) := by
  have g := TwoFrames.orthogonal b c 1
  have e := SampleExit.across c g
  exact project u m (cuts g e h) t (cuts g e k) v f o
    (fun R j => ChangeFrame.move g (conjugate c b R) (move R j))
    ((ChangeFrame.unit g T).trans n) pos fit


end Growth.RemoveSpace

namespace Growth.LabelCut
open Finset Module Submodule InnerProductSpace TwoFrames Letters
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open CutSlots SlotAction Doubling BlockRun SixExit
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 270000

variable {I A M D E : Type} [Fintype M] [Fintype D] [Fintype A] [DecidableEq A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Forbidden (A D : Type) [Fintype A] [Fintype D] (L : Finset (Rot E)) (a z ε : ℝ) :=
  ∀ (b : OrthonormalBasis D ℝ E) (T : (Option A → D) → ℝ),
    normSq T = 1 → Sizes T 1 a → Sizes T 2 z →
    (∀ U ∈ L, Shift (TwoFrames.matrix b U) T ε) → False

open Join SamplingExpansion DirectSumList ThresholdCell ProperCuts MovingChoice ShortRemainders
variable {W : I → Rot E} {l : Finset I} {J K : E →L[ℝ] E}
  {r m n k w i : ℕ} {a ε ζ ξ χ κ ρ τ μ h g σ ν : ℝ}
  {θ α β : ℕ → ℝ}

def Room (A M D : Type) [Fintype A] [DecidableEq A] [Fintype M] [Fintype D]
    (r m n k : ℕ) (a ε θ α β ξ χ κ ρ τ μ h g σ ν : ℝ) :=
  let d : ℝ := Fintype.card D
  ∃ (B C : Finset A → ℝ) (N : ℕ) (δ e f y z Y b₁ b₂ : ℝ),
    0 < N ∧ (∀ X, 0 < B X) ∧ (∀ X, 0 < C X) ∧
    (∀ X : Finset A, X.card = 1 → B X + (Fintype.card (SlotSpectrum.FrontRow X D):ℝ)*C X ≤ b₁) ∧
    (∀ X : Finset A, X.card = 2 → B X + (Fintype.card (SlotSpectrum.FrontRow X D):ℝ)*C X ≤ b₂) ∧
    (∀ X : Finset A, X.card = 1 → Price d N k r (B X)
      (ThresholdCell.error X D N δ (C X)) e a ε θ α) ∧
    (∀ X : Finset A, X.card = 2 → Two D N k (B X)
      (ThresholdCell.error X D N δ (C X)) β) ∧
    2*(d^2*(2*|δ|/(1/d^2))) ≤ α ∧
    0 < f ∧ 0 ≤ e ∧ 0 ≤ z ∧ 0 ≤ y ∧ 0 ≤ Y ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧
    2*(2*e+20*((r:ℝ)/n)/d+8*(4*z)) ≤ y ∧
    4*(f+3*((r:ℝ)*(4/d))) ≤ y ∧
    ShortRemainders.w M * b₁ ≤ Y ∧ ShortRemainders.w M ^ 2 * b₂ ≤ Y ∧
    ShortRemainders.w M ≤ 1 ∧ 0 < ρ ∧ 0 < τ ∧
    ShortRemainders.cost M D y z Y ≤ ρ ∧
    d*charge (2/(Fintype.card M:ℝ)) (d^3*((4/d)/f)^4) 5 ≤ ρ^2 ∧
    (1+μ^2)^5 ≤ τ ∧
    RankStage.cost m α ≤ ξ ∧ 2*δ ≤ χ ∧
    (∀ X : Finset A, X.card = 2 → SampleExit.angle X D
      (ThresholdCell.error X D N δ (C X)) (RankStage.cost m β) f ≤ χ) ∧
    d^3*((4/d)/f)^4 ≤ κ ∧
    0 ≤ θ ∧ Real.sqrt (MovingMask.cost (Option A) D σ θ/ν) ≤ δ ∧
    h/ν ≤ κ ∧ g/ν ≤ z

theorem six [Nonempty D] [DecidableEq D] [Nonempty M] [DecidableEq M]
    (ne : l.Nonempty) (dim : Fintype.card D = finrank ℝ E)
    (order : Fintype.card A = 5)
    (sys : System l W J K r w ζ ε a)
    (plan : Schedule (finrank ℝ E) r w m n k θ α β ζ)
    (family : Ready W l M D r w ξ χ κ ρ τ μ)
    (pos : 0 ≤ h) (pair : 0 ≤ g) (p : 0 < ν) (margin : ν+6*(r*h) ≤ 1)
    (room : ∀ i, i < n → Room A M D r m n k a ε (θ i) (α i) (β i) ξ χ κ ρ τ μ h g σ ν) :
    Forbidden A D (rel W l) h g σ := by
  obtain ⟨i,s,P,Q,b,p₀,q,V⟩ := start D dim sys plan
  obtain ⟨B,C,N,δ,e,f,y,z,Y,b₁,b₂,hn,hb,hg,low1,low2,one,two,test,hf,he,hz,hy,hY,h₁,
    h₂,term1,term2,price1,price2,hm,hρ,hτ,budget,spare,pad,fixed,move,spareMove,spareSize,
    pp,size,e₁,e₂⟩ := room i V.index
  intro c T t h₀ h₂' u
  have sn : s.Nonempty := by
    by_contra! h
    have v := V.cell.2
    rw [h,card_empty,mul_zero] at v
    exact (card_pos.mpr ne).not_ge v
  have y' : ν + (Fintype.card (Option A):ℝ)*(r*h) ≤ 1 := by
    rw [Fintype.card_option,order]
    norm_num
    exact margin
  obtain ⟨X,a₀,a₁,a₂,a₃,a₄⟩ := RemoveSpace.any_frame c V.first V.start.rank h₀ pos
    h₂' pair V.start.fixed pp (fun U j => u U (Letters.mono W V.cell.1 j)) t p y'
  exact SixExit.six sys V plan order a₀ a₁ sn
    (fun U j => (a₄ U j).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) size 2))
    hn hb hg low1 low2 one two rfl test (fun i hi => weaker (a₃ i hi) e₂)
    hf he hz hy hY h₁ h₂ term1 term2 price1 price2 hm hρ hτ budget spare pad family
    ((Real.sqrt_nonneg _).trans size) ((div_nonneg pos p.le).trans e₁)
    fixed move spareMove spareSize (fun i hi => weaker (a₂ i hi) e₁)


variable {L : Finset (Rot E)} {Ω : Type} [Fintype Ω] [Nonempty D]

omit [FiniteDimensional ℝ E] [DecidableEq A] in
theorem four (order : Fintype.card A = 5) (count : Fintype.card Ω = 4)
    (c : OrthonormalBasis D ℝ E) {T : (Ω → D) → ℝ}
    (room : Forbidden A D L h g σ)
    (t : normSq T = 1) (s : Sizes T 1 a) (d : Sizes T 2 κ)
    (p : 0 ≤ a) (v : 0 ≤ κ) (y : 0 ≤ ε)
    (x₁ : Fintype.card D * (a*a) ≤ h) (x₂ : Fintype.card D * (κ*a) ≤ g)
    (z : 2*Real.sqrt (Fintype.card D)*ε ≤ σ) :
    ¬ ∀ U ∈ L, Shift (TwoFrames.matrix c U) T ε := by
  intro u
  obtain ⟨Z,n₀,n₁,n₂,m⟩ := SlotAction.four count t p v s d
  let e : Fin 6 ≃ Option A := Fintype.equivOfCardEq (by simp [order])
  refine room c (changeSlots e Z) ((change_norm e Z).trans n₀)
    (fun _ j => weaker (renamed_sizes e n₁ _ j) x₁)
    (fun _ j => weaker (renamed_sizes e n₂ _ j) x₂) ?_
  intro U j
  exact (renamed_shift e (m _ _ (TwoFrames.orthogonal c c U) (u U j))).trans
    (pow_le_pow_left₀ (by positivity) z 2)

theorem three [DecidableEq D] [Nonempty M] [DecidableEq M] (count : Fintype.card Ω = 3)
    (c : OrthonormalBasis D ℝ E) {T : (Ω → D) → ℝ}
    (room : SampleExit.Test (Fin 5) M D L r 0 (4*(Fintype.card D)*ε)
      ((Fintype.card D:ℝ)^3*a^4) ρ τ μ)
    (t : normSq T = 1) (s : Sizes T 1 a) (p : 0 ≤ a)
    (hρ : 0 < ρ) (hτ : 0 < τ)
    (spare : let d : ℝ := Fintype.card D
      d*charge (2/(Fintype.card M:ℝ)) (d^3*a^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ) :
    ¬ ∀ U ∈ L, Shift (TwoFrames.matrix c U) T ε := by
  intro u
  obtain ⟨Y,n₀,n₁,m,good⟩ := ProperCuts.from_three M count t s p hρ hτ spare pad
  have c₁ : Sizes Y 1 ((Fintype.card D:ℝ)^3*a^4) :=
    fun _ v => n₁ _ (by rw [v]; decide) (by rw [v];simp)
  exact SampleExit.reject room (SampleExit.full c) (by simp) (SampleExit.empty _ le_rfl)
    (fun U j => m _ _ (TwoFrames.orthogonal c c U) (u U j))
    n₀ c₁ (SpectralSample.unmasked c (good _ (SampleExit.full c).1))

end Growth.LabelCut
end


/- Supply the word test from the actual force hypothesis on the
   tracked block and the public short-law construction.
   Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.WordSupply
open Finset Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Letters BlockRun SampleWords
open scoped RealInnerProductSpace Pointwise Classical
set_option maxHeartbeats 265000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : I → Rot E} {l t s : Finset I}
  {P H : Submodule ℝ E} {J K : E →L[ℝ] E} {D : Finset (Rot E)}
  {r p y q w m j : ℕ} {ζ ε η δ a b ξ : ℝ}

theorem across (f : Fixed (rel W t) id P.starProjection a) {i : I} (u : i ∈ t) :
    Preserves t W (W i) Pᗮ a := by
  apply preserves_of_commutes
  intro k v
  have b : commError P.starProjection ((W i)⁻¹*W k) ≤ a :=
    f _ (Letters.member (i:=(i,k)) (mem_product.mpr ⟨u,v⟩))
  rw [commError,map_mul] at b
  rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
    sub_mul,mul_sub,mul_one,one_mul,sub_sub_sub_cancel_left,norm_sub_rev]
  exact b

theorem vector {U : Rot E} (z : 0 ≤ b)
    (h : ∀ v ∈ P, ‖U v-v‖ ≤ b*‖v‖)
    {x : E} (u : ‖Pᗮ.starProjection x‖ ≤ δ*‖x‖) :
    ‖U x-x‖ ≤ (b+2*δ)*‖x‖ := by
  have r := (h _ (P.starProjection_apply_mem x)).trans
    (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) z)
  have k : ‖U (Pᗮ.starProjection x)-Pᗮ.starProjection x‖ ≤ 2*(δ*‖x‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [U.norm_map,two_mul]
    exact add_le_add u u
  have l := (norm_add_le _ _).trans (add_le_add r k)
  rw [sub_add_sub_comm,← map_add,starProjection_add_starProjection_orthogonal] at l
  rwa [add_mul,mul_assoc]

theorem quiet {T : Finset (Rot E)} (z : 0 ≤ b)
    (h : ∀ U ∈ T, ∀ v ∈ P, ‖U v-v‖ ≤ b*‖v‖)
    (c : Captures D id r ζ δ P) (e : 0 ≤ δ)
    (d : finrank ℝ H ≤ r) (f : Fixed D id H.starProjection ζ) :
    ShortTurns.Quiet T H (2*(b+2*δ)) := by
  intro U u V v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have s := c.dual d f (H.starProjection_apply_mem x) e
  have m := (norm_sub_le _ _).trans
    (add_le_add (vector z (h U u) s) (vector z (h V v) s))
  rw [sub_sub_sub_cancel_right,← two_mul,← mul_assoc] at m
  exact m.trans (mul_le_mul_of_nonneg_left (H.norm_starProjection_apply_le x) (by positivity))


def drift (p m : ℕ) := 2*((p:ℝ)⁻¹^6+2*((m:ℝ)⁻¹+(m:ℝ)⁻¹))

variable [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {L R : E →ₗᵢ[ℝ] F} {A : I → Rot F} {r₀ : ℕ} {τ : ℝ}

theorem many (h : Front.Force s A q r₀ y p τ)
    (sub : Shrink s t (2^(r₀*y))) (big : 80000 ≤ (p:ℝ)) (tiny : τ ≤ ((p:ℝ)^24)⁻¹)
    (cost : 2*r₀ ≤ finrank ℝ F) (small : finrank ℝ F+r ≤ finrank ℝ E+q)
    (z : Tracks t A W L R δ) (pos : 0 ≤ δ)
    (geom : RankStage.Geometry (rel W t) J K r m ζ) (e : 0 ≤ ξ)
    (test : (m:ℝ)^30*ξ ≤ ζ) (fit : 8*(δ+2*((m:ℝ)^30*ξ)) ≤ τ) :
    ∃ T ⊆ (rel W t)^(p^4), UDSeparated T (1/20000) ∧
      2^(finrank ℝ F*y) < T.card ∧
      ∀ H : Submodule ℝ E, finrank ℝ H ≤ r → Fixed (rel W t) id H.starProjection ξ →
        ShortTurns.Quiet T H (drift p m) := by
  obtain ⟨P,v,_,f,c⟩ := Front.field_capture geom.jk geom.cj geom.ck geom.hard
    geom.room geom.big geom.dim e test
  obtain ⟨i,o⟩ := sub.2.1
  have d : finrank ℝ F ≤ finrank ℝ Pᗮ + q := by
    have k := P.finrank_add_finrank_orthogonal
    omega
  obtain ⟨T,w,u,x,g⟩ := h.constrained sub big tiny cost d z pos
    (across f o) (by positivity) fit
  refine ⟨T,w,u,x,?_⟩
  intro H k a
  have z' (U) (j : U ∈ T) := (g U j).1
  simp only [orthogonal_orthogonal] at z'
  unfold drift
  rw [inv_pow]
  exact quiet (by positivity) z' c (by positivity) k a


variable {M B : Type} [Fintype M] [Fintype B] {κ ρ σ μ θ : ℝ}

def Figures (M B : Type) [Fintype M] [Fintype B]
    (d d₀ r p m y : ℕ) (ξ η a κ ρ σ μ : ℝ) :=
  ∃ (j n u l k : ℕ) (ω h g t b v e α β : ℝ),
    0 < ω ∧ 2+ω ≤ 2^l*ω ∧ 1 ≤ (k:ℝ)*ω ∧ k*(l*d^2+1) ≤ u ∧
    0 < h ∧ d*h ≤ 1/8 ∧ (d:ℝ)^2*(h⁻¹ * ShortTurns.fee ω ω) ≤ ξ ∧
    0 ≤ v ∧ (d:ℝ) ≤ 4^j * v^2 ∧ (j:ℝ)*(drift p m+e)+2*v ≤ 1/20000 ∧
    RecordedRows.Budget (Fin 5) M B n (drift p m) (u*η) μ α β (2*((p^4:ℕ)+u:ℝ)*a) σ t e ∧
    RecordedRows.count (Fin 5 × M) B n ^ j ≤ 2^(d₀*y) ∧
    0 ≤ η ∧ η ≤ ξ ∧ 0 ≤ a ∧ 0 < g ∧ t < b ∧ (d:ℝ)^2*(g⁻¹*(2*|a|)) ≤ ξ ∧
    0 ≤ κ ∧ d*(b+d*g)+r*κ < 1 ∧ 16*(2*r+2*ρ/(b-t)) ≤ d

theorem test {d₀ : ℕ}
    (f : Figures M B (finrank ℝ E) d₀ r p m y ξ η a κ ρ σ μ)
    (hard : Rigid D (fun R => op R) r ξ)
    (supply : ∃ T ⊆ D^(p^4), UDSeparated T (1/20000) ∧
      2^(d₀*y) < T.card ∧ ∀ H : Submodule ℝ E, finrank ℝ H ≤ r →
        Fixed D id H.starProjection ξ → ShortTurns.Quiet T H (drift p m)) :
    SampleExit.Test (Fin 5) M B D r η a κ ρ σ μ := by
  obtain ⟨j,n,u,l,k,ω,h,g,t,b,v,e,α,β,x,box,fit,len,h₀,h₁,h₂,v₀,v₁,v₂,bud,size,
    η₀,η₁,a₀,g₀,t₀,g₁,κ₀,m₀,m₁⟩ := f
  obtain ⟨T,j₀,j₁,j₂,j₃⟩ := supply
  obtain ⟨law,short,cmp⟩ := short_law (a:=0) D x x box fit (by simpa using len)
  rw [pow_zero,inv_one,mul_one] at cmp
  refine ⟨law,T,p^4,u,j,n,ξ,drift p m,e,_,α,β,_,t,g,b,
    ⟨j₀,short,⟨ω,ω,h,cmp,x.le,x.le,h₀,h₁,h₂⟩,hard,j₃,
    ⟨v,v₀,v₁,fun U a V b c => v₂.trans_lt (j₁ U a V b c)⟩⟩,bud,
    size.trans_lt j₂,η₀,η₁,a₀,le_rfl,le_rfl,g₀,t₀,g₁,κ₀,m₀,m₁⟩


theorem uniform
    (h : Front.Force s A q r₀ y p τ)
    (sub : l ⊆ s) (ne : l.Nonempty)
    (labels : s.card*w ≤ 2^(r₀*y)*l.card)
    (big : 80000 ≤ (p:ℝ)) (tiny : τ ≤ ((p:ℝ)^24)⁻¹)
    (cost : 2*r₀ ≤ finrank ℝ F) (small : finrank ℝ F+r ≤ finrank ℝ E+q)
    (z : Tracks l A W L R δ) (pos : 0 ≤ δ)
    (sys : System l W J K r w ζ ε b) (room : 5*r ≤ finrank ℝ E)
    (large : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (e : 0 ≤ ξ) (test₀ : (m:ℝ)^30*ξ ≤ ζ) (fit : 8*(δ+2*((m:ℝ)^30*ξ)) ≤ τ)
    (f : Figures M B (finrank ℝ E) (finrank ℝ F) r p m y ξ η a κ ρ σ μ) :
    SixExit.Ready W l M B r w η a κ ρ σ μ := by
  intro t c
  have hp : 1 ≤ (m:ℝ) := by linarith
  have limit : ξ ≤ ζ :=
    (le_mul_of_one_le_left e (one_le_pow₀ hp)).trans test₀
  have v : Shrink s t (2^(r₀*y)) := by
    refine ⟨c.1.trans sub,?_,?_⟩
    · by_contra! k
      have u := c.2
      rw [k,card_empty,mul_zero] at u
      exact (card_pos.mpr ne).not_ge u
    · refine Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr ne)
      calc
        _ ≤ s.card*(w*t.card) := Nat.mul_le_mul_left _ c.2
        _ = s.card*w*t.card := (mul_assoc _ _ _).symm
        _ ≤ _ := by rw [mul_right_comm (2^(r₀*y))]; exact Nat.mul_le_mul_right _ labels
  have g : RankStage.Geometry (rel W t) J K r m ζ := by
    refine ⟨sys.jk,?_,?_,sys.hard t c,room,large,dim⟩
    · intro U u
      obtain ⟨i,v,rfl⟩ := mem_image.mp u
      exact ScalarAxes.central sys.cj c.1 _ v
    intro U u
    obtain ⟨i,v,rfl⟩ := mem_image.mp u
    exact ScalarAxes.central sys.ck c.1 _ v
  have hard : Rigid (rel W t) (fun U => op U) r ξ :=
    fun P h => g.hard P fun U u => (h U u).trans limit
  exact test f hard (many h v big tiny cost small (fun i j => z i (c.1 j)) pos
    g e test₀ fit)


variable {u : Finset I} {τ₀ : ℝ} {C : Stages (finrank ℝ F) r τ₀} {c : ℕ}

theorem retained (b₀ : ScalarBlock u A w (-1) C c l W L R J K)
    (stable : NoSplitAfter u A r (3*w) (-1) τ₀) (d : 3*r ≤ finrank ℝ F)
    (h : Front.Force s A q r₀ y p τ) (sub : u ⊆ s) (ne : l.Nonempty)
    (labels : s.card*2^(3*w) ≤ 2^(r₀*y)*u.card)
    (big : 80000 ≤ (p:ℝ)) (tiny : τ ≤ ((p:ℝ)^24)⁻¹)
    (cost : 2*r₀ ≤ finrank ℝ F) (small : 3*r ≤ q) (room : 5*r ≤ finrank ℝ E)
    (large : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (e : 0 ≤ ξ) (test₀ : (m:ℝ)^30*ξ ≤ τ₀-4*C.track c)
    (fit : 8*(C.track c+2*((m:ℝ)^30*ξ)) ≤ τ)
    (f : Figures M B (finrank ℝ E) (finrank ℝ F) r p m y ξ η a κ ρ σ μ) :
    SixExit.Ready W l M B r (2^w) η a κ ρ σ μ := by
  have x := b₀.price_ok
  rw [Front.price_labels,Front.price_labels] at x
  have i : c*w ≤ 2*w := Nat.mul_le_mul_right _ b₀.stage
  have z : s.card*2^w ≤ 2^(r₀*y)*l.card := by
    refine Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr (ne.mono b₀.sub))
    calc
      _ ≤ s.card*2^w*(2^(c*w)*l.card) := Nat.mul_le_mul_left _ x
      _ = s.card*2^(w+c*w)*l.card := by rw [pow_add]; ring
      _ ≤ s.card*2^(3*w)*l.card := by gcongr;omega
      _ ≤ _ := by rw [mul_right_comm (2^(r₀*y))]; exact Nat.mul_le_mul_right _ labels
  have k : c*r ≤ 2*r := Nat.mul_le_mul_right _ b₀.stage
  have b₁ := b₀.rank
  exact uniform h (b₀.sub.trans sub) ne z big tiny cost (by omega) b₀.track
    (C.dp _ b₀.stage) (BlockRun.system b₀ stable d ne) room large dim e test₀ fit f

variable {G : Type} [Fintype G] [DecidableEq G] [Nonempty B] [DecidableEq B]
  [Nonempty M] [DecidableEq M] {o n k : ℕ} {α β γ : ℕ → ℝ} {h z Δ ν : ℝ}

theorem six (b₀ : ScalarBlock u A w (-1) C c l W L R J K)
    (stable : NoSplitAfter u A r (3*w) (-1) τ₀) (d : 3*r ≤ finrank ℝ F)
    (force : Front.Force s A q r₀ y p τ) (sub : u ⊆ s) (ne : l.Nonempty)
    (labels : s.card*2^(3*w) ≤ 2^(r₀*y)*u.card)
    (big : 80000 ≤ (p:ℝ)) (tiny : τ ≤ ((p:ℝ)^24)⁻¹)
    (cost : 2*r₀ ≤ finrank ℝ F) (small : 3*r ≤ q)
    (large : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (e : 0 ≤ ξ) (test₀ : (m:ℝ)^30*ξ ≤ τ₀-4*C.track c)
    (fit : 8*(C.track c+2*((m:ℝ)^30*ξ)) ≤ τ)
    (f : Figures M B (finrank ℝ E) (finrank ℝ F) r p m y ξ η a κ ρ σ μ)
    (size : Fintype.card B = finrank ℝ E) (order : Fintype.card G = 5)
    (plan : BlockRun.Schedule (finrank ℝ E) r (2^w) o n k α β γ (τ₀-4*C.track c))
    (pos : 0 ≤ h) (pair : 0 ≤ z) (v : 0 < ν) (margin : ν+6*(r*h) ≤ 1)
    (room : ∀ i, i < n → LabelCut.Room G M B r o n k C.error (C.test c)
      (α i) (β i) (γ i) η a κ ρ σ μ h z Δ ν) :
    LabelCut.Forbidden G B (rel W l) h z Δ := by
  exact LabelCut.six ne size order (BlockRun.system b₀ stable d ne) plan
    (retained b₀ stable d force sub ne labels big tiny cost small plan.room large dim
      e test₀ fit f) pos pair v margin room
end Growth.WordSupply
end

/- Growth project. A mixed sampling estimate through the third level
   for a bounded number of inputs. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.BoundedSample
open Finset CutSlots Doubling SamplingExpansion MixedCost DirectSumList RepeatedInput
open BGT.Gap.Power.Rotations.Sketch LinkRotation LostVariance ProperCuts
open Join SignMatrix BeforeMask
open ShortRemainders (Covered w individual)
set_option maxHeartbeats 490000

variable {I D M : Type} [Fintype I] [DecidableEq I] [Fintype D] [Nonempty D]
  [Fintype M] {Z : Finset I → Type} [∀ s, Fintype (Z s)]
  {T : (Option I → D) → ℝ} {q : D → ℝ} {a r t l g y : ℝ}

def cost (I M D : Type) [Fintype I] [Fintype M] [Fintype D] (g y : ℝ) :=
  2^(Fintype.card I)*g + Real.sqrt ((Fintype.card D:ℝ) *
    (2^(Fintype.card I)*(y+w M^4)))

theorem late (h : Block q) (n : normSq T ≤ 1) (hy : 0 ≤ y) (hm : w M ≤ 1)
    {s : Finset I} (c : 4 ≤ s.card) :
    w M ^ s.card * (∑ p, Nuclear.sq (cuts (view T) q s p)) ≤ y+w M^4 := by
  have hw : 0 ≤ w M := by unfold w; positivity
  have z := mul_le_mul_of_nonneg_left (individual h n (s:=s)
    (weaker (simple_bound _ _) n) zero_le_one) (pow_nonneg hw s.card)
  rw [mul_one] at z
  exact z.trans ((pow_le_pow_of_le_one hw hm c).trans (le_add_of_nonneg_left hy))

def eraseLarge (v : Factors D D Z) : Factors D D Z :=
  fun s => if s.card ≤ 3 then v s else fun _ _ _ => 0

def rest (T : (Option I → D) → ℝ) (q : D → ℝ) (B : Pieces I D D) : Pieces I D D :=
  fun s => if s.card ≤ 3 then B s else cuts (view T) q s

structure Low (M : Type) [Fintype M] (T : (Option I → D) → ℝ) (q : D → ℝ) (g y : ℝ)
    (v x : Factors D D Z) (B : Pieces I D D) : Prop where
  split : ∀ s ∈ nonvoid I, s.card ≤ 3 → ∀ p i,
    cuts (view T) q s p i = Nuclear.terms (v s) (x s) p i + B s p i
  bill : ∀ s ∈ nonvoid I, s.card ≤ 3 → 2^s.card * Nuclear.bill (v s) (x s) ≤ g
  variance : ∀ s ∈ nonvoid I, s.card ≤ 3 →
    (w M)^s.card * (∑ p, Nuclear.sq (B s p)) ≤ y

variable {v x : Factors D D Z} {B : Pieces I D D}

omit [Nonempty D] in
theorem split_all (e : Low M T q g y v x B) (s : Finset I) (hs : s ∈ nonvoid I)
    (p i) :
    cuts (view T) q s p i = Nuclear.terms (eraseLarge v s) (eraseLarge x s) p i +
      rest T q B s p i := by
  by_cases c : s.card ≤ 3
  · simpa only [eraseLarge,rest,ite_eq_left c] using e.split _ hs c p i
  · simp [eraseLarge,rest,c,Nuclear.terms,Nuclear.entry]

theorem accumulate {f : Finset I → ℝ} (hl : 0 ≤ l)
    (h : ∀ s ∈ nonvoid I, f s ≤ l) :
    ∑ s ∈ nonvoid I, f s ≤ 2^Fintype.card I*l := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hl
  have u := card_le_univ (nonvoid I)
  rw [Fintype.card_finset] at u
  exact_mod_cast u



omit [Nonempty D] in
theorem total_bill
    (e : Low M T q g y v x B) (hg : 0 ≤ g) :
    averageFee (nonvoid I) (eraseLarge v) (eraseLarge x) ≤ 2^Fintype.card I*g := by
  refine accumulate hg fun s z => ?_
  by_cases c : s.card ≤ 3
  · simpa only [eraseLarge,ite_eq_left c] using e.bill _ z c
  · simpa [eraseLarge,c,Nuclear.bill,Nuclear.fee,Nuclear.sq] using hg

theorem total_variance
    (e : Low M T q g y v x B) (h : Block q) (n : normSq T ≤ 1)
    (hy : 0 ≤ y) (hm : w M ≤ 1) :
    varianceFee M (nonvoid I) (rest T q B) ≤ 2^Fintype.card I * (y+w M^4) := by
  have hw : 0 ≤ w M := by unfold w; positivity
  refine accumulate (by positivity) fun s z => ?_
  by_cases c : s.card ≤ 3
  · unfold rest
    rw [ite_eq_left c]
    exact (e.variance _ z c).trans (le_add_of_nonneg_right (by positivity))
  · unfold rest
    rw [ite_eq_right c]
    exact late h n hy hm (by omega)


theorem total (e : Low M T q g y v x B) (h : Block q) (n : normSq T ≤ 1)
    (hg : 0 ≤ g) (hy : 0 ≤ y) (hm : w M ≤ 1) :
    budget M (nonvoid I) (eraseLarge v) (eraseLarge x) (rest T q B) ≤ cost I M D g y :=
  add_le_add (total_bill e hg) (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (total_variance e h n hy hm) (Nat.cast_nonneg _)))

theorem padded [DecidableEq D] [Nonempty M] [DecidableEq M]
    (e : Low M T q g y v x B) (h : Block q) (n : normSq T ≤ 1)
    (hg : 0 ≤ g) (hy : 0 ≤ y) (hm : w M ≤ 1)
    {η : ℝ} (hr : 0 < r) (ht : 0 < t) (room : cost I M D g y ≤ r)
    {V : (Option I → D) → ℝ} (nv : normSq V ≤ 1)
    (pad : (1+η^2)^(Fintype.card I) ≤ t) :
    Covered M T V q η r t := by
  refine large_sample M (view T) (view V) h η (eraseLarge v) (eraseLarge x)
    (rest T q B) (split_all e) hr ht ((total e h n hg hy hm).trans room) ?_
  rw [view_energy]
  exact (mul_le_mul_of_nonneg_left nv (by positivity)).trans ((mul_one _).trans_le pad)

variable {Y : Finset I → Type} [∀ s, Fintype (Y s)]
  {U : Factors D D Z} {V : Factors D D Y} {b : Finset I → ℝ}

omit [Nonempty D] in
theorem three
    (hq : Block q) (n : normSq T ≤ 1)
    (h : ∀ s ∈ nonvoid I, s.card ≤ 3 → SplitAt T s (U s) (V s))
    (c : ∀ s ∈ nonvoid I, s.card ≤ 3 → 0 ≤ b s ∧ Cut (columns (V s)) (b s) ∧
      w M ^ s.card * b s ≤ y)
    (f : ∀ s ∈ nonvoid I, s.card ≤ 3 →
        2^s.card * (∑ i, mass (clip q (U s) i)) ≤ g) :
    Low M (output q T) q g y (upperPart q U) (upperPart q U) (part q V) := by
  have hw : 0 ≤ w M := by unfold w; positivity
  constructor
  · intro s z k
    exact separate (h s z k) q
  · intro s z k
    unfold upperPart
    rw [BeforeMask.total]
    exact f s z k
  · intro s z k
    obtain ⟨l,x,u⟩ := c s z k
    exact (mul_le_mul_of_nonneg_left (variance_bound hq (h s z k) n l x)
      (pow_nonneg hw _)).trans u


open GramOrder ScalarResidual PairInput ThresholdCell SlotAction SpectralList SpectralWindow
open TraceSelection SlotSpectrum
open scoped Classical

variable {s : Finset I} {d e z : ℝ} {m : ℕ}
  {H : Fin m → D → (s → D) → ℝ}

def Axes (T : (Option I → D) → ℝ) (s : Finset I)
    (H : Fin m → D → (s → D) → ℝ) (z : ℝ) :=
  ∀ i, GramOrder.power (array T s) (fun a => H i a.2 a.1) ≤ z

omit [Nonempty D] in
theorem observe_le {J L : Type} [Fintype J] [Fintype L]
    {A : J → D → (s → D) → ℝ} {B : L → D → (s → D) → ℝ}
    (split : SplitAt T s A B) (f : Axes T s H z) :
    ∑ j, mass (observe H A j) ≤ (m:ℝ) * z := by
  have h : Decomp (array T s) (columns A) (columns B) := split
  simp only [mass,Fin.sum_univ_one,observe]
  rw [sum_comm]
  have t (i : Fin m) : ∑ j, (dot (A j) (H i))^2 ≤ z := by
    let u := fun a : (s → D) × D => H i a.2 a.1
    have w : GramOrder.power (array T s) u = GramOrder.power (columns A) u + GramOrder.power (columns B) u := by
      simp only [GramOrder.quadratic,h _ _,add_mul,sum_add_distrib]
    have a : 0 ≤ GramOrder.power (columns B) u := by unfold GramOrder.power; positivity
    have v := (le_add_of_nonneg_right a).trans (w.symm.trans_le (f i))
    have y : ∀ j, (∑ x : (s → D) × D, columns A x j * u x) = dot (A j) (H i) := by
      intro j
      rw [Fintype.sum_prod_type,sum_comm]
      rfl
    simpa only [GramOrder.power,y] using v
  exact (sum_le_sum fun i _ => t i).trans_eq (by simp)

omit [Nonempty D] in
theorem first {J : Type} {W : J → D → D → ℝ} {l : Finset J}
    {p : D → ℝ} {n : ℕ} {a₀ g₀ δ : ℝ}
    {L : FrontRow s D → ℝ} {V : FrontRow s D → FrontRow s D → ℝ}
    {F : Finset (FrontRow s D)}
    (norm : normSq T ≤ 1) (a : Support p T)
    (o : ∀ i ∈ l, Dot (W i)) (u : ∀ i ∈ l, Shift (W i) T δ)
    (h : Spec (CutOrder.initial T s) L V) (win : Window L F a₀ g₀)
    (hn : 0 < n) (hb : 0 < a₀) (hg : 0 < g₀)
    (fit : Fits s p W l H n a₀ (ThresholdCell.error s D n δ g₀) d r e)
    (hd : 0 < d) (f : Axes T s H z)
    (x : CutOrder.left T s q (4/d)) (y : CutOrder.right T s q (4/d)) :
    TraceTest q s (family (SpectralFactors.high L F) V) d r e ((m:ℝ)*z) := by
  have split := high_low h F
  obtain ⟨k,l⟩ := CutOrder.both split (by positivity) x y
  have u' := ThresholdCell.test norm a o u h win hn hb hg fit
  exact ⟨k,l,m,1,_, observe_le split f, fun w => sign_fit _ _ w (u' w)⟩

end Growth.BoundedSample
end

/- Growth project. Transfer a masked pair bound to every member
   of a larger high spectral space, before changing frame. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.NestedPairs
open Finset CutSlots Doubling RepeatedInput SamplingExpansion MarginalRows
open Join SlotFilter DirectSumList BeforeMask SlotAction SpectralList ChangeFrame
open scoped Classical
set_option maxHeartbeats 425000

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] {s : Finset I}
  {p : Option s → Prop} {q : D → ℝ} {T : (Option I → D) → ℝ} {a : ℝ}

def pair (q : D → ℝ) (i : I) (T : (Option I → D) → ℝ) (x : Option I → D) :=
  q (x none) * q (x (some i)) * T x

theorem unmask [Nonempty D] (i : I) (h : Cut (PairInput.restricted T q {i}) a) :
    Holds (pair q i T) (slots {i}) a := by
  refine CutSlots.store _ (right_split (separated {i})) ?_
  have e : (fun x y => pair q i T (Doubling.right (merge {i} D) (x,y))) =
      PairInput.restricted T q {i} := by
    funext x y
    let k : ({i} : Finset I) := ⟨i,mem_singleton_self _⟩
    have u : allIn q {i} x.1 = q (x.1 k) := by
      rw [allIn,prod_eq_single k]
      · intro j _ n
        exact (n (Subtype.ext (mem_singleton.mp j.property))).elim
      · exact fun h => (h (mem_univ _)).elim
    have z : Doubling.right (merge {i} D) (x,y) (some i) = x.1 k := by
      change merge {i} D (x.1,y) i = x.1 k
      simp [merge,k]
    rw [pair,z,PairInput.restricted,u]
    rfl
  rw [e]
  exact h

omit [Fintype I] [DecidableEq I] in
theorem two (u : p none) (h : count p = 2) :
    ∃ i : s, p = slots {i} := by
  let t := univ.filter (fun j : s => p (some j))
  have e : p = slots t := by
    funext j
    cases j <;> simp [slots,inc,u,t]
  rw [e,counted] at h
  obtain ⟨i,b⟩ := card_eq_one.mp (show t.card = 1 by omega)
  exact ⟨i,by rw [e,b]⟩

def arrange (s : Finset I) (D : Type) (p : Option s → Prop) :
    Front p D × (Back s D × Rear p D) ≃ (Option I → D) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
    (Equiv.prodAssoc _ _ _).symm).trans
      ((Equiv.prodCongr (splice p D) (Equiv.refl _)).trans (SlotSpectrum.split s D))

omit [Fintype I] [Fintype D] in
theorem at_slot (x : Front p D) (y : Back s D × Rear p D) (k : Option s) :
    arrange s D p (x,y) (project s k) = splice p D (x,y.2) k :=
  here s _ _ k

omit [Fintype I] [Fintype D] in
theorem separated (i : s) :
    Split (slots {i.val}) (arrange s D (slots {i})) := by
  constructor
  · intro j t x y z
    have f (k : Option s) (h : slots {i} k) (e : j = project s k) :
        arrange s D (slots {i}) (x,y) j = arrange s D (slots {i}) (x,z) j := by
      rw [e,at_slot,at_slot]
      exact (splice_split _ _).fst _ h _ _ _
    cases j with
    | none => exact f none trivial rfl
    | some j =>
      obtain rfl := mem_singleton.mp (show j ∈ ({i.val}:Finset I) from t)
      exact f (some i) (mem_singleton_self _) rfl
  intro j t x x' y
  cases j with
  | none => exact (t trivial).elim
  | some j =>
    by_cases b : j ∈ s
    · let k : s := ⟨j,b⟩
      have c : ¬slots {i} (some k) := by
        intro f
        exact t (mem_singleton.mpr (congrArg Subtype.val (mem_singleton.mp f)))
      exact (at_slot x y (some k)).trans (((splice_split _ _).snd _ c x x' _).trans
        (at_slot x' y (some k)).symm)
    exact (there s _ _ b).trans (there s _ _ b).symm

omit [Fintype I] [Fintype D] in
theorem read_pair (q : D → ℝ) (i : s) (x : Front (slots {i}) D)
    (y : Rear (slots {i}) D) :
    keep q x = q (splice (slots {i}) D (x,y) none) *
      q (splice (slots {i}) D (x,y) (some i)) := by
  let a : Subtype (slots ({i}:Finset s)) := ⟨none,trivial⟩
  let b : Subtype (slots ({i}:Finset s)) := ⟨some i,mem_singleton_self _⟩
  have e : univ = ({a,b} : Finset (Subtype (slots ({i}:Finset s)))) := by
    ext j
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    rcases j with ⟨_|k,w⟩
    · exact .inl rfl
    · have h : k = i := mem_singleton.mp w
      exact .inr (Subtype.ext (congrArg some h))
  have l : splice (slots {i}) D (x,y) none = x a := dite_eq_left a.property
  have r : splice (slots {i}) D (x,y) (some i) = x b := dite_eq_left b.property
  rw [l,r]
  change (∏ j : Subtype (slots ({i}:Finset s)), q (x j)) = _
  rw [e,prod_insert (by intro z; have t : none = some i := congrArg Subtype.val (mem_singleton.mp z); cases t),prod_singleton]

theorem original [Nonempty D] (ha : 0 ≤ a) (hq : Block q)
    (h : ∀ i : I, Cut (PairInput.restricted T q {i}) a)
    (u : p none) (v : count p = 2) :
    CutOrder.original (CutOrder.initial T s) q p a := by
  obtain ⟨i,rfl⟩ := two u v
  have f := CutSlots.read (separated (D:=D) i) (unmask i.val (h _))
  let b := slots ({i}:Finset s)
  have g : Block (fun z : Back s D × Rear b D => keep q z.2) := fun z => kept hq z.2
  have z := MarginalRows.restrict f ha g
  apply adjust _ z
  intro x y
  have a₀ := at_slot (p:=b) x y none
  have a₁ := at_slot (p:=b) x y (some i)
  change arrange _ _ _ _ none = _ at a₀
  change arrange _ _ _ _ (some i.val) = _ at a₁
  change keep q y.2 * pair q i.val T (arrange s D b (x,y)) =
    keep q (splice b D (x,y.2)) * T (arrange s D b (x,y))
  rw [pair,a₀,a₁,piece,read_pair q]
  ring



open SlotSpectrum TraceSelection MovingChoice SpectralFactors ThresholdCell AdaptedMask
open CellAction

variable {Q : D → D → ℝ} {b g : Finset I → ℝ}
  {J : Type} {W : J → D → D → ℝ} {U : J × J → D → D → ℝ} {l : Finset J}
  {n : ℕ} {δ ζ d c r f y : ℝ}

theorem high_pair [Nonempty D] (C : Choices T b g) (ha : 0 ≤ a) (hq : Block q)
    (h : ∀ i : I, Cut (PairInput.restricted T q {i}) a) (v : s.card = 3)
    (adm : Admits q Q) (tr : Dot (swap Q)) (j : FrontRow s D)
    (m : 0 < high (C s).L (C s).F j) (hb : 0 < b s) (hg : 0 < g s) :
    Sizes (compress q (ChangeFrame.lift Q (C s).V j)) 2 (a/b s) := by
  have order : Fintype.card (Option s) = 4 := by simp [v]
  have u := CutOrder.pairs (CutOrder.from_tensor (MovingChoice.split C s)) ha order none
    (fun _ x z => original ha hq h x z) j m
  unfold ChangeFrame.lift
  rw [ChangeFrame.commute hq adm]
  have m' := (levels (C s).window hb hg).1 j m
  exact fun _ k => weaker (RemoveSpace.cuts adm.1 tr u _ k)
    (div_le_div_of_nonneg_left ha hb m')

def Found (s : Finset I) (U : J × J → D → D → ℝ) (l : Finset J)
    (n : ℕ) (b a z δ : ℝ) :=
  ∃ (t : Finset J) (Q : D → D → ℝ) (B : J × J → D → D → ℝ)
      (X : (Option s → D) → ℝ),
    Allow l t n b 2 ∧ Dot Q ∧ normSq X = 1 ∧ Sizes X 1 a ∧
    (s.card = 3 → Sizes X 2 z) ∧
    ∀ i ∈ t ×ˢ t, Dot (B i) ∧ Conj Q (U i) (B i) ∧ Shift (B i) X δ

theorem many [Nonempty D] (C : Choices T b g) (t : normSq T ≤ 1) (hq : Block q)
    (o : ∀ i ∈ l, Dot (W i)) (u : ∀ i ∈ l, Shift (W i) T δ)
    (hn : 0 < n) (hb : 0 < b s) (hg : 0 < g s)
    (before : Rows q (CutOrder.initial T s) (4/d))
    (rel : Pairs W l U) (eq : d = Fintype.card D) (hc : 0 ≤ c) (h : c ≤ 1/d)
    (cap : Narrow q U l n (b s) (ThresholdCell.error s D n δ (g s)) d c r ζ) (hζ : 0 ≤ ζ)
    (ha : 0 ≤ a) (hf : 0 < f)
    (tr : ∀ Q : D → D → ℝ, Dot Q → Dot (swap Q))
    (pairs : ∀ i : I, Cut (PairInput.restricted T q {i}) a)
    (hy : 2^s.card * (f+(Fintype.card (Option s):ℝ)*(r*(4/d))) ≤ y) :
    2^s.card * (∑ j, mass (clip q (MovingChoice.front C s) j)) ≤ y ∨
      Found s U l n (b s) (4/d/f) (a/b s/f)
        (Real.sqrt (MovingMask.cost (Option s) D (ThresholdCell.error s D n δ (g s)) ζ/f)) := by
  have hd : 0 < d := by rw [eq];positivity
  obtain ⟨t',p,Q,B,k',adm,cc,mask,w⟩ := obtain_mask t o u (C s).spec (C s).window hn hb hg
    before rel eq hc h cap
  rcases le_or_gt (TraceLoss.trace (high (C s).L (C s).F) (ChangeFrame.lift Q (C s).V) q)
      (f+(Fintype.card (Option s):ℝ)*(r*(4/d))) with v|v
  · left
    rw [ChangeFrame.preserved hq adm] at v
    unfold MovingChoice.front
    rw [as_trace _ mask.weights]
    exact (mul_le_mul_of_nonneg_left v (by positivity)).trans hy
  obtain ⟨j,X,pos,norm,one,move,more⟩ := TraceSelection.extract mask hq (by positivity)
    (by positivity) hf v
  right
  refine ⟨t',Q,B,X,k',adm.1,norm,one,?_,?_⟩
  · intro h'
    exact more 2 _ (by positivity) (high_pair C ha hq pairs h' adm (tr Q adm.1) j pos hb hg)
  intro i hi
  obtain ⟨d,c,l⟩ := cc i hi
  exact ⟨d,c,move _ _ _ d l hζ (w j pos _ hi)⟩

end Growth.NestedPairs
end

/- Growth project. Reduction of any bounded order to three and four
   slots using the same rank choice at every level. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FixedOrder
open Finset Join CutSlots SlotAction SamplingExpansion DirectSumList RepeatedInput
open Doubling SlotSpectrum CellAction BeforeMask ThresholdCell AdaptedMask
open SingleCapture MarginalRows MovingChoice
open ShortRemainders (Covered w)
open scoped Classical
set_option maxHeartbeats 550000

variable {I D J : Type} [Fintype I] [DecidableEq I] [Fintype D]
  {T : (Option I → D) → ℝ} {s : Finset I} {l : Finset J}
  {δ z d r e v c f y : ℝ} {q p : D → ℝ} {n m : ℕ}
  {W : J → D → D → ℝ} {U : J × J → D → D → ℝ}
  {b g B : Finset I → ℝ} {M : Type} [Fintype M] [Nonempty M] [DecidableEq M]
  [Nonempty D] [DecidableEq D] {ρ τ μ ζ : ℝ} {Y a : ℝ}
  {H : ∀ s : Finset I, Fin m → D → (s → D) → ℝ}

def angle (s : Finset I) (D : Type) [Fintype D] (n : ℕ) (δ g ζ f : ℝ) :=
  Real.sqrt (MovingMask.cost (Option s) D (ThresholdCell.error s D n δ g) ζ/f)

theorem bounded (t : normSq T ≤ 1) (hq : Block q)
    (support : Support p T) (o : ∀ i ∈ l, Dot (W i)) (u : ∀ i ∈ l, Shift (W i) T δ)
    (hn : 0 < n) (hb : ∀ s, 0 < b s) (hg : ∀ s, 0 < g s)
    (low : ∀ s : Finset I, 1 ≤ s.card → s.card ≤ 3 →
      b s + (Fintype.card (FrontRow s D):ℝ)*g s ≤ B s ∧ w M^s.card * B s ≤ Y)
    (fit : ∀ s : Finset I, s.card = 1 → LocalSix.First s p W U l (H s) n (b s)
      (ThresholdCell.error s D n δ (g s)) d r e)
    (axes : ∀ s : Finset I, s.card = 1 → BoundedSample.Axes T s (H s) z)
    (simultaneous : Captures W l q (2*|δ|/(1/d^2)) c)
    (rel : Pairs W l U) (eq : d = Fintype.card D) (hc : 0 ≤ c) (h : c ≤ 1/d)
    (cap : ∀ s : Finset I, 2 ≤ s.card → s.card ≤ 3 →
      Narrow q U l n (b s) (ThresholdCell.error s D n δ (g s)) d c v ζ) (hζ : 0 ≤ ζ)
    (hf : 0 < f) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hy : 0 ≤ y) (hY : 0 ≤ Y) (ha : 0 ≤ a)
    (term1 : 2*(2*e+20*r/d+8*((m:ℝ)*z)) ≤ y)
    (cost1 : ∀ s : Finset I, s.card = 1 → 2*e+20*r/d+8*((m:ℝ)*z)+B s ≤ a)
    (term2 : ∀ s : Finset I, 2 ≤ s.card → s.card ≤ 3 →
      2^s.card * (f+(Fintype.card (Option s):ℝ)*(v*(4/d))) ≤ y)
    (hm : w M ≤ 1) (hρ : 0 < ρ) (hτ : 0 < τ)
    (budget : BoundedSample.cost I M D y Y ≤ ρ)
    (pad : (1+μ^2)^Fintype.card I ≤ τ)
    (tr : ∀ Q : D → D → ℝ, Dot Q → Dot (SpectralList.swap Q)) :
    Covered M (BeforeMask.output q T) T q μ ρ τ ∨
      ∃ s : Finset I, 2 ≤ s.card ∧ s.card ≤ 3 ∧
        NestedPairs.Found s U l n (b s) (4/d/f) (a/b s/f) (angle s D n δ (g s) ζ f) := by
  have hd : 0 < d := by rw [eq];positivity
  have h₄ : 0 ≤ 4/d := by positivity
  have unit := CaptureSlot.single t o u hq eq hc h simultaneous
  let C := MovingChoice.select T b g hg
  have one (s : Finset I) (k : s.card = 1) :
      TraceTest q s (MovingChoice.front C s) d r e ((m:ℝ)*z) :=
    BoundedSample.first t support o u (C s).spec (C s).window hn (hb s) (hg s)
      (LocalSix.first (fit s k) o rel hd hr he) hd (axes s k)
      (left_cut hq h₄ (unit none) s) (right_cut hq h₄ unit k)
  have small (s : Finset I) (i : 1 ≤ s.card) (j : s.card ≤ 3) :
      0 ≤ B s ∧ Cut (columns (back C s)) (B s) ∧ w M^s.card * B s ≤ Y := by
    obtain ⟨n,u⟩ := low s i j
    have x := hb s
    have z := hg s
    exact ⟨le_trans (by positivity) n, MovingChoice.lower C x z n,u⟩
  have pairs (i : I) : Cut (PairInput.restricted T q {i}) a := by
    have j : ({i}:Finset I).card = 1 := card_singleton _
    obtain ⟨a₀,b₀,_⟩ := small {i} j.ge (by rw [j];decide)
    exact cut_mono (PairInput.bound (MovingChoice.split C _) t hq hd hr he
      a₀ b₀ (one _ j)) (cost1 _ j)
  by_cases found : ∃ s : Finset I, 2 ≤ s.card ∧ s.card ≤ 3 ∧
        NestedPairs.Found s U l n (b s) (4/d/f) (a/b s/f) (angle s D n δ (g s) ζ f)
  · exact .inr found
  left
  have pos (s : Finset I) (u : s ∈ nonvoid I) : 1 ≤ s.card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp u).1)
  refine BoundedSample.padded (BoundedSample.three hq t (fun s _ _ => MovingChoice.split C s)
    (fun s z v => small s (pos s z) v) ?_) hq ((SixChoice.norm hq).trans t)
    hy hY hm hρ hτ budget t pad
  intro s z k
  rcases (pos s z).eq_or_lt with j|j
  · rw [← j,pow_one,← BeforeMask.total]
    exact (mul_le_mul_of_nonneg_left (first_level hq (MovingChoice.split C s) t
      (one s j.symm) hd hr he) (by norm_num : (0:ℝ) ≤ 2)).trans term1
  exact (NestedPairs.many (s:=s) C t hq o u hn (hb _) (hg _) (of_tensor h₄ unit s)
    rel eq hc h (cap s j k) hζ ha hf tr pairs (term2 s j k)).resolve_right
    (fun x => found ⟨s,j,k,x⟩)


end Growth.FixedOrder

namespace Growth.FixedOrder
open Finset Module Submodule InnerProductSpace TwoFrames Letters BlockRun
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Join CutSlots SlotAction SlotSpectrum CellAction ThresholdCell
open ShortRemainders (Covered)
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 590000

variable {I A M D E : Type} [Fintype M] [Fintype D] [Fintype A] [DecidableEq A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : I → Rot E} {l s : Finset I} {J K : E →L[ℝ] E}
  {r m n k w i N : ℕ} {a z ε ζ e ρ τ μ δ d f y Y h κ ξ χ : ℝ}
  {θ α β : ℕ → ℝ} {P Q : Submodule ℝ E} {b : OrthonormalBasis D ℝ E}
  {p q : D → ℝ} {T : (Option A → D) → ℝ} {B C R : Finset A → ℝ}

def SmallAxes (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E)
    (T : (Option A → D) → ℝ) (z : ℝ) :=
  ∀ X : Finset A, ∀ [_u : Unique X], BoundedSample.Axes T X
    (ScalarAxes.axes b (ScalarAxes.cols X b) J K) z

open ScalarAxes in
theorem tests (g : System l W J K r w ζ ε a)
    (v : Setup W l J K r m n k θ α β ζ i s P Q b p q)
    (hd : (0:ℝ) < finrank ℝ E) (hw : k^n ≤ w)
    (B δ : Finset A → ℝ) (small : SmallAxes b J K T z)
    (price : ∀ X : Finset A, X.card = 1 → Price (Fintype.card D) N k r
      (B X) (δ X) e a ε (θ i) (α i)) :
    ∃ H : ∀ X : Finset A, UnitIndex J K → D → (X → D) → ℝ,
      ∀ X : Finset A, X.card = 1 → BoundedSample.Axes T X (H X) z ∧
        One W s b p X (H X) N k (B X) (δ X) e (θ i) (α i) := by
  have allow (X : Finset A) (c : X.card = 1) (t : Finset I) (h : Allow s t N (B X) 1) :
      Allowed t W J K r ε a := by
    have f := RankStage.next v.cell (Letters.cell h (price X c).1)
    exact g.scalar t ⟨f.1,f.2.trans (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right v.stages.room v.index).trans hw))⟩
  refine Classical.axiomOfChoice
    (β:=fun X : Finset A => UnitIndex J K → D → (X → D) → ℝ)
    (r:=fun X H => X.card = 1 → BoundedSample.Axes T X H z ∧
        One W s b p X H N k (B X) (δ X) e (θ i) (α i)) ?_
  intro X
  by_cases c : X.card = 1
  · let _ : Unique X := Classical.choice
      (Fintype.card_eq_one_iff_nonempty_unique.mp (by simpa using c : Fintype.card X = 1))
    obtain ⟨x,d₀,t,u,g',w⟩ := price X c
    refine ⟨axes b (cols X b) J K,fun _ => ⟨small X,t,8*r,_,u,g',?_,x,w⟩⟩
    intro t w Y _ j _ h
    have m : t ⊆ l := w.choose_spec.2.1.trans v.cell.1
    have u := ScalarAxes.convert b hd g.jk (ScalarAxes.central g.cj m)
      (ScalarAxes.central g.ck m) (allow X c _ w) j h d₀
    rw [finrank_eq_card_basis b.toBasis] at u
    exact u
  exact ⟨0,fun y => (c y).elim⟩

variable [Nonempty M] [DecidableEq M] [Nonempty D] [DecidableEq D]

theorem reduce (g : System l W J K r w ζ ε a)
    (v : Setup W l J K r m n k θ α β ζ i s P Q b p q) (hw : k^n ≤ w)
    (t : normSq T ≤ 1) (support : Support p T)
    (u : ∀ j ∈ s, Shift (Family b W j) T δ) (small : SmallAxes b J K T z)
    (hn : 0 < N) (hb : ∀ X, 0 < B X) (hg : ∀ X, 0 < C X)
    (low : ∀ X : Finset A, 1 ≤ X.card → X.card ≤ 3 →
      B X + (Fintype.card (FrontRow X D):ℝ)*C X ≤ R X ∧
        ShortRemainders.w M^X.card * R X ≤ Y)
    (one : ∀ X : Finset A, X.card = 1 → Price (Fintype.card D) N k r (B X)
      (ThresholdCell.error X D N δ (C X)) e a ε (θ i) (α i))
    (two : ∀ X : Finset A, 2 ≤ X.card → X.card ≤ 3 → Two D N k (B X)
      (ThresholdCell.error X D N δ (C X)) (β i))
    (eq : d = Fintype.card D) (test : 2*(d^2*(2*|δ|/(1/d^2))) ≤ α i)
    (hf : 0 < f) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (hY : 0 ≤ Y) (ha : 0 ≤ h)
    (term1 : 2*(2*e+20*((r:ℝ)/n)/d+8*(4*z)) ≤ y)
    (cost1 : ∀ X : Finset A, X.card = 1 → 2*e+20*((r:ℝ)/n)/d+8*(4*z)+R X ≤ h)
    (term2 : ∀ X : Finset A, 2 ≤ X.card → X.card ≤ 3 →
      2^X.card * (f+(Fintype.card (Option X):ℝ)*(r*(4/d))) ≤ y)
    (hm : ShortRemainders.w M ≤ 1) (hρ : 0 < ρ) (hτ : 0 < τ)
    (budget : BoundedSample.cost A M D y Y ≤ ρ)
    (pad : (1+μ^2)^Fintype.card A ≤ τ) :
    Covered M (BeforeMask.output q T) T q μ ρ τ ∨
      ∃ X : Finset A, 2 ≤ X.card ∧ X.card ≤ 3 ∧
        NestedPairs.Found X (Family b (Letters.pair W)) s N (B X) (4/d/f) (h/B X/f)
          (angle X D N δ (C X) (RankStage.cost m (β i)) f) := by
  subst d
  have nn : 0 ≤ RankStage.cost m (β i) := by
    have h := beta_nonneg v
    unfold RankStage.cost
    positivity
  have hd : (0:ℝ) < finrank ℝ E := by rw [finrank_eq_card_basis b.toBasis]; positivity
  obtain ⟨H,h⟩ := tests g v hd hw B (fun X => ThresholdCell.error X D N δ (C X)) small one
  have rank : (finrank ℝ (pairSpace J K):ℝ) ≤ 4 := by exact_mod_cast pair_dim J K
  refine bounded t v.second.1 support (fun j _ => TwoFrames.orthogonal b b (W j)) u hn hb hg low
    (fun X x => Letters.first v (by positivity) (h X x).2) (fun X x => (h X x).1)
    ?_ (relative b W s) rfl (sq_nonneg (RankStage.radius m))
    (Letters.epsilon (Letters.here v) b Fintype.card_pos)
    (fun X x x' => Letters.second v (two X x x')) nn hf (by positivity) he hy hY ha
    ?_ ?_ term2 hm hρ hτ budget pad (fun _ => SampleExit.across b)
  · exact Letters.original v.second (Letters.here v) v.cap (start_test v) test (by positivity)
  · refine le_trans ?_ term1
    gcongr
  intro X c
  refine le_trans ?_ (cost1 X c)
  gcongr


open SampleExit SpectralSample Doubling
variable {L : Finset (Rot E)}

omit [Nonempty M] [DecidableEq M] in
theorem output (test : Test A M D L r ξ a κ ρ τ μ)
    (v : Mask b q Q) (k : finrank ℝ Q ≤ r)
    (f : Fixed L id Q.starProjection ξ)
    (h : ∀ U ∈ L, Shift (TwoFrames.matrix b U) T a)
    (z : normSq T = 1) (e : Holds T (RepeatedInput.slots ∅) κ) :
    ¬ Choice M b T q Q μ ρ τ := by
  obtain ⟨law,s,p,q,j,n,ζ,η,y,γ,δ,ε,u,t,g,θ,w,cost,size,h₁,h₂,h₃,ex,ey,hg,ht,
    bound,kk,wide₀,rank⟩ := test
  intro d
  apply SampleWords.reject w cost size rank v k f h₁ h₂ h h₃ ex ey
  have o : 0 ≤ θ := (cost.low.trans ht).le
  rw [← z] at wide₀
  exact sample (W:=id) d k (distributed b kk e wide₀) hg o z.le h w.rigid bound ht


def Excluded (X : Finset A) (D : Type) [Fintype D] (L : Finset (Rot E)) (a h δ : ℝ) :=
  ∀ (b : OrthonormalBasis D ℝ E) (Y : (Option X → D) → ℝ),
    normSq Y = 1 → Sizes Y 1 a → (X.card = 3 → Sizes Y 2 h) →
    ¬ ∀ U ∈ L, Shift (TwoFrames.matrix b U) Y δ

omit [DecidableEq D] [Nonempty D] [DecidableEq A] [Fintype A] in
theorem adapt (X : Finset A) (b : OrthonormalBasis D ℝ E)
    (lower : ∀ t, Allow s t N z 2 → Excluded X D (rel W t) a h δ) :
    ¬ NestedPairs.Found X (Family b (Letters.pair W)) s N z a h δ := by
  rintro ⟨t,V,Z,Y,c,v,t₀,t₁,t₂,p⟩
  obtain ⟨d,e⟩ := adapted b v
  apply lower t c d Y t₀ t₁ t₂
  intro U u
  obtain ⟨j,o,rfl⟩ := mem_image.mp u
  rw [SampleExit.transform b d e v (Letters.pair W j) (p j o).2.1]
  exact (p j o).2.2

theorem exclusion (g : System l W J K r w ζ ε a)
    (v : Setup W l J K r m n k θ α β ζ i s P Q b p q) (plan : Schedule (finrank ℝ E) r w m n k θ α β ζ)
    (ne : s.Nonempty) (t : normSq T = 1) (support : Support p T)
    (u : ∀ U ∈ rel W s, Shift (TwoFrames.matrix b U) T δ) (small : SmallAxes b J K T z)
    (hn : 0 < N) (hb : ∀ X, 0 < B X) (hg : ∀ X, 0 < C X)
    (low : ∀ X : Finset A, 1 ≤ X.card → X.card ≤ 3 →
      B X + (Fintype.card (FrontRow X D):ℝ)*C X ≤ R X ∧
        ShortRemainders.w M^X.card * R X ≤ Y)
    (one : ∀ X : Finset A, X.card = 1 → Price (Fintype.card D) N k r (B X)
      (ThresholdCell.error X D N δ (C X)) e a ε (θ i) (α i))
    (two : ∀ X : Finset A, 2 ≤ X.card → X.card ≤ 3 → Two D N k (B X)
      (ThresholdCell.error X D N δ (C X)) (β i))
    (eq : d = Fintype.card D) (test : 2*(d^2*(2*|δ|/(1/d^2))) ≤ α i)
    (hf : 0 < f) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (hY : 0 ≤ Y) (ha : 0 ≤ h)
    (term1 : 2*(2*e+20*((r:ℝ)/n)/d+8*(4*z)) ≤ y)
    (cost1 : ∀ X : Finset A, X.card = 1 → 2*e+20*((r:ℝ)/n)/d+8*(4*z)+R X ≤ h)
    (term2 : ∀ X : Finset A, 2 ≤ X.card → X.card ≤ 3 →
      2^X.card * (f+(Fintype.card (Option X):ℝ)*(r*(4/d))) ≤ y)
    (hm : ShortRemainders.w M ≤ 1) (hρ : 0 < ρ) (hτ : 0 < τ)
    (budget : BoundedSample.cost A M D y Y ≤ ρ)
    (pad : (1+μ^2)^Fintype.card A ≤ τ)

    (main : Test A M D (rel W s) r (RankStage.cost m (α i)) δ κ ρ τ μ)
    (lower : ∀ X : Finset A, 2 ≤ X.card → X.card ≤ 3 → ∀ t, RankStage.Cell l t w →
      Excluded X D (rel W t) (4/d/f) (h/B X/f)
        (angle X D N δ (C X) (RankStage.cost m (β i)) f)) :
    ¬ Holds T (RepeatedInput.slots ∅) κ := by
  intro e₀
  obtain ⟨j,o⟩ := ne
  have move (i) (h : i ∈ s) : Shift (Family b (SixExit.translate W j) i) T δ :=
    u _ (Letters.member (i:=(j,i)) (mem_product.mpr ⟨o,h⟩))
  obtain v₀|⟨X,f₁,f₂,alt⟩ := reduce (SixExit.system g j (v.cell.1 o)) (SixExit.frame v j)
    plan.price t.le support move small hn hb hg low one two eq test hf he hz hy hY ha term1
    cost1 term2 hm hρ hτ budget pad
  · exact output main v.second v.middle.rank v.middle.fixed u t e₀
      (SpectralSample.masked v.second v₀)
  rw [SixExit.pairs] at alt
  refine adapt X b ?_ alt
  intro t x
  exact lower X f₁ f₂ t (cheap plan v.index (RankStage.next v.cell
    (Letters.cell x (two X f₁ f₂).1)))

omit [Nonempty M] [DecidableEq M] [DecidableEq D] [Fintype A] [DecidableEq A]
  [FiniteDimensional ℝ E] in
theorem by_four (X : Finset A) (x : X.card = 3)
    (test : LabelCut.Forbidden (Fin 5) D L y z ε)
    (p : 0 ≤ a) (v : 0 ≤ h) (u : 0 ≤ δ)
    (x₁ : Fintype.card D * (a*a) ≤ y) (x₂ : Fintype.card D * (h*a) ≤ z)
    (x₃ : 2*Real.sqrt (Fintype.card D)*δ ≤ ε) :
    Excluded X D L a h δ :=
  fun b _ n s t => LabelCut.four rfl (by simp [x]) b test n s (t x) p v u x₁ x₂ x₃

omit [Fintype A] [DecidableEq A] in
theorem by_three (X : Finset A) (x : X.card = 2)
    (test : Test (Fin 5) M D L r 0 (4*(Fintype.card D)*δ)
      ((Fintype.card D:ℝ)^3*a^4) ρ τ μ)
    (p : 0 ≤ a) (hρ : 0 < ρ) (hτ : 0 < τ)
    (spare : let d : ℝ := Fintype.card D
      d*ProperCuts.charge (2/(Fintype.card M:ℝ)) (d^3*a^4) 5 ≤ ρ^2)
    (pad : (1+μ^2)^5 ≤ τ) :
    Excluded X D L a h δ :=
  fun b _ n s _ => LabelCut.three (by simp [x]) b test n s p hρ hτ spare pad



end Growth.FixedOrder

namespace Growth.FixedOrder
open Finset Module Submodule InnerProductSpace
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open Letters BlockRun SampleWords
open WordSupply (drift many)
open scoped RealInnerProductSpace Pointwise Classical
set_option maxHeartbeats 265000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {W : I → Rot E} {l t s : Finset I}
  {P H : Submodule ℝ E} {J K : E →L[ℝ] E} {D : Finset (Rot E)}
  {r p y q w m j : ℕ} {ζ ε η δ a b ξ : ℝ}


variable [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {L R : E →ₗᵢ[ℝ] F} {A : I → Rot F} {r₀ : ℕ} {τ : ℝ}


variable {G : Type} [Fintype G] [DecidableEq G]
def Ready (W : I → Rot E) (l : Finset I) (G M D : Type) [Fintype G] [DecidableEq G]
    [Fintype M] [Fintype D] (r w : ℕ) (ξ a κ ρ τ μ : ℝ) :=
  ∀ t, RankStage.Cell l t w → SampleExit.Test G M D (rel W t) r ξ a κ ρ τ μ

variable {M B : Type} [Fintype M] [Fintype B] {κ ρ σ μ θ : ℝ}

def Figures (G M B : Type) [Fintype G] [DecidableEq G] [Fintype M] [Fintype B]
    (d d₀ r p m y : ℕ) (ξ η a κ ρ σ μ : ℝ) :=
  ∃ (j n u l k : ℕ) (ω h g t b v e α β : ℝ),
    0 < ω ∧ 2+ω ≤ 2^l*ω ∧ 1 ≤ (k:ℝ)*ω ∧ k*(l*d^2+1) ≤ u ∧
    0 < h ∧ d*h ≤ 1/8 ∧ (d:ℝ)^2*(h⁻¹ * ShortTurns.fee ω ω) ≤ ξ ∧
    0 ≤ v ∧ (d:ℝ) ≤ 4^j * v^2 ∧ (j:ℝ)*(drift p m+e)+2*v ≤ 1/20000 ∧
    RecordedRows.Budget G M B n (drift p m) (u*η) μ α β (2*((p^4:ℕ)+u:ℝ)*a) σ t e ∧
    RecordedRows.count (G × M) B n ^ j ≤ 2^(d₀*y) ∧
    0 ≤ η ∧ η ≤ ξ ∧ 0 ≤ a ∧ 0 < g ∧ t < b ∧ (d:ℝ)^2*(g⁻¹*(2*|a|)) ≤ ξ ∧
    0 ≤ κ ∧ d*(b+d*g)+r*κ < 1 ∧ 16*(2*r+2*ρ/(b-t)) ≤ d

theorem test {d₀ : ℕ}
    (f : Figures G M B (finrank ℝ E) d₀ r p m y ξ η a κ ρ σ μ)
    (hard : Rigid D (fun R => op R) r ξ)
    (supply : ∃ T ⊆ D^(p^4), UDSeparated T (1/20000) ∧
      2^(d₀*y) < T.card ∧ ∀ H : Submodule ℝ E, finrank ℝ H ≤ r →
        Fixed D id H.starProjection ξ → ShortTurns.Quiet T H (drift p m)) :
    SampleExit.Test G M B D r η a κ ρ σ μ := by
  obtain ⟨j,n,u,l,k,ω,h,g,t,b,v,e,α,β,x,box,fit,len,h₀,h₁,h₂,v₀,v₁,v₂,bud,size,
    η₀,η₁,a₀,g₀,t₀,g₁,κ₀,m₀,m₁⟩ := f
  obtain ⟨T,j₀,j₁,j₂,j₃⟩ := supply
  obtain ⟨law,short,cmp⟩ := short_law (a:=0) D x x box fit (by simpa using len)
  rw [pow_zero,inv_one,mul_one] at cmp
  refine ⟨law,T,p^4,u,j,n,ξ,drift p m,e,_,α,β,_,t,g,b,
    ⟨j₀,short,⟨ω,ω,h,cmp,x.le,x.le,h₀,h₁,h₂⟩,hard,j₃,
    ⟨v,v₀,v₁,fun U a V b c => v₂.trans_lt (j₁ U a V b c)⟩⟩,bud,
    size.trans_lt j₂,η₀,η₁,a₀,le_rfl,le_rfl,g₀,t₀,g₁,κ₀,m₀,m₁⟩


theorem uniform
    (h : Front.Force s A q r₀ y p τ)
    (sub : l ⊆ s) (ne : l.Nonempty)
    (labels : s.card*w ≤ 2^(r₀*y)*l.card)
    (big : 80000 ≤ (p:ℝ)) (tiny : τ ≤ ((p:ℝ)^24)⁻¹)
    (cost : 2*r₀ ≤ finrank ℝ F) (small : finrank ℝ F+r ≤ finrank ℝ E+q)
    (z : Tracks l A W L R δ) (pos : 0 ≤ δ)
    (sys : System l W J K r w ζ ε b) (room : 5*r ≤ finrank ℝ E)
    (large : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (e : 0 ≤ ξ) (test₀ : (m:ℝ)^30*ξ ≤ ζ) (fit : 8*(δ+2*((m:ℝ)^30*ξ)) ≤ τ)
    (f : Figures G M B (finrank ℝ E) (finrank ℝ F) r p m y ξ η a κ ρ σ μ) :
    Ready W l G M B r w η a κ ρ σ μ := by
  intro t c
  have hp : 1 ≤ (m:ℝ) := by linarith
  have limit : ξ ≤ ζ :=
    (le_mul_of_one_le_left e (one_le_pow₀ hp)).trans test₀
  have v : Shrink s t (2^(r₀*y)) := by
    refine ⟨c.1.trans sub,?_,?_⟩
    · by_contra! k
      have u := c.2
      rw [k,card_empty,mul_zero] at u
      exact (card_pos.mpr ne).not_ge u
    · refine Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr ne)
      calc
        _ ≤ s.card*(w*t.card) := Nat.mul_le_mul_left _ c.2
        _ = s.card*w*t.card := (mul_assoc _ _ _).symm
        _ ≤ _ := by rw [mul_right_comm (2^(r₀*y))]; exact Nat.mul_le_mul_right _ labels
  have g : RankStage.Geometry (rel W t) J K r m ζ := by
    refine ⟨sys.jk,?_,?_,sys.hard t c,room,large,dim⟩
    · intro U u
      obtain ⟨i,v,rfl⟩ := mem_image.mp u
      exact ScalarAxes.central sys.cj c.1 _ v
    intro U u
    obtain ⟨i,v,rfl⟩ := mem_image.mp u
    exact ScalarAxes.central sys.ck c.1 _ v
  have hard : Rigid (rel W t) (fun U => op U) r ξ :=
    fun P h => g.hard P fun U u => (h U u).trans limit
  exact test f hard (many h v big tiny cost small (fun i j => z i (c.1 j)) pos
    g e test₀ fit)


variable {u : Finset I} {τ₀ : ℝ} {C : Stages (finrank ℝ F) r τ₀} {c : ℕ}

theorem retained (b₀ : ScalarBlock u A w (-1) C c l W L R J K)
    (stable : NoSplitAfter u A r (3*w) (-1) τ₀) (d : 3*r ≤ finrank ℝ F)
    (h : Front.Force s A q r₀ y p τ) (sub : u ⊆ s) (ne : l.Nonempty)
    (labels : s.card*2^(3*w) ≤ 2^(r₀*y)*u.card)
    (big : 80000 ≤ (p:ℝ)) (tiny : τ ≤ ((p:ℝ)^24)⁻¹)
    (cost : 2*r₀ ≤ finrank ℝ F) (small : 3*r ≤ q) (room : 5*r ≤ finrank ℝ E)
    (large : 80000 ≤ (m:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m)
    (e : 0 ≤ ξ) (test₀ : (m:ℝ)^30*ξ ≤ τ₀-4*C.track c)
    (fit : 8*(C.track c+2*((m:ℝ)^30*ξ)) ≤ τ)
    (f : Figures G M B (finrank ℝ E) (finrank ℝ F) r p m y ξ η a κ ρ σ μ) :
    Ready W l G M B r (2^w) η a κ ρ σ μ := by
  have x := b₀.price_ok
  rw [Front.price_labels,Front.price_labels] at x
  have i : c*w ≤ 2*w := Nat.mul_le_mul_right _ b₀.stage
  have z : s.card*2^w ≤ 2^(r₀*y)*l.card := by
    refine Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr (ne.mono b₀.sub))
    calc
      _ ≤ s.card*2^w*(2^(c*w)*l.card) := Nat.mul_le_mul_left _ x
      _ = s.card*2^(w+c*w)*l.card := by rw [pow_add]; ring
      _ ≤ s.card*2^(3*w)*l.card := by gcongr;omega
      _ ≤ _ := by rw [mul_right_comm (2^(r₀*y))]; exact Nat.mul_le_mul_right _ labels
  have k : c*r ≤ 2*r := Nat.mul_le_mul_right _ b₀.stage
  have b₁ := b₀.rank
  exact uniform h (b₀.sub.trans sub) ne z big tiny cost (by omega) b₀.track
    (C.dp _ b₀.stage) (BlockRun.system b₀ stable d ne) room large dim e test₀ fit f


end Growth.FixedOrder
end

/- Growth project. Removing the exceptional output and all scalar
   insertions by one orthogonal projection. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.OutputProjection
open Finset Module Submodule InnerProductSpace ExactNesting
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open scoped RealInnerProductSpace
set_option maxHeartbeats 460000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L H : Submodule ℝ V} {U : V →L[ℝ] V} {X : V} {a t : ℝ}

theorem dual (p : ∀ y ∈ L, ‖H.starProjection y‖ ≤ a*‖y‖)
    (ha : 0 ≤ a) (x : V) (h : x ∈ H) : ‖L.starProjection x‖ ≤ a*‖x‖ := by
  by_cases e : L.starProjection x = 0
  · rw [e,norm_zero];positivity
  let y := L.starProjection x
  have v := p y (L.starProjection_apply_mem _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr e)
  change ‖y‖ * ‖y‖ ≤ a*‖x‖*‖y‖
  calc
    _ = ⟪H.starProjection y,x⟫ := by
      rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr h,← sq]
      exact (proj_inner L x).symm
    _ ≤ _ := (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right v (norm_nonneg _)).trans_eq (mul_right_comm _ _ _))

theorem pieces (p : ∀ y ∈ L, ‖H.starProjection y‖ ≤ (1/2)*‖y‖) (x : V)
    (u : x ∈ L ⊔ H) :
    ∃ y ∈ L, ∃ z ∈ H, x = y+z ∧ ‖y‖ ≤ 2*‖x‖ ∧ ‖z‖ ≤ 2*‖x‖ := by
  obtain ⟨y,h,z,k,rfl⟩ := Submodule.mem_sup.mp u
  have v := H.norm_starProjection_apply_le (y+z)
  have w := L.norm_starProjection_apply_le (y+z)
  rw [map_add,starProjection_eq_self_iff.mpr k] at v
  rw [map_add,starProjection_eq_self_iff.mpr h] at w
  have a := norm_sub_norm_le z (-(H.starProjection y))
  have b := norm_sub_norm_le y (-(L.starProjection z))
  rw [sub_neg_eq_add,add_comm z,norm_neg] at a
  rw [sub_neg_eq_add,norm_neg] at b
  have c := dual p (by norm_num) z k
  exact ⟨y,h,z,k,rfl,by linarith only [a,b,c,p y h,v,w],by linarith only [a,b,c,p y h,v,w]⟩

theorem charge (p : ∀ y ∈ L, ‖H.starProjection y‖ ≤ (1/2)*‖y‖) (x : V) :
    ‖(L ⊔ H : Submodule ℝ V).starProjection x‖ ≤
      2*(‖L.starProjection x‖+‖H.starProjection x‖) := by
  let R := L ⊔ H
  by_cases f : R.starProjection x = 0
  · change ‖R.starProjection x‖ ≤ _
    rw [f,norm_zero];positivity
  obtain ⟨y,h,z,k,u,b,c⟩ := pieces p _ (R.starProjection_apply_mem x)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr f)
  change ‖R.starProjection x‖*‖R.starProjection x‖ ≤ _
  rw [← sq,← proj_inner R x,u,inner_add_left]
  have e (P : Submodule ℝ V) (w : V) (d : w ∈ P) (v : ‖w‖ ≤ 2*‖y+z‖) :
      ⟪w,x⟫ ≤ 2*‖y+z‖ * ‖P.starProjection x‖ := by
    rw [← starProjection_eq_self_iff.mpr d,inner_starProjection_left_eq_right]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))
  rw [u] at b c
  exact (add_le_add (e L y h b) (e H z k c)).trans_eq (by ring)

theorem combine {B : V → V → ℝ}
    (p : ∀ y ∈ L, ‖H.starProjection y‖ ≤ (1/2)*‖y‖)
    (d : ∀ x y z, B (x+y) z = B x z + B y z)
    (l : Cross L B 0) (r : Cross H B t) (v : 0 ≤ t) :
    Cross (L ⊔ H) B (2*t) := by
  intro x h w k
  obtain ⟨y,u,z,e,f,_,g⟩ := pieces p x h
  rw [← inf_orthogonal] at k
  rw [f,d]
  rw [f] at g
  have q := (abs_add_le _ _).trans (add_le_add (l _ u w k.1) (r _ e w k.2))
  rw [zero_mul,zero_mul,zero_add] at q
  exact q.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g v)
    (norm_nonneg _)).trans_eq (by ring))

theorem commute_sup (p : ∀ y ∈ L, ‖H.starProjection y‖ ≤ (1/2)*‖y‖)
    (l : ‖L.starProjection*U - U*L.starProjection‖ ≤ 0)
    (h : ‖H.starProjection*U - U*H.starProjection‖ ≤ t) :
    ‖(L ⊔ H : Submodule ℝ V).starProjection*U -
      U*(L ⊔ H : Submodule ℝ V).starProjection‖ ≤ 4*t := by
  have v := (norm_nonneg _).trans h
  have z := ExactNesting.commute
    (combine p (fun _ _ _ => by rw [map_add,inner_add_left]) (blocks l).1 (blocks h).1 v)
    (combine p (fun _ _ _ => inner_add_right _ _ _) (blocks l).2 (blocks h).2 v)
    (by positivity)
  exact z.trans_eq (by ring)

theorem residual (R : Submodule ℝ V) (x : V)
    (h : ‖R.starProjection*U-U*R.starProjection‖ ≤ t) :
    ‖Rᗮ.starProjection x-U (Rᗮ.starProjection x)‖ ≤ ‖x-U x‖+t*‖x‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Rᗮ.starProjection (U x)) _).trans ?_
  rw [← map_sub]
  refine add_le_add (Rᗮ.norm_starProjection_apply_le _) ?_
  have e : Rᗮ.starProjection (U x)-U (Rᗮ.starProjection x) =
      -((R.starProjection*U-U*R.starProjection) x) := by
    rw [R.starProjection_orthogonal]
    change (U x- R.starProjection (U x))-U (x-R.starProjection x) =
      -(R.starProjection (U x)-U (R.starProjection x))
    rw [map_sub]
    abel
  rw [e,norm_neg]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))


open TensorProduct ContinuousLinearMap

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T Z : E ⊗[ℝ] F} {P : Submodule ℝ E} {R : Submodule ℝ (E ⊗[ℝ] F)}

def output (P : Submodule ℝ E) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : Submodule ℝ (E ⊗[ℝ] F) where
  carrier := {Y | ∀ x, mat Y x ∈ P}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro Y W y w x
    rw [map_add,add_apply]
    exact P.add_mem (y x) (w x)
  smul_mem' := by
    intro a Y y x
    rw [map_smul,smul_apply]
    exact P.smul_mem a (y x)

theorem star (P : Submodule ℝ E) (T : E ⊗[ℝ] F) :
    (output P F).starProjection T = firstOp P.starProjection T := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro x
    rw [first_apply]
    exact P.starProjection_apply_mem _
  intro Y h
  have e : firstOp P.starProjection Y = Y := by
    apply mat_injective
    ext x
    rw [first_apply,starProjection_eq_self_iff.mpr (h x)]
  rw [inner_sub_left,first_move,e,sub_self]

theorem orth (h : T ∈ (output P F)ᗮ) :
    firstOp Pᗮ.starProjection T = T := by
  rw [first_orth,← star,(starProjection_apply_eq_zero_iff _).mpr h,sub_zero]

theorem move (P : Submodule ℝ E) (W : Rot E) (S : Rot F) :
    ‖(output P F).starProjection*op (congrIsometry W S) -
      op (congrIsometry W S)*(output P F).starProjection‖ ≤ commError P.starProjection W := by
  refine opNorm_le_bound _ (commError_nonneg _ _) fun x => ?_
  change ‖(output P F).starProjection (congrIsometry W S x) -
    congrIsometry W S ((output P F).starProjection x)‖ ≤ _
  rw [star,star]
  rw [first_interchange]
  exact (first_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map]; rfl)

theorem remove (h : ∀ Y ∈ R, ‖firstOp P.starProjection Y‖ ≤ (1/2)*‖Y‖)
    (T : E ⊗[ℝ] F) (ℓ : ℝ) (l : Spread R ℓ) (p : 0 ≤ ℓ) :
    let Z := (R ⊔ output P F : Submodule ℝ (E ⊗[ℝ] F))ᗮ.starProjection T
    Z ∈ Rᗮ ∧ Z ∈ (output P F)ᗮ ∧ ‖Z‖ ≤ ‖T‖ ∧
    ‖T-Z‖ ≤ 2*(‖R.starProjection T‖+Real.sqrt (finrank ℝ P)*‖mat T‖) ∧
    Real.sqrt (finrank ℝ E)*‖mat Z‖ ≤ Real.sqrt (finrank ℝ E)*‖mat T‖+ℓ*(2*‖T‖) := by
  intro Z
  let B := R ⊔ output P F
  have c : ∀ Y ∈ R, ‖(output P F).starProjection Y‖ ≤ (1/2)*‖Y‖ :=
    fun Y y => by rw [star];exact h Y y
  have a : Z ∈ Rᗮ ⊓ (output P F)ᗮ := by
    rw [inf_orthogonal]
    exact Bᗮ.starProjection_apply_mem _
  have eq : T-Z = B.starProjection T := by
    change T-Bᗮ.starProjection T = _
    rw [B.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,sub_sub_cancel]
  refine ⟨a.1,a.2,Bᗮ.norm_starProjection_apply_le _,?_,?_⟩
  · rw [eq]
    apply (charge c T).trans
    rw [star]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (first_rank _ _) _) (by norm_num)
  obtain ⟨Y,u,X,v,e,y,_⟩ := pieces c _ (B.starProjection_apply_mem T)
  have norm : ‖Y‖ ≤ 2*‖T‖ :=
    y.trans (mul_le_mul_of_nonneg_left (B.norm_starProjection_apply_le _) (by norm_num))
  have f : firstOp Pᗮ.starProjection (T-Y) = Z := by
    have r : T-Y = Z+X := by
      rw [← eq,sub_eq_iff_eq_add] at e
      rw [e]
      abel
    have x₀ : firstOp Pᗮ.starProjection X = 0 := by
      rw [first_orth,← star,starProjection_eq_self_iff.mpr v,sub_self]
    rw [r,first_sum,orth a.2,x₀,add_zero]
  have g : ‖mat Z‖ ≤ ‖mat (T-Y)‖ := by
    rw [← f]
    refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [first_apply]
    exact (Pᗮ.norm_starProjection_apply_le _).trans (le_opNorm _ _)
  rw [map_sub] at g
  refine (mul_le_mul_of_nonneg_left (g.trans (norm_sub_le _ _)) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl ((l Y u).trans (mul_le_mul_of_nonneg_left norm p))



variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {r : ℕ} {η ε δ ℓ u v : ℝ}

theorem loss (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ Real.sqrt (finrank ℝ E))
    (rank : finrank ℝ P ≤ r)
    (room : 8*(4*(r:ℝ)+Fintype.card (I × UnitIndex J K)) ≤ finrank ℝ E)
    (Z : E ⊗[ℝ] F) (z : Z ∈ inserts b c J K) :
    ‖firstOp P.starProjection Z‖ ≤ (1/2)*‖Z‖ := by
  have a := insertion_rank b c jk pos small P Z z
  have f : 8*(4*(finrank ℝ P:ℝ)+Fintype.card (I × UnitIndex J K)) ≤ finrank ℝ E := by
    refine le_trans ?_ room
    gcongr
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < finrank ℝ E by positivity)
  linarith only [a,mul_le_mul_of_nonneg_right f (sq_nonneg ‖Z‖)]

variable [DecidableEq D]

theorem stable (jk : ScalarList J K) (pos : 0 < finrank ℝ E)
    (small : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ Real.sqrt (finrank ℝ E))
    (rank : finrank ℝ P ≤ r)
    (room : 8*(4*(r:ℝ)+Fintype.card (I × UnitIndex J K)) ≤ finrank ℝ E)
    (U : Rot E) (j : J * op U = op U * J) (k : K * op U = op U * K)
    (moveP : commError P.starProjection U ≤ η)
    (moveT : ‖T - rotateFirst b c U T‖ ≤ ε) (n : ‖T‖ ≤ 1) :
    let Z := (inserts b c J K ⊔ output P F : Submodule ℝ (E ⊗[ℝ] F))ᗮ.starProjection T
    ‖Z - rotateFirst b c U Z‖ ≤ ε+4*η := by
  let A := op (rotateFirst b c U)
  let R := inserts b c J K
  have f : R.starProjection * A = A * R.starProjection := by
    apply ContinuousLinearMap.ext
    exact inserts_project b c j k
  have e := commute_sup (L:=R) (U:=A) (H:=output P F) (t:=η)
    (fun X x => by rw [star];exact loss b c jk pos small rank room X x)
    (by rw [f,sub_self,norm_zero]) ((move P U (liftRot b c U)).trans moveP)
  exact (residual _ T e).trans (add_le_add moveT (mul_le_of_le_one_right
    (by have := (commError_nonneg _ _).trans moveP; positivity) n))

structure Plan (d r k : ℕ) (ℓ u v : ℝ) : Prop where
  positive : 0 < d
  count : 2*(k:ℝ) ≤ Real.sqrt d
  rank : 8*(4*(r:ℝ)+k) ≤ d
  factor : 2*(k:ℝ) ≤ ℓ
  flat : 0 ≤ u
  limit : Real.sqrt r*u ≤ 1/64
  bound : 2*(Real.sqrt d*u+ℓ*2) ≤ Real.sqrt d*v

theorem prepare (jk : ScalarList J K)
    (plan : Plan (finrank ℝ E) r (Fintype.card (I × UnitIndex J K)) ℓ u v)
    (rank : finrank ℝ P ≤ r) (n : ‖T‖ ≤ 1) (low : 2/3 < ‖T‖)
    (flat : ‖mat T‖ ≤ u) (near : ‖(inserts b c J K).starProjection T‖ ≤ 1/64) :
    ∃ Y : E ⊗[ℝ] F, ‖Y‖ = 1 ∧ ‖mat Y‖ ≤ v ∧ Y ∈ (inserts b c J K)ᗮ ∧
      Y ∈ (output P F)ᗮ ∧
      ∀ (U : Rot E) (η ε : ℝ), J * op U = op U * J → K * op U = op U * K →
        commError P.starProjection U ≤ η → ‖T - rotateFirst b c U T‖ ≤ ε →
        ‖Y - rotateFirst b c U Y‖ ≤ 2*(ε+4*η) := by
  let R := inserts b c J K
  let Z := (R ⊔ output P F : Submodule ℝ (E ⊗[ℝ] F))ᗮ.starProjection T
  have lp : 0 ≤ ℓ := le_trans (by positivity) plan.factor
  obtain ⟨l,o,_,d,m⟩ := remove (loss b c jk plan.positive plan.count rank plan.rank)
    T ℓ (assembly_spread b c jk plan.positive plan.count plan.factor) lp
  have f : Real.sqrt (finrank ℝ P)*‖mat T‖ ≤ 1/64 :=
    (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr rank)) flat (norm_nonneg _)
      (Real.sqrt_nonneg _)).trans plan.limit
  have z : 1/2 ≤ ‖Z‖ := by
    have g := norm_sub_norm_le T Z
    change ‖T-Z‖ ≤ _ at d
    linarith only [g,d,low,near,f]
  have p : 0 < ‖Z‖ := by linarith
  have a : ‖Z‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ p).mpr (by linarith)
  refine ⟨‖Z‖⁻¹ • Z,?_,?_,Submodule.smul_mem _ _ l,Submodule.smul_mem _ _ o,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg p.le,inv_mul_cancel₀ p.ne']
  · rw [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg p.le]
    have pos : 0 < Real.sqrt (finrank ℝ E) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr plan.positive)
    apply le_of_mul_le_mul_left _ pos
    rw [mul_left_comm]
    refine le_trans ?_ plan.bound
    exact mul_le_mul a (m.trans (add_le_add (mul_le_mul_of_nonneg_left flat pos.le)
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num) n) lp)))
      (by positivity) (by have := plan.flat; positivity)
  intro U η ε j k w x
  rw [map_smul,← smul_sub,norm_smul,norm_inv,Real.norm_of_nonneg p.le]
  exact mul_le_mul a (stable b c jk plan.positive plan.count rank plan.rank U j k w x n)
    (norm_nonneg _) (by norm_num)

end Growth.OutputProjection
end

/- Growth project. Read the public tensor in an adapted basis after
   removing the output and the scalar span. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.TensorCoordinates
open Finset Module Submodule InnerProductSpace TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open CutSlots Join Doubling TwoFrames SlotAction Coordinates
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 515000

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  (d : OrthonormalBasis D ℝ E) {J K : E →L[ℝ] E} {T : E ⊗[ℝ] F}
  {v δ z : ℝ} {p : D → ℝ} {P : Submodule ℝ E}

def tail := liftedBasis b c (b.equiv d (Equiv.refl D))

omit [FiniteDimensional ℝ E] in
theorem read (x : I → D) : tail b c d x = mono b c (fun i => d (x i)) := by
  rw [tail,liftedBasis,OrthonormalBasis.coe_mk]
  simp only [OrthonormalBasis.equiv_apply_basis,Equiv.refl_apply]

def data (T : E ⊗[ℝ] F) (x : Option I → D) :=
  ⟪d (x none),mat T (tail b c d (fun i => x (some i)))⟫

theorem norm (T : E ⊗[ℝ] F) : normSq (data b c d T) = ‖T‖^2 := by
  rw [← measure _ (CoarseFit.frame I D),pair_norm (tail b c d),mass,sum_comm]
  exact sum_congr rfl fun x _ => Coordinates.parseval d (mat T (tail b c d x))

theorem supported (m : Mask d p P) (t : T ∈ (OutputProjection.output P F)ᗮ) :
    ThresholdCell.Support p (data b c d T) := by
  intro x h
  rw [data,← OutputProjection.orth t,first_apply,← inner_starProjection_left_eq_right,
    m.2,h,zero_smul,inner_zero_left]

theorem first [Nonempty D] (h : ‖mat T‖ ≤ v) :
    Holds (data b c d T) (RepeatedInput.slots ∅) (v^2) := by
  have a : Split (RepeatedInput.slots (∅ : Finset I)) (CoarseFit.frame I D) := by
    constructor
    · rintro (_|i) z x y y'
      · rfl
      exact (notMem_empty _ z).elim
    rintro (_|i) z x y y'
    · exact (z trivial).elim
    rfl
  refine CutSlots.store _ a ?_
  intro x
  have e (i) : (∑ j, data b c d T (CoarseFit.frame I D (i,j)) * x j) =
      ⟪d i,mat T (coord (tail b c d) x)⟫ := by
    rw [TwoFrames.coord,map_sum,inner_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul,real_inner_smul_right,mul_comm];rfl
  simp only [e]
  rw [Coordinates.parseval,← Coordinates.dot (tail b c d),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((mat T).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) _

omit [FiniteDimensional ℝ E] in
theorem lifted (U : Rot E) :
    TwoFrames.matrix (tail b c d) (liftRot b c U) = box I (TwoFrames.matrix d U) := by
  funext x y
  rw [TwoFrames.matrix,mixed,read,read,lift_pure,mono_inner]
  rfl

theorem turn (U : Rot E) (T : E ⊗[ℝ] F) :
    LinkRotation.act (box (Option I) (TwoFrames.matrix d U)) (data b c d T) =
      data b c d (rotateFirst b c U T) := by
  let f := tail b c d
  let W := liftRot b c U
  let M := TwoFrames.matrix d U
  have k (i : D) (x : I → D) (j : D) (y : I → D) :
      box (Option I) M (CoarseFit.frame I D (i,x)) (CoarseFit.frame I D (j,y)) =
         M i j * box I M x y := (box_more M x y i j).trans (mul_comm _ _)
  funext z
  obtain ⟨⟨i,x⟩,rfl⟩ := (CoarseFit.frame I D).surjective z
  rw [SlotAction.factor M (box I M) (box (Option I) M) (CoarseFit.frame I D) k,
    LinkRotation.form,sum_comm]
  change _ = ⟪d i,mat (congrIsometry U W T) (f x)⟫
  have m : mat (congrIsometry U W T) (f x) = U (mat T (W.symm (f x))) := by
    rw [← mat_action U W T, W.apply_symm_apply]
  rw [m]
  conv_rhs =>
    rw [← f.sum_repr' (W.symm (f x)),map_sum,map_sum,inner_sum]
  refine sum_congr rfl ?_
  intro y _
  have g : ⟪f y,W.symm (f x)⟫ = box I M x y := by
    rw [← W.inner_map_map (f y) (W.symm (f x)),W.apply_symm_apply,real_inner_comm]
    exact congrFun (congrFun (lifted b c d U) x) y
  rw [map_smul,map_smul,real_inner_smul_right,g]
  conv_rhs =>
    rw [← d.sum_repr' (mat T (f y)),map_sum,inner_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,real_inner_smul_right]
  change M i j * box I M x y * ⟪d j,mat T (f y)⟫ =
    box I M x y * (⟪d j,mat T (f y)⟫ * M i j)
  ring

theorem shift (U : Rot E) (h : ‖T - rotateFirst b c U T‖ ≤ δ) :
    Shift (TwoFrames.matrix d U) (data b c d T) δ := by
  have e : (fun i => data b c d T i - data b c d (rotateFirst b c U T) i) =
      data b c d (T-rotateFirst b c U T) := by
    funext i
    rw [data,data,data,map_sub,sub_apply,inner_sub_right]
  let fint : Fintype (Option I → D) := inferInstance
  have f (g : Fintype (Option I → D)) :
      @LinkRotation.act _ _ g (box (Option I) (TwoFrames.matrix d U)) (data b c d T) =
        data b c d (rotateFirst b c U T) := by
    rw [Subsingleton.elim g fint]
    exact turn b c d U T
  rw [Shift,f,e,norm]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2


open RepeatedInput SamplingExpansion ScalarAxes

variable {s : Finset I} [Unique s]

omit [Fintype I] [DecidableEq I] in
theorem outside (u : {i // i ≠ (default : s).val}) : u.val ∉ s := by
  intro h
  exact u.property (congrArg Subtype.val (Subsingleton.elim (⟨u.val,h⟩ : s) default))

def vector (s : Finset I) [Unique s] (y : Back s D) :=
  mono b (tails (default:s).val D) (fun i => d (y ⟨i.val,outside i⟩))

omit [FiniteDimensional ℝ E] in
theorem feature (x : s → D) (y z : Back s D) :
    ⟪vector b d s y,mono b (tails (default:s).val D)
      (fun i => d (merge s D (x,z) i.val))⟫ = if z = y then 1 else 0 := by
  rw [vector,mono_inner]
  split
  next h =>
    subst z
    refine prod_eq_one fun i _ => ?_
    simp [merge,outside i]
  next h =>
    obtain ⟨i,u⟩ := Function.ne_iff.mp h
    have a : i.val ≠ (default:s).val := by
      intro t
      exact i.property (t.symm ▸ (default:s).property)
    refine prod_eq_zero (mem_univ (⟨i.val,a⟩ : {j // j ≠ (default:s).val})) ?_
    simp [merge,i.property,Ne.symm u]

theorem component (x : s → D) (y z : Back s D) (M : E ⊗[ℝ] E) :
    mat (insertPair b c (default:s).val M (vector b d s y))
      (tail b c d (merge s D (x,z))) =
      (if z = y then (1:ℝ) else 0) • mat M (d (x default)) := by
  rw [read,insert_mono,feature]
  simp [merge,(default:s).property]

theorem scalar (x : s → D) (y : Back s D) (u : UnitIndex J K) :
    (∑ i, array (data b c d T) s (x,i) y *
      ScalarAxes.axes d (cols s d) J K u i x) =
    ⟪mat (unitTensor J K u) (d (x default)),mat T (tail b c d (merge s D (x,y)))⟫ := by
  rw [← d.sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (d i) _,mul_comm]
  simp only [ScalarAxes.axes,arr,cols,OrthonormalBasis.reindex_apply]
  rfl

theorem vanishes (t : T ∈ (inserts b c J K)ᗮ) (y : Back s D) (u : UnitIndex J K) :
    (∑ w : (s → D) × D, array (data b c d T) s w y *
      ScalarAxes.axes d (cols s d) J K u w.2 w.1) = 0 := by
  have h := (Submodule.mem_orthogonal _ _).mp t _
    (insert_mem b c (default:s).val u (vector b d s y))
  rw [pair_inner (tail b c d),← Equiv.sum_comp (merge s D),Fintype.sum_prod_type] at h
  rw [Fintype.sum_prod_type]
  refine (sum_congr rfl ?_).trans h
  intro x _
  rw [scalar]
  simp only [component,real_inner_smul_left]
  simp

theorem harmonic (t : T ∈ (inserts b c J K)ᗮ) (hz : 0 ≤ z) :
    FixedOrder.SmallAxes d J K (data b c d T) z := by
  intro X h j
  unfold GramOrder.power
  simpa only [vanishes b c d t,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow, sum_const_zero] using hz


open Letters BlockRun

variable {A : Type} {l : Finset A} {W : A → Rot E}
  {r m n k w : ℕ} {θ α β : ℕ → ℝ} {Δ ε ζ a ℓ u : ℝ}

def Bound (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
    (S : Finset (Rot E)) (J K : E →L[ℝ] E) (u Δ : ℝ) :=
  ∀ T, ‖T‖ ≤ 1 → ‖mat T‖ ≤ u → ‖(inserts b c J K).starProjection T‖ ≤ 1/64 →
    (∀ U ∈ S, ‖T-rotateFirst b c U T‖ ≤ Δ) → ‖T‖ ≤ 2/3

def Reject (I : Type) [Fintype I] [DecidableEq I] (d : OrthonormalBasis D ℝ E)
    (S : Finset (Rot E)) (J K : E →L[ℝ] E) (p : D → ℝ) (v δ : ℝ) :=
  ∀ X : (Option I → D) → ℝ, normSq X = 1 → ThresholdCell.Support p X →
    FixedOrder.SmallAxes d J K X 0 → (∀ U ∈ S, Shift (TwoFrames.matrix d U) X δ) →
    ¬ Holds X (RepeatedInput.slots ∅) (v^2)

theorem transfer [Nonempty D] (sys : System l W J K r w ζ ε a)
    (size : OutputProjection.Plan (finrank ℝ E) r (Fintype.card (I × UnitIndex J K)) ℓ u v)
    (S : Finset A) (cell : S ⊆ l) (rank : finrank ℝ P ≤ r)
    (fix : Fixed (rel W S) id P.starProjection z) (mask : Mask d p P)
    (price : 2*(Δ+4*z) ≤ δ)
    (reject : Reject I d (rel W S) J K p v δ) : Bound b c (rel W l) J K u Δ := by
  intro T t f h moved
  by_contra! lo
  obtain ⟨Y,n,g,j,o,y⟩ := OutputProjection.prepare b c sys.jk size rank t lo f h
  have sh (U) (x : U ∈ rel W S) : Shift (TwoFrames.matrix d U) (data b c d Y) δ := by
    obtain ⟨i,e,rfl⟩ := mem_image.mp x
    have jj := ScalarAxes.central sys.cj cell i e
    have kk := ScalarAxes.central sys.ck cell i e
    have mem := Letters.member (W:=W) e
    have f := y _ _ _ jj kk (fix _ mem) (moved _ (Letters.mono W cell mem))
    exact shift b c d _ (f.trans price)
  exact reject (data b c d Y) (by rw [norm,n,one_pow]) (supported b c d mask o)
    (harmonic b c d j le_rfl) sh (first b c d g)


open FixedOrder (angle)
open SlotSpectrum

variable {M : Type} [Fintype M] [Nonempty M] [DecidableEq M] [Nonempty D]
  {ρ τ μ κ ξ χ h₁ h₂ σ : ℝ}

def Room (I M D : Type) [Fintype I] [DecidableEq I] [Fintype M] [Fintype D]
    (r m n k : ℕ) (a ε θ α β ξ χ κ ρ τ μ v Δ h₁ h₂ σ : ℝ) :=
  let d : ℝ := Fintype.card D
  ∃ (B C R : Finset I → ℝ) (N : ℕ) (δ e f y Y h : ℝ),
    0 < N ∧ (∀ X, 0 < B X) ∧ (∀ X, 0 < C X) ∧
    (∀ X : Finset I, 1 ≤ X.card → X.card ≤ 3 →
      B X + (Fintype.card (FrontRow X D):ℝ)*C X ≤ R X ∧
        ShortRemainders.w M^X.card * R X ≤ Y) ∧
    (∀ X : Finset I, X.card = 1 → Price d N k r (B X)
      (ThresholdCell.error X D N δ (C X)) e a ε θ α) ∧
    (∀ X : Finset I, 2 ≤ X.card → X.card ≤ 3 → Two D N k (B X)
      (ThresholdCell.error X D N δ (C X)) β) ∧
    2*(d^2*(2*|δ|/(1/d^2))) ≤ α ∧
    0 < f ∧ 0 ≤ e ∧ 0 ≤ y ∧ 0 ≤ Y ∧ 0 ≤ h ∧
    2*(2*e+20*((r:ℝ)/n)/d) ≤ y ∧
    (∀ X : Finset I, X.card = 1 → 2*e+20*((r:ℝ)/n)/d+R X ≤ h) ∧
    (∀ X : Finset I, 2 ≤ X.card → X.card ≤ 3 →
      2^X.card * (f+(Fintype.card (Option X):ℝ)*(r*(4/d))) ≤ y) ∧
    ShortRemainders.w M ≤ 1 ∧ 0 < ρ ∧ 0 < τ ∧
    BoundedSample.cost I M D y Y ≤ ρ ∧
    (1+μ^2)^Fintype.card I ≤ τ ∧
    RankStage.cost m α ≤ ξ ∧ 0 ≤ δ ∧ δ ≤ χ ∧ v^2 ≤ κ ∧ 2*(Δ+4*θ) ≤ δ ∧
    d*ProperCuts.charge (2/(Fintype.card M:ℝ)) (d^3*(4/d/f)^4) 5 ≤ ρ^2 ∧
    (1+μ^2)^5 ≤ τ ∧
    d^3*(4/d/f)^4 ≤ κ ∧
    (∀ X : Finset I, X.card = 2 → 4*d*angle X D N δ (C X) (RankStage.cost m β) f ≤ χ) ∧
    d*(4/d/f*(4/d/f)) ≤ h₁ ∧
    (∀ X : Finset I, X.card = 3 → d*(h/B X/f*(4/d/f)) ≤ h₂ ∧
      2*Real.sqrt d*angle X D N δ (C X) (RankStage.cost m β) f ≤ σ)

theorem bounded (sys : System l W J K r w ζ ε a) (ne : l.Nonempty)
    (plan : BlockRun.Schedule (finrank ℝ E) r w m n k θ α β ζ)
    (size : OutputProjection.Plan (finrank ℝ E) r (Fintype.card (I × UnitIndex J K)) ℓ u v)
    (sample : FixedOrder.Ready W l I M D r w ξ χ κ ρ τ μ)
    (three : SixExit.Ready W l M D r w ξ χ κ ρ τ μ)
    (four : ∀ t, RankStage.Cell l t w → LabelCut.Forbidden (Fin 5) D (rel W t) h₁ h₂ σ)
    (room : ∀ i, i < n → Room I M D r m n k a ε (θ i) (α i) (β i) ξ χ κ ρ τ μ v Δ h₁ h₂ σ) :
    Bound b c (rel W l) J K u Δ := by
  have dim : Fintype.card D = finrank ℝ E := (finrank_eq_card_basis b.toBasis).symm
  obtain ⟨i,s,P,Q,d,p,q,V⟩ := BlockRun.start D dim sys plan
  obtain ⟨B,C,R,N,δ,e,f,y,Y,h,hn,hb,hg,low,one,two,test,hf,he,hy,hY,ha,term1,
    cost1,term2,hm,hρ,hτ,budget,pad,fix,pos,move,flat,price,spare,pad₀,size₀,move₀,
    sing,dbl⟩ := room i V.index
  have sn : s.Nonempty := by
    by_contra! h
    have u := V.cell.2
    rw [h,card_empty,mul_zero] at u
    exact (card_pos.mpr ne).not_ge u
  have fixed : 0 ≤ RankStage.cost m (α i) := by
    have h := plan.pos i V.index
    unfold RankStage.cost
    positivity
  refine transfer b c d sys size s V.cell.1 V.start.rank V.start.fixed V.first price ?_
  intro X x supp small shift
  have st := SixExit.weaken rfl (sample s (cheap plan V.index.le V.cell))
    fixed fix pos move (sq_nonneg v) flat
  refine FixedOrder.exclusion sys V plan sn x supp shift small hn hb hg low one two
    rfl test hf he le_rfl hy hY ha (by simpa only [mul_zero,add_zero] using term1)
    (by simpa only [mul_zero,add_zero] using cost1) term2 hm hρ hτ budget pad st ?_
  intro F c₁ c₂ t u
  have b₀ := hb F
  rcases c₁.eq_or_lt with k|k
  · have p' := move₀ F k.symm
    refine FixedOrder.by_three (r:=r) F k.symm ?_ (by positivity) hρ hτ spare pad₀
    exact SixExit.weaken rfl (three t u) le_rfl (fixed.trans fix)
      (by unfold angle; positivity) p' (by positivity) size₀
  have eq : F.card = 3 := by omega
  exact FixedOrder.by_four F eq (four t u) (by positivity) (by positivity)
    (Real.sqrt_nonneg _) sing (dbl F eq).1 (dbl F eq).2



variable {w₁ w₂ m₀ n₀ k₀ : ℕ} {θ₀ α₀ β₀ : ℕ → ℝ} {ν : ℝ}

theorem descend {s t : Finset A} (x : RankStage.Cell l s w₁)
    (y : RankStage.Cell s t w₂) (cost : w₁*w₂ ≤ w) : RankStage.Cell l t w := by
  exact ⟨y.1.trans x.1,x.2.trans ((Nat.mul_le_mul_left _ y.2).trans
    ((Nat.mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ cost)))⟩

theorem restrict {s : Finset A} (sys : System l W J K r w ζ ε a)
    (x : RankStage.Cell l s w₁) (cost : w₁*w₂ ≤ w) : System s W J K r w₂ ζ ε a :=
  ⟨sys.jk,fun i u => sys.cj i (x.1 u),fun i u => sys.ck i (x.1 u),
    fun t y => sys.hard t (descend x y cost),fun t y => sys.scalar t (descend x y cost)⟩

theorem block (sys : System l W J K r w ζ ε a) (ne : l.Nonempty)
    (cost : w₁*w₂ ≤ w) (plan : BlockRun.Schedule (finrank ℝ E) r w₁ m n k θ α β ζ)
    (size : OutputProjection.Plan (finrank ℝ E) r (Fintype.card (I × UnitIndex J K)) ℓ u v)
    (sample : FixedOrder.Ready W l I M D r w ξ χ κ ρ τ μ)
    (three : SixExit.Ready W l M D r w ξ χ κ ρ τ μ)
    (plan₀ : BlockRun.Schedule (finrank ℝ E) r w₂ m₀ n₀ k₀ θ₀ α₀ β₀ ζ)
    (pos : 0 ≤ h₁) (pair : 0 ≤ h₂) (pn : 0 < ν) (margin : ν+6*(r*h₁) ≤ 1)
    (room₀ : ∀ i, i < n₀ → LabelCut.Room (Fin 5) M D r m₀ n₀ k₀ a ε
      (θ₀ i) (α₀ i) (β₀ i) ξ χ κ ρ τ μ h₁ h₂ σ ν)
    (room : ∀ i, i < n → Room I M D r m n k a ε (θ i) (α i) (β i) ξ χ κ ρ τ μ v Δ h₁ h₂ σ) :
    Bound b c (rel W l) J K u Δ := by
  have p : 0 < w₂ := lt_of_lt_of_le (pow_pos plan₀.step _) plan₀.price
  have keep (s) (x : RankStage.Cell l s w₁) := descend x (RankStage.self s p) cost
  refine bounded b c (restrict sys (RankStage.self l p) ((Nat.mul_comm _ _).le.trans cost))
    ne plan size (fun s x => sample s (keep s x)) (fun s x => three s (keep s x)) ?_ room
  intro s x
  have sn : s.Nonempty := by
    by_contra! h
    have u := x.2
    rw [h,card_empty,mul_zero] at u
    exact (card_pos.mpr ne).not_ge u
  exact LabelCut.six sn (finrank_eq_card_basis b.toBasis).symm rfl
    (restrict sys x cost) plan₀ (fun t y => three t (descend x y cost))
    pos pair pn margin room₀

variable {G : Type} [Finite A] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] {L R : E →ₗᵢ[ℝ] G} {B : A → Rot G} {s l₀ : Finset A}
  {r₀ q y o m₁ p₁ : ℕ} {η τ₀ τ₁ : ℝ} {C : Stages (finrank ℝ G) r τ₀}

theorem forced (s₀ : ScalarBlock l₀ B w (-1) C o l W L R J K)
    (stable : NoSplitAfter l₀ B r (3*w) (-1) τ₀) (d₀ : 3*r ≤ finrank ℝ G)
    (force : Front.Force s B q r₀ y p₁ τ₁) (sub : l₀ ⊆ s) (ne : l.Nonempty)
    (labels : s.card*2^(3*w) ≤ 2^(r₀*y)*l₀.card)
    (big : 80000 ≤ (p₁:ℝ)) (tiny : τ₁ ≤ ((p₁:ℝ)^24)⁻¹)
    (rank : 2*r₀ ≤ finrank ℝ G) (small : 3*r ≤ q)
    (large : 80000 ≤ (m₁:ℝ)) (dim : (finrank ℝ E:ℝ) ≤ m₁)
    (e : 0 ≤ η) (test₀ : (m₁:ℝ)^30*η ≤ τ₀-4*C.track o)
    (fit : 8*(C.track o+2*((m₁:ℝ)^30*η)) ≤ τ₁)
    (f : FixedOrder.Figures I M D (finrank ℝ E) (finrank ℝ G) r p₁ m₁ y η ξ χ κ ρ τ μ)
    (f₀ : WordSupply.Figures M D (finrank ℝ E) (finrank ℝ G) r p₁ m₁ y η ξ χ κ ρ τ μ)
    (cost : w₁*w₂ ≤ 2^w)
    (plan : BlockRun.Schedule (finrank ℝ E) r w₁ m n k θ α β (τ₀-4*C.track o))
    (size : OutputProjection.Plan (finrank ℝ E) r (Fintype.card (I × UnitIndex J K)) ℓ u v)
    (plan₀ : BlockRun.Schedule (finrank ℝ E) r w₂ m₀ n₀ k₀ θ₀ α₀ β₀ (τ₀-4*C.track o))
    (pos : 0 ≤ h₁) (pair : 0 ≤ h₂) (pn : 0 < ν) (margin : ν+6*(r*h₁) ≤ 1)
    (room₀ : ∀ i, i < n₀ → LabelCut.Room (Fin 5) M D r m₀ n₀ k₀ C.error (C.test o)
      (θ₀ i) (α₀ i) (β₀ i) ξ χ κ ρ τ μ h₁ h₂ σ ν)
    (room : ∀ i, i < n → Room I M D r m n k C.error (C.test o) (θ i) (α i) (β i)
      ξ χ κ ρ τ μ v Δ h₁ h₂ σ) :
    Bound b c (rel W l) J K u Δ :=
  block b c (BlockRun.system s₀ stable d₀ ne) ne cost plan size
    (FixedOrder.retained s₀ stable d₀ force sub ne labels big tiny rank small plan.room
      large dim e test₀ fit f)
    (WordSupply.retained s₀ stable d₀ force sub ne labels big tiny rank small plan.room
      large dim e test₀ fit f₀) plan₀ pos pair pn margin room₀ room

end Growth.TensorCoordinates
end

/- Growth project. Geometric decay for fixed orders outside a
   capturing output space. Based on PowerGap.OneRemoval and
   PowerGap.ManyRemovals. Apache-2.0. -/

@[expose] public noncomputable section
namespace Growth.FirstApprox
open Finset Module Submodule TensorProduct
open BGT.Gap.Power.Rotations BGT.Gap.Power.Rotations.Sketch
open OutputProjection (output)
open scoped RealInnerProductSpace Classical
set_option maxHeartbeats 400000

variable {E F D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {P Q : Submodule ℝ E} {T Z : E ⊗[ℝ] F} {S : Finset (Rot E)}
  {J K : E →L[ℝ] E} {r m : ℕ} {ε η δ u Δ τ B : ℝ}

def Moves (S : Finset (Rot E)) (T : E ⊗[ℝ] F) (ε : ℝ) :=
  ∀ U ∈ S, ‖T - rotateFirst b c U T‖ ≤ ε

structure Plan (S : Finset (Rot E)) (J K : E →L[ℝ] E)
    (Q : Submodule ℝ E) (r : ℕ) (u Δ τ η δ B : ℝ) : Prop where
  jk : ScalarList J K
  cj : ∀ U ∈ S, J * op U = op U * J
  ck : ∀ U ∈ S, K * op U = op U * K
  hard : Rigid S (fun U => op U) r τ
  dim : 0 < finrank ℝ E
  room : 2*r ≤ finrank ℝ E
  count : 2*(Fintype.card (I × UnitIndex J K):ℝ) ≤ Real.sqrt (finrank ℝ E)
  size : 8192*(4*(r:ℝ)+Fintype.card (I × UnitIndex J K)) ≤ finrank ℝ E
  flat : 3/2 ≤ Real.sqrt (finrank ℝ E)*u
  factor : 4*(1+8*(finrank ℝ E:ℝ)^4) ≤ B
  price : 0 ≤ δ
  limit : η ≤ τ
  test : η ≤ Δ
  cap : Captures S id r η δ Q
  result : TensorCoordinates.Bound b c S J K u Δ

theorem leakage (g : Plan b c S J K Q r u Δ τ η δ B) (rk : finrank ℝ P ≤ r)
    (h : Z ∈ (inserts b c J K)ᗮ) (n : ‖Z‖ ≤ 1) :
    ‖(inserts b c J K).starProjection (firstOp Pᗮ.starProjection Z)‖ ≤ 1/64 := by
  let L := inserts b c J K
  have step (Y) (y : Y ∈ L) : ‖(output P F).starProjection Y‖ ≤ (1/64)*‖Y‖ := by
    rw [OutputProjection.star]
    have a := insertion_rank b c g.jk g.dim g.count P Y y
    have f : 8192*(4*(finrank ℝ P:ℝ)+Fintype.card (I × UnitIndex J K)) ≤ finrank ℝ E := by
      refine le_trans ?_ g.size
      gcongr
    apply le_of_sq_le_sq _ (by positivity)
    have hd : (0:ℝ) < finrank ℝ E := Nat.cast_pos.mpr g.dim
    apply le_of_mul_le_mul_left _ hd
    linarith only [a,mul_le_mul_of_nonneg_right f (sq_nonneg ‖Y‖)]
  rw [first_orth,map_sub,(starProjection_apply_eq_zero_iff _).mpr h,zero_sub,norm_neg,
    ← OutputProjection.star]
  exact (OutputProjection.dual step (by norm_num) _ ((output P F).starProjection_apply_mem _)).trans
    (mul_le_of_le_one_right (by norm_num) (((output P F).norm_starProjection_apply_le _).trans n))

theorem step (g : Plan b c S J K Q r u Δ τ η δ B) (n : ‖T‖ ≤ 1)
    (f : Moves b c S T ε) (p : 0 ≤ ε) (cost : B*ε ≤ η) :
    ∃ H W, H ∈ inserts b c J K ∧ ‖H‖ ≤ 1 ∧ Moves b c S H ε ∧ ‖W‖ ≤ 2/3 ∧
      Moves b c S W (B*ε/4) ∧ ‖firstOp Qᗮ.starProjection (T-H-W)‖ ≤ δ := by
  let L := inserts b c J K
  let Z := Lᗮ.starProjection T
  have zn : ‖Z‖ ≤ 1 := (Lᗮ.norm_starProjection_apply_le _).trans n
  have comm (V : Rot E) (v : V ∈ S) (X : E ⊗[ℝ] F) :
      L.starProjection (rotateFirst b c V X) = rotateFirst b c V (L.starProjection X) :=
    inserts_project b c (g.cj V v) (g.ck V v) X
  have zf : Moves b c S Z ε := by
    intro V v
    have o : Lᗮ.starProjection (rotateFirst b c V T) = rotateFirst b c V Z := by
      simp only [Z,L.starProjection_orthogonal,sub_apply,
        ContinuousLinearMap.id_apply,map_sub,comm V v]
    rw [← o]
    unfold Z
    rw [← map_sub]
    exact (Lᗮ.norm_starProjection_apply_le _).trans (f V v)
  have m := pow_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)) 4
  have y := mul_le_mul_of_nonneg_right g.factor p
  have a : 8*(finrank ℝ E:ℝ)^4*ε ≤ η := by linarith only [y,p,cost,mul_nonneg m p]
  obtain ⟨P,rk,pf,flat,wf⟩ := peel_move (U:=id) (V:=liftRot b c)
    zn g.hard g.dim g.room zf (a.trans g.limit)
  let W := firstOp Pᗮ.starProjection Z
  have w : Moves b c S W (B*ε/4) := fun V v => (wf V v).trans (by linarith only [y])
  have wn : ‖W‖ ≤ 2/3 := by
    refine g.result W ((first_contract _ Z).trans zn) ?_
      (leakage b c g rk.le (Lᗮ.starProjection_apply_mem T) zn) ?_
    · exact le_of_mul_le_mul_left (flat.trans g.flat) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr g.dim))
    intro V v
    exact (w V v).trans (by linarith only [g.test,cost,y,p,mul_nonneg m p])
  refine ⟨L.starProjection T,W,L.starProjection_apply_mem _,
    (L.norm_starProjection_apply_le T).trans n,?_,wn,w,?_⟩
  · intro V v
    rw [← comm V v,← map_sub]
    exact (L.norm_starProjection_apply_le _).trans (f V v)
  have eq : T-L.starProjection T = Z := by unfold Z; rw [L.starProjection_orthogonal]; rfl
  rw [eq,show W = Z-firstOp P.starProjection Z from first_orth _ _,sub_sub_cancel]
  exact (first_capture g.cap rk.le (fun v hv => (pf v hv).trans a) g.price Z).trans
    (mul_le_of_le_one_right g.price zn)

theorem approximation (g : Plan b c S J K Q r u Δ τ η δ B) (norm : ‖T‖ ≤ 1)
    (fix : Moves b c S T ε) (p : 0 ≤ ε) (q : ℕ) (cost : B^q*ε ≤ η) :
    ∃ H ∈ inserts b c J K, ‖H‖ ≤ 3 ∧ Moves b c S H (B^q*ε) ∧
      ‖firstOp Qᗮ.starProjection (T-H)‖ ≤ 3*δ + (2/3)^q := by
  induction q generalizing T ε with
  | zero =>
    refine ⟨0,(inserts b c J K).zero_mem,by simp,fun V _ => by simpa using p,?_⟩
    rw [sub_zero,pow_zero]
    exact ((first_contract _ _).trans norm).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) g.price))
  | succ q ih =>
    have bigB : 3 ≤ B := by linarith only [g.factor,show (0:ℝ) ≤ (finrank ℝ E:ℝ)^4 by positivity]
    have bp : 1 ≤ B := by linarith
    have pos : 0 < B := by linarith
    rw [pow_succ,mul_assoc] at cost
    have ep := mul_nonneg pos.le p
    have le : B*ε ≤ B^q*(B*ε) := le_mul_of_one_le_left ep (one_le_pow₀ bp)
    obtain ⟨H,W,h,n,f,k,w,y⟩ := step b c g norm fix p (le.trans cost)
    have wn : ‖(3/2:ℝ) • W‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      linarith only [k]
    have wf : Moves b c S ((3/2:ℝ) • W) (B*ε) := by
      intro V hV
      rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
      have ww : ‖W - rotateFirst b c V W‖ ≤ B*ε/4 := w V hV
      linarith only [ww,ep]
    obtain ⟨X,m,sx,fx,z⟩ := ih wn wf ep cost
    refine ⟨H+(2/3:ℝ) • X,(inserts b c J K).add_mem h ((inserts b c J K).smul_mem _ m),?_,?_,?_⟩
    · apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      linarith only [n,sx]
    · intro V hV
      rw [map_add,map_smul,add_sub_add_comm,← smul_sub,pow_succ,mul_assoc]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      change _ ≤ B^q*(B*ε)
      linarith only [f V hV,fx V hV,le,mul_le_mul_of_nonneg_right bigB p]
    · have eq : T - (H+(2/3:ℝ) • X) =
          (T-H-W) + (2/3:ℝ) • ((3/2:ℝ) • W - X) := by
        rw [smul_sub,smul_smul,show (2/3:ℝ)*(3/2) = 1 by norm_num,one_smul]
        abel
      rw [eq,first_sum,first_scalar]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),pow_succ]
      linarith only [z,y,g.price,pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) q]


theorem resolution (g : Plan b c S J K Q r u Δ τ η δ B) (norm : ‖T‖ ≤ 1)
    (fix : Moves b c S T ε) (p : 0 ≤ ε) (q : ℕ) (cost : B^q*ε ≤ η) :
    ∃ X : Pieces I D J K,
      ‖firstOp Qᗮ.starProjection (T-assemble b c J K X)‖ ≤ 3*δ + (2/3)^q ∧
      ∀ j, ‖X j‖ ≤ 6 ∧ ∀ V ∈ S,
        ‖X j - liftRot b (tails j.1 D) V (X j)‖ ≤ 2*(B^q*ε) := by
  obtain ⟨H,⟨X,rfl⟩,bound,move,error⟩ := approximation b c g norm fix p q cost
  refine ⟨X,error,fun j => ⟨?_,?_⟩⟩
  · exact (part_norm b c g.jk X g.dim g.count j).trans (by linarith)
  intro V hV
  have d := part_norm b c g.jk (X-rotatedParts b V X) g.dim g.count j
  rw [map_sub,← assembly_rotate b c (g.cj V hV) (g.ck V hV)] at d
  exact d.trans (mul_le_mul_of_nonneg_left (move V hV) (by norm_num))


end Growth.FirstApprox
end
