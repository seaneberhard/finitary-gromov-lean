/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankSelection
public import PowerGap.LatePacking

/-! A packing estimate using the remaining number of permissible splits. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {n h r w l i j p q u : ℕ} {g : ℕ → ℕ} {a : Schedule n h r w}

def RankExpansion (a : Schedule n h r w) (l u j : ℕ) (g : ℕ → ℕ) (p c m : ℕ) : Prop :=
  ∀ {I E : Type} [Finite I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
    (i : ℕ) (s : Finset I) (U : I → (E ≃ₗᵢ[ℝ] E)),
    0 < finrank ℝ E → finrank ℝ E ≤ n → finrank ℝ E ≤ m → i < j → h ≤ 32*n*finrank ℝ E →
    Dense n h l (finrank ℝ E) (price s U (a.ρ i)) →
    2^(h^2) ≤ (price s U (a.ρ i))^(64*n^2) →
    ¬ RankSplit a l u g i s U →
    ∃ q : ℕ, 2*q ≤ p ∧ ∃ t ⊆ (relatives s U)^q, 2^c < t.card ∧
      ∀ X ∈ t, ∀ Y ∈ t, X ≠ Y →
        2*(2*(q:ℝ)*a.δ i + ((p:ℝ)^100)⁻¹) < ‖op X-op Y‖

/-- A separated alphabet with a fine cover of all products. We only count the centers. -/
def CoveredProducts (p n H c : ℕ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
    (W : Finset (E ≃ₗᵢ[ℝ] E)) (B : Finset (E →L[ℝ] E)),
    finrank ℝ E ≤ n → B.card ≤ 2^c →
    (∀ U ∈ W, ∀ V ∈ W, U ≠ V → 1/2000 < ‖op U - op V‖) →
    (∀ U ∈ (symmetric W)^p, ∃ X ∈ B, ‖op U - X‖ ≤ ((p:ℝ)^100)⁻¹) →
    W.card < H


theorem rank_packing {c m H : ℕ} (hp : 0 < H) (inc : m*h ≤ n*H) (pp : 0 < p) (fit : m ≤ n)
    (base : 1 < u) (slope : RankSteps g) (minimum : ∀ e, l ≤ u^(g e))
    (weight : 2*n*w ≤ l*h)
    (slots : j*r ≤ n) (fine : ∀ i, a.ρ i ≤ 1/2000) (room : Roomy a)
    (floor : ∀ d ≤ m, H ≤ 16*d^2 →
      CoveredProducts p d (2^H) c ∨ ∃ z, z + blockDepth u g d ≤ j ∧ ∀ i, z ≤ i → i < j → 2 ≤ (p:ℝ)*a.δ i)
    (expand : RankExpansion a l u j g q c m) :
    CoveredProducts p m (2^H) c := by
  classical
  intro F _ _ _ _ A B dim size sep cover
  by_contra! many
  let W := fun x : A => (x:F ≃ₗᵢ[ℝ] F)
  have many' (b : ℕ) : 2^H ≤ price univ W (a.ρ b) := by
    apply many.trans
    rw [← Fintype.card_coe A,← card_univ]
    apply card_le_cost
    intro i _ j _ ne
    exact (fine b).trans_lt (sep i i.prop j j.prop (fun e => ne (Subtype.ext e)))
  have count := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((many' 0).trans (price_upper _ _ (a.large 0 (by simpa using a.np))))
  rcases floor _ dim count with localBound | ⟨z,start,le⟩
  · exact many.not_gt (localBound A B le_rfl size sep cover)
  obtain ⟨i,E,e₁,e₂,e₃,s,U,L,R,bi,_,pos,space,hi,tracks,high,rank,mass,stop⟩ :=
    rank_selection (tighter a room) base slope minimum weight slots (dim.trans fit) start
      ((one_lt_pow₀ (by decide : (1:ℕ) < 2) hp.ne').trans_le (many' z)) (dense_linear dim inc (many' z))
  have inj := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  obtain ⟨k,_,t,sub,big,apart⟩ := expand i s U pos space (inj.trans dim) hi rank high mass stop
  have large : 1 < t.card := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans_lt big
  obtain ⟨X,hx,Y,hy,ne,_⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun _ => (0:ℕ)) (s := t) (t := {0}) (by simpa using large) (fun _ _ => mem_singleton_self _)
  have dp := le i bi hi
  have nn := a.nonneg i ((Nat.mul_lt_mul_of_pos_right hi a.rp).trans_le slots)
  have kp : 0 < k := by
    by_contra! z
    have g := card_le_card sub
    rw [show k = 0 by omega,pow_zero] at g
    exact large.not_ge (g.trans_eq (by simp))
  have len : 2*k ≤ p := by
    have f : 0 < a.δ i := pos_of_mul_pos_right (by linarith only [dp] : 0 < (p:ℝ)*a.δ i) (by positivity)
    have e := (apart X hx Y hy ne).trans_le ((norm_sub_le _ _).trans (add_le_add (norm_op X) (norm_op Y)))
    have y : 0 ≤ ((q:ℝ)^100)⁻¹ := by positivity
    have le : 2*(k:ℝ) ≤ p := le_of_mul_le_mul_right (by linarith only [dp,e,y]) f
    exact_mod_cast le
  have u := slack_width (show 1 ≤ (p:ℝ) by exact_mod_cast pp)
    (show 1 ≤ (k:ℝ) by exact_mod_cast kp) dp
  change Tracks s W U L R (3/4*a.δ i) at tracks
  refine big.not_ge ((packing_lift tracks (fun x _ => x.prop) len cover
    (by positivity) t sub ?_).trans size)
  intro x h y k' ne'
  have y' : 0 ≤ ((q:ℝ)^100)⁻¹ := by positivity
  linarith only [u,y',apart x h y k' ne']

end Sketch
end BGT.Gap.Power.Rotations
