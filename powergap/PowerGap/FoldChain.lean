/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FoldPrice
public import PowerGap.Labels

/-! An ordered chain of unsuccessful commutation tests gives an
exponentially large separated set of products, one for each binary string. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.ShortProbes
open Finset Module Real ContinuousLinearMap InnerProductSpace Sketch
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X U V Z : Rot E} {p q k m : ℕ} {a b δ ε : ℝ} {A B D : E →L[ℝ] E} {x : E}

variable {Y W : Rot E} {ρ η : ℝ}

theorem ce_close (V W Y : Rot E) : ce V Y ≤ ce W Y + 2*ud V W := by
  have h := (ud.tri (V*Y) (W*Y) (Y*V)).trans
    (add_le_add le_rfl (ud.tri (W*Y) (Y*W) (Y*V)))
  rw [ud.right,ud.left,ud.symm W V] at h
  unfold ce
  linarith only [h]

theorem different (large : η < ce V Y) (a : ce U Y ≤ δ) (b : ce W Y ≤ δ)
    (room : 2*δ + 2*ε ≤ η) : ε < ud (V*U) W := by
  have c := ce.mul (V*U) U⁻¹ Y
  rw [mul_inv_cancel_right, ce.inv] at c
  linarith only [c,ce_close (V*U) W Y,a,b,room,large]

def Cross (ρ : ℝ) (v w : Rot E × Rot E) : Prop := ce w.1 v.2 ≤ ρ

structure Chain (η ρ : ℝ) (l : List (Rot E × Rot E)) : Prop where
  large : ∀ v ∈ l, η < ce v.1 v.2
  cross : l.Pairwise (Cross ρ)

variable {l : List (Rot E × Rot E)}

theorem binary (chain : Chain η ρ l) (rp : 0 ≤ ρ) (ep : 0 ≤ ε)
    (room : 2*(l.length:ℝ)*ρ + 2*ε ≤ η) :
    ∃ S : Finset (Rot E), S.card = 2^l.length ∧
      (∀ U ∈ S, ∀ V ∈ S, U ≠ V → ε < ud U V) ∧
      ∀ Y : Rot E, (∀ w ∈ l, ce w.1 Y ≤ ρ) → ∀ W ∈ S, ce W Y ≤ l.length*ρ := by
  classical
  induction l with
  | nil => exact ⟨{1},by simp,by simp,by simp [ce,ud]⟩
  | cons v l ih =>
    obtain ⟨cross,rest⟩ := List.pairwise_cons.mp chain.cross
    have c : Chain η ρ l := ⟨fun w h => chain.large w (List.mem_cons_of_mem _ h),rest⟩
    rw [List.length_cons,Nat.cast_succ] at room
    obtain ⟨S,sz,sep,base⟩ := ih c (by linarith only [room,rp])
    have pair (U : Rot E) (u : U ∈ S) (W : Rot E) (w : W ∈ S) :
        ε < ud (v.1*U) W := by
      have h := base v.2 cross
      exact different (chain.large _ List.mem_cons_self) (h _ u) (h _ w)
        (by linarith only [room,rp])
    let T := S.image (fun W => v.1*W)
    have dis : Disjoint T S := by
      rw [Finset.disjoint_left]
      intro W hw h
      obtain ⟨U,u,rfl⟩ := mem_image.mp hw
      have e := ep.trans_lt (pair _ u _ h)
      simp [ud] at e
    refine ⟨T ∪ S,?_,?_,?_⟩
    · have h : T.card = S.card := card_image_of_injective _ (fun _ _ e => mul_left_cancel e)
      rw [card_union_of_disjoint dis,h,sz,List.length_cons,pow_succ,mul_two]
    · intro U hu V hv ne
      rcases mem_union.mp hu with u|u <;> rcases mem_union.mp hv with w|w
      · obtain ⟨U,u₁,rfl⟩ := mem_image.mp u
        obtain ⟨V,w₁,rfl⟩ := mem_image.mp w
        rw [ud.left]
        exact sep _ u₁ _ w₁ (fun e => ne (by rw [e]))
      · obtain ⟨U,u₁,rfl⟩ := mem_image.mp u
        exact pair _ u₁ _ w
      · obtain ⟨V,w₁,rfl⟩ := mem_image.mp w
        rw [ud.symm]
        exact pair _ w₁ _ u
      · exact sep _ u _ w ne
    · intro Y h W hw
      have z := base Y (fun w hw => h w (List.mem_cons_of_mem _ hw))
      rw [List.length_cons,Nat.cast_succ]
      rcases mem_union.mp hw with a|a
      · obtain ⟨U,u,rfl⟩ := mem_image.mp a
        exact (ce.mul _ _ _).trans ((add_le_add (h _ List.mem_cons_self) (z _ u)).trans_eq (by ring))
      · linarith only [z _ a,rp]

variable [FiniteDimensional ℝ E]

theorem chain_length (chain : Chain η ρ l) (rp : 0 ≤ ρ)
    (room : 2*(l.length:ℝ)*ρ + 2*((2:ℝ)^k)⁻¹ ≤ η) :
    l.length ≤ (k+3)*(finrank ℝ E)^2 := by
  classical
  obtain ⟨S,sz,sep,_⟩ := binary chain rp (by positivity : 0 ≤ ((2:ℝ)^k)⁻¹) room
  have z := unit_family_cost (univ : Finset S) (fun i => op i.val) (fun _ _ => norm_op _) k
  rw [BGT.Walks.end_dim] at z
  have h : (univ : Finset S).card ≤ 2^((k+3)*(finrank ℝ E)^2) := by
    refine le_trans (card_le_cost ?_) z
    intro U _ V _ ne
    exact sep _ U.property _ V.property (fun e => ne (Subtype.ext e))
  rw [card_univ,Fintype.card_coe,sz] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end BGT.Gap.Power.Rotations.ShortProbes
