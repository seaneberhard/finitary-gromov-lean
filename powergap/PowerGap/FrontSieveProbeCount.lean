/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveProbeWord

/-! Encode a tuple with no isolated occurrence by h labels and 2h addresses. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Sample

variable {A B R : Type} {n k J h : ℕ}

def Single (w : Fin n → Fin J) :=
  ∃ p, ∀ i, i ≠ p → w i ≠ w p

theorem small_image (w : Fin (2*h) → Fin J) (hs : ¬ Single w) :
    (univ.image w).card ≤ h := by
  have col (j : Fin J) (hj : j ∈ univ.image w) :
      2 ≤ (univ.filter fun i => w i = j).card := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    have pp : p ∈ univ.filter (fun i => w i = w p) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have pos := card_pos.mpr (show (univ.filter fun i => w i = w p).Nonempty from ⟨p,pp⟩)
    by_contra! h
    obtain ⟨x,eq⟩ := card_eq_one.mp (show (univ.filter fun i => w i = w p).card = 1 by omega)
    apply hs
    refine ⟨p,?_⟩
    intro i ne he
    rw [eq,mem_singleton] at pp
    have u : i ∈ univ.filter (fun i => w i = w p) := mem_filter.mpr ⟨mem_univ i,he⟩
    rw [eq,mem_singleton] at u
    exact ne (u.trans pp.symm)
  have v := sum_le_sum col
  rw [sum_const,smul_eq_mul,← card_eq_sum_card_image,card_univ,Fintype.card_fin] at v
  omega

def unpack (t : (Fin h → Fin J) × (Fin (2*h) → Fin h)) :=
  fun i => t.1 (t.2 i)

theorem encoded (w : Fin (2*h) → Fin J) (hp : 0 < h) (no : ¬ Single w) :
    ∃ v, unpack v = w := by
  classical
  let s := univ.image w
  let f : Fin (2*h) → s := fun i => ⟨w i,mem_image_of_mem w (mem_univ i)⟩
  let _ : Nonempty ↥s := ⟨f ⟨0, by omega⟩⟩
  have b : Fintype.card ↥s ≤ Fintype.card (Fin h) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact small_image w no
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le b
  refine ⟨(fun x => (Function.invFun e x).val, fun i => e (f i)),?_⟩
  funext i
  exact congrArg Subtype.val (Function.leftInverse_invFun e.injective (f i))

theorem count_repeated (h J : ℕ) (hp : 0 < h) :
    ∃ T : Finset (Fin (2*h) → Fin J), T.card ≤ J^h * h^(2*h) ∧
      ∀ w, w ∉ T → Single w := by
  classical
  let encode := unpack (h := h) (J := J)
  let T := univ.image encode
  refine ⟨T,?_,?_⟩
  · refine (card_image_le (s := univ) (f := encode)).trans ?_
    simp [Fintype.card_prod]
  · intro w hw
    by_contra no
    obtain ⟨v,q⟩ := encoded w hp no
    exact hw (mem_image.mpr ⟨v,mem_univ v,q⟩)

end Sample
end Growth.Sieve
