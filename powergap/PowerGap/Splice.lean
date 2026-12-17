/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import GrowthGap.RelativePullback
public import GrowthGap.ShortChain
public import PowerGap.Volume

/-! Metric pullback and pushforward for short subnormal series.
This refines the pullback used in Gupta's GrowthGap.RelativePullback.
All the coset representatives retain their lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

variable {G F : Type} [Group G] [Group F] {B T S : Finset G}
    {C : Finset F} {H J : Subgroup F} {K : Subgroup G} {x : G} {y : F}
    (q : G →* F)

theorem pull_cyclic (norm : y ∈ Subgroup.normalizer H) (eq : q x = y) :
    (extendBy H y).comap q = extendBy (H.comap q) x := by
  apply le_antisymm
  · intro a ha
    obtain ⟨i,b,hb,e⟩ := extend_form norm (show q a ∈ extendBy H y from ha)
    have mem : (x^i)⁻¹*a ∈ H.comap q := by
      change q ((x^i)⁻¹*a) ∈ H
      rwa [map_mul,map_inv,map_zpow,eq,e,inv_mul_cancel_left]
    simpa only [mul_inv_cancel_left] using
      (extendBy (H.comap q) x).mul_mem
        ((extendBy (H.comap q) x).zpow_mem (extension_mem _ _) i) (base_le _ _ mem)
  apply extend_le (Subgroup.comap_mono (base_le _ _))
  change q x ∈ extendBy H y
  rw [eq]
  exact extension_mem _ _

variable [DecidableEq G] [DecidableEq F]

/-- The homomorphism need not map onto the whole target group. -/
theorem pull_series (chain : ShortChain C H)
    (ker : gen T = q.ker) (sub : T ⊆ B)
    (bottom : ShortChain B (gen T)) (room : C ⊆ B.image q) :
    ShortChain B (H.comap q) := by
  induction chain with
  | @start J short =>
    rw [ker] at bottom
    apply bottom.cover
    · intro x hx
      change q x ∈ J
      rw [show q x = 1 from hx]
      exact J.one_mem
    · rw [Subgroup.normalizer_eq_top]
      exact le_top
    intro x hx
    obtain ⟨y,hy,e⟩ := mem_image.mp (room (short (q x) hx))
    exact ⟨y,hy,show q (y⁻¹*x) = 1 by rw [map_mul,map_inv,e,inv_mul_cancel]⟩
  | @cover J K _ le norm cover ih =>
    apply ih.cover (Subgroup.comap_mono le)
      ((Subgroup.comap_mono norm).trans (J.le_normalizer_comap q))
    intro x hx
    obtain ⟨a,ha,p⟩ := cover (q x) hx
    obtain ⟨b,hb,e⟩ := mem_image.mp (room ha)
    refine ⟨b,hb,?_⟩
    change q (b⁻¹*x) ∈ J
    rwa [map_mul,map_inv,e]
  | @cyclic Y g _ ys hg norm ih =>
    obtain ⟨V,vs,ev⟩ := preimage_gen q ker sub (ys.trans room)
    obtain ⟨a,ha,e⟩ := mem_image.mp (room hg)
    rw [pull_cyclic q norm e,← ev]
    rw [← ev] at ih
    apply ih.cyclic vs ha
    rw [ev]
    exact (gen Y).le_normalizer_comap q (show q a ∈ Subgroup.normalizer (gen Y) by rwa [e])

omit [DecidableEq G] in
theorem push_series (chain : ShortChain B K) :
    ShortChain (B.image q) (K.map q) := by
  induction chain with
  | start sh =>
    refine .start ?_
    rintro _ ⟨x,hx,rfl⟩
    exact mem_image_of_mem q (sh x hx)
  | @cover K J _ le norm c ih =>
    apply ih.cover (Subgroup.map_mono le)
      ((Subgroup.map_mono norm).trans (K.le_normalizer_map q))
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,p⟩ := c x hx
    exact ⟨q y,mem_image_of_mem q hy,_,p,by rw [map_mul,map_inv]⟩
  | @cyclic Y g _ ys hg norm ih =>
    rw [extendBy,Subgroup.map_sup,MonoidHom.map_zpowers,← gen_image]
    rw [← gen_image] at ih
    apply ih.cyclic (image_mono q ys) (mem_image_of_mem q hg)
    rw [gen_image]
    exact (gen Y).le_normalizer_map q ⟨g,norm,rfl⟩

/-- Splice the kernel series and the series of the marked image.
The resulting witness radius is the maximum of the two costs. -/
theorem splice {L ℓ : ℕ} (s : Alphabet S) (ker : gen T = q.ker) (sub : T ⊆ S^L)
    (bottom : ShortChain (S^L) (gen T))
    (upper : ShortChain ((S.image q)^ℓ) (gen (S.image q))) (fit : ℓ ≤ L) :
    ShortChain (S^L) (gen S) := by
  have room : (S.image q)^ℓ ⊆ (S^L).image q := by
    rw [← image_pow]
    exact image_mono _ (pow_subset_pow_right s.unit fit)
  have full := pull_series q upper ker sub bottom room
  rw [gen_image,Subgroup.comap_map_eq,← ker,sup_eq_left.mpr (gen_power sub)] at full
  exact full

/-- Rebase a marking to its generated subgroup at no cost in volume,
retaining a way to return any series to its original ambient group. -/
theorem rebase (s : Alphabet S) :
    ∃ T : Finset (gen S), Alphabet T ∧ gen T = ⊤ ∧ T.card = S.card ∧
      (∀ D : ℕ, (T^D).card = (S^D).card) ∧
      ∀ L : ℕ, ShortChain (T^L) (gen T) → ShortChain (S^L) (gen S) := by
  classical
  let T : Finset (gen S) := S.subtype (· ∈ gen S)
  let ι := (gen S).subtype
  have inj : Function.Injective ι := Subtype.val_injective
  have back : T.image ι = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact mem_subtype.mp ha
    · intro hx
      exact mem_image.mpr ⟨⟨x,letter hx⟩,mem_subtype.mpr hx,rfl⟩
  have onto : (gen T).map ι = gen S := by rw [← gen_image,back]
  refine ⟨T,⟨mem_subtype.mpr s.unit,fun a ha =>
    mem_subtype.mpr (s.inv _ (mem_subtype.mp ha))⟩,?_,?_,?_,?_⟩
  · apply top_unique
    intro a _
    have ha : ι a ∈ (gen T).map ι := onto.symm ▸ a.property
    obtain ⟨b,hb,e⟩ := ha
    exact inj e ▸ hb
  · rw [← card_image_of_injective T inj,back]
  · intro D
    rw [← card_image_of_injective (T^D) inj,image_pow,back]
  · intro L h
    have move := push_series ι h
    rwa [image_pow,back,onto] at move

end BGT.Gap.Power
