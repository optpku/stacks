module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp
public import ReasLib.CategoryTheory.Sites.Cohomology.Map

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace EtaleMayerVietoris

/-- The inclusion of the intersection into the first open is a morphism over `X`. -/
theorem intersectionToLeft_over (X : Scheme.{u}) (U V : X.Opens) :
    X.homOfLE inf_le_left ≫ U.ι = (U ⊓ V).ι := by
  exact X.homOfLE_ι inf_le_left

/-- The morphism from the intersection open to the first open in the small etale site. -/
abbrev intersectionToLeft (X : Scheme.{u}) (U V : X.Opens) :
    Scheme.Etale.mk (U ⊓ V).ι ⟶ Scheme.Etale.mk U.ι :=
  MorphismProperty.Over.homMk (X.homOfLE inf_le_left) (intersectionToLeft_over X U V)

/-- The inclusion of the intersection into the second open is a morphism over `X`. -/
theorem intersectionToRight_over (X : Scheme.{u}) (U V : X.Opens) :
    X.homOfLE inf_le_right ≫ V.ι = (U ⊓ V).ι := by
  exact X.homOfLE_ι inf_le_right

/-- The morphism from the intersection open to the second open in the small etale site. -/
abbrev intersectionToRight (X : Scheme.{u}) (U V : X.Opens) :
    Scheme.Etale.mk (U ⊓ V).ι ⟶ Scheme.Etale.mk V.ι :=
  MorphismProperty.Over.homMk (X.homOfLE inf_le_right) (intersectionToRight_over X U V)

/-- The morphism from the first open to `X` in the small etale site. -/
abbrev leftToSpace (X : Scheme.{u}) (U : X.Opens) :
    Scheme.Etale.mk U.ι ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk U.ι

/-- The morphism from the second open to `X` in the small etale site. -/
abbrev rightToSpace (X : Scheme.{u}) (V : X.Opens) :
    Scheme.Etale.mk V.ι ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk V.ι

/-- An open inclusion into `X` is a monomorphism in the small etale site. -/
instance openToSpace_mono (X : Scheme.{u}) (U : X.Opens) : Mono (leftToSpace X U) := by
  constructor
  intro A g h e
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono U.ι).mp
  exact congrArg (fun k => k.left) e

/-- The two composites from the intersection open to `X` agree. -/
theorem openSquare_fac (X : Scheme.{u}) (U V : X.Opens) :
    intersectionToLeft X U V ≫ leftToSpace X U =
      intersectionToRight X U V ≫ rightToSpace X V := by
  apply MorphismProperty.Over.Hom.ext
  exact (intersectionToLeft_over X U V).trans (intersectionToRight_over X U V).symm

/-- The commutative square of small-etale objects determined by two opens. -/
def openSquare (X : Scheme.{u}) (U V : X.Opens) : Square X.Etale where
  X₁ := Scheme.Etale.mk (U ⊓ V).ι
  X₂ := Scheme.Etale.mk U.ι
  X₃ := Scheme.Etale.mk V.ι
  X₄ := Scheme.Etale.mk (𝟙 X)
  f₁₂ := intersectionToLeft X U V
  f₁₃ := intersectionToRight X U V
  f₂₄ := leftToSpace X U
  f₃₄ := rightToSpace X V
  fac := openSquare_fac X U V

/-- The first open-to-space arrow of the open square is a monomorphism. -/
theorem openSquare_mono_f₂₄ (X : Scheme.{u}) (U V : X.Opens) :
    Mono (openSquare X U V).f₂₄ := by
  exact openToSpace_mono X U

/-- The second open-to-space arrow of the open square is a monomorphism. -/
theorem openSquare_mono_f₃₄ (X : Scheme.{u}) (U V : X.Opens) :
    Mono (openSquare X U V).f₃₄ := by
  exact openToSpace_mono X V

set_option backward.isDefEq.respectTransparency false in
/-- The open-intersection square is a pullback square in the small etale site. -/
theorem openSquare_isPullback (X : Scheme.{u}) (U V : X.Opens) :
    (openSquare X U V).IsPullback := by
  let S := openSquare X U V
  let h := AlgebraicGeometry.isPullback_opens_inf U V
  have hc (s : PullbackCone S.f₂₄ S.f₃₄) :
      s.fst.left ≫ U.ι = s.snd.left ≫ V.ι :=
    congrArg (fun k => k.left) s.condition
  let l (s : PullbackCone S.f₂₄ S.f₃₄) : s.pt ⟶ S.X₁ :=
    MorphismProperty.Over.homMk (h.lift s.fst.left s.snd.left (hc s)) (by
      change h.lift s.fst.left s.snd.left (hc s) ≫ (U ⊓ V).ι = s.pt.hom
      rw [← intersectionToLeft_over X U V, ← Category.assoc, IsPullback.lift_fst]
      exact MorphismProperty.Over.w s.fst)
  apply Square.IsPullback.mk
  refine PullbackCone.IsLimit.mk _ l ?_ ?_ ?_
  · intro s
    apply MorphismProperty.Over.Hom.ext
    exact h.lift_fst _ _ (hc s)
  · intro s
    apply MorphismProperty.Over.Hom.ext
    exact h.lift_snd _ _ (hc s)
  · intro s m hm₁ hm₂
    apply MorphismProperty.Over.Hom.ext
    apply h.hom_ext
    · exact (congrArg (fun k => k.left) hm₁).trans (h.lift_fst _ _ (hc s)).symm
    · exact (congrArg (fun k => k.left) hm₂).trans (h.lift_snd _ _ (hc s)).symm

/-- If `U` and `V` cover `X`, their two maps cover the terminal small-etale object. -/
theorem openSquare_mem_smallEtaleTopology (X : Scheme.{u}) (U V : X.Opens)
    (hUV : U ⊔ V = ⊤) :
    Sieve.ofTwoArrows (openSquare X U V).f₂₄ (openSquare X U V).f₃₄ ∈
      X.smallEtaleTopology (openSquare X U V).X₄ := by
  rw [Sieve.ofTwoArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff,
    Set.eq_univ_iff_forall]
  intro x
  have hx : x ∈ U ⊔ V := by
    rw [hUV]
    trivial
  rcases hx with hx | hx
  · exact Set.mem_iUnion.mpr ⟨WalkingPair.left, ⟨x, hx⟩, rfl⟩
  · exact Set.mem_iUnion.mpr ⟨WalkingPair.right, ⟨x, hx⟩, rfl⟩

/-- The canonical Mayer-Vietoris square in the small etale site attached to `X = U ∪ V`. -/
noncomputable def square (X : Scheme.{u}) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    [HasWeakSheafify X.smallEtaleTopology (Type u)] :
    X.smallEtaleTopology.MayerVietorisSquare :=
  @GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback _ _ _ _
    (openSquare X U V) (openSquare_mono_f₂₄ X U V) (openSquare_mono_f₃₄ X U V)
    (openSquare_isPullback X U V) (openSquare_mem_smallEtaleTopology X U V hUV)

/-- The intersection object of the canonical small-etale Mayer-Vietoris square. -/
theorem square_X₁ (X : Scheme.{u}) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    [HasWeakSheafify X.smallEtaleTopology (Type u)] :
    (square X U V hUV).X₁ = Scheme.Etale.mk (U ⊓ V).ι := rfl

/-- The first open object of the canonical small-etale Mayer-Vietoris square. -/
theorem square_X₂ (X : Scheme.{u}) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    [HasWeakSheafify X.smallEtaleTopology (Type u)] :
    (square X U V hUV).X₂ = Scheme.Etale.mk U.ι := rfl

/-- The second open object of the canonical small-etale Mayer-Vietoris square. -/
theorem square_X₃ (X : Scheme.{u}) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    [HasWeakSheafify X.smallEtaleTopology (Type u)] :
    (square X U V hUV).X₃ = Scheme.Etale.mk V.ι := rfl

/-- The ambient object of the canonical small-etale Mayer-Vietoris square. -/
theorem square_X₄ (X : Scheme.{u}) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    [HasWeakSheafify X.smallEtaleTopology (Type u)] :
    (square X U V hUV).X₄ = Scheme.Etale.mk (𝟙 X) := rfl

variable {X : Scheme.{u}}
variable [HasWeakSheafify X.smallEtaleTopology (Type u)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]

/-- The cohomology map at a small-etale object induced by a coefficient-sheaf morphism. -/
noncomputable abbrev mapAt {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (n : ℕ) (W : X.Etale) : F.H' n W ⟶ G.H' n W :=
  Sheaf.cohomologyMap φ n W

/-- The biproduct of the cohomology maps at the two middle objects of a square. -/
noncomputable abbrev mapBiprod
    (S : X.smallEtaleTopology.MayerVietorisSquare)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (n : ℕ) :
    F.H' n S.X₂ ⊞ F.H' n S.X₃ ⟶ G.H' n S.X₂ ⊞ G.H' n S.X₃ :=
  biprod.map (mapAt φ n S.X₂) (mapAt φ n S.X₃)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the first arrow in a small-etale Mayer-Vietoris segment. -/
theorem map_naturality_zero
    (S : X.smallEtaleTopology.MayerVietorisSquare)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ) :
    (S.sequence F n (n + 1) rfl).map' 0 1 ≫ mapBiprod S φ n =
      mapAt φ n S.X₄ ≫ (S.sequence G n (n + 1) rfl).map' 0 1 := by
  change S.toBiprod F n ≫ mapBiprod S φ n = mapAt φ n S.X₄ ≫ S.toBiprod G n
  dsimp only [GrothendieckTopology.MayerVietorisSquare.toBiprod, mapBiprod]
  apply biprod.hom_ext
  · simpa only [Category.assoc, biprod.map_fst, biprod.lift_fst,
      biprod.lift_fst_assoc] using
      ((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ).naturality S.f₂₄.op
  · simpa only [Category.assoc, biprod.map_snd, biprod.lift_snd,
      biprod.lift_snd_assoc] using
      ((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ).naturality S.f₃₄.op

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the second arrow in a small-etale Mayer-Vietoris segment. -/
theorem map_naturality_one
    (S : X.smallEtaleTopology.MayerVietorisSquare)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ) :
    (S.sequence F n (n + 1) rfl).map' 1 2 ≫ mapAt φ n S.X₁ =
      mapBiprod S φ n ≫ (S.sequence G n (n + 1) rfl).map' 1 2 := by
  change S.fromBiprod F n ≫ mapAt φ n S.X₁ = mapBiprod S φ n ≫ S.fromBiprod G n
  dsimp only [GrothendieckTopology.MayerVietorisSquare.fromBiprod, mapBiprod]
  apply biprod.hom_ext'
  · simpa only [Category.assoc, biprod.inl_desc_assoc, biprod.inl_desc,
      biprod.inl_map_assoc] using
      ((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ).naturality S.f₁₂.op
  · simpa only [Category.assoc, biprod.inr_desc_assoc, biprod.inr_desc,
      biprod.inr_map_assoc, Preadditive.neg_comp, Preadditive.comp_neg] using congrArg Neg.neg
      (((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n).map φ).naturality S.f₁₃.op)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the connecting arrow in a small-etale Mayer-Vietoris segment. -/
theorem map_naturality_two
    (S : X.smallEtaleTopology.MayerVietorisSquare)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ) :
    (S.sequence F n (n + 1) rfl).map' 2 3 ≫ mapAt φ (n + 1) S.X₄ =
      mapAt φ n S.X₁ ≫ (S.sequence G n (n + 1) rfl).map' 2 3 := by
  ext x
  change (S.shortComplex_shortExact.extClass.comp x (by omega)).comp
      (CategoryTheory.Abelian.Ext.mk₀ φ) (add_zero (n + 1)) =
    S.shortComplex_shortExact.extClass.comp
      (x.comp (CategoryTheory.Abelian.Ext.mk₀ φ) (add_zero n)) (by omega)
  exact CategoryTheory.Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ (by omega)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the fourth arrow in a small-etale Mayer-Vietoris segment. -/
theorem map_naturality_three
    (S : X.smallEtaleTopology.MayerVietorisSquare)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ) :
    (S.sequence F n (n + 1) rfl).map' 3 4 ≫ mapBiprod S φ (n + 1) =
      mapAt φ (n + 1) S.X₄ ≫ (S.sequence G n (n + 1) rfl).map' 3 4 := by
  change S.toBiprod F (n + 1) ≫ mapBiprod S φ (n + 1) =
    mapAt φ (n + 1) S.X₄ ≫ S.toBiprod G (n + 1)
  exact map_naturality_zero S φ (n + 1)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the fifth arrow in a small-etale Mayer-Vietoris segment. -/
theorem map_naturality_four
    (S : X.smallEtaleTopology.MayerVietorisSquare)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ) :
    (S.sequence F n (n + 1) rfl).map' 4 5 ≫ mapAt φ (n + 1) S.X₁ =
      mapBiprod S φ (n + 1) ≫ (S.sequence G n (n + 1) rfl).map' 4 5 := by
  change S.fromBiprod F (n + 1) ≫ mapAt φ (n + 1) S.X₁ =
    mapBiprod S φ (n + 1) ≫ S.fromBiprod G (n + 1)
  exact map_naturality_one S φ (n + 1)

/-- The canonical morphism of Mayer-Vietoris segments induced by a sheaf morphism. -/
noncomputable def sequenceMap
    (S : X.smallEtaleTopology.MayerVietorisSquare)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ) :
    S.sequence F n (n + 1) rfl ⟶ S.sequence G n (n + 1) rfl :=
  ComposableArrows.homMk₅
    (mapAt φ n S.X₄) (mapBiprod S φ n) (mapAt φ n S.X₁)
    (mapAt φ (n + 1) S.X₄) (mapBiprod S φ (n + 1)) (mapAt φ (n + 1) S.X₁)
    (map_naturality_zero S φ n) (map_naturality_one S φ n)
    (map_naturality_two S φ n) (map_naturality_three S φ n)
    (map_naturality_four S φ n)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical segment map induced by an identity sheaf morphism is the identity. -/
theorem sequenceMap_id (S : X.smallEtaleTopology.MayerVietorisSquare)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    sequenceMap S (𝟙 F) n = 𝟙 _ := by
  have hid (m : ℕ) (W : X.Etale) : mapAt (𝟙 F) m W = 𝟙 _ := by
    dsimp only [mapAt, Sheaf.cohomologyMap]
    rw [(Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology m).map_id]
    rfl
  have hB (m : ℕ) : mapBiprod S (𝟙 F) m = 𝟙 _ := by
    apply biprod.hom_ext <;> simp [mapBiprod, hid]
  apply ComposableArrows.hom_ext₅
  · exact hid n S.X₄
  · exact hB n
  · exact hid n S.X₁
  · exact hid (n + 1) S.X₄
  · exact hB (n + 1)
  · exact hid (n + 1) S.X₁

set_option backward.isDefEq.respectTransparency false in
/-- Canonical Mayer-Vietoris segment maps respect composition of sheaf morphisms. -/
theorem sequenceMap_comp (S : X.smallEtaleTopology.MayerVietorisSquare)
    {F G H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (ψ : G ⟶ H) (n : ℕ) :
    sequenceMap S (φ ≫ ψ) n = sequenceMap S φ n ≫ sequenceMap S ψ n := by
  have hcomp (m : ℕ) (W : X.Etale) :
      mapAt (φ ≫ ψ) m W = mapAt φ m W ≫ mapAt ψ m W := by
    dsimp only [mapAt, Sheaf.cohomologyMap]
    rw [(Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology m).map_comp]
    rfl
  have hB (m : ℕ) :
      mapBiprod S (φ ≫ ψ) m = mapBiprod S φ m ≫ mapBiprod S ψ m := by
    apply biprod.hom_ext <;> simp [mapBiprod, hcomp, Category.assoc]
  apply ComposableArrows.hom_ext₅
  · exact hcomp n S.X₄
  · exact hB n
  · exact hcomp n S.X₁
  · exact hcomp (n + 1) S.X₄
  · exact hB (n + 1)
  · exact hcomp (n + 1) S.X₁

/-- A Mayer-Vietoris segment as a functor of its coefficient sheaf. -/
noncomputable def sequenceFunctor (S : X.smallEtaleTopology.MayerVietorisSquare) (n : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      ComposableArrows AddCommGrpCat.{u} 5 where
  obj F := S.sequence F n (n + 1) rfl
  map φ := sequenceMap S φ n
  map_id F := sequenceMap_id S F n
  map_comp φ ψ := sequenceMap_comp S φ ψ n

/-- The object action of the Mayer-Vietoris sequence functor is the canonical segment. -/
theorem sequenceFunctor_obj (S : X.smallEtaleTopology.MayerVietorisSquare) (n : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (sequenceFunctor S n).obj F = S.sequence F n (n + 1) rfl := rfl

/-- The morphism action of the Mayer-Vietoris sequence functor is the canonical segment map. -/
theorem sequenceFunctor_map (S : X.smallEtaleTopology.MayerVietorisSquare) (n : ℕ)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    (sequenceFunctor S n).map φ = sequenceMap S φ n := rfl

open scoped ZeroObject in
set_option backward.isDefEq.respectTransparency false in
/-- Exactness of the augmented and degreewise Mayer--Vietoris cohomology segments for a two-open cover. -/
@[stacks 0A50]
theorem mayerVietorisEtaleExact (X : Scheme.{u}) (U V : X.Opens)
    (hUV : U ⊔ V = ⊤)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] :
    ∀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u},
      (((square X U V hUV).sequence F 0 1 rfl).zeroPrecomp 1).Exact ∧
        ∀ n : ℕ,
          ((square X U V hUV).sequence F n (n + 1) rfl).Exact := by
  intro F
  let S := square X U V hUV
  have hm : Mono (S.toBiprod F 0) := by
    apply (AddCommGrpCat.mono_iff_injective _).2
    intro x y hxy
    apply CategoryTheory.Abelian.Ext.precomp_mk₀_injective_of_epi F S.shortComplex.g
    change (CategoryTheory.Abelian.Ext.mk₀ S.shortComplex.g).comp x (zero_add 0) =
      (CategoryTheory.Abelian.Ext.mk₀ S.shortComplex.g).comp y (zero_add 0)
    rw [← S.biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply,
      ← S.biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply, hxy]
  constructor
  · change ((S.sequence F 0 1 rfl).precomp (0 : (0 : AddCommGrpCat.{u}) ⟶ _)).Exact
    apply ComposableArrows.exact_of_δ₀
    · apply ComposableArrows.exact₂_mk _ (by
        change (0 : (0 : AddCommGrpCat.{u}) ⟶ _) ≫ _ = 0
        exact zero_comp)
      exact (ShortComplex.exact_iff_mono _ rfl).2 hm
    · simpa only [ComposableArrows.precomp_δ₀] using S.sequence_exact F 0 1 rfl
  · intro n
    exact S.sequence_exact F n (n + 1) rfl

/-- Functoriality of the Mayer--Vietoris cohomology segments in the coefficient sheaf. -/
@[stacks 0A50]
theorem mayerVietorisEtaleFunctorial (X : Scheme.{u}) (U V : X.Opens)
    (hUV : U ⊔ V = ⊤)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (n : ℕ) {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    (sequenceFunctor (square X U V hUV) n).obj F =
        (square X U V hUV).sequence F n (n + 1) rfl ∧
      (sequenceFunctor (square X U V hUV) n).map φ =
        sequenceMap (square X U V hUV) φ n := by
  exact ⟨rfl, rfl⟩

end EtaleMayerVietoris
