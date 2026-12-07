module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.HomSmall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.SpacesEtale.AtlasCharts
variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/-- The topology on the shared small chart category. -/
abbrev topology := SmallEtale.AtlasCharts.topology X

instance spacesLocallySmall : LocallySmall.{u} (spacesEtaleSite X) := by
  exact locallySmall_of_faithful
    (MorphismProperty.Over.forget (@AlgebraicSpace.Etale S) ⊤ X)

/-- Include the actual small chart family into the spaces-étale category. -/
def inclusion : AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.Site X ⥤ spacesEtaleSite X :=
  AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.inclusion X ⋙ smallEtaleToSpaces X

instance : (inclusion X).Faithful := by
  change (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.inclusion X ⋙
    smallEtaleToSpaces X).Faithful
  infer_instance

/-- The inverse on Hom sets is Yoneda evaluation of the given space map. -/
def fullyFaithful : (inclusion X).FullyFaithful :=
  (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.fullyFaithful X).comp
    { preimage := smallEtaleToSpacesPreimage X
      map_preimage := smallEtaleToSpaces_map_preimage X
      preimage_map := by
        intro U V f
        apply (smallEtaleToSpaces X).map_injective
        exact smallEtaleToSpaces_map_preimage X ((smallEtaleToSpaces X).map f) }

instance : (inclusion X).Full := (fullyFaithful X).full

set_option backward.isDefEq.respectTransparency false in
/-- Pulling the stored atlas back to an étale algebraic space and taking affine covers
shows that the actual small chart family covers every spaces-étale object. -/
instance coverDense : (inclusion X).IsCoverDense (spacesEtaleTopology X) where
  is_cover U := by
    let F := AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.inclusion X
    let G := smallEtaleToSpaces X
    apply (spacesEtaleTopology X).transitive (G.is_cover_of_isCoverDense _ U)
    rintro V h ⟨⟨W, a, b, fac⟩⟩
    rw [← fac, Sieve.pullback_comp]
    apply (spacesEtaleTopology X).pullback_stable a
    apply (spacesEtaleTopology X).superset_covering _
      ((smallEtaleToSpaces_coverPreserving X).cover_preserve
        (F.is_cover_of_isCoverDense _ W))
    rintro V h ⟨W', g, k, ⟨⟨A, l, m, hm⟩⟩, rfl⟩
    exact ⟨⟨A, k ≫ G.map l, G.map m ≫ b, by
      dsimp only [G]
      simpa only [Category.assoc] using
        congrArg (fun e : (smallEtaleToSpaces X).obj W' ⟶ (smallEtaleToSpaces X).obj W ↦
          k ≫ e ≫ b)
          (((smallEtaleToSpaces X).map_comp l m).symm.trans
            ((smallEtaleToSpaces X).congr_map hm))⟩⟩

/-- The small-site induced chart topology also presents a dense subsite of the
spaces-étale site; the covering comparison is proved by composing the inclusions. -/
instance dense : (inclusion X).IsDenseSubsite (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X) where
  functorPushforward_mem_iff := by
    intro U R
    change R.functorPushforward
      (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.inclusion X ⋙
        smallEtaleToSpaces X) ∈ spacesEtaleTopology X _ ↔
      R ∈ AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology X U
    rw [Sieve.functorPushforward_comp]
    have htop {V : smallEtaleSite X} {R : Sieve V} :
        R.functorPushforward (smallEtaleToSpaces X) ∈
          spacesEtaleTopology X ((smallEtaleToSpaces X).obj V) ↔
            R ∈ smallEtaleTopology X V := by
      constructor
      · intro h
        have hh := (smallEtaleToSpaces X).cover_lift
          (smallEtaleTopology X) (spacesEtaleTopology X) h
        rwa [Sieve.functorPullback_functorPushforward_eq] at hh
      · exact (smallEtaleToSpaces_coverPreserving X).cover_preserve
    exact htop.trans
      (Functor.functorPushforward_mem_iff
        (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.topology X)
        (smallEtaleTopology X)
        (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.inclusion X))

/-- The Kan indexing categories are essentially small by the proved Hom-size bound. -/
instance rightKanLimits (U : (spacesEtaleSite X)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow U (inclusion X).op) (Type u) :=
  hasLimitsOfShape_of_essentiallySmall.{u} _ _

/-- Actual pointwise right Kan extension, without a postulated extension witness. -/
instance rightKan (P : (AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts.Site X)ᵒᵖ ⥤ Type u) :
    (inclusion X).op.HasPointwiseRightKanExtension P := by
  intro U
  infer_instance

/-- Restriction to small charts. -/
def restrict : Sheaf (spacesEtaleTopology X) (Type u) ⥤
    Sheaf (SmallEtale.AtlasCharts.topology X) (Type u) :=
  (inclusion X).sheafPushforwardContinuous (Type u)
    (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)

/-- The actual right Kan extension on the small chart family. -/
def extend : Sheaf (SmallEtale.AtlasCharts.topology X) (Type u) ⥤ Sheaf (spacesEtaleTopology X) (Type u) :=
  (inclusion X).sheafPushforwardCocontinuous (Type u)
    (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)

/-- The adjunction contains the explicit Kan unit and counit. -/
def adjunction : restrict X ⊣ extend X :=
  (inclusion X).sheafAdjunctionCocontinuous (Type u)
    (SmallEtale.AtlasCharts.topology X) (spacesEtaleTopology X)

set_option backward.isDefEq.respectTransparency false in
/-- Dense-site sheafification from the actual small chart model and right Kan extension. -/
instance sheafification : HasSheafify (spacesEtaleTopology X) (Type u) := by
  let J := SmallEtale.AtlasCharts.topology X
  let K := spacesEtaleTopology X
  let G := SpacesEtale.AtlasCharts.inclusion X
  let A := Type u
  letI := (G.sheafAdjunctionCocontinuous A J K).isRightAdjoint
  letI : (G.sheafPushforwardContinuous A J K).Full := inferInstance
  letI : (G.sheafPushforwardContinuous A J K).Faithful := inferInstance
  letI := SpacesEtale.AtlasCharts.coverDense X
  haveI (F : Sheaf K A) : IsIso ((SpacesEtale.AtlasCharts.adjunction X).unit.app F) := by
    change IsIso ((G.sheafAdjunctionCocontinuous A J K).unit.app F)
    letI := Adjunction.unit_isIso_of_L_fully_faithful
      (G.sheafAdjunctionCocontinuous A J K)
    infer_instance
  haveI (F : Sheaf J A) : IsIso ((SpacesEtale.AtlasCharts.adjunction X).counit.app F) := by
    dsimp [SpacesEtale.AtlasCharts.adjunction]
    infer_instance
  let E := (SpacesEtale.AtlasCharts.adjunction X).toEquivalence
  let adj₁ := E.symm.toAdjunction
  let adj₂ := sheafificationAdjunction J A
  let F := (Functor.whiskeringLeft _ _ A).obj G.op ⋙ presheafToSheaf J A ⋙
    SpacesEtale.AtlasCharts.extend X
  haveI : PreservesFiniteLimits F := by
    dsimp [F, SpacesEtale.AtlasCharts.extend]
    infer_instance
  let equiv {P : (spacesEtaleSite X)ᵒᵖ ⥤ A} {Q : Sheaf K A} :
      (F.obj P ⟶ Q) ≃ (P ⟶ Q.obj) :=
    (adj₁.homEquiv _ _).trans ((adj₂.homEquiv _ _).trans
      (Functor.IsCoverDense.restrictHomEquivHom (G := G)))
  have nat_left {P₁ P₂ : (spacesEtaleSite X)ᵒᵖ ⥤ A} (f : P₁ ⟶ P₂) {Q : Sheaf K A}
      (g : F.obj P₂ ⟶ Q) : equiv (F.map f ≫ g) = f ≫ equiv g := by
    change Functor.IsCoverDense.restrictHomEquivHom
      (adj₂.homEquiv _ _ (adj₁.homEquiv _ _ (F.map f ≫ g))) =
      f ≫ Functor.IsCoverDense.restrictHomEquivHom
        (adj₂.homEquiv _ _ (adj₁.homEquiv _ _ g))
    rw [← Functor.IsCoverDense.restrictHomEquivHom_naturality_left]
    congr 2
    trans adj₂.homEquiv _ _ ((presheafToSheaf J A).map (G.op.whiskerLeft f) ≫
      (adj₁.homEquiv _ _) g)
    · congr 1
      apply adj₁.homEquiv_naturality_left
    · apply adj₂.homEquiv_naturality_left
  have nat_right {P : (spacesEtaleSite X)ᵒᵖ ⥤ A} {Q₁ Q₂ : Sheaf K A}
      (f : F.obj P ⟶ Q₁) (g : Q₁ ⟶ Q₂) : equiv (f ≫ g) = equiv f ≫ g.hom := by
    change Functor.IsCoverDense.restrictHomEquivHom
      (adj₂.homEquiv _ _ (adj₁.homEquiv _ _ (f ≫ g))) =
      Functor.IsCoverDense.restrictHomEquivHom (adj₂.homEquiv _ _ (adj₁.homEquiv _ _ f)) ≫ g.hom
    rw [adj₁.homEquiv_naturality_right, adj₂.homEquiv_naturality_right]
    apply Functor.IsCoverDense.restrictHomEquivHom_naturality_right
  apply HasSheafify.mk' K A (F := F)
  exact Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ ↦ equiv
    homEquiv_naturality_left_symm := fun {P₁ P₂ Q} f g ↦ by
      apply equiv.injective
      simp [nat_left]
    homEquiv_naturality_right := nat_right }

/-- Local bijectivity detects sheafification equivalences also for the original
`Type u` coefficients. Restrict to the actual small atlas site, where the usual
universe-sized sheafification theorem applies, and reflect local properties
along its cover-preserving, cover-dense inclusion. -/
instance smallCoefficientsWEqualsLocallyBijective :
    (spacesEtaleTopology X).WEqualsLocallyBijective (Type u) where
  iff a := by
    let J := SmallEtale.AtlasCharts.topology X
    let K := spacesEtaleTopology X
    let G := inclusion X
    have hcover : CoverPreserving J K G :=
      Functor.IsDenseSubsite.coverPreserving J K G
    have hW : K.W a ↔ J.W (Functor.whiskerLeft G.op a) := by
      rw [K.W_iff, J.W_iff]
      let e := Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G (Type u)
      change IsIso ((presheafToSheaf K (Type u)).map a) ↔
        IsIso (((Functor.whiskeringLeft _ _ (Type u)).obj G.op ⋙
          presheafToSheaf J (Type u)).map a)
      rw [NatIso.isIso_map_iff e]
      exact (isIso_iff_of_reflects_iso _
        (Functor.IsDenseSubsite.sheafEquiv J K G (Type u)).inverse).symm
    exact hW.trans ((J.W_iff_isLocallyBijective _).trans
      (and_congr
        (Presheaf.isLocallyInjective_whisker_iff J K G a hcover)
        (Presheaf.isLocallySurjective_whisker_iff J K G a hcover)))


/-- Actual charts of inverse images of target scheme charts. The arrow is part
of the index; no factorization is chosen from a mere existence proposition. -/
abbrev InverseImageIndex {Y : AlgebraicSpace S} (f : X ⟶ Y) :=
  Σ V : smallEtaleSite Y, StructuredArrow (op ((etaleBaseChange f).obj V)) (inclusion X).op

/-- Forget only the target chart and the specified factorization. -/
def inverseImageObject {Y : AlgebraicSpace S} (f : X ⟶ Y)
    (i : InverseImageIndex X f) : smallEtaleSite X :=
  SmallEtale.AtlasCharts.object X i.2.right.unop

/-- All arrows between the underlying source charts are retained, including
arrows between two different representations of the same source chart. -/
abbrev InverseImageSite {Y : AlgebraicSpace S} (f : X ⟶ Y) :=
  InducedCategory (smallEtaleSite X) (inverseImageObject X f)

/-- The inclusion used to descend local maps is fully faithful by construction. -/
def inverseImageInclusion {Y : AlgebraicSpace S} (f : X ⟶ Y) :
    InverseImageSite X f ⥤ smallEtaleSite X := inducedFunctor (inverseImageObject X f)

instance inverseImageInclusion_full {Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (inverseImageInclusion X f).Full := InducedCategory.full _

instance inverseImageInclusion_faithful {Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (inverseImageInclusion X f).Faithful := InducedCategory.faithful _

set_option backward.isDefEq.respectTransparency false in
/-- A specified square gives its actual map to the functor-of-points pullback. -/
def inverseImageIndexOfSquare {Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) (i : SmallEtale.AtlasCharts.Site X)
    (k : (SmallEtale.AtlasCharts.object X i).left ⟶ V.left)
    (w : ofOverMap k ≫ V.hom = (SmallEtale.AtlasCharts.object X i).hom ≫ f) :
    InverseImageIndex X f :=
  ⟨V, StructuredArrow.mk
    (MorphismProperty.Over.homMk
      (pullback.lift (f := homFunctor f) (g := homFunctor V.hom)
        (SmallEtale.AtlasCharts.object X i).hom (ofOverMap k) w.symm)
      (by
        change pullback.lift _ _ _ ≫
          pullback.fst (homFunctor f) (homFunctor V.hom) = _
        exact pullback.lift_fst _ _ _)).op⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Pull the supplied target atlas back to each source chart, then refine by
source atlas charts. This proves density for the actual inverse-image family. -/
instance inverseImageInclusion_coverDense {Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (inverseImageInclusion X f).IsCoverDense (smallEtaleTopology X) where
  is_cover U := by
    classical
    let V := SmallEtale.AtlasCharts.atlasObject Y
    letI : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) V.hom :=
      SmallEtale.AtlasCharts.atlasMap_surjective Y
    have hc := Presheaf.imageSieve_mem (Scheme.etaleTopology.over S) V.hom
      (yonedaEquiv (U.hom ≫ f))
    obtain ⟨cover, coverOver, coverInImage⟩ :=
      (Scheme.mem_overGrothendieckTopology (P := @AlgebraicGeometry.Etale)
        U.left (Presheaf.imageSieve V.hom (yonedaEquiv (U.hom ≫ f)))).mp hc
    letI := coverOver
    letI (i : cover.I₀) : AlgebraicGeometry.Etale (((cover.f i).asOver S).left) := by
      change AlgebraicGeometry.Etale (cover.f i)
      exact cover.map_prop i
    let W := fun i : cover.I₀ ↦ smallEtaleSite.mk
      (ofOverMap ((cover.f i).asOver S) ≫ U.hom)
      (smallEtaleSite.etale_precomp ((cover.f i).asOver S) U.hom)
    let q : ∀ i, W i ⟶ U := fun i ↦
      MorphismProperty.CostructuredArrow.homMk ((cover.f i).asOver S) trivial rfl
    have hcover : Presieve.ofArrows W q ∈ smallEtalePrecoverage X U := by
      change (Presieve.ofArrows W q).map (smallEtaleToOver X) ∈
        (Scheme.overPretopology (@AlgebraicGeometry.Etale) S).toPrecoverage U.left
      refine ⟨cover, inferInstance, ?_⟩
      rw [Presieve.map_ofArrows]
      rfl
    apply (smallEtaleTopology X).transitive (Precoverage.generate_mem_toGrothendieck hcover)
    rintro Z z ⟨T, l, _, ⟨i⟩, rfl⟩
    rw [Sieve.pullback_comp]
    apply (smallEtaleTopology X).pullback_stable l
    apply (smallEtaleTopology X).superset_covering _
      ((SmallEtale.AtlasCharts.inclusion X).is_cover_of_isCoverDense _ (W i))
    rintro Z z ⟨⟨j, l, m, fac⟩⟩
    obtain ⟨k, hk⟩ := coverInImage _ ((cover.f i).asOver S) ⟨i⟩
    have hw : yoneda.map k ≫ V.hom = yoneda.map ((cover.f i).asOver S) ≫ (U.hom ≫ f) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, ← yonedaEquiv_naturality]
      exact hk
    have square : ofOverMap (m.left ≫ k) ≫ V.hom =
        (SmallEtale.AtlasCharts.object X j).hom ≫ f := by
      change (yoneda.map m.left ≫ yoneda.map k) ≫ V.hom = _
      rw [Category.assoc, hw, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun a ↦ a ≫ f) m.w
    refine ⟨⟨inverseImageIndexOfSquare X f V j (m.left ≫ k) square, l, m ≫ q i, ?_⟩⟩
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun a ↦ a ≫ q i) fac)

end AlgebraicGeometry.AlgebraicSpace.SpacesEtale.AtlasCharts
