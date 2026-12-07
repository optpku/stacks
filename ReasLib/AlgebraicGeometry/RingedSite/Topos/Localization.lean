module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Sheaf.Relocalization
public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements.Relocalization
public import ReasLib.CategoryTheory.Sites.Localization.Subcanonical
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.CategoryTheory.Sites.Over.SheafCompose
public import ReasLib.CategoryTheory.Adjunction.LeftExact.Localization
public import ReasLib.CategoryTheory.Limits.OverPost
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of morphisms between site-presented ringed topoi

This module specializes slice localization of a left-exact adjunction to the underlying sheaves of
the structure sheaves of an arbitrary ringed-topos morphism. The site-presented API is retained
for callers using explicit morphisms of sites.  The underlying categorical base change remains
owned by `LeftExactAdjunction.Localization`; only the ringed specialization lives here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe uX vX uY vY uZ w

namespace RingedSite.Hom

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vX, w}]

section DirectImage

variable (f : Hom X Y)
variable [PreservesFiniteLimits
  (f.sheafPullback (A := Type w))]

/-- The underlying direct-image-form structure map of the morphism localized at `G`. -/
@[stacks 04IF "(structure map)"]
noncomputable def localizedUnderlyingDirectImageMap
    (G : Sheaf Y.siteTopology (Type w)) :
    (Over.star G).obj (underlyingStructureSheaf Y) ⟶
      (f.toMorphismOfTopoi.localization G).pushforward.obj
        ((Over.star (f.toMorphismOfTopoi.inverseImage.obj G)).obj
          (underlyingStructureSheaf X)) :=
  (Over.star G).map f.underlyingDirectImageMap ≫
    ((f.toMorphismOfTopoi.localization_pushforwardStarIso G).app
      (underlyingStructureSheaf X)).inv

end DirectImage

section InverseImage

variable (f : Hom X Y)
variable [PreservesFiniteLimits
  (f.sheafPullback (A := Type w))]

/-- The canonical inverse-image comparison in the ambient square for localization along
`s : F ⟶ f⁻¹G`.  It compares localization followed by pullback along `s` with applying
the ambient inverse image and then forming the slice-product object over `F`.

The isomorphism is assembled from explicit product and pullback comparisons; it does not choose
an inverse from a deferred `IsIso` proof. -/
@[stacks 04J8 "ambient inverse-image comparison"]
noncomputable def localizedAmbientIso
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toMorphismOfTopoi.inverseImage.obj G) :
    Over.star G ⋙ (f.toMorphismOfTopoi.localization G).inverseImage ⋙
        Over.pullback s ≅
      f.toMorphismOfTopoi.inverseImage ⋙ Over.star F :=
  Functor.isoWhiskerRight
      (TwoSquare.overPost.rightAdjointIso
        f.toMorphismOfTopoi.inverseImage G)
      (Over.pullback s) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft f.toMorphismOfTopoi.inverseImage
      (Over.starPullbackIsoStar s)

/-- The source transport comparing localized inverse image with pullback of the slice-product
structure sheaf. -/
noncomputable def localizedInverseImageSourceIso
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toMorphismOfTopoi.inverseImage.obj G) :
    ((f.toMorphismOfTopoi.localization G).inverseImage ⋙ Over.pullback s).obj
        ((Over.star G).obj (underlyingStructureSheaf Y)) ≅
      (Over.star (f.toMorphismOfTopoi.inverseImage.obj G) ⋙ Over.pullback s).obj
        (f.toMorphismOfTopoi.inverseImage.obj (underlyingStructureSheaf Y)) :=
  (Functor.isoWhiskerRight
      (TwoSquare.overPost.rightAdjointIso f.toMorphismOfTopoi.inverseImage G)
      (Over.pullback s)).app (underlyingStructureSheaf Y)

/-- The inverse-image-form map on underlying structure sheaves for localization along
`s : F ⟶ f⁻¹G`. -/
@[stacks 04J8 "(structure map)"]
noncomputable def localizedUnderlyingInverseImageMap
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toMorphismOfTopoi.inverseImage.obj G) :
    ((f.toMorphismOfTopoi.localization G).inverseImage ⋙ Over.pullback s).obj
        ((Over.star G).obj (underlyingStructureSheaf Y)) ⟶
      (Over.star F).obj (underlyingStructureSheaf X) :=
  (localizedInverseImageSourceIso f s).hom ≫
    ((Over.starPullbackIsoStar s).app
      (f.toMorphismOfTopoi.inverseImage.obj (underlyingStructureSheaf Y))).hom ≫
    (Over.star F).map f.underlyingInverseImageMap

set_option backward.isDefEq.respectTransparency false in
/-- The ambient inverse-image comparison carries the ambient structure map to the localized
underlying structure map.  This is the structure-sheaf compatibility missing from a merely
functor-level localization square. -/
@[stacks 04J8 "ambient structure compatibility"]
theorem localizedAmbientIso_structure
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toMorphismOfTopoi.inverseImage.obj G) :
    (localizedAmbientIso f s).hom.app (underlyingStructureSheaf Y) ≫
        (Over.star F).map f.underlyingInverseImageMap =
      localizedUnderlyingInverseImageMap f s := by
  simp [localizedAmbientIso, localizedUnderlyingInverseImageMap,
    localizedInverseImageSourceIso, Category.assoc]

/-- The base-change isomorphism associated to a commuting square is compatible with the
localized underlying structure maps. -/
@[stacks 04J8 "(base change)"]
theorem localizedUnderlyingInverseImageMap_commSq
    {G G' : Sheaf Y.siteTopology (Type w)}
    {F F' : Sheaf X.siteTopology (Type w)}
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toMorphismOfTopoi.inverseImage.obj G)
    (s' : F' ⟶ f.toMorphismOfTopoi.inverseImage.obj G')
    (h : s' ≫ f.toMorphismOfTopoi.inverseImage.map b = a ≫ s) :
    CommSq
      ((LeftExactAdjunction.Localization.inverseImageBaseChangeIso
          f.toMorphismOfTopoi b a s s' h).hom.app
        ((Over.star G).obj (underlyingStructureSheaf Y)))
      (((f.toMorphismOfTopoi.localization G').inverseImage ⋙ Over.pullback s').map
          (((Over.starPullbackIsoStar b).app (underlyingStructureSheaf Y)).hom) ≫
        localizedUnderlyingInverseImageMap f s')
      ((Over.pullback a).map (localizedUnderlyingInverseImageMap f s) ≫
        ((Over.starPullbackIsoStar a).app (underlyingStructureSheaf X)).hom)
      (𝟙 ((Over.star F').obj (underlyingStructureSheaf X))) := sorry

end InverseImage

end RingedSite.Hom

namespace RingedSite.ToposHom

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]

section DirectImage

variable (f : ToposHom X Y)

/-- The underlying direct-image-form structure map of the morphism localized at `G`. -/
@[stacks 04IF "(structure map)"]
noncomputable def localizedUnderlyingDirectImageMap
    (G : Sheaf Y.siteTopology (Type w)) :
    (Over.star G).obj (Hom.underlyingStructureSheaf Y) ⟶
      (f.toTopos.localization G).pushforward.obj
        ((Over.star (f.toTopos.inverseImage.obj G)).obj
          (Hom.underlyingStructureSheaf X)) :=
  (Over.star G).map f.underlyingDirectImageMap ≫
    ((f.toTopos.localization_pushforwardStarIso G).app
      (Hom.underlyingStructureSheaf X)).inv

end DirectImage

section InverseImage

variable (f : ToposHom X Y)

/-- The canonical inverse-image comparison in the ambient square for localization along
`s : F ⟶ f⁻¹G`.  It compares localization followed by pullback along `s` with applying
the ambient inverse image and then forming the slice-product object over `F`.

The isomorphism is assembled from explicit product and pullback comparisons; it does not choose
an inverse from a deferred `IsIso` proof. -/
@[stacks 04J8 "ambient inverse-image comparison"]
noncomputable def localizedAmbientIso
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    Over.star G ⋙ (f.toTopos.localization G).inverseImage ⋙
        Over.pullback s ≅
      f.toTopos.inverseImage ⋙ Over.star F :=
  Functor.isoWhiskerRight
      (TwoSquare.overPost.rightAdjointIso
        f.toTopos.inverseImage G)
      (Over.pullback s) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft f.toTopos.inverseImage
      (Over.starPullbackIsoStar s)

/-- The source transport comparing localized inverse image with pullback of the slice-product
structure sheaf. -/
noncomputable def localizedInverseImageSourceIso
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    ((f.toTopos.localization G).inverseImage ⋙ Over.pullback s).obj
        ((Over.star G).obj (Hom.underlyingStructureSheaf Y)) ≅
      (Over.star (f.toTopos.inverseImage.obj G) ⋙ Over.pullback s).obj
        (f.toTopos.inverseImage.obj (Hom.underlyingStructureSheaf Y)) :=
  (Functor.isoWhiskerRight
      (TwoSquare.overPost.rightAdjointIso f.toTopos.inverseImage G)
      (Over.pullback s)).app (Hom.underlyingStructureSheaf Y)

/-- The inverse-image-form map on underlying structure sheaves for localization along
`s : F ⟶ f⁻¹G`. -/
@[stacks 04J8 "(structure map)"]
noncomputable def localizedUnderlyingInverseImageMap
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    ((f.toTopos.localization G).inverseImage ⋙ Over.pullback s).obj
        ((Over.star G).obj (Hom.underlyingStructureSheaf Y)) ⟶
      (Over.star F).obj (Hom.underlyingStructureSheaf X) :=
  (localizedInverseImageSourceIso f s).hom ≫
    ((Over.starPullbackIsoStar s).app
      (f.toTopos.inverseImage.obj (Hom.underlyingStructureSheaf Y))).hom ≫
    (Over.star F).map f.underlyingMap

set_option backward.isDefEq.respectTransparency false in
/-- The ambient inverse-image comparison carries the ambient structure map to the localized
underlying structure map.  This is the structure-sheaf compatibility missing from a merely
functor-level localization square. -/
@[stacks 04J8 "ambient structure compatibility"]
theorem localizedAmbientIso_structure
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (localizedAmbientIso f s).hom.app (Hom.underlyingStructureSheaf Y) ≫
        (Over.star F).map f.underlyingMap =
      localizedUnderlyingInverseImageMap f s := by
  simp [localizedAmbientIso, localizedUnderlyingInverseImageMap,
    localizedInverseImageSourceIso, Category.assoc]

/-- The base-change isomorphism associated to a commuting square is compatible with the
localized underlying structure maps. -/
@[stacks 04J8 "(base change)"]
theorem localizedUnderlyingInverseImageMap_commSq
    {G G' : Sheaf Y.siteTopology (Type w)}
    {F F' : Sheaf X.siteTopology (Type w)}
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    CommSq
      ((LeftExactAdjunction.Localization.inverseImageBaseChangeIso
          f.toTopos b a s s' h).hom.app
        ((Over.star G).obj (Hom.underlyingStructureSheaf Y)))
      (((f.toTopos.localization G').inverseImage ⋙ Over.pullback s').map
          (((Over.starPullbackIsoStar b).app (Hom.underlyingStructureSheaf Y)).hom) ≫
        localizedUnderlyingInverseImageMap f s')
      ((Over.pullback a).map (localizedUnderlyingInverseImageMap f s) ≫
        ((Over.starPullbackIsoStar a).app (Hom.underlyingStructureSheaf X)).hom)
      (𝟙 ((Over.star F').obj (Hom.underlyingStructureSheaf X))) := sorry


end InverseImage


/-! ### Ring objects in the localized topoi

The following data live in the canonical categories of internal rings in the slice topoi.
In particular, the localized structure map retains all ring operations, rather than only
its underlying morphism of set-valued sheaves.
-/

section RingObjects

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

open CategoryTheory.Sheaf.InternalRing

attribute [local instance] sheafBraidedCategory

/-- Inverse image on internal rings along the slice projection. The canonical sheaf
braiding is supplied explicitly, as in `MorphismOfTopoiIn.internalRingInverseImage`. -/
noncomputable def localizedRingRestriction
    (X : RingedSite.{uX, vX, w})
    (F : Sheaf X.siteTopology (Type w)) :
    RingObjects X.siteTopology ⥤ RingObjCat (Over F) :=
  @Functor.mapRingOfFiniteProducts
    (Sheaf X.siteTopology (Type w)) _ _ (sheafBraidedCategory X.siteTopology)
    (Over F) _ _ _ (Over.star F) inferInstance

/-- The structure ring of the slice topos at `F`, obtained by inverse image along its
localization projection. Its underlying object is `F × |𝒪_X| → F`. -/
noncomputable abbrev localizedStructureRing
    (X : RingedSite.{uX, vX, w})
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    (F : Sheaf X.siteTopology (Type w)) : RingObjCat (Over F) :=
  (localizedRingRestriction X F).obj (toInternal.obj X.structureSheaf)

/-- The internal-ring form of the structure map of an arbitrary ringed-topos morphism.
The reconstruction comparison has explicit identity maps on the underlying sheaves. -/
noncomputable def internalStructureMap (f : ToposHom X Y) :
    f.toTopos.internalRingInverseImage.obj (toInternal.obj Y.structureSheaf) ⟶
      toInternal.obj X.structureSheaf :=
  fromToIso.inv.app
      (f.toTopos.internalRingInverseImage.obj (toInternal.obj Y.structureSheaf)) ≫
    toInternal.map f.structureMap

/-- The ambient inverse-image comparison lifted to internal rings, including the canonical
comparisons between lifting a composite and composing the lifts. -/
noncomputable def localizedAmbientRingIso (f : ToposHom X Y)
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    localizedRingRestriction Y G ⋙
        Functor.mapRingOfFiniteProducts
          ((f.toTopos.localization G).inverseImage ⋙ Over.pullback s) ≅
      f.toTopos.internalRingInverseImage ⋙
        localizedRingRestriction X F :=
  (@Functor.mapRingOfFiniteProductsCompIso
      (Sheaf Y.siteTopology (Type w)) _ _ (sheafBraidedCategory Y.siteTopology)
      (Over G) _ _ _ (Over F) _ _ _ (Over.star G) inferInstance
      ((f.toTopos.localization G).inverseImage ⋙ Over.pullback s) inferInstance).symm ≪≫
    @Functor.mapRingOfFiniteProductsNatIso
      (Sheaf Y.siteTopology (Type w)) _ _ (sheafBraidedCategory Y.siteTopology)
      (Over F) _ _ _ _ _ _ _ (localizedAmbientIso f s) ≪≫
    @Functor.mapRingOfFiniteProductsCompIso
      (Sheaf Y.siteTopology (Type w)) _ _ (sheafBraidedCategory Y.siteTopology)
      (Sheaf X.siteTopology (Type w)) _ _ (sheafBraidedCategory X.siteTopology)
      (Over F) _ _ _ f.toTopos.inverseImage inferInstance (Over.star F) inferInstance

/-- The inverse-image structure map of the localized ringed-topos morphism, as a morphism
of internal rings in `Sh(X)/F`. Both its underlying map and its ring operations are canonical. -/
@[stacks 04J8 "ring structure map"]
noncomputable def localizedStructureMap (f : ToposHom X Y)
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (Functor.mapRingOfFiniteProducts
        ((f.toTopos.localization G).inverseImage ⋙ Over.pullback s)).obj
        (localizedStructureRing Y G) ⟶ localizedStructureRing X F :=
  (localizedAmbientRingIso f s).hom.app (toInternal.obj Y.structureSheaf) ≫
    (localizedRingRestriction X F).map (internalStructureMap f)


/-- The canonical ring isomorphism identifying relocalization of the structure ring with
the structure ring of the smaller slice. -/
noncomputable def localizedStructureRingPullbackIso
    (X : RingedSite.{uX, vX, w})
    [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
    {F F' : Sheaf X.siteTopology (Type w)} (a : F' ⟶ F) :
    (Functor.mapRingOfFiniteProducts (Over.pullback a)).obj
        (localizedStructureRing X F) ≅ localizedStructureRing X F' :=
  ((@Functor.mapRingOfFiniteProductsCompIso
      (Sheaf X.siteTopology (Type w)) _ _ (sheafBraidedCategory X.siteTopology)
      (Over F) _ _ _ (Over F') _ _ _ (Over.star F) inferInstance
      (Over.pullback a) inferInstance).symm ≪≫
    @Functor.mapRingOfFiniteProductsNatIso
      (Sheaf X.siteTopology (Type w)) _ _ (sheafBraidedCategory X.siteTopology)
      (Over F') _ _ _ _ _ _ _ (Over.starPullbackIsoStar a)).app
      (toInternal.obj X.structureSheaf)

/-- The canonical invertible base-change comparison on internal rings. Its two directions
are the lifts of the explicit two directions of the slice-topos comparison. -/
noncomputable def localizedBaseChangeRingIso (f : ToposHom X Y)
    {G G' : Sheaf Y.siteTopology (Type w)}
    {F F' : Sheaf X.siteTopology (Type w)}
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    Functor.mapRingOfFiniteProducts (Over.pullback b) ⋙
        Functor.mapRingOfFiniteProducts
          ((f.toTopos.localization G').inverseImage ⋙ Over.pullback s') ≅
      Functor.mapRingOfFiniteProducts
          ((f.toTopos.localization G).inverseImage ⋙ Over.pullback s) ⋙
        Functor.mapRingOfFiniteProducts (Over.pullback a) :=
  (Functor.mapRingOfFiniteProductsCompIso (Over.pullback b)
      ((f.toTopos.localization G').inverseImage ⋙ Over.pullback s')).symm ≪≫
    Functor.mapRingOfFiniteProductsNatIso
      (LeftExactAdjunction.Localization.inverseImageBaseChangeIso f.toTopos b a s s' h) ≪≫
    Functor.mapRingOfFiniteProductsCompIso
      ((f.toTopos.localization G).inverseImage ⋙ Over.pullback s) (Over.pullback a)

/-- The ambient ring comparison carries the ambient ring structure map to the localized
ring structure map. This is an equality of ring morphisms, not only of their carriers. -/
@[stacks 04J8 "ambient ring compatibility"]
theorem localizedAmbientRingIso_structure (f : ToposHom X Y)
    {G : Sheaf Y.siteTopology (Type w)}
    {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (localizedAmbientRingIso f s).hom.app (toInternal.obj Y.structureSheaf) ≫
        (localizedRingRestriction X F).map (internalStructureMap f) =
      localizedStructureMap f s := rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the internal-ring structure map recovers the canonical underlying structure map. -/
theorem internalStructureMap_hom (f : ToposHom X Y) : RingObjects.hom X.siteTopology f.internalStructureMap = f.underlyingMap := by
  change (𝟙 _) ≫ (sheafCompose X.siteTopology (forget RingCat.{w})).map f.structureMap =
    f.toTopos.ringInverseImageForgetIso.inv.app Y.structureSheaf ≫
      (sheafCompose X.siteTopology (forget RingCat.{w})).map f.structureMap
  congr 1
  simp [MorphismOfTopoiIn.ringInverseImageForgetIso,
    MorphismOfTopoiIn.internalRingInverseImageForgetIso,
    Functor.mapRingOfFiniteProductsForgetIso,
    fromInternalForgetIso, toInternalForgetIso]
  change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  simp only [Functor.map_id, Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ambient ring comparison has exactly the specified ambient inverse-image comparison as carrier. -/
theorem localizedAmbientRingIso_hom_app (f : ToposHom X Y) {G : Sheaf Y.siteTopology (Type w)} {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toTopos.inverseImage.obj G) (R : RingObjects Y.siteTopology) :
    ((f.localizedAmbientRingIso s).hom.app R).hom =
      (f.localizedAmbientIso s).hom.app (RingObjects.carrier Y.siteTopology R) := by
  simp [RingedSite.ToposHom.localizedAmbientRingIso,
    Functor.mapRingOfFiniteProductsCompIso, Functor.mapRingBraidedIso,
    Functor.mapRingCompIso, Functor.MapRing.compAppIso,
    Functor.MapRing.compHom, Functor.MapRing.compInv,
    Functor.mapRingOfFiniteProductsNatIso, Functor.mapRingNatIso,
    Functor.mapRingNatTrans, Functor.MapRing.natApp]
  change (𝟙 _ ≫ 𝟙 _) ≫ (f.localizedAmbientIso s).hom.app R.X ≫ 𝟙 _ ≫ 𝟙 _ =
    (f.localizedAmbientIso s).hom.app R.X
  simp only [Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical localized ring morphism has the previously defined underlying structure map. -/
theorem localizedStructureMap_hom (f : ToposHom X Y) {G : Sheaf Y.siteTopology (Type w)} {F : Sheaf X.siteTopology (Type w)}
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (f.localizedStructureMap s).hom = f.localizedUnderlyingInverseImageMap s := by
  change ((f.localizedAmbientRingIso s).hom.app (toInternal.obj Y.structureSheaf)).hom ≫
    (Over.star F).map (RingObjects.hom X.siteTopology f.internalStructureMap) = _
  rw [localizedAmbientRingIso_hom_app, internalStructureMap_hom]
  exact f.localizedAmbientIso_structure s

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the ring restriction comparison gives the canonical slice-product pullback comparison. -/
theorem localizedStructureRingPullbackIso_hom_hom
    (Z : RingedSite.{uX, vX, w})
    [Z.siteTopology.HasSheafCompose (forget RingCat.{w})]
    {K K' : Sheaf Z.siteTopology (Type w)} (a : K' ⟶ K) :
    (RingedSite.ToposHom.localizedStructureRingPullbackIso Z a).hom.hom =
      ((Over.starPullbackIsoStar a).app (RingedSite.Hom.underlyingStructureSheaf Z)).hom := by
  simp [RingedSite.ToposHom.localizedStructureRingPullbackIso,
    Functor.mapRingOfFiniteProductsCompIso, Functor.mapRingBraidedIso,
    Functor.mapRingCompIso, Functor.MapRing.compAppIso,
    Functor.MapRing.compHom, Functor.MapRing.compInv,
    Functor.mapRingOfFiniteProductsNatIso, Functor.mapRingNatIso,
    Functor.mapRingNatTrans, Functor.MapRing.natApp]
  change (𝟙 _ ≫ 𝟙 _) ≫
    ((Over.starPullbackIsoStar a).app (RingedSite.Hom.underlyingStructureSheaf Z)).hom =
    ((Over.starPullbackIsoStar a).app (RingedSite.Hom.underlyingStructureSheaf Z)).hom
  simp only [Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ring base-change comparison has exactly the specified slice-topos comparison as carrier. -/
theorem localizedBaseChangeRingIso_hom_app (f : ToposHom X Y)
    {G G' : Sheaf Y.siteTopology (Type w)} {F F' : Sheaf X.siteTopology (Type w)}
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G) (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s)
    (R : RingObjCat (Over G)) :
    ((f.localizedBaseChangeRingIso b a s s' h).hom.app R).hom =
      (LeftExactAdjunction.Localization.inverseImageBaseChangeIso f.toTopos b a s s' h).hom.app R.X := by
  simp [RingedSite.ToposHom.localizedBaseChangeRingIso,
    Functor.mapRingOfFiniteProductsCompIso, Functor.mapRingBraidedIso,
    Functor.mapRingCompIso, Functor.MapRing.compAppIso,
    Functor.MapRing.compHom, Functor.MapRing.compInv,
    Functor.mapRingOfFiniteProductsNatIso, Functor.mapRingNatIso,
    Functor.mapRingNatTrans, Functor.MapRing.natApp]
  change (𝟙 _ ≫ 𝟙 _) ≫
    (LeftExactAdjunction.Localization.inverseImageBaseChangeIso f.toTopos b a s s' h).hom.app R.X ≫
    𝟙 _ ≫ 𝟙 _ =
    (LeftExactAdjunction.Localization.inverseImageBaseChangeIso f.toTopos b a s s' h).hom.app R.X
  simp only [Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The invertible base-change comparison is compatible with the actual localized ring morphisms. -/
@[stacks 04J8 "base-change ring compatibility"]
theorem localizedStructureMap_commSq (f : ToposHom X Y)
    {G G' : Sheaf Y.siteTopology (Type w)} {F F' : Sheaf X.siteTopology (Type w)}
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G) (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    CommSq
      ((f.localizedBaseChangeRingIso b a s s' h).hom.app
        (RingedSite.ToposHom.localizedStructureRing Y G))
      ((Functor.mapRingOfFiniteProducts
          ((f.toTopos.localization G').inverseImage ⋙ Over.pullback s')).map
            (RingedSite.ToposHom.localizedStructureRingPullbackIso Y b).hom ≫
        f.localizedStructureMap s')
      ((Functor.mapRingOfFiniteProducts (Over.pullback a)).map (f.localizedStructureMap s) ≫
        (RingedSite.ToposHom.localizedStructureRingPullbackIso X a).hom)
      (𝟙 (RingedSite.ToposHom.localizedStructureRing X F')) := by
  constructor
  apply RingObjCat.hom_ext
  change ((f.localizedBaseChangeRingIso b a s s' h).hom.app
      (RingedSite.ToposHom.localizedStructureRing Y G)).hom ≫
      ((Over.pullback a).map (f.localizedStructureMap s).hom ≫
        (RingedSite.ToposHom.localizedStructureRingPullbackIso X a).hom.hom) =
    (((f.toTopos.localization G').inverseImage ⋙ Over.pullback s').map
        (RingedSite.ToposHom.localizedStructureRingPullbackIso Y b).hom.hom ≫
      (f.localizedStructureMap s').hom) ≫ 𝟙 _
  rw [localizedBaseChangeRingIso_hom_app, localizedStructureMap_hom, localizedStructureMap_hom, localizedStructureRingPullbackIso_hom_hom, localizedStructureRingPullbackIso_hom_hom]
  exact (f.localizedUnderlyingInverseImageMap_commSq b a s s' h).w

end RingObjects

end RingedSite.ToposHom

namespace RingedSite.Localization.AtSheaf

open CategoryTheory.Sheaf.InternalRing

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
attribute [local instance] sheafBraidedCategory
attribute [local instance] LeftExactAdjunction.inverseImagePreservesFiniteLimits

/-! The category-of-elements equivalence uses the same universe for the homs of the
presenting category and the set-valued sheaves. The object universe remains independent.
In a smaller coefficient universe, relocalization below retains the actual Kan-existence
hypothesis; no local cartesian closedness instance is postulated. -/

variable (Z : RingedSite.{uZ, w, w})
variable [Z.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable (F : Sheaf Z.siteTopology (Type w))
variable [(localizationTopology F).HasSheafCompose (forget RingCat.{w})]

/-- Internal rings transported from the category-of-elements presentation to the slice. -/
noncomputable abbrev presentationRingFunctor :
    RingObjects (localizationTopology F) ⥤ RingObjCat (Over F) :=
  @Functor.mapRingOfFiniteProducts
    (Sheaf (localizationTopology F) (Type w)) _ _
    (sheafBraidedCategory (localizationTopology F)) (Over F) _ _ _
    (sheafCategoryOfElementsEquivOver F).functor inferInstance

/-- Internal rings transported back from the slice to the category of elements. -/
noncomputable abbrev presentationRingInverse :
    RingObjCat (Over F) ⥤ RingObjects (localizationTopology F) :=
  @Functor.mapRingOfFiniteProducts
    (Over F) _ _ _ (Sheaf (localizationTopology F) (Type w)) _ _
    (sheafBraidedCategory (localizationTopology F))
    (sheafCategoryOfElementsEquivOver F).inverse inferInstance

/-- The explicit section-pairing comparison on underlying structure objects. -/
noncomputable def presentationStructureIso :
    (sheafCategoryOfElementsEquivOver F).functor.obj
        (Hom.underlyingStructureSheaf (site Z.structureSheaf F)) ≅
      (ToposHom.localizedStructureRing Z F).X :=
  (sheafCategoryOfElementsInverseImageIsoStar F).app (Hom.underlyingStructureSheaf Z)

omit [Z.siteTopology.HasSheafCompose (forget RingCat.{w})]
    [(localizationTopology F).HasSheafCompose (forget RingCat.{w})] in
/-- The category-of-elements restriction preserves finite limits, as is also visible
from its comparison with the slice projection. -/
theorem presentationRestriction_preservesFiniteLimits :
    PreservesFiniteLimits
      ((localizationProjection F).sheafPushforwardContinuous (Type w)
        (localizationTopology F) Z.siteTopology) := by
  letI := preservesFiniteLimits_of_natIso (sheafCategoryOfElementsInverseImageIsoStar F).symm
  exact preservesFiniteLimits_of_reflects_of_preserves
    ((localizationProjection F).sheafPushforwardContinuous (Type w)
      (localizationTopology F) Z.siteTopology)
    (sheafCategoryOfElementsEquivOver F).functor

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a ring sheaf agrees with restriction of its internal ring. The
comparison is the identity on the underlying restricted sheaf. -/
noncomputable def presentationRestrictionRingIso :
    (@Functor.mapRingOfFiniteProducts
      (Sheaf Z.siteTopology (Type w)) _ _ (sheafBraidedCategory Z.siteTopology)
      (Sheaf (localizationTopology F) (Type w)) _ _
      (sheafBraidedCategory (localizationTopology F))
      ((localizationProjection F).sheafPushforwardContinuous (Type w)
        (localizationTopology F) Z.siteTopology)
      (by letI := presentationRestriction_preservesFiniteLimits Z F; infer_instance)).obj
        (toInternal.obj Z.structureSheaf) ≅
      toInternal.obj (site Z.structureSheaf F).structureSheaf := by
  letI : BraidedCategory (Sheaf Z.siteTopology (Type w)) :=
    sheafBraidedCategory Z.siteTopology
  letI : BraidedCategory (Sheaf (localizationTopology F) (Type w)) :=
    sheafBraidedCategory (localizationTopology F)
  letI := presentationRestriction_preservesFiniteLimits Z F
  let L := (localizationProjection F).sheafPushforwardContinuous (Type w)
    (localizationTopology F) Z.siteTopology
  letI : L.Braided := Functor.Braided.ofChosenFiniteProducts L
  have hε : Functor.LaxMonoidal.ε L = 𝟙 _ :=
    CartesianMonoidalCategory.toUnit_unique _ _
  have hμ (A B : Sheaf Z.siteTopology (Type w)) :
      Functor.LaxMonoidal.μ L A B = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext (X := L.obj A) (Y := L.obj B)
    · exact (Functor.Monoidal.μ_fst L A B).trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd L A B).trans (Category.id_comp _).symm
  refine
    { hom := @RingObjCat.Hom.mk (Sheaf (localizationTopology F) (Type w)) _ _
        (sheafBraidedCategory (localizationTopology F)) _ _ (𝟙 _) ?_
      inv := @RingObjCat.Hom.mk (Sheaf (localizationTopology F) (Type w)) _ _
        (sheafBraidedCategory (localizationTopology F)) _ _ (𝟙 _) ?_
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  all_goals
    first
    | apply RingObjCat.hom_ext
      exact Category.id_comp _
    | refine { zero_hom := ?_, add_hom := ?_, one_hom := ?_, mul_hom := ?_ }
      all_goals
        first
        | change (Functor.LaxMonoidal.ε L ≫ L.map (zero Z.structureSheaf)) ≫ 𝟙 _ = _
        | change (Functor.LaxMonoidal.μ L _ _ ≫ L.map (add Z.structureSheaf)) ≫ 𝟙 _ = _
        | change (Functor.LaxMonoidal.ε L ≫ L.map (one Z.structureSheaf)) ≫ 𝟙 _ = _
        | change (Functor.LaxMonoidal.μ L _ _ ≫ L.map (mul Z.structureSheaf)) ≫ 𝟙 _ = _
        | change zero (site Z.structureSheaf F).structureSheaf ≫ 𝟙 _ =
            Functor.LaxMonoidal.ε L ≫ L.map (zero Z.structureSheaf)
        | change add (site Z.structureSheaf F).structureSheaf ≫ 𝟙 _ =
            MonoidalCategoryStruct.tensorHom (𝟙 _) (𝟙 _) ≫
              (Functor.LaxMonoidal.μ L _ _ ≫ L.map (add Z.structureSheaf))
        | change one (site Z.structureSheaf F).structureSheaf ≫ 𝟙 _ =
            Functor.LaxMonoidal.ε L ≫ L.map (one Z.structureSheaf)
        | change mul (site Z.structureSheaf F).structureSheaf ≫ 𝟙 _ =
            MonoidalCategoryStruct.tensorHom (𝟙 _) (𝟙 _) ≫
              (Functor.LaxMonoidal.μ L _ _ ≫ L.map (mul Z.structureSheaf))
        simp only [hε, hμ, Category.id_comp, Category.comp_id,
          MonoidalCategory.id_tensorHom_id] <;> rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both directions of the canonical section-pairing preserve the structure-ring operations. -/
theorem presentationStructureIso_isRingHom :
    let R := (presentationRingFunctor Z F).obj
      (toInternal.obj (site Z.structureSheaf F).structureSheaf)
    let S := ToposHom.localizedStructureRing Z F
    @IsRingHom (Over F) _ _ R.X S.X
        R.ringObj.toAddGrpObj.toAddMonObj S.ringObj.toAddGrpObj.toAddMonObj
        R.ringObj.toMonObj S.ringObj.toMonObj (presentationStructureIso Z F).hom ∧
      @IsRingHom (Over F) _ _ S.X R.X
        S.ringObj.toAddGrpObj.toAddMonObj R.ringObj.toAddGrpObj.toAddMonObj
        S.ringObj.toMonObj R.ringObj.toMonObj (presentationStructureIso Z F).inv := by
  letI : BraidedCategory (Sheaf Z.siteTopology (Type w)) :=
    sheafBraidedCategory Z.siteTopology
  letI : BraidedCategory (Sheaf (localizationTopology F) (Type w)) :=
    sheafBraidedCategory (localizationTopology F)
  letI := presentationRestriction_preservesFiniteLimits Z F
  let L := (localizationProjection F).sheafPushforwardContinuous (Type w)
    (localizationTopology F) Z.siteTopology
  let E := (sheafCategoryOfElementsEquivOver F).functor
  let e := (presentationRingFunctor Z F).mapIso (presentationRestrictionRingIso Z F).symm ≪≫
    (Functor.mapRingOfFiniteProductsCompIso L E).symm.app
      (toInternal.obj Z.structureSheaf) ≪≫
    (Functor.mapRingOfFiniteProductsNatIso
      (sheafCategoryOfElementsInverseImageIsoStar F)).app (toInternal.obj Z.structureSheaf)
  have hh : e.hom.hom = (presentationStructureIso Z F).hom := by
    simp [e, presentationStructureIso, Functor.mapRingOfFiniteProductsCompIso,
      Functor.mapRingBraidedIso, Functor.mapRingCompIso, Functor.MapRing.compAppIso,
      Functor.MapRing.compHom, Functor.MapRing.compInv,
      Functor.mapRingOfFiniteProductsNatIso, Functor.mapRingNatIso,
      Functor.mapRingNatTrans, Functor.MapRing.natApp, presentationRestrictionRingIso]
    change E.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫
        (sheafCategoryOfElementsInverseImageIsoStar F).hom.app (Hom.underlyingStructureSheaf Z) =
      (sheafCategoryOfElementsInverseImageIsoStar F).hom.app (Hom.underlyingStructureSheaf Z)
    simp only [Category.id_comp]
    exact (congrArg
      (fun k => k ≫ (sheafCategoryOfElementsInverseImageIsoStar F).hom.app
        (Hom.underlyingStructureSheaf Z))
      (E.map_id (L.obj (Hom.underlyingStructureSheaf Z)))).trans (Category.id_comp _)
  have hi : e.inv.hom = (presentationStructureIso Z F).inv := by
    apply (cancel_mono (presentationStructureIso Z F).hom).1
    rw [Iso.inv_hom_id]
    rw [← hh]
    exact congrArg RingObjCat.Hom.hom e.inv_hom_id
  constructor
  · rw [← hh]
    exact e.hom.isRingHom
  · rw [← hi]
    exact e.inv.isRingHom

/-- The structure ring in the category-of-elements presentation is the slice structure ring.
The maps are the existing section-pairing and its explicit inverse. -/
noncomputable def presentationStructureRingIso :
    (presentationRingFunctor Z F).obj
        (toInternal.obj (site Z.structureSheaf F).structureSheaf) ≅
      ToposHom.localizedStructureRing Z F where
  hom := @RingObjCat.Hom.mk (Over F) _ _ _ _ _
    (presentationStructureIso Z F).hom (presentationStructureIso_isRingHom Z F).1
  inv := @RingObjCat.Hom.mk (Over F) _ _ _ _ _
    (presentationStructureIso Z F).inv (presentationStructureIso_isRingHom Z F).2
  hom_inv_id := by
    apply RingObjCat.hom_ext
    exact (presentationStructureIso Z F).hom_inv_id
  inv_hom_id := by
    apply RingObjCat.hom_ext
    exact (presentationStructureIso Z F).inv_hom_id

/-- The unit comparison for internal-ring transport, lifted from the specified equivalence. -/
noncomputable def presentationRingUnitIso :
    presentationRingFunctor Z F ⋙ presentationRingInverse Z F ≅
      𝟭 (RingObjects (localizationTopology F)) := by
  letI : BraidedCategory (Sheaf (localizationTopology F) (Type w)) :=
    sheafBraidedCategory (localizationTopology F)
  exact (@Functor.mapRingOfFiniteProductsCompIso
      (Sheaf (localizationTopology F) (Type w)) _ _
      (sheafBraidedCategory (localizationTopology F)) (Over F) _ _ _
      (Sheaf (localizationTopology F) (Type w)) _ _
      (sheafBraidedCategory (localizationTopology F))
      (sheafCategoryOfElementsEquivOver F).functor inferInstance
      (sheafCategoryOfElementsEquivOver F).inverse inferInstance).symm ≪≫
    @Functor.mapRingOfFiniteProductsNatIso
      (Sheaf (localizationTopology F) (Type w)) _ _
      (sheafBraidedCategory (localizationTopology F))
      (Sheaf (localizationTopology F) (Type w)) _ _
      (sheafBraidedCategory (localizationTopology F)) _ _ _ _
      (sheafCategoryOfElementsEquivOver F).unitIso.symm ≪≫
    @Functor.mapRingOfFiniteProductsIdIso
      (Sheaf (localizationTopology F) (Type w)) _ _
      (sheafBraidedCategory (localizationTopology F))

end RingedSite.Localization.AtSheaf

namespace RingedSite.ToposHom

open CategoryTheory.Sheaf.InternalRing
open RingedSite.Localization.AtSheaf
open CategoryTheory.Sheaf.Localization

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
attribute [local instance] sheafBraidedCategory
attribute [local instance] LeftExactAdjunction.inverseImagePreservesFiniteLimits

variable {X : RingedSite.{uX, w, w}} {Y : RingedSite.{uY, w, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable {F : Sheaf X.siteTopology (Type w)} {G : Sheaf Y.siteTopology (Type w)}
variable [(localizationTopology F).HasSheafCompose (forget RingCat.{w})]
variable [(localizationTopology G).HasSheafCompose (forget RingCat.{w})]

/-- Transport a specified slice geometric morphism through the canonical presentations. -/
noncomputable def slicePresentationTopos (l : LeftExactAdjunction (Over F) (Over G)) :
    MorphismOfTopoiIn (localizationTopology G) (localizationTopology F) where
  inverseImageFunctor :=
    ⟨(sheafCategoryOfElementsEquivOver G).functor ⋙
      l.inverseImage ⋙ (sheafCategoryOfElementsEquivOver F).inverse,
      by
        letI : PreservesFiniteLimits l.inverseImage := l.inverseImagePreservesFiniteLimits
        letI : PreservesFiniteLimits
            (l.inverseImage ⋙ (sheafCategoryOfElementsEquivOver F).inverse) :=
          comp_preservesFiniteLimits _ _
        exact comp_preservesFiniteLimits _ _⟩
  pushforward := (sheafCategoryOfElementsEquivOver F).functor ⋙
    l.pushforward ⋙ (sheafCategoryOfElementsEquivOver G).inverse
  adjunction :=
    ((sheafCategoryOfElementsEquivOver G).toAdjunction.comp
      l.adjunction).comp (sheafCategoryOfElementsEquivOver F).symm.toAdjunction

/-- Inverse image of the transported morphism is the specified slice inverse image. -/
noncomputable def slicePresentationInverseImageIso
    (l : LeftExactAdjunction (Over F) (Over G)) :
    (slicePresentationTopos l).inverseImage ⋙
        (sheafCategoryOfElementsEquivOver F).functor ≅
      (sheafCategoryOfElementsEquivOver G).functor ⋙ l.inverseImage :=
  Functor.associator (sheafCategoryOfElementsEquivOver G).functor
      (l.inverseImage ⋙ (sheafCategoryOfElementsEquivOver F).inverse)
      (sheafCategoryOfElementsEquivOver F).functor ≪≫
    Functor.isoWhiskerLeft (sheafCategoryOfElementsEquivOver G).functor
      (Functor.associator l.inverseImage
          (sheafCategoryOfElementsEquivOver F).inverse
          (sheafCategoryOfElementsEquivOver F).functor ≪≫
        Functor.isoWhiskerLeft l.inverseImage
          (sheafCategoryOfElementsEquivOver F).counitIso ≪≫
        Functor.rightUnitor l.inverseImage)

/-- Transport a specified slice structure-ring map. Every comparison is canonical. -/
noncomputable def slicePresentationStructureMap
    (l : LeftExactAdjunction (Over F) (Over G))
    (m : (Functor.mapRingOfFiniteProducts l.inverseImage).obj
      (localizedStructureRing Y G) ⟶ localizedStructureRing X F) :
    (slicePresentationTopos l).internalRingInverseImage.obj
        (toInternal.obj (site Y.structureSheaf G).structureSheaf) ⟶
      toInternal.obj (site X.structureSheaf F).structureSheaf := by
  letI : BraidedCategory (Sheaf (localizationTopology F) (Type w)) :=
    sheafBraidedCategory (localizationTopology F)
  letI : BraidedCategory (Sheaf (localizationTopology G) (Type w)) :=
    sheafBraidedCategory (localizationTopology G)
  exact (@Functor.mapRingOfFiniteProductsCompIso
      (Sheaf (localizationTopology G) (Type w)) _ _
      (sheafBraidedCategory (localizationTopology G)) (Over G) _ _ _
      (Sheaf (localizationTopology F) (Type w)) _ _
      (sheafBraidedCategory (localizationTopology F))
      (sheafCategoryOfElementsEquivOver G).functor inferInstance
      (l.inverseImage ⋙ (sheafCategoryOfElementsEquivOver F).inverse)
      inferInstance).hom.app _ ≫
    (@Functor.mapRingOfFiniteProducts (Over G) _ _ _
      (Sheaf (localizationTopology F) (Type w)) _ _
      (sheafBraidedCategory (localizationTopology F))
      (l.inverseImage ⋙ (sheafCategoryOfElementsEquivOver F).inverse)
      inferInstance).map (presentationStructureRingIso Y G).hom ≫
    (@Functor.mapRingOfFiniteProductsCompIso
      (Over G) _ _ _ (Over F) _ _ _
      (Sheaf (localizationTopology F) (Type w)) _ _
      (sheafBraidedCategory (localizationTopology F)) l.inverseImage inferInstance
      (sheafCategoryOfElementsEquivOver F).inverse inferInstance).hom.app _ ≫
    (presentationRingInverse X F).map m ≫
    (presentationRingInverse X F).map (presentationStructureRingIso X F).inv ≫
    (presentationRingUnitIso X F).hom.app _

/-- Assemble a slice geometric morphism and its ring map into the actual site-presented
ringed-topos morphism, using the canonical ring-valued inverse image. -/
noncomputable def slicePresentationHom
    (l : LeftExactAdjunction (Over F) (Over G))
    (m : (Functor.mapRingOfFiniteProducts l.inverseImage).obj
      (localizedStructureRing Y G) ⟶ localizedStructureRing X F) :
    ToposHom (site X.structureSheaf F) (site Y.structureSheaf G) where
  toTopos := slicePresentationTopos l
  structureMap := fromInternal.map (slicePresentationStructureMap l m) ≫
    toFromIso.hom.app (site X.structureSheaf F).structureSheaf

/-- Reconstructing the ring-valued map and returning to internal rings recovers exactly
its transported internal-ring map. -/
theorem slicePresentationHom_internalStructureMap
    (l : LeftExactAdjunction (Over F) (Over G))
    (m : (Functor.mapRingOfFiniteProducts l.inverseImage).obj
      (localizedStructureRing Y G) ⟶ localizedStructureRing X F) :
    (slicePresentationHom l m).internalStructureMap =
      slicePresentationStructureMap l m := by
  apply @RingObjCat.hom_ext (Sheaf (localizationTopology F) (Type w)) _ _
    (sheafBraidedCategory (localizationTopology F))
  ext U x
  rfl

/-- Localization at an arbitrary parameter `s : F ⟶ f⁻¹G`, as an actual ringed-topos
morphism between the category-of-elements sites. In an independent small coefficient
universe the right Kan extension required by relocalization remains explicit. -/
@[stacks 04J8 "ringed-topos morphism"]
noncomputable def relocalizedTopos (f : ToposHom X Y)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    [∀ P : F.obj.Elementsᵒᵖᵒᵖ ⥤ Type w,
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    ToposHom (site X.structureSheaf F) (site Y.structureSheaf G) :=
  slicePresentationHom
    ((f.toTopos.localization G).comp (CategoryTheory.Sheaf.Localization.relocalizationAtSheaf s))
    (f.localizedStructureMap s)

/-- Remove the redundant pullback along the identity in the slice structure map. -/
noncomputable def localizedSliceStructureMap (f : ToposHom X Y)
    (G : Sheaf Y.siteTopology (Type w)) :
    (Functor.mapRingOfFiniteProducts (f.toTopos.localization G).inverseImage).obj
        (localizedStructureRing Y G) ⟶
      localizedStructureRing X (f.toTopos.inverseImage.obj G) :=
  (Functor.mapRingOfFiniteProductsNatIso
      (Functor.isoWhiskerLeft (f.toTopos.localization G).inverseImage
        Over.pullbackId ≪≫ Functor.rightUnitor _)).inv.app
          (localizedStructureRing Y G) ≫
    f.localizedStructureMap (𝟙 (f.toTopos.inverseImage.obj G))

/-- The `F = f⁻¹G` case is also an actual ringed-topos morphism. Its slice inverse image
is `Over.post f⁻¹`, so it needs no relocalization Kan-existence hypothesis. -/
@[stacks 04IF "ringed-topos morphism"]
noncomputable def localizedTopos (f : ToposHom X Y)
    (G : Sheaf Y.siteTopology (Type w))
    [(localizationTopology G).HasSheafCompose (forget RingCat.{w})]
    [(localizationTopology (f.toTopos.inverseImage.obj G)).HasSheafCompose
      (forget RingCat.{w})] :
    ToposHom (site X.structureSheaf (f.toTopos.inverseImage.obj G))
      (site Y.structureSheaf G) :=
  slicePresentationHom (f.toTopos.localization G) (f.localizedSliceStructureMap G)

/-- Computation of the actual ring-valued structure map in the inverse-image special case. -/
theorem localizedTopos_structureMap (f : ToposHom X Y)
    (G : Sheaf Y.siteTopology (Type w))
    [(localizationTopology G).HasSheafCompose (forget RingCat.{w})]
    [(localizationTopology (f.toTopos.inverseImage.obj G)).HasSheafCompose
      (forget RingCat.{w})] :
    (f.localizedTopos G).structureMap =
      fromInternal.map (slicePresentationStructureMap (f.toTopos.localization G)
        (f.localizedSliceStructureMap G)) ≫
      toFromIso.hom.app
        (site X.structureSheaf (f.toTopos.inverseImage.obj G)).structureSheaf := rfl

/-- The localized structure map is precisely the transported slice ring map. -/
theorem relocalizedTopos_structureMap (f : ToposHom X Y)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    [∀ P : F.obj.Elementsᵒᵖᵒᵖ ⥤ Type w,
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    (f.relocalizedTopos s).structureMap =
      fromInternal.map (slicePresentationStructureMap
        ((f.toTopos.localization G).comp (CategoryTheory.Sheaf.Localization.relocalizationAtSheaf s))
        (f.localizedStructureMap s)) ≫
      toFromIso.hom.app (site X.structureSheaf F).structureSheaf := rfl

/-- Computation of the underlying geometric morphism for arbitrary `s`. -/
theorem relocalizedTopos_toTopos (f : ToposHom X Y)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    [∀ P : F.obj.Elementsᵒᵖᵒᵖ ⥤ Type w,
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    (f.relocalizedTopos s).toTopos =
      slicePresentationTopos
        ((f.toTopos.localization G).comp (CategoryTheory.Sheaf.Localization.relocalizationAtSheaf s)) := rfl

/-- Under the canonical presentations, arbitrary localized inverse image is localized
ambient inverse image followed by pullback along the specified parameter. -/
noncomputable def relocalizedTopos_inverseImageIso (f : ToposHom X Y)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    [∀ P : F.obj.Elementsᵒᵖᵒᵖ ⥤ Type w,
      (relocalizationFunctor s).op.HasPointwiseRightKanExtension P] :
    (f.relocalizedTopos s).toTopos.inverseImage ⋙
        (sheafCategoryOfElementsEquivOver F).functor ≅
      (sheafCategoryOfElementsEquivOver G).functor ⋙
        (f.toTopos.localization G).inverseImage ⋙ Over.pullback s :=
  slicePresentationInverseImageIso
    ((f.toTopos.localization G).comp (CategoryTheory.Sheaf.Localization.relocalizationAtSheaf s))

/-- Computation of the underlying geometric morphism in the inverse-image special case. -/
theorem localizedTopos_toTopos (f : ToposHom X Y)
    (G : Sheaf Y.siteTopology (Type w))
    [(localizationTopology G).HasSheafCompose (forget RingCat.{w})]
    [(localizationTopology (f.toTopos.inverseImage.obj G)).HasSheafCompose
      (forget RingCat.{w})] :
    (f.localizedTopos G).toTopos = slicePresentationTopos (f.toTopos.localization G) := rfl

/-- Under the canonical presentations, inverse image in the special case is exactly
postcomposition by the ambient inverse image. -/
noncomputable def localizedTopos_inverseImageIso (f : ToposHom X Y)
    (G : Sheaf Y.siteTopology (Type w))
    [(localizationTopology G).HasSheafCompose (forget RingCat.{w})]
    [(localizationTopology (f.toTopos.inverseImage.obj G)).HasSheafCompose
      (forget RingCat.{w})] :
    (f.localizedTopos G).toTopos.inverseImage ⋙
        (sheafCategoryOfElementsEquivOver (f.toTopos.inverseImage.obj G)).functor ≅
      (sheafCategoryOfElementsEquivOver G).functor ⋙
        (f.toTopos.localization G).inverseImage :=
  slicePresentationInverseImageIso (f.toTopos.localization G)

end RingedSite.ToposHom

namespace RingedSite.Localization.AtSheaf

open CategoryTheory.Sheaf.Localization

universe u

variable {Z : RingedSite.{u, u, u}}
variable [Z.siteTopology.HasSheafCompose (forget RingCat.{u})]

/-- The specified ambient localization edge has slice-product inverse image under the
category-of-elements equivalence. -/
noncomputable def toAmbient_inverseImageIso (F : Sheaf Z.siteTopology (Type u)) :
    (toAmbient Z.structureSheaf F).toTopos.inverseImage ⋙
        (sheafCategoryOfElementsEquivOver F).functor ≅ Over.star F :=
  localizationAtSheafSmallSite_siteInverseImageIso F

/-- The specified ringed relocalization edge has pullback along its parameter as inverse
image under the category-of-elements equivalences. -/
noncomputable def relocalization_inverseImageIso
    {F F' : Sheaf Z.siteTopology (Type u)} (a : F' ⟶ F) :
    (relocalization Z.structureSheaf a).toTopos.inverseImage ⋙
        (sheafCategoryOfElementsEquivOver F').functor ≅
      (sheafCategoryOfElementsEquivOver F).functor ⋙ Over.pullback a :=
  relocalizationMorphismOfTopoiInSmallSite_inverseImageIsoPullback a

end RingedSite.Localization.AtSheaf

namespace RingedSite.ToposHom

open RingedSite.Localization.AtSheaf

universe u

variable {X Y : RingedSite.{u, u, u}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{u})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{u})]
variable (f : ToposHom X Y)
variable {G G' : Sheaf Y.siteTopology (Type u)}
variable {F F' : Sheaf X.siteTopology (Type u)}

/-- The two ambient paths, after passage to the slice, are compared by exactly
`localizedAmbientIso`.  Both directions use the specified localization edges. -/
noncomputable def relocalizedAmbientSliceIso
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (comp (f.relocalizedTopos s) (toAmbient Y.structureSheaf G)).toTopos.inverseImage ⋙
        (sheafCategoryOfElementsEquivOver F).functor ≅
      (comp (toAmbient X.structureSheaf F) f).toTopos.inverseImage ⋙
        (sheafCategoryOfElementsEquivOver F).functor :=
  Functor.isoWhiskerLeft (toAmbient Y.structureSheaf G).toTopos.inverseImage
      (f.relocalizedTopos_inverseImageIso s) ≪≫
    Functor.isoWhiskerRight (toAmbient_inverseImageIso (Z := Y) G)
      ((f.toTopos.localization G).inverseImage ⋙ Over.pullback s) ≪≫
    f.localizedAmbientIso s ≪≫
    Functor.isoWhiskerLeft f.toTopos.inverseImage (toAmbient_inverseImageIso (Z := X) F).symm

/-- The canonical inverse-image comparison between the actual ambient composites.  Cancellation
uses the specified equivalence, rather than selecting an isomorphism from an existence claim. -/
noncomputable def relocalizedAmbientInverseImageIso
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (comp (f.relocalizedTopos s) (toAmbient Y.structureSheaf G)).toTopos.inverseImage ≅
      (comp (toAmbient X.structureSheaf F) f).toTopos.inverseImage :=
  Iso.isoCompInverse (H := sheafCategoryOfElementsEquivOver F)
      (f.relocalizedAmbientSliceIso s) ≪≫
    Iso.compInverseIso (H := sheafCategoryOfElementsEquivOver F) (Iso.refl _)

/-- Both direct-image directions of the ambient comparison are mates of the specified
inverse-image directions.  `conjugateIsoEquiv` supplies and proves both inverse laws. -/
noncomputable def relocalizedAmbientPushforwardIso
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (comp (toAmbient X.structureSheaf F) f).toTopos.pushforward ≅
      (comp (f.relocalizedTopos s) (toAmbient Y.structureSheaf G)).toTopos.pushforward :=
  conjugateIsoEquiv (comp (toAmbient X.structureSheaf F) f).toTopos.adjunction
    (comp (f.relocalizedTopos s) (toAmbient Y.structureSheaf G)).toTopos.adjunction
    (f.relocalizedAmbientInverseImageIso s)

/-- The two relocalization paths, after passage to the slice, are compared by exactly the
base-change isomorphism belonging to `s' ≫ f⁻¹b = a ≫ s`. -/
noncomputable def relocalizedBaseChangeSliceIso
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    (comp (f.relocalizedTopos s') (relocalization Y.structureSheaf b)).toTopos.inverseImage ⋙
        (sheafCategoryOfElementsEquivOver F').functor ≅
      (comp (relocalization X.structureSheaf a) (f.relocalizedTopos s)).toTopos.inverseImage ⋙
        (sheafCategoryOfElementsEquivOver F').functor :=
  Functor.isoWhiskerLeft (relocalization Y.structureSheaf b).toTopos.inverseImage
      (f.relocalizedTopos_inverseImageIso s') ≪≫
    Functor.isoWhiskerRight (relocalization_inverseImageIso (Z := Y) b)
      ((f.toTopos.localization G').inverseImage ⋙ Over.pullback s') ≪≫
    Functor.isoWhiskerLeft (sheafCategoryOfElementsEquivOver G).functor
      (LeftExactAdjunction.Localization.inverseImageBaseChangeIso f.toTopos b a s s' h) ≪≫
    Functor.isoWhiskerRight (f.relocalizedTopos_inverseImageIso s).symm (Over.pullback a) ≪≫
    Functor.isoWhiskerLeft (f.relocalizedTopos s).toTopos.inverseImage
      (relocalization_inverseImageIso (Z := X) a).symm

/-- The canonical inverse-image comparison between the actual relocalization composites. -/
noncomputable def relocalizedBaseChangeInverseImageIso
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    (comp (f.relocalizedTopos s') (relocalization Y.structureSheaf b)).toTopos.inverseImage ≅
      (comp (relocalization X.structureSheaf a) (f.relocalizedTopos s)).toTopos.inverseImage :=
  Iso.isoCompInverse (H := sheafCategoryOfElementsEquivOver F')
      (f.relocalizedBaseChangeSliceIso b a s s' h) ≪≫
    Iso.compInverseIso (H := sheafCategoryOfElementsEquivOver F') (Iso.refl _)

/-- The specified direct-image comparison for the relocalization square, with its canonical
inverse.  It is the mate of `relocalizedBaseChangeInverseImageIso`. -/
noncomputable def relocalizedBaseChangePushforwardIso
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    (comp (relocalization X.structureSheaf a) (f.relocalizedTopos s)).toTopos.pushforward ≅
      (comp (f.relocalizedTopos s') (relocalization Y.structureSheaf b)).toTopos.pushforward :=
  conjugateIsoEquiv
    (comp (relocalization X.structureSheaf a) (f.relocalizedTopos s)).toTopos.adjunction
    (comp (f.relocalizedTopos s') (relocalization Y.structureSheaf b)).toTopos.adjunction
    (f.relocalizedBaseChangeInverseImageIso b a s s' h)

end RingedSite.ToposHom

namespace RingedSite.ToposHom

open RingedSite.Localization.AtSheaf

universe u

variable {X Y : RingedSite.{u, u, u}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{u})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{u})]
variable (f : ToposHom X Y)
variable {G G' : Sheaf Y.siteTopology (Type u)}
variable {F F' : Sheaf X.siteTopology (Type u)}

/-- The canonical ambient comparison commutes with the actual ring-valued structure maps.
This is the direct-image transport of `localizedAmbientRingIso_structure`. -/
theorem relocalizedAmbientPushforwardIso_comm
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (comp (toAmbient X.structureSheaf F) f).directStructureMap ≫
        (MorphismOfTopoiIn.ringDirectImageNatTrans
          (f.relocalizedAmbientPushforwardIso s).hom).app (site X.structureSheaf F).structureSheaf =
      (comp (f.relocalizedTopos s) (toAmbient Y.structureSheaf G)).directStructureMap := sorry

/-- The ambient square as an invertible, structure-ring-compatible `2`-cell between its
specified paths.  The underlying isomorphism is the mate of the canonical slice comparison. -/
@[stacks 04J8 "ambient ringed two-isomorphism"]
noncomputable def relocalizedAmbientTwoIso
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    TwoIso (comp (toAmbient X.structureSheaf F) f)
      (comp (f.relocalizedTopos s) (toAmbient Y.structureSheaf G)) where
  homIso := f.relocalizedAmbientPushforwardIso s
  comm := f.relocalizedAmbientPushforwardIso_comm s

/-- The ambient ringed-topos square of 04J8, with the two canonical localization projections,
the given ambient morphism, and localization at the specified parameter as its four edges. -/
@[stacks 04J8 "ambient ringed square"]
noncomputable def relocalizedAmbientSquare
    (s : F ⟶ f.toTopos.inverseImage.obj G) :
    CommSquare (site X.structureSheaf F) X (site Y.structureSheaf G) Y where
  upper := toAmbient X.structureSheaf F
  left := f.relocalizedTopos s
  right := f
  lower := toAmbient Y.structureSheaf G
  cell := f.relocalizedAmbientTwoIso s

@[simp] theorem relocalizedAmbientSquare_upper (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (f.relocalizedAmbientSquare s).upper = toAmbient X.structureSheaf F := rfl

@[simp] theorem relocalizedAmbientSquare_left (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (f.relocalizedAmbientSquare s).left = f.relocalizedTopos s := rfl

@[simp] theorem relocalizedAmbientSquare_right (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (f.relocalizedAmbientSquare s).right = f := rfl

@[simp] theorem relocalizedAmbientSquare_lower (s : F ⟶ f.toTopos.inverseImage.obj G) :
    (f.relocalizedAmbientSquare s).lower = toAmbient Y.structureSheaf G := rfl

/-- The canonical relocalization comparison commutes with the actual ring-valued structure maps.
This is the direct-image transport of `localizedStructureMap_commSq`. -/
theorem relocalizedBaseChangePushforwardIso_comm
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    (comp (relocalization X.structureSheaf a) (f.relocalizedTopos s)).directStructureMap ≫
        (MorphismOfTopoiIn.ringDirectImageNatTrans
          (f.relocalizedBaseChangePushforwardIso b a s s' h).hom).app
            (site X.structureSheaf F').structureSheaf =
      (comp (f.relocalizedTopos s') (relocalization Y.structureSheaf b)).directStructureMap := sorry

/-- The ringed `2`-isomorphism determined by the specified commuting square of parameters. -/
@[stacks 04J8 "relocalization ringed two-isomorphism"]
noncomputable def relocalizedBaseChangeTwoIso
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    TwoIso (comp (relocalization X.structureSheaf a) (f.relocalizedTopos s))
      (comp (f.relocalizedTopos s') (relocalization Y.structureSheaf b)) where
  homIso := f.relocalizedBaseChangePushforwardIso b a s s' h
  comm := f.relocalizedBaseChangePushforwardIso_comm b a s s' h

/-- The relocalization square of 04J8.  Its horizontal edges are the existing ringed
relocalizations along `a` and `b`, and its vertical edges use exactly `s'` and `s`. -/
@[stacks 04J8 "relocalization ringed square"]
noncomputable def relocalizedBaseChangeSquare
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G)
    (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    CommSquare (site X.structureSheaf F') (site X.structureSheaf F)
      (site Y.structureSheaf G') (site Y.structureSheaf G) where
  upper := relocalization X.structureSheaf a
  left := f.relocalizedTopos s'
  right := f.relocalizedTopos s
  lower := relocalization Y.structureSheaf b
  cell := f.relocalizedBaseChangeTwoIso b a s s' h

@[simp] theorem relocalizedBaseChangeSquare_upper
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G) (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    (f.relocalizedBaseChangeSquare b a s s' h).upper = relocalization X.structureSheaf a := rfl

@[simp] theorem relocalizedBaseChangeSquare_left
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G) (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    (f.relocalizedBaseChangeSquare b a s s' h).left = f.relocalizedTopos s' := rfl

@[simp] theorem relocalizedBaseChangeSquare_right
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G) (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    (f.relocalizedBaseChangeSquare b a s s' h).right = f.relocalizedTopos s := rfl

@[simp] theorem relocalizedBaseChangeSquare_lower
    (b : G' ⟶ G) (a : F' ⟶ F)
    (s : F ⟶ f.toTopos.inverseImage.obj G) (s' : F' ⟶ f.toTopos.inverseImage.obj G')
    (h : s' ≫ f.toTopos.inverseImage.map b = a ≫ s) :
    (f.relocalizedBaseChangeSquare b a s s' h).lower = relocalization Y.structureSheaf b := rfl

end RingedSite.ToposHom

namespace RingedSite.Localization.AtSheaf

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf.InternalRing

section RepresentablePresentation

variable (Z : RingedSite.{uZ, w, w}) [Z.siteTopology.Subcanonical] (U : Z.carrier)

/-- The prescribed representable-elements equivalence on sheaves of types.
Its two functors are restriction along the two specified site functors. -/
noncomputable def representableTypeEquivalence :
    Sheaf (localizationTopology (Z.siteTopology.yoneda.obj U)) (Type w) ≌
      Sheaf (Z.siteTopology.over U) (Type w) :=
  ((CategoryTheory.RepresentablePresheaf.Elements.overEquivalence U).symm.sheafCongr
    (Z.siteTopology.over U) (localizationTopology (Z.siteTopology.yoneda.obj U))
    (Type w)).symm

/-- The same canonical comparison with ring coefficients; no sheafification or
Kan extension is used to select its inverse. -/
noncomputable def representableRingEquivalence :
    Sheaf (localizationTopology (Z.siteTopology.yoneda.obj U)) RingCat.{w} ≌
      Sheaf (Z.siteTopology.over U) RingCat.{w} :=
  ((CategoryTheory.RepresentablePresheaf.Elements.overEquivalence U).symm.sheafCongr
    (Z.siteTopology.over U) (localizationTopology (Z.siteTopology.yoneda.obj U))
    RingCat.{w}).symm

/-- Unit on ring-valued sheaves, evaluated using the specified site unit. -/
noncomputable def representableRingUnitIso :
    𝟭 (Sheaf (localizationTopology (Z.siteTopology.yoneda.obj U)) RingCat.{w}) ≅
      (representableRingEquivalence Z U).functor ⋙
        (representableRingEquivalence Z U).inverse :=
  (representableRingEquivalence Z U).unitIso

/-- Counit on ring-valued sheaves, evaluated using the specified site counit. -/
noncomputable def representableRingCounitIso :
    (representableRingEquivalence Z U).inverse ⋙
        (representableRingEquivalence Z U).functor ≅
      𝟭 (Sheaf (Z.siteTopology.over U) RingCat.{w}) :=
  (representableRingEquivalence Z U).counitIso

/-- The forward structure-ring comparison on a slice chart is the identity on its sections. -/
noncomputable def representableStructureRingMapApp (W : (Over U)ᵒᵖ) :
    (Z.structureSheaf.over U).obj.obj W ⟶
      (((representableRingEquivalence Z U).functor.obj
        (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf).obj.obj W) :=
  𝟙 _

/-- The reverse structure-ring comparison uses the same section ring. -/
noncomputable def representableStructureRingInvApp (W : (Over U)ᵒᵖ) :
    (((representableRingEquivalence Z U).functor.obj
        (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf).obj.obj W) ⟶
      (Z.structureSheaf.over U).obj.obj W :=
  𝟙 _

/-- The localized structure sheaves agree through the explicit identity maps on sections. -/
noncomputable def representableStructureRingIso :
    Z.structureSheaf.over U ≅
      (representableRingEquivalence Z U).functor.obj
        (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf where
  hom := ⟨{ app := representableStructureRingMapApp Z U
            naturality := by intro A B f; simp [representableStructureRingMapApp]; rfl }⟩
  inv := ⟨{ app := representableStructureRingInvApp Z U
            naturality := by intro A B f; simp [representableStructureRingInvApp]; rfl }⟩
  hom_inv_id := by ext W x; rfl
  inv_hom_id := by ext W x; rfl

variable [Z.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [(localizationTopology (Z.siteTopology.yoneda.obj U)).HasSheafCompose
  (forget RingCat.{w})]

/-- The forward geometric morphism is the specified restriction equivalence of type sheaves. -/
noncomputable def representableToOrdinaryTopos :
    MorphismOfTopoiIn (Z.siteTopology.over U)
      (localizationTopology (Z.siteTopology.yoneda.obj U)) where
  inverseImageFunctor := LeftExactFunctor.of (representableTypeEquivalence Z U).inverse
  pushforward := (representableTypeEquivalence Z U).functor
  adjunction := (representableTypeEquivalence Z U).symm.toAdjunction

/-- Forgetting coefficients commutes with the specified forward restriction. -/
noncomputable def representableForgetIso :
    (representableRingEquivalence Z U).functor ⋙
        sheafCompose (Z.siteTopology.over U) (forget RingCat.{w}) ≅
      sheafCompose (localizationTopology (Z.siteTopology.yoneda.obj U))
          (forget RingCat.{w}) ⋙ (representableTypeEquivalence Z U).functor :=
  Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- The identity section map respects the structure-ring operations. -/
theorem representableToOrdinary_isRingCompatible :
    ToposHom.Direct.IsRingCompatible
      (X := site Z.structureSheaf (Z.siteTopology.yoneda.obj U))
      (Y := Z.localization U) (representableToOrdinaryTopos Z U)
      (representableRingEquivalence Z U).functor (representableForgetIso Z U)
      (representableStructureRingIso Z U).hom := by
  letI : BraidedCategory (Sheaf (localizationTopology (Z.siteTopology.yoneda.obj U)) (Type w)) := sheafBraidedCategory _
  letI : BraidedCategory (Sheaf (Z.siteTopology.over U) (Type w)) := sheafBraidedCategory _
  let L : Sheaf (localizationTopology (Z.siteTopology.yoneda.obj U)) (Type w) ⥤
      Sheaf (Z.siteTopology.over U) (Type w) := (representableTypeEquivalence Z U).functor
  letI : L.Braided := Functor.Braided.ofChosenFiniteProducts L
  have hε : Functor.LaxMonoidal.ε L = 𝟙 _ :=
    CartesianMonoidalCategory.toUnit_unique _ _
  have hμ (A B : Sheaf (localizationTopology (Z.siteTopology.yoneda.obj U)) (Type w)) :
      Functor.LaxMonoidal.μ L A B = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext (X := L.obj A) (Y := L.obj B)
    · exact (Functor.Monoidal.μ_fst L A B).trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd L A B).trans (Category.id_comp _).symm
  refine { zero_hom := ?_, add_hom := ?_, one_hom := ?_, mul_hom := ?_ }
  · change zero (Z.structureSheaf.over U) ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε L ≫ L.map (zero (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf)
    simp only [hε, Category.comp_id, Category.id_comp] <;> rfl
  · change add (Z.structureSheaf.over U) ≫ 𝟙 _ =
      MonoidalCategoryStruct.tensorHom (𝟙 _) (𝟙 _) ≫
        (Functor.LaxMonoidal.μ L _ _ ≫ L.map (add (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf))
    simp only [hμ, Category.comp_id, Category.id_comp, MonoidalCategory.id_tensorHom_id] <;> rfl
  · change one (Z.structureSheaf.over U) ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε L ≫ L.map (one (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf)
    simp only [hε, Category.comp_id, Category.id_comp] <;> rfl
  · change mul (Z.structureSheaf.over U) ≫ 𝟙 _ =
      MonoidalCategoryStruct.tensorHom (𝟙 _) (𝟙 _) ≫
        (Functor.LaxMonoidal.μ L _ _ ≫ L.map (mul (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf))
    simp only [hμ, Category.comp_id, Category.id_comp, MonoidalCategory.id_tensorHom_id] <;> rfl

/-- Ringed comparison from representable elements to the ordinary slice. -/
noncomputable def representableToOrdinary :
    ToposHom (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)) (Z.localization U) :=
  ToposHom.ofDirectImage (representableToOrdinaryTopos Z U)
    (representableRingEquivalence Z U).functor (representableForgetIso Z U)
    (representableStructureRingIso Z U).hom (representableToOrdinary_isRingCompatible Z U)

/-- The reverse morphism uses the specified forward restriction as its inverse image. -/
noncomputable def ordinaryToRepresentableTopos :
    MorphismOfTopoiIn (localizationTopology (Z.siteTopology.yoneda.obj U))
      (Z.siteTopology.over U) where
  inverseImageFunctor := LeftExactFunctor.of (representableTypeEquivalence Z U).functor
  pushforward := (representableTypeEquivalence Z U).inverse
  adjunction := (representableTypeEquivalence Z U).toAdjunction

/-- Forgetting ring coefficients also commutes with reverse restriction. -/
noncomputable def ordinaryForgetIso :
    (representableRingEquivalence Z U).inverse ⋙
        sheafCompose (localizationTopology (Z.siteTopology.yoneda.obj U))
          (forget RingCat.{w}) ≅
      sheafCompose (Z.siteTopology.over U) (forget RingCat.{w}) ⋙
        (representableTypeEquivalence Z U).inverse :=
  Iso.refl _

/-- The reverse structure-sheaf map uses the identity on the same source section ring. -/
noncomputable def ordinaryStructureRingMap :
    (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf ⟶
      (representableRingEquivalence Z U).inverse.obj (Z.structureSheaf.over U) :=
  ⟨{ app := fun _ ↦ 𝟙 _
     naturality := by intro A B f; simp; rfl }⟩

set_option backward.isDefEq.respectTransparency false in
/-- The reverse restriction and its canonical structure map respect ring operations. -/
theorem ordinaryToRepresentable_isRingCompatible :
    ToposHom.Direct.IsRingCompatible
      (X := Z.localization U)
      (Y := site Z.structureSheaf (Z.siteTopology.yoneda.obj U))
      (ordinaryToRepresentableTopos Z U)
      (representableRingEquivalence Z U).inverse (ordinaryForgetIso Z U)
      (ordinaryStructureRingMap Z U) := by
  letI : BraidedCategory (Sheaf (Z.siteTopology.over U) (Type w)) := sheafBraidedCategory _
  letI : BraidedCategory (Sheaf (localizationTopology (Z.siteTopology.yoneda.obj U)) (Type w)) := sheafBraidedCategory _
  let L : Sheaf (Z.siteTopology.over U) (Type w) ⥤
      Sheaf (localizationTopology (Z.siteTopology.yoneda.obj U)) (Type w) :=
    (representableTypeEquivalence Z U).inverse
  letI : L.Braided := Functor.Braided.ofChosenFiniteProducts L
  have hε : Functor.LaxMonoidal.ε L = 𝟙 _ :=
    CartesianMonoidalCategory.toUnit_unique _ _
  have hμ (A B : Sheaf (Z.siteTopology.over U) (Type w)) :
      Functor.LaxMonoidal.μ L A B = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext (X := L.obj A) (Y := L.obj B)
    · exact (Functor.Monoidal.μ_fst L A B).trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd L A B).trans (Category.id_comp _).symm
  refine { zero_hom := ?_, add_hom := ?_, one_hom := ?_, mul_hom := ?_ }
  · change zero (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε L ≫ L.map (zero (Z.structureSheaf.over U))
    simp only [hε, Category.comp_id, Category.id_comp] <;> rfl
  · change add (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf ≫ 𝟙 _ =
      MonoidalCategoryStruct.tensorHom (𝟙 _) (𝟙 _) ≫
        (Functor.LaxMonoidal.μ L _ _ ≫ L.map (add (Z.structureSheaf.over U)))
    simp only [hμ, Category.comp_id, Category.id_comp, MonoidalCategory.id_tensorHom_id] <;> rfl
  · change one (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε L ≫ L.map (one (Z.structureSheaf.over U))
    simp only [hε, Category.comp_id, Category.id_comp] <;> rfl
  · change mul (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)).structureSheaf ≫ 𝟙 _ =
      MonoidalCategoryStruct.tensorHom (𝟙 _) (𝟙 _) ≫
        (Functor.LaxMonoidal.μ L _ _ ≫ L.map (mul (Z.structureSheaf.over U)))
    simp only [hμ, Category.comp_id, Category.id_comp, MonoidalCategory.id_tensorHom_id] <;> rfl

/-- Ringed comparison from the ordinary slice to representable elements. -/
noncomputable def ordinaryToRepresentable :
    ToposHom (Z.localization U) (site Z.structureSheaf (Z.siteTopology.yoneda.obj U)) :=
  ToposHom.ofDirectImage (ordinaryToRepresentableTopos Z U)
    (representableRingEquivalence Z U).inverse (ordinaryForgetIso Z U)
    (ordinaryStructureRingMap Z U) (ordinaryToRepresentable_isRingCompatible Z U)

end RepresentablePresentation

end RingedSite.Localization.AtSheaf
