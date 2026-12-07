module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmallSheaf.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData.Effectivity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf.LocallySurjective
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Sheafification

/-!
# Descent data as sheaves over an algebraic space

An fppf covering of algebraic spaces identifies descent data with small-valued fppf
sheaves over the base space whose covering pullbacks are algebraic spaces. Gluing
is the universe-preserving sheafification of the coequalizer of the coproduct
relation determined by the descent comparisons.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.Scheme.FppfSheafification

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

namespace DescentData

variable {I : Type v} {S : Scheme.{u}} {X : AlgebraicSpace S}
variable (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

/-- A sheaf `F` over `toSmallSheaf X` is locally an algebraic space along `{Xᵢ → X}` when
each fibre product `Xᵢ ×_X F` is an algebraic space. -/
def locallyAlgebraicSpaceAlong : ObjectProperty (Over (toSmallSheaf X)) :=
  fun F ↦ ∀ i, IsAlgebraicSpace (pullback (toSmallSheafMap (f i)) F.hom).obj

/-- Membership in `locallyAlgebraicSpaceAlong` is componentwise algebraicity of the
fibre products `Xᵢ ×_X F`. -/
theorem mem_locallyAlgebraicSpaceAlong_iff (F : Over (toSmallSheaf X)) :
    locallyAlgebraicSpaceAlong Xᵢ f F ↔
      ∀ i, IsAlgebraicSpace (pullback (toSmallSheafMap (f i)) F.hom).obj :=
  Iff.rfl

/-- The category of sheaves on `(Sch/S)_fppf` over `X` whose pullbacks along the family
`{Xᵢ → X}` are algebraic spaces. -/
abbrev LocallyAlgebraicSpaceAlong :=
  (locallyAlgebraicSpaceAlong Xᵢ f).FullSubcategory

variable [Small.{u} I]

/-- The component algebraic spaces of a descent datum. -/
abbrev localSpace (D : DescentData Xᵢ f) (i : I) : AlgebraicSpace S :=
  (D.obj i).left

/-- The structure map of a component space to `X`. -/
abbrev localToX (D : DescentData Xᵢ f) (i : I) : localSpace Xᵢ f D i ⟶ X :=
  (D.obj i).hom ≫ f i

/-- The overlap algebraic space `Vᵢ ×_X Xⱼ`. -/
def overlapSpace (D : DescentData Xᵢ f) (i j : I) : AlgebraicSpace S :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOver (localToX Xᵢ f D i) (f j) X.isSheaf X.representableDiagonal

/-- The first projection `Vᵢ ×_X Xⱼ ⟶ Vᵢ`. -/
def overlapToLeft (D : DescentData Xᵢ f) (i j : I) :
    overlapSpace Xᵢ f D i j ⟶ localSpace Xᵢ f D i :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverFst (localToX Xᵢ f D i) (f j) X.isSheaf X.representableDiagonal

/-- The second projection `Vᵢ ×_X Xⱼ ⟶ Xⱼ`. -/
def overlapToCover (D : DescentData Xᵢ f) (i j : I) :
    overlapSpace Xᵢ f D i j ⟶ Xᵢ j :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd (localToX Xᵢ f D i) (f j) X.isSheaf X.representableDiagonal

/-- The composite `Vᵢ ×_X Xⱼ ⟶ Xᵢ`. -/
def overlapToLocalCover (D : DescentData Xᵢ f) (i j : I) :
    overlapSpace Xᵢ f D i j ⟶ Xᵢ i :=
  overlapToLeft Xᵢ f D i j ≫ (D.obj i).hom

/-- The two projections of an overlap agree after mapping to `X`. -/
theorem overlapToCover_comp (D : DescentData Xᵢ f) (i j : I) :
    overlapToCover Xᵢ f D i j ≫ f j = overlapToLocalCover Xᵢ f D i j ≫ f i := by
  simpa only [overlapSpace, localToX, overlapToCover, overlapToLocalCover, overlapToLeft,
    Category.assoc] using
    (AlgebraicGeometry.AlgebraicSpace.isPullback
      (localToX Xᵢ f D i) (f j)).w.symm

/-- The tautological section of `Vᵢ` over the overlap `Vᵢ ×_X Xⱼ`. -/
def overlapTaut (D : DescentData Xᵢ f) (i j : I) :
    overlapSpace Xᵢ f D i j ⟶
      ((overPullback (overlapToLocalCover Xᵢ f D i j)).obj (D.obj i)).left :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift (D.obj i).hom (overlapToLocalCover Xᵢ f D i j)
    (overlapToLeft Xᵢ f D i j) (𝟙 (overlapSpace Xᵢ f D i j)) (by simp [overlapToLocalCover])

/-- The descent comparison on an overlap, followed by projection to `Vⱼ`. -/
def overlapToRight (D : DescentData Xᵢ f) (i j : I) :
    overlapSpace Xᵢ f D i j ⟶ localSpace Xᵢ f D j :=
  overlapTaut Xᵢ f D i j ≫
    (D.hom (overlapToLocalCover Xᵢ f D i j ≫ f i)
        (overlapToLocalCover Xᵢ f D i j) (overlapToCover Xᵢ f D i j) rfl
        (overlapToCover_comp Xᵢ f D i j)).left ≫
      overPullbackFst (overlapToCover Xᵢ f D i j) (D.obj j)

/-- The sheaf associated to the component space `Vᵢ`. -/
abbrev localSheaf (D : DescentData Xᵢ f) (i : I) :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  toSmallSheaf (localSpace Xᵢ f D i)

/-- The sheaf associated to an overlap `Vᵢ ×_X Xⱼ`. -/
abbrev overlapSheaf (D : DescentData Xᵢ f) (i j : I) :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  toSmallSheaf (overlapSpace Xᵢ f D i j)

/-- The small family of component spaces `Vᵢ`. -/
abbrev localFamily (D : DescentData Xᵢ f) : I → AlgebraicSpace S :=
  fun i ↦ localSpace Xᵢ f D i

/-- The small family of overlap spaces `Vᵢ ×_X Xⱼ`. -/
abbrev overlapFamily (D : DescentData Xᵢ f) : I × I → AlgebraicSpace S :=
  fun ij ↦ overlapSpace Xᵢ f D ij.1 ij.2

/-- The coproduct `∐ᵢ Vᵢ` of the component spaces of a descent datum. -/
def localCoproduct (D : DescentData Xᵢ f) : AlgebraicSpace S :=
  coproduct (localFamily Xᵢ f D)

/-- The coproduct of component spaces is `coproduct` of `localFamily`. -/
theorem localCoproduct_eq (D : DescentData Xᵢ f) :
    localCoproduct Xᵢ f D = coproduct (localFamily Xᵢ f D) :=
  rfl

/-- The coproduct `∐_{i,j} Vᵢ ×_X Xⱼ` of the overlap spaces of a descent datum. -/
def overlapCoproduct (D : DescentData Xᵢ f) : AlgebraicSpace S :=
  coproduct (overlapFamily Xᵢ f D)

/-- The first relation map `∐_{i,j} Vᵢ ×_X Xⱼ ⟶ ∐ᵢ Vᵢ`, induced by the projections
`Vᵢ ×_X Xⱼ ⟶ Vᵢ`. -/
def relationFstSpace (D : DescentData Xᵢ f) :
    overlapCoproduct Xᵢ f D ⟶ localCoproduct Xᵢ f D :=
  coproductDesc fun ij ↦
    overlapToLeft Xᵢ f D ij.1 ij.2 ≫ coproductι (localFamily Xᵢ f D) ij.1

/-- The second relation map `∐_{i,j} Vᵢ ×_X Xⱼ ⟶ ∐ᵢ Vᵢ`, induced by the descent
comparisons `φᵢⱼ` followed by projection to `Vⱼ`. -/
def relationSndSpace (D : DescentData Xᵢ f) :
    overlapCoproduct Xᵢ f D ⟶ localCoproduct Xᵢ f D :=
  coproductDesc fun ij ↦
    overlapToRight Xᵢ f D ij.1 ij.2 ≫ coproductι (localFamily Xᵢ f D) ij.2

/-- The first coproduct relation as a morphism of fppf sheaves. -/
def relationFst (D : DescentData Xᵢ f) :
    toSmallSheaf (overlapCoproduct Xᵢ f D) ⟶ toSmallSheaf (localCoproduct Xᵢ f D) :=
  toSmallSheafMap (relationFstSpace Xᵢ f D)

/-- The second coproduct relation as a morphism of fppf sheaves. -/
def relationSnd (D : DescentData Xᵢ f) :
    toSmallSheaf (overlapCoproduct Xᵢ f D) ⟶ toSmallSheaf (localCoproduct Xᵢ f D) :=
  toSmallSheafMap (relationSndSpace Xᵢ f D)

/-- The underlying presheaf morphism of `relationFst` is `relationFstSpace`. -/
theorem relationFst_hom (D : DescentData Xᵢ f) :
    (relationFst Xᵢ f D).hom = relationFstSpace Xᵢ f D :=
  rfl

/-- The underlying presheaf morphism of `relationSnd` is `relationSndSpace`. -/
theorem relationSnd_hom (D : DescentData Xᵢ f) :
    (relationSnd Xᵢ f D).hom = relationSndSpace Xᵢ f D :=
  rfl

/-- The presheaf coequalizer of `∐_{i,j} toSmallSheaf(Vᵢ ×_X Xⱼ) ⇉ ∐ᵢ toSmallSheaf Vᵢ`. -/
def gluedPresheaf (D : DescentData Xᵢ f) : (Over S)ᵒᵖ ⥤ Type u :=
  coequalizer
    (relationFst Xᵢ f D).hom
    (relationSnd Xᵢ f D).hom

/-- The sheaf on `(Sch/S)_fppf` glued from descent data: the Type `u` sheafification of
the coproduct coequalizer `∐_{i,j} toSmallSheaf(Vᵢ ×_X Xⱼ) ⇉ ∐ᵢ toSmallSheaf Vᵢ`. -/
def gluedSheaf (D : DescentData Xᵢ f) :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  ⟨sheafifyTypeU (gluedPresheaf Xᵢ f D), sheafifyTypeU_isSheaf _⟩

/-- The underlying presheaf of `gluedSheaf D` is the Type `u` sheafification of the
coproduct coequalizer. -/
theorem gluedSheaf_obj (D : DescentData Xᵢ f) :
    (gluedSheaf Xᵢ f D).obj = sheafifyTypeU (gluedPresheaf Xᵢ f D) :=
  rfl

/-- The two overlap maps coequalize after the coproduct inclusions into `X`. -/
theorem relation_comp_toX (D : DescentData Xᵢ f) :
    (relationFst Xᵢ f D).hom ≫ coproductDesc (localToX Xᵢ f D) =
      (relationSnd Xᵢ f D).hom ≫ coproductDesc (localToX Xᵢ f D) :=
  sorry

/-- The presheaf comparison from the coproduct coequalizer to `toSmallSheaf X`. -/
def gluedToXPresheaf (D : DescentData Xᵢ f) :
    gluedPresheaf Xᵢ f D ⟶ X.functorOfPoints :=
  coequalizer.desc (coproductDesc (localToX Xᵢ f D)) (relation_comp_toX Xᵢ f D)

/-- The structure map of the glued sheaf to `toSmallSheaf X`. -/
def gluedToX (D : DescentData Xᵢ f) : gluedSheaf Xᵢ f D ⟶ toSmallSheaf X :=
  ObjectProperty.homMk (sheafifyTypeULift (gluedToXPresheaf Xᵢ f D) X.isSheaf)

/-- A morphism of descent data induces maps of component spaces. -/
def localMap {D E : DescentData Xᵢ f} (φ : D ⟶ E) (i : I) :
    localSpace Xᵢ f D i ⟶ localSpace Xᵢ f E i :=
  (φ.hom i).left

/-- The coproduct of the component maps of a morphism of descent data. -/
def localCoproductMap {D E : DescentData Xᵢ f} (φ : D ⟶ E) :
    localCoproduct Xᵢ f D ⟶ localCoproduct Xᵢ f E :=
  coproductDesc fun i ↦ localMap Xᵢ f φ i ≫ coproductι (localFamily Xᵢ f E) i

-- Local declaration justification (metaprogramming implementation): make the private
-- compatibility proof available inside exposed constructors while retaining its private name.
set_option backward.privateInPublic true in
/-- The coproduct of the local maps coequalizes the two overlap relations. -/
private theorem localCoproductMap_coequalizes {D E : DescentData Xᵢ f} (φ : D ⟶ E) :
    (relationFst Xᵢ f D).hom ≫ localCoproductMap Xᵢ f φ ≫
        coequalizer.π (relationFst Xᵢ f E).hom (relationSnd Xᵢ f E).hom =
      (relationSnd Xᵢ f D).hom ≫ localCoproductMap Xᵢ f φ ≫
        coequalizer.π (relationFst Xᵢ f E).hom (relationSnd Xᵢ f E).hom :=
  sorry

-- Local declaration justification (metaprogramming implementation): the exposed map uses
-- a private compatibility theorem only in its proof field, without publishing proof-only API.
set_option backward.privateInPublic true in
/-- The morphism of coequalizer presheaves induced by a morphism of descent data. -/
def gluedPresheafMap {D E : DescentData Xᵢ f} (φ : D ⟶ E) :
    gluedPresheaf Xᵢ f D ⟶ gluedPresheaf Xᵢ f E :=
  coequalizer.desc
    (localCoproductMap Xᵢ f φ ≫
      coequalizer.π (relationFst Xᵢ f E).hom (relationSnd Xᵢ f E).hom)
    (localCoproductMap_coequalizes Xᵢ f φ)

/-- The morphism of glued sheaves induced by a morphism of descent data. -/
def gluedMap {D E : DescentData Xᵢ f} (φ : D ⟶ E) :
    gluedSheaf Xᵢ f D ⟶ gluedSheaf Xᵢ f E :=
  ObjectProperty.homMk
    (plusTypeUMap (plusTypeUMap (gluedPresheafMap Xᵢ f φ)))

/-- The glued map of an identity descent morphism is the identity. -/
theorem gluedMap_id (D : DescentData Xᵢ f) :
    gluedMap Xᵢ f (𝟙 D) = 𝟙 (gluedSheaf Xᵢ f D) :=
  sorry

/-- Glued maps preserve composition of descent morphisms. -/
theorem gluedMap_comp {D E F : DescentData Xᵢ f} (φ : D ⟶ E) (ψ : E ⟶ F) :
    gluedMap Xᵢ f (φ ≫ ψ) = gluedMap Xᵢ f φ ≫ gluedMap Xᵢ f ψ :=
  sorry

/-- The glued sheaf of a descent morphism lies over `toSmallSheaf X`. -/
theorem gluedMap_over {D E : DescentData Xᵢ f} (φ : D ⟶ E) :
    gluedMap Xᵢ f φ ≫ gluedToX Xᵢ f E = gluedToX Xᵢ f D :=
  sorry

/-- The inclusion of a component space into the glued sheaf, as the coproduct inclusion
followed by the coequalizer projection and sheafification unit. -/
def localToGlued (D : DescentData Xᵢ f) (i : I) :
    toSmallSheaf (localSpace Xᵢ f D i) ⟶ gluedSheaf Xᵢ f D :=
  ObjectProperty.homMk <|
    coproductι (localFamily Xᵢ f D) i ≫
      coequalizer.π (relationFst Xᵢ f D).hom (relationSnd Xᵢ f D).hom ≫
        toSheafifyTypeU (gluedPresheaf Xᵢ f D)

/-- The inclusion of a component space into the glued sheaf is compatible with the
maps to `X`. -/
theorem localToGlued_comp (D : DescentData Xᵢ f) (i : I) :
    toSmallSheafMap (localToX Xᵢ f D i) = localToGlued Xᵢ f D i ≫ gluedToX Xᵢ f D :=
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- The two overlap maps coequalize after inclusion into the glued sheaf. -/
theorem relation_comp_localToGlued (D : DescentData Xᵢ f) (i j : I) :
    toSmallSheafMap (overlapToLeft Xᵢ f D i j) ≫ localToGlued Xᵢ f D i =
      toSmallSheafMap (overlapToRight Xᵢ f D i j) ≫ localToGlued Xᵢ f D j := by
  apply ObjectProperty.hom_ext
  have hf :
      (toSmallSheafMap (coproductι (overlapFamily Xᵢ f D) (i, j))).hom ≫
          (relationFst Xᵢ f D).hom =
        (toSmallSheafMap (overlapToLeft Xᵢ f D i j)).hom ≫
          coproductι (localFamily Xᵢ f D) i := by
    exact coproductι_desc _ (i, j)
  have hs :
      (toSmallSheafMap (coproductι (overlapFamily Xᵢ f D) (i, j))).hom ≫
          (relationSnd Xᵢ f D).hom =
        (toSmallSheafMap (overlapToRight Xᵢ f D i j)).hom ≫
          coproductι (localFamily Xᵢ f D) j := by
    exact coproductι_desc _ (i, j)
  have he := coequalizer.condition
    (relationFst Xᵢ f D).hom (relationSnd Xᵢ f D).hom
  have hi := congrArg (fun k : (overlapCoproduct Xᵢ f D).functorOfPoints ⟶
      gluedPresheaf Xᵢ f D ↦
    (toSmallSheafMap (coproductι (overlapFamily Xᵢ f D) (i, j))).hom ≫ k ≫
      toSheafifyTypeU (gluedPresheaf Xᵢ f D)) he
  simpa only [localToGlued, ObjectProperty.homMk_hom,
    ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, hf, hs] using hi

variable [FppfCovering Xᵢ f]

/-- The glued sheaf of descent data is locally an algebraic space along the covering
family. -/
theorem gluedSheaf_locallyAlgebraic (D : DescentData Xᵢ f) :
    locallyAlgebraicSpaceAlong Xᵢ f (Over.mk (gluedToX Xᵢ f D)) :=
  sorry

/-- Explicit gluing sends algebraic-space descent data to sheaves over `X` whose
pullbacks along the covering family are algebraic spaces. -/
def glue : DescentData Xᵢ f ⥤ LocallyAlgebraicSpaceAlong Xᵢ f where
  obj D := ⟨Over.mk (gluedToX Xᵢ f D), gluedSheaf_locallyAlgebraic Xᵢ f D⟩
  map φ := ObjectProperty.homMk (Over.homMk (gluedMap Xᵢ f φ) (gluedMap_over Xᵢ f φ))
  map_id := sorry
  map_comp := sorry

/-- The underlying object of `glue.obj D` is the glued sheaf over `toSmallSheaf X`. -/
theorem glue_obj (D : DescentData Xᵢ f) :
    ((glue Xᵢ f).obj D).obj = Over.mk (gluedToX Xᵢ f D) :=
  rfl

/-- The sheaf fibre product `Xᵢ ×_X F` is an algebraic space. -/
instance instIsAlgebraicSpace_sheafFiber (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) :
    IsAlgebraicSpace (pullback (toSmallSheafMap (f i)) F.obj.hom).obj :=
  F.property i

/-- The algebraic space `Xᵢ ×_X F` associated to a sheaf over `X` whose pullbacks along
the covering family are algebraic spaces. -/
def sheafFiber (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) : AlgebraicSpace S :=
  ofIsAlgebraicSpace (pullback (toSmallSheafMap (f i)) F.obj.hom).obj

/-- The structure morphism `Xᵢ ×_X F ⟶ Xᵢ` is the first projection of the sheaf
fibre product. -/
def fiberToCover (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) :
    sheafFiber Xᵢ f F i ⟶ Xᵢ i :=
  (pullback.fst (toSmallSheafMap (f i)) F.obj.hom).hom

/-- The structure map `sheafFiber F i ⟶ Xᵢ` is the first sheaf projection. -/
theorem sheafFiber_fst (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) :
    fiberToCover Xᵢ f F i = (pullback.fst (toSmallSheafMap (f i)) F.obj.hom).hom :=
  rfl

/-- The structure morphism `Xᵢ ×_X F ⟶ F` is the second projection of the sheaf
fibre product. -/
def fiberToSheaf (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) :
    toSmallSheaf (sheafFiber Xᵢ f F i) ⟶ F.obj.left :=
  ObjectProperty.homMk (pullback.snd (toSmallSheafMap (f i)) F.obj.hom).hom

omit [Small.{u} I] [FppfCovering Xᵢ f] in
/-- The two projections of `Xᵢ ×_X F` agree after mapping to `X`. -/
theorem fiber_comp (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) :
    toSmallSheafMap (fiberToCover Xᵢ f F i) ≫ toSmallSheafMap (f i) =
      fiberToSheaf Xᵢ f F i ≫ F.obj.hom := by
  exact pullback.condition

omit [Small.{u} I] [FppfCovering Xᵢ f] in
/-- Compatible sections of `Xᵢ` and `F` lift to the sheaf fibre product. -/
theorem exists_sheafFiber_section (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I)
    (T : (Over S)ᵒᵖ) (x : (Xᵢ i).functorOfPoints.obj T) (t : F.obj.left.obj.obj T)
    (h : (f i).app T x = F.obj.hom.hom.app T t) :
    ∃ z : (sheafFiber Xᵢ f F i).functorOfPoints.obj T,
      (fiberToCover Xᵢ f F i).app T z = x ∧
        (fiberToSheaf Xᵢ f F i).hom.app T z = t := by
  let E := sheafToPresheaf (Scheme.fppfTopology.over S) (Type u) ⋙
    (evaluation (Over S)ᵒᵖ (Type u)).obj T
  let hc := isLimitOfHasPullbackOfPreservesLimit E (toSmallSheafMap (f i)) F.obj.hom
  let e := PullbackCone.IsLimit.equivPullbackObj hc
  refine ⟨e.symm ⟨⟨x, t⟩, h⟩, ?_, ?_⟩
  · exact PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst hc _
  · exact PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd hc _

/-- The left component of a descent comparison between fibre products of a sheaf along
two maps into the covering family with equal composites to the base space. -/
def fromSheafHomLeft {Y : AlgebraicSpace S} (F : LocallyAlgebraicSpaceAlong Xᵢ f)
    {i₁ i₂ : I} (f₁ : Y ⟶ Xᵢ i₁) (f₂ : Y ⟶ Xᵢ i₂)
    (hcomp : f₁ ≫ f i₁ = f₂ ≫ f i₂) :
    ((overPullback f₁).obj (Over.mk (fiberToCover Xᵢ f F i₁))).left ⟶
      ((overPullback f₂).obj (Over.mk (fiberToCover Xᵢ f F i₂))).left :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift (fiberToCover Xᵢ f F i₂) f₂
    ((pullback.lift
        (toSmallSheafMap (overPullbackSnd f₁ (Over.mk (fiberToCover Xᵢ f F i₁)) ≫ f₂))
        (toSmallSheafMap (overPullbackFst f₁ (Over.mk (fiberToCover Xᵢ f F i₁))) ≫
          fiberToSheaf Xᵢ f F i₁)
        (by
          apply ObjectProperty.hom_ext
          change (overPullbackSnd f₁ (Over.mk (fiberToCover Xᵢ f F i₁)) ≫ f₂) ≫
              f i₂ = _
          rw [Category.assoc, ← hcomp, ← Category.assoc,
            ← overPullback_condition f₁ (Over.mk (fiberToCover Xᵢ f F i₁))]
          change (_ ≫ fiberToCover Xᵢ f F i₁) ≫ f i₁ = _
          rw [Category.assoc]
          exact congrArg
            (fun k ↦ overPullbackFst f₁ (Over.mk (fiberToCover Xᵢ f F i₁)) ≫ k.hom)
            (fiber_comp Xᵢ f F i₁))).hom)
    (overPullbackSnd f₁ (Over.mk (fiberToCover Xᵢ f F i₁)))
    (by
      exact congrArg
        (fun k : toSmallSheaf (overPullbackObj f₁ (Over.mk (fiberToCover Xᵢ f F i₁))) ⟶
          toSmallSheaf (Xᵢ i₂) ↦ k.hom)
        (pullback.lift_fst (f := toSmallSheafMap (f i₂)) (g := F.obj.hom) _ _ _))

-- Local declaration justification (metaprogramming implementation): make the private
-- compatibility proof available inside exposed constructors while retaining its private name.
set_option backward.privateInPublic true in
/-- Descent comparisons between fibre products of a sheaf lie over the test object. -/
private theorem fromSheafHom_fac {Y : AlgebraicSpace S} (F : LocallyAlgebraicSpaceAlong Xᵢ f)
    {i₁ i₂ : I} (f₁ : Y ⟶ Xᵢ i₁) (f₂ : Y ⟶ Xᵢ i₂)
    (hcomp : f₁ ≫ f i₁ = f₂ ≫ f i₂) :
    fromSheafHomLeft Xᵢ f F f₁ f₂ hcomp ≫
        overPullbackSnd f₂ (Over.mk (fiberToCover Xᵢ f F i₂)) =
      overPullbackSnd f₁ (Over.mk (fiberToCover Xᵢ f F i₁)) := by
  unfold fromSheafHomLeft
  exact AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd _ _ _ _ _

-- Local declaration justification (metaprogramming implementation): the exposed map uses
-- a private compatibility theorem only in its proof field, without publishing proof-only API.
set_option backward.privateInPublic true in
/-- The descent comparison between fibre products of a sheaf, as a morphism over the
test algebraic space. -/
def fromSheafHom {Y : AlgebraicSpace S} (F : LocallyAlgebraicSpaceAlong Xᵢ f)
    (q : Y ⟶ X) {i₁ i₂ : I} (f₁ : Y ⟶ Xᵢ i₁) (f₂ : Y ⟶ Xᵢ i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (overPullback f₁).obj (Over.mk (fiberToCover Xᵢ f F i₁)) ⟶
      (overPullback f₂).obj (Over.mk (fiberToCover Xᵢ f F i₂)) :=
  Over.homMk (fromSheafHomLeft Xᵢ f F f₁ f₂ (hf₁.trans hf₂.symm))
    (fromSheafHom_fac Xᵢ f F f₁ f₂ (hf₁.trans hf₂.symm))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The descent comparison preserves the projection to the original sheaf `F`. -/
theorem fromSheafHom_fiberToSheaf {Y : AlgebraicSpace S}
    (F : LocallyAlgebraicSpaceAlong Xᵢ f)
    {i₁ i₂ : I} (f₁ : Y ⟶ Xᵢ i₁) (f₂ : Y ⟶ Xᵢ i₂)
    (hcomp : f₁ ≫ f i₁ = f₂ ≫ f i₂) :
    toSmallSheafMap (fromSheafHomLeft Xᵢ f F f₁ f₂ hcomp ≫
      overPullbackFst f₂ (Over.mk (fiberToCover Xᵢ f F i₂))) ≫
        fiberToSheaf Xᵢ f F i₂ =
      toSmallSheafMap (overPullbackFst f₁ (Over.mk (fiberToCover Xᵢ f F i₁))) ≫
        fiberToSheaf Xᵢ f F i₁ := by
  unfold fromSheafHomLeft
  erw [AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst]
  apply ObjectProperty.hom_ext
  exact congrArg
    (fun k : toSmallSheaf (overPullbackObj f₁ (Over.mk (fiberToCover Xᵢ f F i₁))) ⟶
      F.obj.left ↦ k.hom)
    (pullback.lift_snd (f := toSmallSheafMap (f i₂)) (g := F.obj.hom) _ _ _)

/-- Restricting a sheaf over `X` along the covering family produces algebraic-space
descent data. -/
def fromSheafObj (F : LocallyAlgebraicSpaceAlong Xᵢ f) : DescentData Xᵢ f where
  obj i := Over.mk (fiberToCover Xᵢ f F i)
  hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := fromSheafHom Xᵢ f F q f₁ f₂ hf₁ hf₂
  pullHom_hom := sorry
  hom_self := sorry
  hom_comp := sorry

/-- The `i`th component of `fromSheafObj F` is `Xᵢ ×_X F` over `Xᵢ`. -/
theorem fromSheaf_obj_obj (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i : I) :
    (fromSheafObj Xᵢ f F).obj i = Over.mk (fiberToCover Xᵢ f F i) :=
  rfl

/-- A morphism of sheaves over `X` induces a morphism of fibre products along a covering
member. -/
def fiberMap {F G : LocallyAlgebraicSpaceAlong Xᵢ f} (ψ : F ⟶ G) (i : I) :
    sheafFiber Xᵢ f F i ⟶ sheafFiber Xᵢ f G i :=
  (pullback.map (toSmallSheafMap (f i)) F.obj.hom (toSmallSheafMap (f i)) G.obj.hom
      (𝟙 (toSmallSheaf (Xᵢ i))) ψ.hom.left (𝟙 (toSmallSheaf X)) sorry sorry).hom

/-- Fibre maps induced by a morphism of sheaves over `X` lie over `Xᵢ`. -/
theorem fiberMap_cover {F G : LocallyAlgebraicSpaceAlong Xᵢ f} (ψ : F ⟶ G) (i : I) :
    fiberMap Xᵢ f ψ i ≫ fiberToCover Xᵢ f G i = fiberToCover Xᵢ f F i :=
  sorry

/-- A morphism of sheaves over `X` induces a morphism of the associated descent data. -/
def fromSheafMap {F G : LocallyAlgebraicSpaceAlong Xᵢ f} (ψ : F ⟶ G) :
    fromSheafObj Xᵢ f F ⟶ fromSheafObj Xᵢ f G where
  hom i := Over.homMk (fiberMap Xᵢ f ψ i) (fiberMap_cover Xᵢ f ψ i)
  comm := sorry

/-- Restricting sheaves over `X` along the covering family is a functor to descent
data. -/
def fromSheaf : LocallyAlgebraicSpaceAlong Xᵢ f ⥤ DescentData Xᵢ f where
  obj := fromSheafObj Xᵢ f
  map ψ := fromSheafMap Xᵢ f ψ
  map_id := sorry
  map_comp := sorry

/-- The specified coproduct quotient followed by the small sheafification unit. -/
def gluedSheafCoproductMap (D : DescentData Xᵢ f) :
    toSmallSheaf (localCoproduct Xᵢ f D) ⟶ gluedSheaf Xᵢ f D :=
  ObjectProperty.homMk
    (coequalizer.π (relationFst Xᵢ f D).hom (relationSnd Xᵢ f D).hom ≫
      toSheafifyTypeU (gluedPresheaf Xᵢ f D))

omit [FppfCovering Xᵢ f] in
/-- The canonical quotient coequalizes the overlap relation. -/
theorem gluedSheafCoproductMap_coequalizes (D : DescentData Xᵢ f) :
    relationFst Xᵢ f D ≫ gluedSheafCoproductMap Xᵢ f D =
      relationSnd Xᵢ f D ≫ gluedSheafCoproductMap Xᵢ f D := by
  apply ObjectProperty.hom_ext
  change (relationFst Xᵢ f D).hom ≫
      (coequalizer.π _ _ ≫ toSheafifyTypeU (gluedPresheaf Xᵢ f D)) =
    (relationSnd Xᵢ f D).hom ≫
      (coequalizer.π _ _ ≫ toSheafifyTypeU (gluedPresheaf Xᵢ f D))
  rw [← Category.assoc, coequalizer.condition, Category.assoc]

omit [FppfCovering Xᵢ f] in
/-- Maps from the glued sheaf are determined by the specified coproduct quotient. -/
theorem gluedSheafCoproductMap_hom_ext (D : DescentData Xᵢ f)
    {G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {α β : gluedSheaf Xᵢ f D ⟶ G}
    (h : gluedSheafCoproductMap Xᵢ f D ≫ α =
      gluedSheafCoproductMap Xᵢ f D ≫ β) : α = β := by
  apply ObjectProperty.hom_ext
  have he : toSheafifyTypeU (gluedPresheaf Xᵢ f D) ≫ α.hom =
      toSheafifyTypeU (gluedPresheaf Xᵢ f D) ≫ β.hom := by
    apply (cancel_epi (coequalizer.π
      (relationFst Xᵢ f D).hom (relationSnd Xᵢ f D).hom)).mp
    exact congrArg (fun k ↦ k.hom) h
  exact ((sheafifyTypeULift_spec _ G.property).2 α.hom he).trans
    ((sheafifyTypeULift_spec _ G.property).2 β.hom rfl).symm

omit [FppfCovering Xᵢ f] in
set_option backward.isDefEq.respectTransparency false in
/-- Compatible maps from the components coequalize the actual coproduct relation. -/
theorem relation_comp_coproductToSmallSheafDesc (D : DescentData Xᵢ f)
    {G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (π : ∀ i, localSheaf Xᵢ f D i ⟶ G)
    (hπ : ∀ i j,
      toSmallSheafMap (overlapToLeft Xᵢ f D i j) ≫ π i =
        toSmallSheafMap (overlapToRight Xᵢ f D i j) ≫ π j) :
    relationFst Xᵢ f D ≫ coproductToSmallSheafDesc π =
      relationSnd Xᵢ f D ≫ coproductToSmallSheafDesc π := by
  have hf (ij : I × I) :
      toSmallSheafMap (coproductι (overlapFamily Xᵢ f D) ij) ≫
        relationFst Xᵢ f D =
      toSmallSheafMap (overlapToLeft Xᵢ f D ij.1 ij.2 ≫
        coproductι (localFamily Xᵢ f D) ij.1) := by
    apply ObjectProperty.hom_ext
    exact coproductι_desc _ ij
  have hs (ij : I × I) :
      toSmallSheafMap (coproductι (overlapFamily Xᵢ f D) ij) ≫
        relationSnd Xᵢ f D =
      toSmallSheafMap (overlapToRight Xᵢ f D ij.1 ij.2 ≫
        coproductι (localFamily Xᵢ f D) ij.2) := by
    apply ObjectProperty.hom_ext
    exact coproductι_desc _ ij
  let p := fun ij : I × I ↦
    toSmallSheafMap (overlapToLeft Xᵢ f D ij.1 ij.2) ≫ π ij.1
  apply (coproductToSmallSheafDesc_unique p _ ?_).trans
    (coproductToSmallSheafDesc_unique p _ ?_).symm
  · intro ij
    rw [← Category.assoc, hf]
    change toSmallSheafMap (overlapToLeft Xᵢ f D ij.1 ij.2) ≫
      (toSmallSheafMap (coproductι (localFamily Xᵢ f D) ij.1) ≫
        coproductToSmallSheafDesc π) = p ij
    rw [coproductToSmallSheafDesc_comp]
  · intro ij
    rw [← Category.assoc, hs]
    change toSmallSheafMap (overlapToRight Xᵢ f D ij.1 ij.2) ≫
      (toSmallSheafMap (coproductι (localFamily Xᵢ f D) ij.2) ≫
        coproductToSmallSheafDesc π) = p ij
    rw [coproductToSmallSheafDesc_comp]
    exact (hπ ij.1 ij.2).symm

set_option backward.isDefEq.respectTransparency false in
/-- The glued sheaf corepresents compatible families for the overlap coequalizer
diagram of local and overlap sheaves. -/
theorem isCoequalizer (D : DescentData Xᵢ f)
    {G : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (π : ∀ i, localSheaf Xᵢ f D i ⟶ G)
    (hπ : ∀ i j,
      toSmallSheafMap (overlapToLeft Xᵢ f D i j) ≫ π i =
        toSmallSheafMap (overlapToRight Xᵢ f D i j) ≫ π j) :
    ∃! (α : gluedSheaf Xᵢ f D ⟶ G), ∀ i, localToGlued Xᵢ f D i ≫ α = π i := by
  let p := coproductToSmallSheafDesc π
  have hp : (relationFst Xᵢ f D).hom ≫ p.hom =
      (relationSnd Xᵢ f D).hom ≫ p.hom :=
    congrArg (fun k ↦ k.hom) (relation_comp_coproductToSmallSheafDesc Xᵢ f D π hπ)
  let d : gluedPresheaf Xᵢ f D ⟶ G.obj := coequalizer.desc p.hom hp
  let α : gluedSheaf Xᵢ f D ⟶ G :=
    ObjectProperty.homMk (sheafifyTypeULift d G.property)
  have hα : gluedSheafCoproductMap Xᵢ f D ≫ α = p := by
    apply ObjectProperty.hom_ext
    change (coequalizer.π _ _ ≫ toSheafifyTypeU _) ≫
      sheafifyTypeULift d G.property = p.hom
    rw [Category.assoc, toSheafifyTypeU_sheafifyTypeULift]
    exact coequalizer.π_desc _ _
  refine ⟨α, ?_, ?_⟩
  · intro i
    change toSmallSheafMap (coproductι (localFamily Xᵢ f D) i) ≫
      gluedSheafCoproductMap Xᵢ f D ≫ α = π i
    rw [hα]
    exact coproductToSmallSheafDesc_comp π i
  · intro β hβ
    apply gluedSheafCoproductMap_hom_ext Xᵢ f D
    rw [hα]
    apply coproductToSmallSheafDesc_unique π
    intro i
    exact hβ i

/-- The canonical comparison `Vᵢ ⟶ Xᵢ ×_X F` from a component of descent data into the
corresponding fibre of the glued sheaf. -/
def productComparisonInvLeft (D : DescentData Xᵢ f) (i : I) :
    localSpace Xᵢ f D i ⟶ sheafFiber Xᵢ f ((glue Xᵢ f).obj D) i :=
  (pullback.lift (toSmallSheafMap (D.obj i).hom) (localToGlued Xᵢ f D i) sorry).hom

/-- The comparison `Vᵢ ⟶ Xᵢ ×_X F` lies over `Xᵢ`. -/
theorem productComparisonInvLeft_cover (D : DescentData Xᵢ f) (i : I) :
    productComparisonInvLeft Xᵢ f D i ≫
        fiberToCover Xᵢ f ((glue Xᵢ f).obj D) i = (D.obj i).hom := by
  exact congrArg
    (fun k : toSmallSheaf (localSpace Xᵢ f D i) ⟶ toSmallSheaf (Xᵢ i) ↦ k.hom)
    (pullback.lift_fst _ _ _)

/-- The coequalizer-inclusion comparison `Vᵢ ⟶ Xᵢ ×_X gluedSheaf` is an isomorphism. -/
theorem productComparisonInvLeft_isIso (D : DescentData Xᵢ f) (i : I) :
    IsIso (productComparisonInvLeft Xᵢ f D i) := by
  sorry

instance instIsIso_productComparisonInvLeft (D : DescentData Xᵢ f) (i : I) :
    IsIso (productComparisonInvLeft Xᵢ f D i) :=
  productComparisonInvLeft_isIso Xᵢ f D i

/-- The comparison `Xᵢ ×_X F ⟶ Vᵢ` is the inverse of the coequalizer inclusion. -/
def productComparisonHomLeft (D : DescentData Xᵢ f) (i : I) :
    sheafFiber Xᵢ f ((glue Xᵢ f).obj D) i ⟶ localSpace Xᵢ f D i :=
  CategoryTheory.inv (productComparisonInvLeft Xᵢ f D i)

/-- The canonical inverse is a right inverse to the coequalizer inclusion. -/
theorem productComparisonInvLeft_homLeft (D : DescentData Xᵢ f) (i : I) :
    productComparisonInvLeft Xᵢ f D i ≫ productComparisonHomLeft Xᵢ f D i =
      𝟙 _ := by
  exact IsIso.hom_inv_id (productComparisonInvLeft Xᵢ f D i)

/-- The canonical inverse is a left inverse to the coequalizer inclusion. -/
theorem productComparisonHomLeft_invLeft (D : DescentData Xᵢ f) (i : I) :
    productComparisonHomLeft Xᵢ f D i ≫ productComparisonInvLeft Xᵢ f D i =
      𝟙 _ := by
  exact IsIso.inv_hom_id (productComparisonInvLeft Xᵢ f D i)

/-- The comparison `Xᵢ ×_X F ⟶ Vᵢ` lies over `Xᵢ`. -/
theorem productComparisonHomLeft_cover (D : DescentData Xᵢ f) (i : I) :
    productComparisonHomLeft Xᵢ f D i ≫ (D.obj i).hom =
      fiberToCover Xᵢ f ((glue Xᵢ f).obj D) i := by
  rw [← productComparisonInvLeft_cover Xᵢ f D i]
  change inv (productComparisonInvLeft Xᵢ f D i) ≫
    (productComparisonInvLeft Xᵢ f D i ≫ _) = _
  simp

/-- The comparison identifying `Vᵢ` with `Xᵢ ×_X F`, as an isomorphism over `Xᵢ`. -/
def productIso (D : DescentData Xᵢ f) (i : I) :
    D.obj i ≅ ((fromSheaf Xᵢ f).obj ((glue Xᵢ f).obj D)).obj i :=
  Over.isoMk
    { hom := productComparisonInvLeft Xᵢ f D i
      inv := productComparisonHomLeft Xᵢ f D i
      hom_inv_id := @IsIso.hom_inv_id _ _ _ _ _
        (instIsIso_productComparisonInvLeft Xᵢ f D i)
      inv_hom_id := @IsIso.inv_hom_id _ _ _ _ _
        (instIsIso_productComparisonInvLeft Xᵢ f D i) }
    (productComparisonInvLeft_cover Xᵢ f D i)

/-- The forward map of `productIso` is the coequalizer inclusion of the component
space into the fibre product. -/
theorem productIso_hom (D : DescentData Xᵢ f) (i : I) :
    (productIso Xᵢ f D i).hom =
      Over.homMk (productComparisonInvLeft Xᵢ f D i)
        (productComparisonInvLeft_cover Xᵢ f D i) :=
  rfl

/-- The inverse map of `productIso` is the inverse of the coequalizer inclusion. -/
theorem productIso_inv (D : DescentData Xᵢ f) (i : I) :
    (productIso Xᵢ f D i).inv =
      Over.homMk (productComparisonHomLeft Xᵢ f D i)
        (productComparisonHomLeft_cover Xᵢ f D i) := by
  apply Over.OverMorphism.ext
  rfl

/-- The coproduct of the restricted fibres `Xᵢ ×_X F` maps to `F` by the second
projections. -/
def sheafCounitFromCoproduct (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    toSmallSheaf (localCoproduct Xᵢ f ((fromSheaf Xᵢ f).obj F)) ⟶ F.obj.left :=
  coproductToSmallSheafDesc (fun i ↦ fiberToSheaf Xᵢ f F i)

/-- The restricted fibres jointly cover `F` locally on the scheme fppf site. -/
theorem sheafCounitFromCoproduct_isLocallySurjective
    (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (sheafCounitFromCoproduct Xᵢ f F).hom := by
  constructor
  intro T t
  apply (Scheme.fppfTopology.over S).superset_covering _
    (Presheaf.imageSieve_mem (Scheme.fppfTopology.over S)
      (sheafCoproductDesc Xᵢ f) (F.obj.hom.hom.app (op T) t))
  intro U g hg
  obtain ⟨w, hw⟩ := hg
  obtain ⟨⟨i⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op U))
      (coproductIsCoproduct (fun i ↦ (Xᵢ i).functorOfPoints))) w
  have hbase : (f i).app (op U) x =
      F.obj.hom.hom.app (op U) (F.obj.left.obj.map g.op t) := by
    rw [← hx] at hw
    have hi := ConcreteCategory.congr_hom (NatTrans.congr_app
      (Sigma.ι_desc (f := fun i ↦ (Xᵢ i).functorOfPoints)
        (P := X.functorOfPoints) (fun i ↦ f i) i) (op U)) x
    exact hi.symm.trans (hw.trans (F.obj.hom.hom.naturality_apply g.op t).symm)
  obtain ⟨z, hz, hzt⟩ := exists_sheafFiber_section Xᵢ f F i (op U) x
    (F.obj.left.obj.map g.op t) hbase
  refine ⟨(coproductι (localFamily Xᵢ f ((fromSheaf Xᵢ f).obj F)) i).app (op U) z, ?_⟩
  have hi := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun k ↦ k.hom)
      (coproductToSmallSheafDesc_comp (fun i ↦ fiberToSheaf Xᵢ f F i) i)) (op U)) z
  exact hi.trans hzt

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- On a restricted descent datum, the overlap comparison preserves the `F` coordinate. -/
theorem overlapToRight_fiberToSheaf (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i j : I) :
    toSmallSheafMap (overlapToRight Xᵢ f ((fromSheaf Xᵢ f).obj F) i j) ≫
        fiberToSheaf Xᵢ f F j =
      toSmallSheafMap (overlapToLeft Xᵢ f ((fromSheaf Xᵢ f).obj F) i j) ≫
        fiberToSheaf Xᵢ f F i := by
  let D := (fromSheaf Xᵢ f).obj F
  have h := fromSheafHom_fiberToSheaf Xᵢ f F
    (overlapToLocalCover Xᵢ f D i j) (overlapToCover Xᵢ f D i j)
    (overlapToCover_comp Xᵢ f D i j).symm
  change toSmallSheafMap (overlapTaut Xᵢ f D i j) ≫
    (toSmallSheafMap (fromSheafHomLeft Xᵢ f F
        (overlapToLocalCover Xᵢ f D i j) (overlapToCover Xᵢ f D i j)
        (overlapToCover_comp Xᵢ f D i j).symm ≫
        overPullbackFst (overlapToCover Xᵢ f D i j)
          (Over.mk (fiberToCover Xᵢ f F j))) ≫ fiberToSheaf Xᵢ f F j) = _
  rw [h]
  have ht : overlapTaut Xᵢ f D i j ≫
      overPullbackFst (overlapToLocalCover Xᵢ f D i j) (D.obj i) =
        overlapToLeft Xᵢ f D i j :=
    AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst _ _ _ _ _
  change toSmallSheafMap (overlapTaut Xᵢ f D i j ≫
    overPullbackFst (overlapToLocalCover Xᵢ f D i j) (D.obj i)) ≫
      fiberToSheaf Xᵢ f F i = _
  rw [ht]

-- Local declaration justification (metaprogramming implementation): make the private
-- compatibility proof available inside exposed constructors while retaining its private name.
set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The family of restricted sheaves `Xᵢ ×_X F` coequalizes after mapping to `F`. -/
private theorem fiberToSheaf_coequalizes (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    (relationFst Xᵢ f ((fromSheaf Xᵢ f).obj F)).hom ≫
        (sheafCounitFromCoproduct Xᵢ f F).hom =
      (relationSnd Xᵢ f ((fromSheaf Xᵢ f).obj F)).hom ≫
        (sheafCounitFromCoproduct Xᵢ f F).hom := by
  let D := (fromSheaf Xᵢ f).obj F
  have hf (ij : I × I) :
      toSmallSheafMap (coproductι (overlapFamily Xᵢ f D) ij) ≫
        relationFst Xᵢ f D =
      toSmallSheafMap (overlapToLeft Xᵢ f D ij.1 ij.2 ≫
        coproductι (localFamily Xᵢ f D) ij.1) := by
    apply ObjectProperty.hom_ext
    exact coproductι_desc _ ij
  have hs (ij : I × I) :
      toSmallSheafMap (coproductι (overlapFamily Xᵢ f D) ij) ≫
        relationSnd Xᵢ f D =
      toSmallSheafMap (overlapToRight Xᵢ f D ij.1 ij.2 ≫
        coproductι (localFamily Xᵢ f D) ij.2) := by
    apply ObjectProperty.hom_ext
    exact coproductι_desc _ ij
  have he : relationFst Xᵢ f D ≫ sheafCounitFromCoproduct Xᵢ f F =
      relationSnd Xᵢ f D ≫ sheafCounitFromCoproduct Xᵢ f F := by
    apply Eq.trans (coproductToSmallSheafDesc_unique
      (G := overlapFamily Xᵢ f D) (P := F.obj.left)
      (fun ij ↦ toSmallSheafMap (overlapToLeft Xᵢ f D ij.1 ij.2) ≫
        fiberToSheaf Xᵢ f F ij.1)
      (relationFst Xᵢ f D ≫ sheafCounitFromCoproduct Xᵢ f F) ?_)
    symm
    apply coproductToSmallSheafDesc_unique
      (G := overlapFamily Xᵢ f D) (P := F.obj.left)
    · intro ij
      rw [← Category.assoc, hs]
      change toSmallSheafMap (overlapToRight Xᵢ f D ij.1 ij.2) ≫
        (toSmallSheafMap (coproductι (localFamily Xᵢ f D) ij.2) ≫
          coproductToSmallSheafDesc _) = _
      rw [coproductToSmallSheafDesc_comp]
      exact overlapToRight_fiberToSheaf Xᵢ f F ij.1 ij.2
    · intro ij
      rw [← Category.assoc, hf]
      change toSmallSheafMap (overlapToLeft Xᵢ f D ij.1 ij.2) ≫
        (toSmallSheafMap (coproductι (localFamily Xᵢ f D) ij.1) ≫
          coproductToSmallSheafDesc _) = _
      rw [coproductToSmallSheafDesc_comp]
  exact congrArg (fun k ↦ k.hom) he

theorem fiberToSheaf_coequalizes_sheaf (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    relationFst Xᵢ f ((fromSheaf Xᵢ f).obj F) ≫ sheafCounitFromCoproduct Xᵢ f F =
      relationSnd Xᵢ f ((fromSheaf Xᵢ f).obj F) ≫ sheafCounitFromCoproduct Xᵢ f F := by
  apply ObjectProperty.hom_ext
  exact fiberToSheaf_coequalizes Xᵢ f F

/-- The kernel pair of the coproduct counit.  This is kept as the categorical
pullback in the sheaf category, so its two projections are canonical. -/
def sheafCounitKernelPair (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  pullback (sheafCounitFromCoproduct Xᵢ f F)
    (sheafCounitFromCoproduct Xᵢ f F)

/-- The canonical overlap map into the kernel pair of the coproduct counit. -/
def overlapToSheafCounitKernelPair (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    toSmallSheaf (overlapCoproduct Xᵢ f ((fromSheaf Xᵢ f).obj F)) ⟶
      sheafCounitKernelPair Xᵢ f F :=
  pullback.lift
    (relationFst Xᵢ f ((fromSheaf Xᵢ f).obj F))
    (relationSnd Xᵢ f ((fromSheaf Xᵢ f).obj F))
    (fiberToSheaf_coequalizes_sheaf Xᵢ f F)

/-- The first kernel-pair projection of the overlap map is `relationFst`. -/
theorem overlapToSheafCounitKernelPair_fst (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    overlapToSheafCounitKernelPair Xᵢ f F ≫
        pullback.fst (sheafCounitFromCoproduct Xᵢ f F)
          (sheafCounitFromCoproduct Xᵢ f F) =
      relationFst Xᵢ f ((fromSheaf Xᵢ f).obj F) :=
  pullback.lift_fst _ _ _

/-- The second kernel-pair projection of the overlap map is `relationSnd`. -/
theorem overlapToSheafCounitKernelPair_snd (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    overlapToSheafCounitKernelPair Xᵢ f F ≫
        pullback.snd (sheafCounitFromCoproduct Xᵢ f F)
          (sheafCounitFromCoproduct Xᵢ f F) =
      relationSnd Xᵢ f ((fromSheaf Xᵢ f).obj F) :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The overlap comparison lies over the right covering member. -/
theorem overlapToRight_cover (D : DescentData Xᵢ f) (i j : I) :
    overlapToRight Xᵢ f D i j ≫ (D.obj j).hom =
      overlapToCover Xᵢ f D i j := by
  unfold overlapToRight
  simp only [Category.assoc, overPullback_condition]
  erw [← Category.assoc _ (overPullbackSnd _ _) _, Over.w]
  have ht : overlapTaut Xᵢ f D i j ≫
      overPullbackSnd (overlapToLocalCover Xᵢ f D i j) (D.obj i) = 𝟙 _ :=
    AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd _ _ _ _ _
  erw [← Category.assoc, ht, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Equal `F` coordinates give a section of the specified overlap. -/
theorem exists_overlap_section (F : LocallyAlgebraicSpaceAlong Xᵢ f) (i j : I)
    (T : (Over S)ᵒᵖ) (x : (sheafFiber Xᵢ f F i).functorOfPoints.obj T)
    (y : (sheafFiber Xᵢ f F j).functorOfPoints.obj T)
    (h : (fiberToSheaf Xᵢ f F i).hom.app T x =
      (fiberToSheaf Xᵢ f F j).hom.app T y) :
    ∃ z : (overlapSpace Xᵢ f ((fromSheaf Xᵢ f).obj F) i j).functorOfPoints.obj T,
      (overlapToLeft Xᵢ f ((fromSheaf Xᵢ f).obj F) i j).app T z = x ∧
      (overlapToRight Xᵢ f ((fromSheaf Xᵢ f).obj F) i j).app T z = y := by
  let D := (fromSheaf Xᵢ f).obj F
  let a : (sheafFiber Xᵢ f F i).functorOfPoints ⟶ X.functorOfPoints :=
    localToX Xᵢ f D i
  let b : (Xᵢ j).functorOfPoints ⟶ X.functorOfPoints := f j
  have hab : a.app T x = b.app T ((fiberToCover Xᵢ f F j).app T y) := by
    have hi := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun k ↦ k.hom) (fiber_comp Xᵢ f F i)) T) x
    have hj := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun k ↦ k.hom) (fiber_comp Xᵢ f F j)) T) y
    exact hi.trans ((congrArg (F.obj.hom.hom.app T) h).trans hj.symm)
  let hc := isLimitOfHasPullbackOfPreservesLimit
    ((evaluation (Over S)ᵒᵖ (Type u)).obj T) a b
  let z := (PullbackCone.IsLimit.equivPullbackObj hc).symm
    ⟨⟨x, (fiberToCover Xᵢ f F j).app T y⟩, hab⟩
  have hz : (overlapToLeft Xᵢ f D i j).app T z = x :=
    PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst hc _
  have hz' : (overlapToCover Xᵢ f D i j).app T z =
      (fiberToCover Xᵢ f F j).app T y :=
    PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd hc _
  refine ⟨z, hz, ?_⟩
  let E := sheafToPresheaf (Scheme.fppfTopology.over S) (Type u) ⋙
    (evaluation (Over S)ᵒᵖ (Type u)).obj T
  apply PullbackCone.IsLimit.type_ext
    (isLimitOfHasPullbackOfPreservesLimit E (toSmallSheafMap (f j)) F.obj.hom)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (overlapToRight_cover Xᵢ f D i j) T) z).trans hz'
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun k ↦ k.hom) (overlapToRight_fiberToSheaf Xᵢ f F i j)) T) z).trans
        ((congrArg ((fiberToSheaf Xᵢ f F i).hom.app T) hz).trans h)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The coproduct presheaf of the summands covers the actual algebraic-space coproduct. -/
theorem coproductInclusions_isLocallySurjective (G : I → AlgebraicSpace S) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (sheafCoproductDesc G (coproductι G)) := by
  constructor
  intro T t
  obtain ⟨U, g, hg, ht⟩ := toSmallSheaf_coproduct_locally_from_summand G t
  apply (Scheme.fppfTopology.over S).superset_covering _ hg
  intro V k hk
  obtain ⟨j, a, rfl⟩ := Sieve.ofArrows.exists hk
  obtain ⟨i, x, hx⟩ := ht j
  apply (Presheaf.imageSieve (sheafCoproductDesc G (coproductι G)) t).downward_closed
    ?_ a
  refine ⟨(Sigma.ι (fun i ↦ (G i).functorOfPoints) i).app _ x, ?_⟩
  have hi := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Sigma.ι_desc (f := fun i ↦ (G i).functorOfPoints)
      (P := (coproduct G).functorOfPoints) (fun i ↦ coproductι G i) i) _) x
  exact hi.trans hx

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The overlap coproduct locally generates the kernel pair of the counit. -/
theorem overlapToSheafCounitKernelPair_isLocallySurjective
    (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (overlapToSheafCounitKernelPair Xᵢ f F).hom := by
  let D := (fromSheaf Xᵢ f).obj F
  let G := localFamily Xᵢ f D
  let c := sheafCounitFromCoproduct Xᵢ f F
  let p := pullback.fst c c
  let q := pullback.snd c c
  let d := sheafCoproductDesc G (coproductι G)
  letI : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) d :=
    coproductInclusions_isLocallySurjective G
  constructor
  intro T t
  apply (Scheme.fppfTopology.over S).superset_covering _
    ((Scheme.fppfTopology.over S).intersection_covering
      (Presheaf.imageSieve_mem _ d (p.hom.app (op T) t))
      (Presheaf.imageSieve_mem _ d (q.hom.app (op T) t)))
  intro U g hg
  obtain ⟨w, hw⟩ := hg.1
  obtain ⟨w', hw'⟩ := hg.2
  obtain ⟨⟨i⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op U))
      (coproductIsCoproduct (fun i ↦ (G i).functorOfPoints))) w
  obtain ⟨⟨j⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op U))
      (coproductIsCoproduct (fun i ↦ (G i).functorOfPoints))) w'
  have hι (k : I) (v : (G k).functorOfPoints.obj (op U)) :
      d.app _ ((Sigma.ι (fun i ↦ (G i).functorOfPoints) k).app _ v) =
        (coproductι G k).app _ v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (Sigma.ι_desc (f := fun i ↦ (G i).functorOfPoints)
        (P := (coproduct G).functorOfPoints) (fun i ↦ coproductι G i) k) _) v
  have hp : (coproductι G i).app _ x =
      p.hom.app _ ((sheafCounitKernelPair Xᵢ f F).obj.map g.op t) := by
    erw [← hx] at hw
    exact (hι i x).symm.trans (hw.trans (p.hom.naturality_apply g.op t).symm)
  have hq : (coproductι G j).app _ y =
      q.hom.app _ ((sheafCounitKernelPair Xᵢ f F).obj.map g.op t) := by
    erw [← hy] at hw'
    exact (hι j y).symm.trans (hw'.trans (q.hom.naturality_apply g.op t).symm)
  have hcι (k : I) (v : (G k).functorOfPoints.obj (op U)) :
      c.hom.app _ ((coproductι G k).app _ v) =
        (fiberToSheaf Xᵢ f F k).hom.app _ v :=
    coproductToSmallSheafDesc_single (G := G) (P := F.obj.left)
      (fun i ↦ fiberToSheaf Xᵢ f F i) U k v
  have hF : (fiberToSheaf Xᵢ f F i).hom.app _ x =
      (fiberToSheaf Xᵢ f F j).hom.app _ y := by
    erw [← hcι i x, ← hcι j y, hp, hq]
    have hcond : p ≫ c = q ≫ c := pullback.condition (f := c) (g := c)
    have hcond' : p.hom ≫ c.hom = q.hom ≫ c.hom :=
      congrArg (fun m : sheafCounitKernelPair Xᵢ f F ⟶ F.obj.left ↦ m.hom) hcond
    exact congrArg
      (fun m : (sheafCounitKernelPair Xᵢ f F).obj ⟶ F.obj.left.obj ↦
        m.app (op U) ((sheafCounitKernelPair Xᵢ f F).obj.map g.op t)) hcond'
  obtain ⟨z, hz, hz'⟩ := exists_overlap_section Xᵢ f F i j (op U) x y hF
  let a := coproductι (overlapFamily Xᵢ f D) (i, j)
  refine ⟨a.app (op U) z, ?_⟩
  let E := sheafToPresheaf (Scheme.fppfTopology.over S) (Type u) ⋙
    (evaluation (Over S)ᵒᵖ (Type u)).obj (op U)
  apply PullbackCone.IsLimit.type_ext (isLimitOfHasPullbackOfPreservesLimit E c c)
  · have hrel : a ≫ (relationFst Xᵢ f D).hom =
        overlapToLeft Xᵢ f D i j ≫ coproductι G i := coproductι_desc _ (i, j)
    have hproj := congrArg
      (fun m : toSmallSheaf (overlapCoproduct Xᵢ f D) ⟶
        toSmallSheaf (localCoproduct Xᵢ f D) ↦ m.hom)
      (overlapToSheafCounitKernelPair_fst Xᵢ f F)
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app hproj (op U))
      (a.app (op U) z)
    have he' := ConcreteCategory.congr_hom (NatTrans.congr_app hrel (op U)) z
    exact he.trans (he'.trans ((congrArg ((coproductι G i).app (op U)) hz).trans hp))
  · have hrel : a ≫ (relationSnd Xᵢ f D).hom =
        overlapToRight Xᵢ f D i j ≫ coproductι G j := coproductι_desc _ (i, j)
    have hproj := congrArg
      (fun m : toSmallSheaf (overlapCoproduct Xᵢ f D) ⟶
        toSmallSheaf (localCoproduct Xᵢ f D) ↦ m.hom)
      (overlapToSheafCounitKernelPair_snd Xᵢ f F)
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app hproj (op U))
      (a.app (op U) z)
    have he' := ConcreteCategory.congr_hom (NatTrans.congr_app hrel (op U)) z
    exact he.trans (he'.trans ((congrArg ((coproductι G j).app (op U)) hz').trans hq))

-- Local declaration justification (metaprogramming implementation): the exposed map uses
-- a private compatibility theorem only in its proof field, without publishing proof-only API.
set_option backward.privateInPublic true in
/-- The presheaf comparison from the coequalizer of restricted descent data to `F`. -/
def sheafCounitPresheaf (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    gluedPresheaf Xᵢ f ((fromSheaf Xᵢ f).obj F) ⟶ F.obj.left.obj :=
  coequalizer.desc (sheafCounitFromCoproduct Xᵢ f F).hom
    (fiberToSheaf_coequalizes Xᵢ f F)

/-- The coequalizer comparison from the glued sheaf of a restricted sheaf to the original
sheaf. -/
def sheafCounitHomLeft (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    gluedSheaf Xᵢ f ((fromSheaf Xᵢ f).obj F) ⟶ F.obj.left :=
  ObjectProperty.homMk (sheafifyTypeULift (sheafCounitPresheaf Xᵢ f F) F.obj.left.property)

-- Local declaration justification (metaprogramming implementation): make the private
-- compatibility proof available inside exposed constructors while retaining its private name.
set_option backward.privateInPublic true in
/-- The coequalizer comparison of a restricted sheaf lies over `toSmallSheaf X`. -/
private theorem sheafCounitHomLeft_over (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    sheafCounitHomLeft Xᵢ f F ≫ F.obj.hom =
      gluedToX Xᵢ f ((fromSheaf Xᵢ f).obj F) :=
  sorry

-- Local declaration justification (metaprogramming implementation): the exposed map uses
-- a private compatibility theorem only in its proof field, without publishing proof-only API.
set_option backward.privateInPublic true in
/-- The counit component as a morphism of sheaves over `X`. -/
def sheafCounitHom (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    (glue Xᵢ f).obj ((fromSheaf Xᵢ f).obj F) ⟶ F :=
  ObjectProperty.homMk
    (Over.homMk (sheafCounitHomLeft Xᵢ f F) (sheafCounitHomLeft_over Xᵢ f F))

/-- The left map of `sheafCounitHom` is the coequalizer comparison. -/
theorem sheafCounitHom_left (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    (sheafCounitHom Xᵢ f F).hom.left = sheafCounitHomLeft Xᵢ f F :=
  rfl

/-- The specified counit extends the coproduct of the fibre projections. -/
theorem gluedSheafCoproductMap_sheafCounitHomLeft
    (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    gluedSheafCoproductMap Xᵢ f ((fromSheaf Xᵢ f).obj F) ≫
      sheafCounitHomLeft Xᵢ f F = sheafCounitFromCoproduct Xᵢ f F := by
  apply ObjectProperty.hom_ext
  change (coequalizer.π _ _ ≫ toSheafifyTypeU _) ≫
    sheafifyTypeULift (sheafCounitPresheaf Xᵢ f F) F.obj.left.property = _
  rw [Category.assoc, toSheafifyTypeU_sheafifyTypeULift]
  exact coequalizer.π_desc _ _

set_option backward.isDefEq.respectTransparency false in
/-- Local surjectivity of the fibres and of the overlap-to-kernel-pair map
identifies the specified sheaf coequalizer with the original sheaf. -/
theorem sheafCounitHomLeft_isIso (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    IsIso (sheafCounitHomLeft Xᵢ f F) := by
  let D := (fromSheaf Xᵢ f).obj F
  let c := sheafCounitFromCoproduct Xᵢ f F
  let q := gluedSheafCoproductMap Xᵢ f D
  let e := overlapToSheafCounitKernelPair Xᵢ f F
  let h := sheafCounitHomLeft Xᵢ f F
  letI : Sheaf.IsLocallySurjective c :=
    sheafCounitFromCoproduct_isLocallySurjective Xᵢ f F
  letI : Sheaf.IsLocallySurjective e :=
    overlapToSheafCounitKernelPair_isLocallySurjective Xᵢ f F
  have hk : pullback.fst c c ≫ q = pullback.snd c c ≫ q := by
    apply (cancel_epi e).mp
    rw [← Category.assoc, ← Category.assoc,
      overlapToSheafCounitKernelPair_fst, overlapToSheafCounitKernelPair_snd]
    exact gluedSheafCoproductMap_coequalizes Xᵢ f D
  letI : IsRegularEpi c := IsRegularEpiCategory.regularEpiOfEpi c
  let hc := isColimitCoforkOfEffectiveEpi c _ (pullback.isLimit c c)
  let r : F.obj.left ⟶ gluedSheaf Xᵢ f D := Cofork.IsColimit.desc hc q hk
  have hr : c ≫ r = q := Cofork.IsColimit.π_desc' hc q hk
  have hqh : q ≫ h = c := gluedSheafCoproductMap_sheafCounitHomLeft Xᵢ f F
  have hrh : r ≫ h = 𝟙 _ := by
    apply (cancel_epi c).mp
    rw [← Category.assoc, hr, hqh, Category.comp_id]
  have hhr : h ≫ r = 𝟙 _ := by
    obtain ⟨α, hα, hu⟩ := isCoequalizer Xᵢ f D
      (fun i ↦ localToGlued Xᵢ f D i) (relation_comp_localToGlued Xᵢ f D)
    apply (hu (h ≫ r) ?_).trans (hu (𝟙 _) ?_).symm
    · intro i
      change (toSmallSheafMap (coproductι (localFamily Xᵢ f D) i) ≫ q) ≫
        (h ≫ r) = toSmallSheafMap (coproductι (localFamily Xᵢ f D) i) ≫ q
      rw [Category.assoc, ← Category.assoc q, hqh, hr]
    · intro i
      exact Category.comp_id _
  exact ⟨⟨r, hhr, hrh⟩⟩

instance instIsIso_sheafCounitHomLeft (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    IsIso (sheafCounitHomLeft Xᵢ f F) :=
  sheafCounitHomLeft_isIso Xᵢ f F

/-- The inverse comparison reconstructing a sheaf from the sheaf coequalizer of its
restricted descent data. -/
def sheafCounitInvLeft (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    F.obj.left ⟶ gluedSheaf Xᵢ f ((fromSheaf Xᵢ f).obj F) :=
  CategoryTheory.inv (sheafCounitHomLeft Xᵢ f F)

/-- The inverse counit map is a left inverse to the counit comparison. -/
theorem sheafCounitInvLeft_homLeft (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    sheafCounitInvLeft Xᵢ f F ≫ sheafCounitHomLeft Xᵢ f F = 𝟙 _ := by
  change inv (sheafCounitHomLeft Xᵢ f F) ≫ sheafCounitHomLeft Xᵢ f F = _
  exact IsIso.inv_hom_id (sheafCounitHomLeft Xᵢ f F)

/-- The counit comparison is a right inverse to the inverse counit map. -/
theorem sheafCounitHomLeft_invLeft (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    sheafCounitHomLeft Xᵢ f F ≫ sheafCounitInvLeft Xᵢ f F = 𝟙 _ := by
  change sheafCounitHomLeft Xᵢ f F ≫ inv (sheafCounitHomLeft Xᵢ f F) = _
  exact IsIso.hom_inv_id (sheafCounitHomLeft Xᵢ f F)

-- Local declaration justification (metaprogramming implementation): make the private
-- compatibility proof available inside exposed constructors while retaining its private name.
set_option backward.privateInPublic true in
/-- The inverse counit component reconstructing a sheaf from its restricted descent data. -/
private theorem sheafCounitInvLeft_over (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    sheafCounitInvLeft Xᵢ f F ≫ gluedToX Xᵢ f ((fromSheaf Xᵢ f).obj F) =
      F.obj.hom := by
  rw [← sheafCounitHomLeft_over Xᵢ f F]
  change inv (sheafCounitHomLeft Xᵢ f F) ≫
    (sheafCounitHomLeft Xᵢ f F ≫ _) = _
  simp

-- Local declaration justification (metaprogramming implementation): the exposed map uses
-- a private compatibility theorem only in its proof field, without publishing proof-only API.
set_option backward.privateInPublic true in
/-- The inverse counit component as a morphism of sheaves over `X`. -/
def sheafCounitInv (F : LocallyAlgebraicSpaceAlong Xᵢ f) :
    F ⟶ (glue Xᵢ f).obj ((fromSheaf Xᵢ f).obj F) :=
  ObjectProperty.homMk
    (Over.homMk (sheafCounitInvLeft Xᵢ f F) (sheafCounitInvLeft_over Xᵢ f F))

/-- The unit component sending descent data to the descent data of its glued sheaf. -/
def sheafUnitHom (D : DescentData Xᵢ f) :
    D ⟶ (fromSheaf Xᵢ f).obj ((glue Xᵢ f).obj D) where
  hom i := (productIso Xᵢ f D i).hom
  comm := sorry

/-- The inverse unit component recovering descent data from the glued sheaf. -/
def sheafUnitInv (D : DescentData Xᵢ f) :
    (fromSheaf Xᵢ f).obj ((glue Xᵢ f).obj D) ⟶ D where
  hom i := (productIso Xᵢ f D i).inv
  comm := sorry

/-- The unit isomorphism of algebraic-space sheaf descent. -/
def sheafUnitIso :
    𝟭 (DescentData Xᵢ f) ≅ glue Xᵢ f ⋙ fromSheaf Xᵢ f :=
  NatIso.ofComponents
    (fun D ↦
      { hom := sheafUnitHom Xᵢ f D
        inv := sheafUnitInv Xᵢ f D
        hom_inv_id := sorry
        inv_hom_id := sorry })
    sorry

/-- The counit isomorphism of algebraic-space sheaf descent. -/
def sheafCounitIso :
    fromSheaf Xᵢ f ⋙ glue Xᵢ f ≅ 𝟭 (LocallyAlgebraicSpaceAlong Xᵢ f) :=
  NatIso.ofComponents
    (fun F ↦
      { hom := sheafCounitHom Xᵢ f F
        inv := sheafCounitInv Xᵢ f F
        hom_inv_id := sorry
        inv_hom_id := sorry })
    sorry

/-- Descent data relative to an fppf covering of algebraic spaces are equivalent to
sheaves on `(Sch/S)_fppf` over `X` whose pullbacks along the covering are algebraic
spaces. -/
def sheafEquivalence : DescentData Xᵢ f ≌ LocallyAlgebraicSpaceAlong Xᵢ f :=
  CategoryTheory.Equivalence.mk (glue Xᵢ f) (fromSheaf Xᵢ f)
    (sheafUnitIso Xᵢ f) (sheafCounitIso Xᵢ f)

/-- The forward functor of `sheafEquivalence` is gluing of descent data. -/
theorem sheafEquivalence_functor :
    (sheafEquivalence Xᵢ f).functor = glue Xᵢ f :=
  rfl

/-- The inverse functor of `sheafEquivalence` restricts sheaves along the covering. -/
theorem sheafEquivalence_inverse :
    (sheafEquivalence Xᵢ f).inverse = fromSheaf Xᵢ f :=
  rfl

/-- Gluing of algebraic-space descent data along an fppf covering is an equivalence. -/
instance glueIsEquivalence : (glue Xᵢ f).IsEquivalence :=
  (sheafEquivalence Xᵢ f).isEquivalence_functor

/-- The sheaf glued from a descent datum is an algebraic space if and only if the
descent datum is effective. -/
theorem isAlgebraicSpace_iff_effective (D : DescentData Xᵢ f) :
    IsAlgebraicSpace (gluedSheaf Xᵢ f D).obj ↔ D.IsEffective :=
  sorry

end DescentData

end AlgebraicGeometry.AlgebraicSpace
