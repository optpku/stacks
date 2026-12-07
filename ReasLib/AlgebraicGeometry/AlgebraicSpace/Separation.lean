module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Separation

/-!
# Separation conditions on algebraic spaces and their morphisms

An algebraic space or a morphism of algebraic spaces is separated, locally separated,
or quasi-separated according as its diagonal is a representable closed immersion,
a representable immersion, or a representable quasi-compact morphism. Zariski-local
quasi-separatedness is expressed by a covering by quasi-separated open subspaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u w

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicSpace

/-- The diagonal morphism of an algebraic space, as the binary product diagonal of its functor of
points. -/
abbrev diag {S : Scheme.{u}} (F : AlgebraicSpace S) :
    F.functorOfPoints ⟶ F.functorOfPoints ⨯ F.functorOfPoints :=
  Limits.diag F.functorOfPoints

/-- The diagonal of an algebraic space is the product diagonal of its functor of points. -/
theorem diag_def {S : Scheme.{u}} (F : AlgebraicSpace S) :
    diag F = Limits.diag F.functorOfPoints :=
  rfl

/-- The identity family on an algebraic space is a Zariski covering. -/
theorem isZariskiCover_id {S : Scheme.{u}} (F : AlgebraicSpace S) :
    IsZariskiCover F (fun _ : PUnit.{u + 1} ↦ F) (fun _ : PUnit.{u + 1} ↦ 𝟙 F) :=
  (ZariskiCover.id F).isZariskiCover

/-- An algebraic space is separated over its base if the diagonal is a closed immersion. -/
@[mk_iff]
class IsSeparated {S : Scheme.{u}} (F : AlgebraicSpace S) : Prop where
  /-- The diagonal is a representable closed immersion. -/
  isClosedImmersion_diagonal : (MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion)).presheaf (diag F)

/-- An algebraic space is locally separated over its base if the diagonal is an immersion. This
does not include quasi-separatedness. -/
@[mk_iff]
class IsLocallySeparated {S : Scheme.{u}} (F : AlgebraicSpace S) : Prop where
  /-- The diagonal is a representable immersion. -/
  isImmersion_diagonal : (MorphismProperty.over (@AlgebraicGeometry.IsImmersion)).presheaf (diag F)

/-- An algebraic space is quasi-separated over its base if the diagonal is quasi-compact. -/
@[mk_iff]
class IsQuasiSeparated {S : Scheme.{u}} (F : AlgebraicSpace S) : Prop where
  /-- The diagonal is a representable quasi-compact morphism. -/
  quasiCompact_diagonal : (MorphismProperty.over (@QuasiCompact)).presheaf (diag F)

/-- An algebraic space is Zariski locally quasi-separated over its base if it admits a Zariski
covering by quasi-separated open subspaces. -/
@[mk_iff]
class IsZariskiLocallyQuasiSeparated {S : Scheme.{u}} (F : AlgebraicSpace S) : Prop where
  /-- There is a Zariski covering by quasi-separated algebraic spaces. -/
  exists_zariskiCover : ∃ (I : Type u) (_ : Small.{u} I) (Fi : I → AlgebraicSpace S)
    (ι : ∀ i, Fi i ⟶ F), IsZariskiCover F Fi ι ∧ ∀ i, IsQuasiSeparated (Fi i)

/-- The algebraic space represented by a separated scheme over its base is separated. -/
instance instIsSeparated_ofOver {S : Scheme.{u}} (T : CategoryTheory.Over S)
    [AlgebraicGeometry.IsSeparated T.hom] : IsSeparated (ofOver T) := by
  letI : (over (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})
      (X := S)).IsStableUnderBaseChange :=
    ⟨fun sq hg ↦ MorphismProperty.of_isPullback
      (P := (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u}))
      (sq.map (Over.forget S)) hg⟩
  have hd : AlgebraicGeometry.IsClosedImmersion (Limits.diag T).left := by
    have he : (Limits.diag T).left ≫ (Over.prodLeftIsoPullback T T).hom =
        pullback.diagonal T.hom := by
      apply pullback.hom_ext <;> simp [← Over.comp_left, Limits.diag]
    apply (MorphismProperty.cancel_right_of_respectsIso
      (@AlgebraicGeometry.IsClosedImmersion) _ (Over.prodLeftIsoPullback T T).hom).mp
    rw [he]
    infer_instance
  have hp : (over (@AlgebraicGeometry.IsClosedImmersion)).presheaf
      (yoneda.map (Limits.diag T)) := MorphismProperty.relative_map hd
  have he : yoneda.map (Limits.diag T) ≫ prodComparison yoneda T T =
      Limits.diag (yoneda.obj T) := by
    apply prod.hom_ext <;> simp [← Functor.map_comp, Limits.diag]
  constructor
  change (over (@AlgebraicGeometry.IsClosedImmersion)).presheaf
    (Limits.diag (yoneda.obj T))
  rw [← he]
  exact (MorphismProperty.cancel_right_of_respectsIso
    (over (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})).presheaf
    _ _).mpr hp

/-- A separated algebraic space is locally separated. -/
instance (priority := 900) instIsLocallySeparated {S : Scheme.{u}} (F : AlgebraicSpace S)
    [IsSeparated F] : IsLocallySeparated F := by
  refine ⟨MorphismProperty.relative_monotone ?_ _ (IsSeparated.isClosedImmersion_diagonal (F := F))⟩
  intro A B g hg
  letI : AlgebraicGeometry.IsClosedImmersion g.left := hg
  change AlgebraicGeometry.IsImmersion g.left
  infer_instance

/-- A separated algebraic space is quasi-separated. -/
instance (priority := 900) instIsQuasiSeparated {S : Scheme.{u}} (F : AlgebraicSpace S)
    [IsSeparated F] : IsQuasiSeparated F := by
  refine ⟨MorphismProperty.relative_monotone ?_ _ (IsSeparated.isClosedImmersion_diagonal (F := F))⟩
  intro A B g hg
  letI : AlgebraicGeometry.IsClosedImmersion g.left := hg
  change QuasiCompact g.left
  infer_instance

/-- A quasi-separated algebraic space is Zariski locally quasi-separated, via the singleton
covering. -/
instance (priority := 900) instIsZariskiLocallyQuasiSeparated {S : Scheme.{u}}
    (F : AlgebraicSpace S) [IsQuasiSeparated F] : IsZariskiLocallyQuasiSeparated F :=
  ⟨⟨PUnit.{u + 1}, inferInstance, fun _ ↦ F, fun _ ↦ 𝟙 F,
    isZariskiCover_id F, fun _ ↦ inferInstance⟩⟩

/-- A morphism of algebraic spaces is locally separated if the relative diagonal is an immersion.
This does not include quasi-separatedness. -/
@[mk_iff]
class LocallySeparated {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The relative diagonal is a representable immersion. -/
  isImmersion_diagonal :
    (over (@AlgebraicGeometry.IsImmersion : MorphismProperty Scheme.{u})).presheaf
      (pullback.diagonal (C := (Over S)ᵒᵖ ⥤ Type u) f)

/-- Quasi-separatedness is the corresponding predicate on functorial points. -/
abbrev QuasiSeparated {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  FormalAlgebraicSpace.QuasiSeparated (f : X.functorOfPoints ⟶ Y.functorOfPoints)

private theorem separation_presheaf_over_of_isIso (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.RespectsIso] {S : Scheme.{u}}
    {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) [IsIso f] :
    (P.over (X := S)).presheaf f := by
  letI : (P.over (X := S)).IsMultiplicative := by
    rw [over_eq_inverseImage]
    infer_instance
  letI : (P.over (X := S)).RespectsIso := by
    rw [over_eq_inverseImage]
    infer_instance
  exact (P.over (X := S)).presheaf.of_isIso f

namespace Separated

/-- The identity morphism of an algebraic space is separated. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : Separated (𝟙 X) :=
  FormalAlgebraicSpace.Separated.id

/-- An isomorphism of algebraic spaces is separated. -/
instance of_isIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [IsIso f] :
    Separated f := by
  letI : IsIso (C := (Over S)ᵒᵖ ⥤ Type u) f :=
    ⟨⟨(inv f : Y ⟶ X), IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩⟩
  exact FormalAlgebraicSpace.Separated.of_isIso _

/-- A monomorphism of algebraic spaces is separated. -/
instance of_mono {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [Mono f] : Separated f := by
  letI : Mono (C := (Over S)ᵒᵖ ⥤ Type u) f := by
    constructor
    intro Z g h w
    apply hom_ext_yoneda
    intro T a
    have hw : (NatTrans.vcomp a g : ofOver T ⟶ X) ≫ f =
        (NatTrans.vcomp a h : ofOver T ⟶ X) ≫ f := by
      change NatTrans.vcomp a (NatTrans.vcomp g f) = NatTrans.vcomp a (NatTrans.vcomp h f)
      exact congrArg (NatTrans.vcomp a) w
    exact (cancel_mono (C := AlgebraicSpace S) f).1 hw
  exact ⟨separation_presheaf_over_of_isIso _ _⟩

/-- A morphism of algebraic spaces is separated if and only if the relative diagonal is a
representable closed immersion. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Separated f ↔
      (over (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})).presheaf
        (pullback.diagonal (C := (Over S)ᵒᵖ ⥤ Type u) f) :=
  ⟨fun h ↦ h.isClosedImmersion_diagonal, fun h ↦ ⟨h⟩⟩

end Separated

namespace LocallySeparated

/-- The identity morphism of an algebraic space is locally separated. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : LocallySeparated (𝟙 X) := by
  letI : Mono (C := (Over S)ᵒᵖ ⥤ Type u) (𝟙 X : X ⟶ X) :=
    inferInstanceAs (Mono (𝟙 X.functorOfPoints))
  exact ⟨separation_presheaf_over_of_isIso _ _⟩

/-- An isomorphism of algebraic spaces is locally separated. -/
instance of_isIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [IsIso f] :
    LocallySeparated f := by
  letI : IsIso (C := (Over S)ᵒᵖ ⥤ Type u) f :=
    ⟨⟨(inv f : Y ⟶ X), IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩⟩
  exact ⟨separation_presheaf_over_of_isIso _ _⟩

/-- A separated morphism of algebraic spaces is locally separated. -/
@[instance 900]
theorem of_separated {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [Separated f] : LocallySeparated f := by
  refine ⟨MorphismProperty.relative_monotone ?_ _
    (FormalAlgebraicSpace.Separated.isClosedImmersion_diagonal (f := f))⟩
  intro A B g hg
  letI : AlgebraicGeometry.IsClosedImmersion g.left := hg
  change AlgebraicGeometry.IsImmersion g.left
  infer_instance

/-- A morphism of algebraic spaces is locally separated if and only if the relative diagonal is a
representable immersion. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    LocallySeparated f ↔
      (over (@AlgebraicGeometry.IsImmersion : MorphismProperty Scheme.{u})).presheaf
        (pullback.diagonal (C := (Over S)ᵒᵖ ⥤ Type u) f) :=
  ⟨fun h ↦ h.isImmersion_diagonal, fun h ↦ ⟨h⟩⟩

end LocallySeparated

namespace QuasiSeparated

/-- The identity morphism of an algebraic space is quasi-separated. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : QuasiSeparated (𝟙 X) :=
  FormalAlgebraicSpace.QuasiSeparated.id

/-- An isomorphism of algebraic spaces is quasi-separated. -/
instance of_isIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [IsIso f] :
    QuasiSeparated f := by
  letI : IsIso (C := (Over S)ᵒᵖ ⥤ Type u) f :=
    ⟨⟨(inv f : Y ⟶ X), IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩⟩
  exact FormalAlgebraicSpace.QuasiSeparated.of_isIso _

/-- A separated morphism of algebraic spaces is quasi-separated. -/
@[instance 900]
theorem of_separated {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [Separated f] : QuasiSeparated f :=
  FormalAlgebraicSpace.QuasiSeparated.of_separated _

/-- A morphism of algebraic spaces is quasi-separated if and only if the relative diagonal is a
representable quasi-compact morphism. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    QuasiSeparated f ↔
      (over (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})).presheaf
        (pullback.diagonal (C := (Over S)ᵒᵖ ⥤ Type u) f) :=
  ⟨fun h ↦ h.quasiCompact_diagonal, fun h ↦ ⟨h⟩⟩

end QuasiSeparated

end AlgebraicGeometry.AlgebraicSpace
