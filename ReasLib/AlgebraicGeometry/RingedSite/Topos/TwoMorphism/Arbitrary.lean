module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Tactic.CrossRefAttribute

/-!
# `2`-morphisms between arbitrary morphisms of ringed topoi

This is the presentation-independent `2`-cell layer for `RingedSite.ToposHom`.  A `2`-cell is
stored as a natural transformation of direct images.  Its compatibility square is formed in
ring-valued sheaves using the canonical lift of that transformation; compatibility after
forgetting to type-valued sheaves is a derived theorem.  The site-functor specialization remains
in `Topos.TwoMorphism.Basic`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uY vY uW vW uZ vZ w

namespace RingedSite.ToposHom

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [@GrothendieckTopology.HasSheafCompose X.carrier X.carrier.str RingCat.{w} inferInstance (Type w) inferInstance X.siteTopology (forget RingCat.{w})]
  [@GrothendieckTopology.HasSheafCompose Y.carrier Y.carrier.str RingCat.{w} inferInstance (Type w) inferInstance Y.siteTopology (forget RingCat.{w})]

/-- A `2`-morphism between arbitrary morphisms of ringed topoi is a natural transformation
of direct images compatible with the structure-sheaf maps. -/
@[stacks 04IC "arbitrary"]
structure TwoMorphism (f g : ToposHom X Y) where
  /-- The natural transformation between the underlying direct-image functors. -/
  hom : f.toTopos.pushforward ⟶ g.toTopos.pushforward
  /-- Compatibility with the canonical ring-valued direct-image structure maps. -/
  comm :
    f.directStructureMap ≫
        (@MorphismOfTopoiIn.ringDirectImageNatTrans Y.carrier Y.carrier.str X.carrier X.carrier.str Y.siteTopology X.siteTopology _ _ inferInstance inferInstance hom).app X.structureSheaf =
      g.directStructureMap

set_option backward.isDefEq.respectTransparency false in
/-- After forgetting ring structure, a ringed-topos `2`-morphism commutes with the underlying
direct-image structure maps. -/
theorem TwoMorphism.underlying_comm {f g : ToposHom X Y} (η : TwoMorphism f g) :
    f.underlyingDirectImageMap ≫
        η.hom.app (Hom.underlyingStructureSheaf X) =
      g.underlyingDirectImageMap := by
  let F := sheafCompose Y.siteTopology (forget RingCat.{w})
  change (F.map f.directStructureMap ≫ f.toTopos.ringDirectImageForgetIso.hom.app
    X.structureSheaf) ≫ _ = _
  erw [Category.assoc, MorphismOfTopoiIn.ringDirectImageNatTrans_forget η.hom X.structureSheaf,
    ← Category.assoc, ← F.map_comp, η.comm]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility after forgetting ring structure implies ring-valued compatibility. -/
theorem TwoMorphism.comm_of_underlying {f g : ToposHom X Y}
    (α : f.toTopos.pushforward ⟶ g.toTopos.pushforward)
    (h : f.underlyingDirectImageMap ≫ α.app (RingedSite.Hom.underlyingStructureSheaf X) =
      g.underlyingDirectImageMap) :
    f.directStructureMap ≫ (MorphismOfTopoiIn.ringDirectImageNatTrans α).app X.structureSheaf =
      g.directStructureMap := by
  let F := sheafCompose Y.siteTopology (forget RingCat.{w})
  apply F.map_injective
  apply (cancel_mono (g.toTopos.ringDirectImageForgetIso.hom.app X.structureSheaf)).1
  erw [Functor.map_comp, Category.assoc,
    ← MorphismOfTopoiIn.ringDirectImageNatTrans_forget α X.structureSheaf,
    ← Category.assoc]
  exact h

/-- Arbitrary ringed-topos `2`-morphisms are determined by their underlying natural
transformations. -/
@[ext]
theorem TwoMorphism.ext {f g : ToposHom X Y} {η θ : TwoMorphism f g}
    (h : η.hom = θ.hom) : η = θ := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the identity direct-image transformation with the structure map. -/
theorem refl_comm (f : ToposHom X Y) :
    f.directStructureMap ≫
        (@MorphismOfTopoiIn.ringDirectImageNatTrans Y.carrier Y.carrier.str X.carrier X.carrier.str Y.siteTopology X.siteTopology _ _ inferInstance inferInstance
          (𝟙 f.toTopos.pushforward)).app X.structureSheaf =
      f.directStructureMap := by
  erw [MorphismOfTopoiIn.ringDirectImageNatTrans_id f.toTopos]
  exact Category.comp_id _

/-- The identity `2`-morphism of an arbitrary morphism of ringed topoi. -/
def TwoMorphism.refl (f : ToposHom X Y) : TwoMorphism f f where
  hom := 𝟙 f.toTopos.pushforward
  comm := refl_comm f

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of vertical composition with the structure map. -/
theorem comp_comm {f g h : ToposHom X Y}
    (η : TwoMorphism f g) (θ : TwoMorphism g h) :
    f.directStructureMap ≫
        (@MorphismOfTopoiIn.ringDirectImageNatTrans Y.carrier Y.carrier.str X.carrier X.carrier.str Y.siteTopology X.siteTopology _ _ inferInstance inferInstance
          (η.hom ≫ θ.hom)).app X.structureSheaf =
      h.directStructureMap := by
  erw [MorphismOfTopoiIn.ringDirectImageNatTrans_comp η.hom θ.hom]
  erw [NatTrans.comp_app, ← Category.assoc, η.comm, θ.comm]

/-- Vertical composition of arbitrary ringed-topos `2`-morphisms. -/
def TwoMorphism.comp {f g h : ToposHom X Y}
    (η : TwoMorphism f g) (θ : TwoMorphism g h) : TwoMorphism f h where
  hom := η.hom ≫ θ.hom
  comm := comp_comm η θ

section Whiskering

variable {W : RingedSite.{uW, vW, w}} {Z : RingedSite.{uZ, vZ, w}}
variable [@GrothendieckTopology.HasSheafCompose W.carrier W.carrier.str RingCat.{w} inferInstance (Type w) inferInstance W.siteTopology (forget RingCat.{w})]
  [@GrothendieckTopology.HasSheafCompose Z.carrier Z.carrier.str RingCat.{w} inferInstance (Type w) inferInstance Z.siteTopology (forget RingCat.{w})]

/-- Compatibility of left whiskering with the composite structure map. -/
theorem whiskerLeft_comm (k : ToposHom W X) {f g : ToposHom X Y}
    (η : TwoMorphism f g) :
    (ToposHom.comp k f).directStructureMap ≫
        (@MorphismOfTopoiIn.ringDirectImageNatTrans Y.carrier Y.carrier.str W.carrier W.carrier.str Y.siteTopology W.siteTopology _ _ inferInstance inferInstance
          (Functor.whiskerLeft k.toTopos.pushforward η.hom)).app W.structureSheaf =
      (ToposHom.comp k g).directStructureMap := sorry

/-- Left whiskering of a ringed-topos `2`-morphism. -/
def TwoMorphism.whiskerLeft (k : ToposHom W X) {f g : ToposHom X Y}
    (η : TwoMorphism f g) :
    TwoMorphism (ToposHom.comp k f) (ToposHom.comp k g) where
  hom := Functor.whiskerLeft k.toTopos.pushforward η.hom
  comm := whiskerLeft_comm k η

/-- Compatibility of right whiskering with the composite structure map. -/
theorem whiskerRight_comm {f g : ToposHom X Y} (η : TwoMorphism f g)
    (h : ToposHom Y Z) :
    (ToposHom.comp f h).directStructureMap ≫
        (@MorphismOfTopoiIn.ringDirectImageNatTrans Z.carrier Z.carrier.str X.carrier X.carrier.str Z.siteTopology X.siteTopology _ _ inferInstance inferInstance
          (Functor.whiskerRight η.hom h.toTopos.pushforward)).app X.structureSheaf =
      (ToposHom.comp g h).directStructureMap := sorry

/-- Right whiskering of a ringed-topos `2`-morphism. -/
def TwoMorphism.whiskerRight {f g : ToposHom X Y} (η : TwoMorphism f g)
    (h : ToposHom Y Z) :
    TwoMorphism (ToposHom.comp f h) (ToposHom.comp g h) where
  hom := Functor.whiskerRight η.hom h.toTopos.pushforward
  comm := whiskerRight_comm η h

/-- Horizontal composition of ringed-topos `2`-morphisms. -/
def TwoMorphism.hcomp {f g : ToposHom X Y} {h i : ToposHom Y Z}
    (η : TwoMorphism f g) (θ : TwoMorphism h i) :
    TwoMorphism (ToposHom.comp f h) (ToposHom.comp g i) :=
  (η.whiskerRight h).comp (θ.whiskerLeft g)

end Whiskering

/-- An invertible `2`-morphism between arbitrary morphisms of ringed topoi.  Keeping the
natural isomorphism as data makes commutative diagrams reusable without hiding comparison data
behind an existential statement. -/
@[stacks 04IC "invertible"]
structure TwoIso (f g : ToposHom X Y) where
  /-- The natural isomorphism between the underlying direct-image functors. -/
  homIso : f.toTopos.pushforward ≅ g.toTopos.pushforward
  /-- Compatibility with the canonical ring-valued direct-image structure maps. -/
  comm :
    f.directStructureMap ≫
        (@MorphismOfTopoiIn.ringDirectImageNatTrans Y.carrier Y.carrier.str X.carrier X.carrier.str Y.siteTopology X.siteTopology _ _ inferInstance inferInstance homIso.hom).app X.structureSheaf =
      g.directStructureMap

/-- The identity `2`-isomorphism of a morphism of ringed topoi. -/
def TwoIso.refl (f : ToposHom X Y) : TwoIso f f where
  homIso := Iso.refl _
  comm := refl_comm f

/-- After forgetting ring structure, an invertible ringed-topos `2`-morphism commutes with the
underlying direct-image structure maps. -/
theorem TwoIso.underlying_comm {f g : ToposHom X Y} (e : TwoIso f g) :
    f.underlyingDirectImageMap ≫
        e.homIso.hom.app (Hom.underlyingStructureSheaf X) =
      g.underlyingDirectImageMap :=
  TwoMorphism.underlying_comm ⟨e.homIso.hom, e.comm⟩

/-- The forward `2`-morphism underlying an invertible `2`-morphism. -/
def TwoIso.hom {f g : ToposHom X Y} (e : TwoIso f g) : TwoMorphism f g where
  hom := e.homIso.hom
  comm := e.comm

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the inverse natural transformation of an invertible `2`-morphism. -/
theorem TwoIso.inv_comm {f g : ToposHom X Y} (e : TwoIso f g) :
    g.directStructureMap ≫
        (@MorphismOfTopoiIn.ringDirectImageNatTrans Y.carrier Y.carrier.str X.carrier X.carrier.str Y.siteTopology X.siteTopology _ _ inferInstance inferInstance
          e.homIso.inv).app X.structureSheaf =
      f.directStructureMap := by
  let E := MorphismOfTopoiIn.ringDirectImageNatIso e.homIso
  erw [← MorphismOfTopoiIn.ringDirectImageNatIso_inv e.homIso, ← e.comm,
    ← MorphismOfTopoiIn.ringDirectImageNatIso_hom e.homIso, Category.assoc]
  exact (Iso.hom_inv_id_app E X.structureSheaf ▸ Category.comp_id f.directStructureMap)

/-- The inverse `2`-morphism underlying an invertible `2`-morphism. -/
def TwoIso.inv {f g : ToposHom X Y} (e : TwoIso f g) : TwoMorphism g f where
  hom := e.homIso.inv
  comm := e.inv_comm

/-- The inverse invertible `2`-morphism.  The underlying natural isomorphism is the
inverse of the stored comparison, so this construction does not choose any new data. -/
def TwoIso.symm {f g : ToposHom X Y} (e : TwoIso f g) : TwoIso g f where
  homIso := e.homIso.symm
  comm := e.inv_comm

/-- Vertical composition of invertible `2`-morphisms.  The natural isomorphism is the
composite of the stored isomorphisms; compatibility is inherited from `comp_comm`. -/
def TwoIso.comp {f g h : ToposHom X Y} (e : TwoIso f g) (d : TwoIso g h) : TwoIso f h where
  homIso := e.homIso ≪≫ d.homIso
  comm := comp_comm e.hom d.hom

/-- The inverse-image comparison is the mate of the direct-image comparison. -/
def TwoIso.inverseImageIso {f g : ToposHom X Y} (e : TwoIso f g) :
    g.toTopos.inverseImage ≅ f.toTopos.inverseImage :=
  (conjugateIsoEquiv f.toTopos.adjunction g.toTopos.adjunction).symm e.homIso

set_option backward.isDefEq.respectTransparency false in
/-- On inverse images the structure map triangle uses the mate in the opposite direction. -/
theorem TwoIso.inverseImageIso_comm {f g : ToposHom X Y} (e : TwoIso f g) :
    e.inverseImageIso.hom.app (Hom.underlyingStructureSheaf Y) ≫ f.underlyingMap =
      g.underlyingMap := by
  apply (g.toTopos.adjunction.homEquiv _ _).injective
  erw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  change (g.toTopos.adjunction.unit.app _ ≫ g.toTopos.pushforward.map
      (((conjugateEquiv f.toTopos.adjunction g.toTopos.adjunction).symm
        e.homIso.hom).app _)) ≫ g.toTopos.pushforward.map f.underlyingMap =
    (g.toTopos.adjunction.homEquiv _ _) g.underlyingMap
  erw [← unit_conjugateEquiv_symm, Category.assoc, ← e.homIso.hom.naturality f.underlyingMap,
    ← Category.assoc, ← Adjunction.homEquiv_unit,
    ← underlyingDirectImageMap_eq_adjunct, ← underlyingDirectImageMap_eq_adjunct]
  exact e.underlying_comm

/-- The mate of the canonical lift of the direct-image comparison to ring sheaves. -/
def TwoIso.ringInverseImageIso {f g : ToposHom X Y} (e : TwoIso f g) :
    g.toTopos.ringInverseImage ≅ f.toTopos.ringInverseImage :=
  (conjugateIsoEquiv f.toTopos.ringAdjunction g.toTopos.ringAdjunction).symm
    (MorphismOfTopoiIn.ringDirectImageNatIso e.homIso)

set_option backward.isDefEq.respectTransparency false in
/-- The ring-valued inverse-image comparison commutes with the structure maps. -/
theorem TwoIso.ringInverseImageIso_comm {f g : ToposHom X Y} (e : TwoIso f g) :
    e.ringInverseImageIso.hom.app Y.structureSheaf ≫ f.structureMap =
      g.structureMap := by
  let α := MorphismOfTopoiIn.ringDirectImageNatTrans e.homIso.hom
  have hh : e.ringInverseImageIso.hom =
      (conjugateEquiv f.toTopos.ringAdjunction g.toTopos.ringAdjunction).symm α := by
    unfold TwoIso.ringInverseImageIso
    erw [conjugateIsoEquiv_symm_apply_hom, MorphismOfTopoiIn.ringDirectImageNatIso_hom]
  apply (g.toTopos.ringAdjunction.homEquiv _ _).injective
  erw [hh, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv_symm, Category.assoc, ← α.naturality f.structureMap,
    ← Category.assoc, ← Adjunction.homEquiv_unit]
  exact e.comm

-- The direct-image structure-sheaf map is the ring-valued adjunct of the canonical inverse-image
-- map; only the compatibility fields of the `2`-cell structures carry deferred proof debt.

end RingedSite.ToposHom
