module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Category

/-!
# Picard category of a morphism of algebraic spaces

Objects are triples `(T, g, L)` consisting of a scheme `T` over an algebraic
space `B` and an invertible module on the fibre `X_T`. Morphisms are pairs of
a morphism of schemes over `B` and an isomorphism of the pulled-back line
bundles along the induced fibre map.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Picard

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- An object of the Picard category of `f : X ⟶ B`: a scheme over `B` together
with an invertible module on the fibre `X_T`. -/
structure Object (f : X ⟶ B) where
  /-- The test scheme over `B`. -/
  σ : CohStack.SchemesOver B
  /-- The invertible module on the fibre `X_T`. -/
  line : (CohStack.fiber f σ).Modules
  /-- The module is tensor-invertible. -/
  invertible : isInvertibleObject line

/-- Construct a Picard object from a test scheme and a tensor-invertible module. -/
def Object.ofLine {f : X ⟶ B} (σ : CohStack.SchemesOver B)
    (L : (CohStack.fiber f σ).Modules) [isInvertibleObject L] : Object f where
  σ := σ
  line := L
  invertible := inferInstance

/-- A morphism of Picard objects is a morphism of schemes over `B` together with
an isomorphism of the modules pulled back along the induced fibre map. -/
def Hom {f : X ⟶ B} (x y : Object f) :=
  Σ (base : x.σ ⟶ y.σ), (Modules.pullback (CohStack.fiberMap f base)).obj y.line ≅ x.line

/-- The underlying morphism of schemes over `B` of a Picard morphism. -/
def Hom.base {f : X ⟶ B} {x y : Object f} (α : Hom x y) :
    x.σ ⟶ y.σ := α.1

/-- The line-bundle isomorphism along the fibre map of a Picard morphism. -/
def Hom.iso {f : X ⟶ B} {x y : Object f} (α : Hom x y) :
    (Modules.pullback (CohStack.fiberMap f α.base)).obj y.line ≅ x.line := α.2

/-- Build a Picard morphism from a morphism of schemes over `B` and a line
isomorphism along the induced fibre map. -/
def homMk {f : X ⟶ B} {x y : Object f} (base : x.σ ⟶ y.σ)
    (iso : (Modules.pullback (CohStack.fiberMap f base)).obj y.line ≅ x.line) :
    Hom x y :=
  ⟨base, iso⟩

/-- The underlying morphism of schemes of `homMk` is the supplied base map. -/
theorem homMk_base {f : X ⟶ B} {x y : Object f} (base : x.σ ⟶ y.σ)
    (iso : (Modules.pullback (CohStack.fiberMap f base)).obj y.line ≅ x.line) :
    (homMk base iso).base = base := rfl

/-- The module component of `homMk` is the supplied isomorphism. -/
theorem homMk_iso {f : X ⟶ B} {x y : Object f} (base : x.σ ⟶ y.σ)
    (iso : (Modules.pullback (CohStack.fiberMap f base)).obj y.line ≅ x.line) :
    (homMk base iso).iso = iso := rfl

/-- The identity comparison `(fiberMap f (𝟙))^* x.line ≅ x.line`, obtained by
transporting `Modules.pullbackIdIso` along the identity comparison. -/
def Hom.idIso {f : X ⟶ B} (x : Object f) :
    (Modules.pullback (CohStack.fiberMap f (𝟙 x.σ))).obj x.line ≅ x.line :=
  (CohStack.pullbackFiberMapIdIso f x.σ).app x.line ≪≫
    (Modules.pullbackIdIso (CohStack.fiber f x.σ)).app x.line

/-- The identity morphism uses the identity scheme map over `B` and the
comparison isomorphism along `fiberMap f (𝟙)`. -/
def Hom.id {f : X ⟶ B} (x : Object f) : Hom x x :=
  homMk (𝟙 x.σ) (Hom.idIso x)

/-- The module isomorphism of a composite morphism, conjugating by
`Modules.pullbackCompIso` along the fibre maps of the factors. -/
def Hom.compIso {f : X ⟶ B} {x y z : Object f} (α : Hom x y) (β : Hom y z) :
    (Modules.pullback (CohStack.fiberMap f α.base ≫ CohStack.fiberMap f β.base)).obj
      z.line ≅ x.line :=
  (Modules.pullbackCompIso (CohStack.fiberMap f α.base) (CohStack.fiberMap f β.base)).symm.app
    z.line ≪≫
    (Modules.pullback (CohStack.fiberMap f α.base)).mapIso β.iso ≪≫ α.iso

/-- Composition of morphisms is composition of scheme maps over `B` and of the
conjugated module isomorphisms along `fiberMap` of the composite. -/
def Hom.comp {f : X ⟶ B} {x y z : Object f} (α : Hom x y) (β : Hom y z) : Hom x z :=
  homMk (α.base ≫ β.base)
    ((CohStack.pullbackFiberMapCompIso f α.base β.base).app z.line ≪≫ Hom.compIso α β)

section UnitLaws

open CategoryTheory.Functor CategoryTheory.Limits Opposite

/- The specified pullback comparisons inherit their unit laws from the actual
spaces-étale pushforward comparisons. Equality transports are retained throughout. -/

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackSite_left_unit {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : spacesEtaleSite Y) :
    (spacesEtalePullbackComp (𝟙 X) f).hom.app V ≫
      (Modules.spacesEtalePullbackId X).hom.app ((spacesEtalePullback f).obj V) =
    eqToHom (congrArg (fun k => (spacesEtalePullback k).obj V) (Category.id_comp f)) := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · simp [spacesEtalePullbackComp, Modules.spacesEtalePullbackId,
      MorphismProperty.Over.pullbackComp]
    congr 1
  · simp [spacesEtalePullbackComp, Modules.spacesEtalePullbackId,
      MorphismProperty.Over.pullbackComp]
    congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem typePushforward_transport_evaluation {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {f g : X ⟶ Y} (h : f = g)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (V : smallEtaleSite Y)
    {U : smallEtaleSite X} (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange g).obj V) :
    ((eqToIso (congrArg typePushforward h)).hom.app Q).hom.app (op V) ≫
      EtaleTopos.extensionEvaluation X Q a =
    EtaleTopos.extensionEvaluation X Q
      (a ≫ eqToHom (congrArg (fun k => (etaleBaseChange k).obj V) h.symm)) := by
  subst g
  simp [EtaleTopos.extensionEvaluation]

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackInclusion_transport {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {f g : X ⟶ Y} (h : f = g) (V : smallEtaleSite Y) :
    eqToHom (congrArg (fun k => (etaleBaseChange k).obj V) h.symm) ≫
      (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app V ≫
      eqToHom (congrArg (fun k => (spacesEtalePullback k).obj
        ((smallEtaleToSpaces Y).obj V)) h) =
    (smallEtaleInclusion_comp_spacesEtalePullback g).inv.app V := by
  subst g
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackSite_left_unit_diagonal {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V) :
    (a ≫ eqToHom (congrArg (fun k => (etaleBaseChange k).obj V) (Category.id_comp f).symm)) ≫
        (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X ≫ f)).inv.app V ≫
        (spacesEtalePullbackComp (𝟙 X) f).hom.app ((smallEtaleToSpaces Y).obj V) ≫
        (spacesEtalePullback (𝟙 X)).map
          ((smallEtaleInclusion_comp_spacesEtalePullback f).hom.app V) =
      ((Modules.spacesEtalePullbackId X).inv.app ((smallEtaleToSpaces X).obj U) ≫
        (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X)).hom.app U) ≫
        (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X)).inv.app U ≫
        (spacesEtalePullback (𝟙 X)).map a := by
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  let I := Modules.spacesEtalePullbackId X
  let j := (smallEtaleInclusion_comp_spacesEtalePullback f).hom.app V
  let c := eqToHom (congrArg (fun k => (etaleBaseChange k).obj V)
    (Category.id_comp f).symm)
  let b := (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X ≫ f)).inv.app V
  let m := (spacesEtalePullbackComp (𝟙 X) f).hom.app ((smallEtaleToSpaces Y).obj V)
  let t := eqToHom (congrArg (fun k => (spacesEtalePullback k).obj
    ((smallEtaleToSpaces Y).obj V)) (Category.id_comp f))
  have hn : (spacesEtalePullback (𝟙 X)).map j ≫ I.hom.app ((etaleBaseChange f).obj V) =
      I.hom.app ((spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V)) ≫ j :=
    I.hom.naturality j
  have hs : m ≫ I.hom.app ((spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V)) = t :=
    pullbackSite_left_unit f ((smallEtaleToSpaces Y).obj V)
  have ht : c ≫ b ≫ t = (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app V :=
    pullbackInclusion_transport (Category.id_comp f) V
  apply (cancel_mono (I.hom.app ((etaleBaseChange f).obj V))).1
  calc
    _ = a ≫ c ≫ b ≫ m ≫ ((spacesEtalePullback (𝟙 X)).map j ≫
        I.hom.app ((etaleBaseChange f).obj V)) := by
      simp only [I, j, c, b, m, Category.assoc]
    _ = a ≫ c ≫ b ≫ m ≫
        (I.hom.app ((spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V)) ≫ j) :=
      congrArg (fun q => a ≫ c ≫ b ≫ m ≫ q) hn
    _ = a ≫ c ≫ b ≫
        (m ≫ I.hom.app ((spacesEtalePullback f).obj ((smallEtaleToSpaces Y).obj V))) ≫ j := by
      simp only [Category.assoc]
    _ = a ≫ (c ≫ b ≫ t) ≫ j := by
      rw [hs]
      simp only [Category.assoc]
    _ = a := by
      rw [ht]
      simp only [j, Iso.inv_hom_id_app, Category.comp_id]
    _ = (I.inv.app ((smallEtaleToSpaces X).obj U) ≫
        (spacesEtalePullback (𝟙 X)).map a) ≫ I.hom.app ((etaleBaseChange f).obj V) := by
      symm
      rw [Category.assoc, I.hom.naturality]
      simp

set_option backward.isDefEq.respectTransparency false in
private theorem typePushforward_left_unit {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Modules.typePushforwardComp (𝟙 X) f ≪≫
      eqToIso (congrArg typePushforward (Category.id_comp f)) =
    isoWhiskerRight (Modules.typePushforwardId X) (typePushforward f) ≪≫
      Functor.leftUnitor (typePushforward f) := by
  apply Iso.ext
  apply NatTrans.ext
  funext Q
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply (EtaleTopos.allChartIsLimit X Q ((etaleBaseChange f).obj V.unop)).hom_ext
  intro a
  change (((Modules.typePushforwardComp (𝟙 X) f).hom.app Q).hom.app V ≫
    ((eqToIso (congrArg typePushforward (Category.id_comp f))).hom.app Q).hom.app V) ≫
      EtaleTopos.extensionEvaluation X Q a.hom.unop =
    (((typePushforward f).map ((Modules.typePushforwardId X).hom.app Q)).hom.app V) ≫
      EtaleTopos.extensionEvaluation X Q a.hom.unop
  rw [Category.assoc, typePushforward_transport_evaluation (Category.id_comp f)]
  rw [Modules.typePushforwardComp_evaluation (𝟙 X) f Q V.unop
    a.hom.unop
    ((Modules.spacesEtalePullbackId X).inv.app ((smallEtaleToSpaces X).obj a.right.unop) ≫
      (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X)).hom.app a.right.unop)
    _ (pullbackSite_left_unit_diagonal f V.unop a.hom.unop)]
  have hn := EtaleTopos.extensionEvaluation_naturality X
    ((Modules.typePushforwardId X).hom.app Q) a.hom.unop
  have hi : ((Modules.typePushforwardId X).hom.app Q).hom.app a.right =
      EtaleTopos.extensionEvaluation X Q
        ((Modules.spacesEtalePullbackId X).inv.app ((smallEtaleToSpaces X).obj a.right.unop) ≫
          (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X)).hom.app a.right.unop) := by
    ext z
    exact Modules.typePushforwardId_hom_app X Q a.right z
  rw [hi] at hn
  exact hn.symm

set_option backward.isDefEq.respectTransparency false in
private theorem pushforward_transport {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {f g : X ⟶ Y} (h : f = g) (M : X.Modules) (V : (smallEtaleSite Y)ᵒᵖ)
    (s : ((Modules.pushforward f).obj M).val.obj V) :
    (((eqToIso (congrArg Modules.pushforward h)).hom.app M).val.app V) s =
    (((eqToIso (congrArg typePushforward h)).hom.app
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)).hom.app V) s := by
  subst g
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pushforward_map_app {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {M N : X.Modules} (h : M ⟶ N) (V : (smallEtaleSite Y)ᵒᵖ)
    (s : ((Modules.pushforward f).obj M).val.obj V) :
    (((Modules.pushforward f).map h).val.app V) s =
    (((typePushforward f).map
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map h)).hom.app V) s := by
  have hn := (RingedSite.ToposHom.ModulePushforward.forgetIso
    (ringedToposHom f)).hom.naturality h
  rw [Modules.pullbackComparison_forget_hom, Modules.pullbackComparison_forget_hom] at hn
  exact congrArg (fun k => k.hom.app V s) hn

set_option backward.isDefEq.respectTransparency false in
private theorem adjointComp_left_transport {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {p q : X ⟶ Y} (h : p = q)
    (e : Modules.pushforward (𝟙 X) ⋙ Modules.pushforward f ≅ Modules.pushforward p) :
    Adjunction.leftAdjointCompIso
      (Modules.pullbackPushforwardAdjunction f)
      (Modules.pullbackPushforwardAdjunction (𝟙 X))
      (Modules.pullbackPushforwardAdjunction p) e ≪≫
        eqToIso (congrArg Modules.pullback h) =
    Adjunction.leftAdjointCompIso
      (Modules.pullbackPushforwardAdjunction f)
      (Modules.pullbackPushforwardAdjunction (𝟙 X))
      (Modules.pullbackPushforwardAdjunction q)
      (e ≪≫ eqToIso (congrArg Modules.pushforward h)) := by
  subst q
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem pushforward_left_unit {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Modules.pushforwardComp (𝟙 X) f ≪≫
      eqToIso (congrArg Modules.pushforward (Category.id_comp f)) =
    isoWhiskerRight (Modules.pushforwardId X) (Modules.pushforward f) ≪≫
      Functor.leftUnitor (Modules.pushforward f) := by
  have htype := typePushforward_left_unit f
  ext M V s
  change (((eqToIso (congrArg Modules.pushforward (Category.id_comp f))).hom.app M).val.app V)
      ((((Modules.pushforwardComp (𝟙 X) f).hom.app M).val.app V) s) =
    (((Modules.pushforward f).map ((Modules.pushforwardId X).hom.app M)).val.app V) s
  rw [pushforward_transport (Category.id_comp f), Modules.pushforwardComp_hom_app, pushforward_map_app]
  have hi : (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map
      ((Modules.pushforwardId X).hom.app M) =
      (Modules.typePushforwardId X).hom.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M) := by
    ext A t
    exact Modules.pushforwardId_hom_app X M A t
  rw [hi]
  exact congrArg (fun e => (e.hom.app
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)).hom.app V s) htype

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_left_unit {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Modules.pullbackCompIso (𝟙 X) f ≪≫
      eqToIso (congrArg Modules.pullback (Category.id_comp f)) =
    isoWhiskerLeft (Modules.pullback f) (Modules.pullbackIdIso X) ≪≫
      Functor.rightUnitor (Modules.pullback f) := by
  have hmodule := pushforward_left_unit f
  rw [Modules.pullbackCompIso, adjointComp_left_transport f (Category.id_comp f)]
  exact Adjunction.leftAdjointCompIso_comp_id
    (Modules.pullbackPushforwardAdjunction f)
    (Modules.pullbackPushforwardAdjunction (𝟙 X)) _ (Modules.pushforwardId X) hmodule

set_option backward.isDefEq.respectTransparency false in
private theorem homMk_transport {S : Scheme.{u}} {X B : AlgebraicSpace S} {f : X ⟶ B}
    {x y : Object f} {b c : x.σ ⟶ y.σ} (h : b = c)
    (i : (Modules.pullback (CohStack.fiberMap f b)).obj y.line ≅ x.line)
    (j : (Modules.pullback (CohStack.fiberMap f c)).obj y.line ≅ x.line)
    (hi : (eqToIso (congrArg (fun k => Modules.pullback (CohStack.fiberMap f k)) h)).symm.app
      y.line ≪≫ i = j) : homMk b i = homMk c j := by
  subst c
  change Iso.refl _ ≪≫ i = j at hi
  have hij : i = j := by simpa using hi
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackIso_left_unit_transport {S : Scheme.{u}} {A C : AlgebraicSpace S}
    (p : A ⟶ A) (k l : A ⟶ C) (hp : p = 𝟙 A) (hl : l = p ≫ k)
    (L : C.Modules) (M : A.Modules) (i : (Modules.pullback k).obj L ≅ M) :
    (eqToIso (congrArg Modules.pullback
      ((hl.trans (congrArg (fun q => q ≫ k) hp)).trans (Category.id_comp k)))).symm.app L ≪≫
      (eqToIso (congrArg Modules.pullback hl)).app L ≪≫
      (Modules.pullbackCompIso p k).symm.app L ≪≫
      (Modules.pullback p).mapIso i ≪≫
      (eqToIso (congrArg Modules.pullback hp)).app M ≪≫
      (Modules.pullbackIdIso A).app M = i := by
  have hunit := pullback_left_unit k
  subst p
  subst l
  simp only [eqToIso_refl]
  apply Iso.ext
  have hc := congrArg (fun e => e.inv.app L) hunit
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    whiskerLeft_app, Functor.rightUnitor_inv_app, eqToIso_refl, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp] at hc
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, Functor.mapIso_hom]
  calc
    _ = (𝟙 _ ≫ (Modules.pullbackCompIso (𝟙 A) k).inv.app L) ≫
        ((Modules.pullback (𝟙 A)).map i.hom ≫ (Modules.pullbackIdIso A).hom.app M) :=
      (Category.assoc _ _ _).symm
    _ = (Modules.pullbackIdIso A).inv.app ((Modules.pullback k).obj L) ≫
        ((Modules.pullback (𝟙 A)).map i.hom ≫ (Modules.pullbackIdIso A).hom.app M) :=
      congrArg (fun q => q ≫
        ((Modules.pullback (𝟙 A)).map i.hom ≫ (Modules.pullbackIdIso A).hom.app M)) hc
    _ = (Modules.pullbackIdIso A).inv.app ((Modules.pullback k).obj L) ≫
        (Modules.pullbackIdIso A).hom.app ((Modules.pullback k).obj L) ≫ i.hom :=
      congrArg (fun q => (Modules.pullbackIdIso A).inv.app ((Modules.pullback k).obj L) ≫ q)
        ((Modules.pullbackIdIso A).hom.naturality i.hom)
    _ = i.hom := Iso.inv_hom_id_app_assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackSite_right_unit {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : spacesEtaleSite Y) :
    (spacesEtalePullbackComp f (𝟙 Y)).hom.app V ≫
      (spacesEtalePullback f).map ((Modules.spacesEtalePullbackId Y).hom.app V) =
    eqToHom (congrArg (fun k => (spacesEtalePullback k).obj V) (Category.comp_id f)) := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · simp [spacesEtalePullbackComp, Modules.spacesEtalePullbackId,
      MorphismProperty.Over.pullbackComp, spacesEtalePullback]
    congr 1
  · simp [spacesEtalePullbackComp, Modules.spacesEtalePullbackId,
      MorphismProperty.Over.pullbackComp, spacesEtalePullback]
    congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackSite_right_unit_diagonal {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V) :
    (a ≫ eqToHom (congrArg (fun k => (etaleBaseChange k).obj V) (Category.comp_id f).symm)) ≫
        (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ 𝟙 Y)).inv.app V ≫
        (spacesEtalePullbackComp f (𝟙 Y)).hom.app ((smallEtaleToSpaces Y).obj V) ≫
        (spacesEtalePullback f).map
          ((smallEtaleInclusion_comp_spacesEtalePullback (𝟙 Y)).hom.app V) =
      a ≫ (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app V ≫
        (spacesEtalePullback f).map
          ((Modules.spacesEtalePullbackId Y).inv.app ((smallEtaleToSpaces Y).obj V) ≫
            (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 Y)).hom.app V) := by
  let F := spacesEtalePullback f
  let I := Modules.spacesEtalePullbackId Y
  let j := (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 Y)).hom.app V
  let c := eqToHom (congrArg (fun k => (etaleBaseChange k).obj V)
    (Category.comp_id f).symm)
  let b := (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ 𝟙 Y)).inv.app V
  let m := (spacesEtalePullbackComp f (𝟙 Y)).hom.app ((smallEtaleToSpaces Y).obj V)
  let t := eqToHom (congrArg (fun k => (spacesEtalePullback k).obj
    ((smallEtaleToSpaces Y).obj V)) (Category.comp_id f))
  have hs : m ≫ F.map (I.hom.app ((smallEtaleToSpaces Y).obj V)) = t :=
    pullbackSite_right_unit f ((smallEtaleToSpaces Y).obj V)
  have ht : c ≫ b ≫ t = (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app V :=
    pullbackInclusion_transport (Category.comp_id f) V
  have hc : c ≫ b ≫ m =
      (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app V ≫
        F.map (I.inv.app ((smallEtaleToSpaces Y).obj V)) := by
    apply (cancel_mono (F.map (I.hom.app ((smallEtaleToSpaces Y).obj V)))).1
    calc
      _ = c ≫ b ≫ (m ≫ F.map (I.hom.app ((smallEtaleToSpaces Y).obj V))) := by
        simp only [Category.assoc]
      _ = (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app V := by
        rw [hs]
        exact ht
      _ = _ := by
        suffices h : (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app V =
            (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app V ≫
              𝟙 (F.obj ((smallEtaleToSpaces Y).obj V)) by
          simpa [← F.map_comp, Category.assoc] using h
        exact (Category.comp_id _).symm
  change (a ≫ c) ≫ b ≫ m ≫ F.map j = _
  calc
    _ = a ≫ (c ≫ b ≫ m) ≫ F.map j := by simp only [Category.assoc]
    _ = _ := by
      rw [hc]
      simp only [F, I, j, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem typePushforward_right_unit {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Modules.typePushforwardComp f (𝟙 Y) ≪≫
      eqToIso (congrArg typePushforward (Category.comp_id f)) =
    isoWhiskerLeft (typePushforward f) (Modules.typePushforwardId Y) ≪≫
      Functor.rightUnitor (typePushforward f) := by
  apply Iso.ext
  apply NatTrans.ext
  funext Q
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply (EtaleTopos.allChartIsLimit X Q ((etaleBaseChange f).obj V.unop)).hom_ext
  intro a
  change (((Modules.typePushforwardComp f (𝟙 Y)).hom.app Q).hom.app V ≫
    ((eqToIso (congrArg typePushforward (Category.comp_id f))).hom.app Q).hom.app V) ≫
      EtaleTopos.extensionEvaluation X Q a.hom.unop =
    (((Modules.typePushforwardId Y).hom.app ((typePushforward f).obj Q)).hom.app V) ≫
      EtaleTopos.extensionEvaluation X Q a.hom.unop
  rw [Category.assoc, typePushforward_transport_evaluation (Category.comp_id f)]
  rw [Modules.typePushforwardComp_evaluation f (𝟙 Y) Q V.unop
    ((Modules.spacesEtalePullbackId Y).inv.app ((smallEtaleToSpaces Y).obj V.unop) ≫
      (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 Y)).hom.app V.unop)
    a.hom.unop _ (pullbackSite_right_unit_diagonal f V.unop a.hom.unop)]
  have hi : ((Modules.typePushforwardId Y).hom.app ((typePushforward f).obj Q)).hom.app V =
      EtaleTopos.extensionEvaluation Y ((typePushforward f).obj Q)
        ((Modules.spacesEtalePullbackId Y).inv.app ((smallEtaleToSpaces Y).obj V.unop) ≫
          (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 Y)).hom.app V.unop) := by
    ext z
    exact Modules.typePushforwardId_hom_app Y ((typePushforward f).obj Q) V z
  rw [hi]

set_option backward.isDefEq.respectTransparency false in
private theorem pushforward_right_unit {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Modules.pushforwardComp f (𝟙 Y) ≪≫
      eqToIso (congrArg Modules.pushforward (Category.comp_id f)) =
    isoWhiskerLeft (Modules.pushforward f) (Modules.pushforwardId Y) ≪≫
      Functor.rightUnitor (Modules.pushforward f) := by
  have htype := typePushforward_right_unit f
  ext M V s
  change (((eqToIso (congrArg Modules.pushforward (Category.comp_id f))).hom.app M).val.app V)
      ((((Modules.pushforwardComp f (𝟙 Y)).hom.app M).val.app V) s) =
    (((Modules.pushforwardId Y).hom.app ((Modules.pushforward f).obj M)).val.app V) s
  rw [pushforward_transport (Category.comp_id f), Modules.pushforwardComp_hom_app,
    Modules.pushforwardId_hom_app]
  exact congrArg (fun e => (e.hom.app
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M)).hom.app V s) htype

set_option backward.isDefEq.respectTransparency false in
private theorem adjointComp_right_transport {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {p q : X ⟶ Y} (h : p = q)
    (e : Modules.pushforward f ⋙ Modules.pushforward (𝟙 Y) ≅ Modules.pushforward p) :
    Adjunction.leftAdjointCompIso
      (Modules.pullbackPushforwardAdjunction (𝟙 Y))
      (Modules.pullbackPushforwardAdjunction f)
      (Modules.pullbackPushforwardAdjunction p) e ≪≫
        eqToIso (congrArg Modules.pullback h) =
    Adjunction.leftAdjointCompIso
      (Modules.pullbackPushforwardAdjunction (𝟙 Y))
      (Modules.pullbackPushforwardAdjunction f)
      (Modules.pullbackPushforwardAdjunction q)
      (e ≪≫ eqToIso (congrArg Modules.pushforward h)) := by
  subst q
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_right_unit {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Modules.pullbackCompIso f (𝟙 Y) ≪≫
      eqToIso (congrArg Modules.pullback (Category.comp_id f)) =
    isoWhiskerRight (Modules.pullbackIdIso Y) (Modules.pullback f) ≪≫
      Functor.leftUnitor (Modules.pullback f) := by
  have hmodule := pushforward_right_unit f
  rw [Modules.pullbackCompIso, adjointComp_right_transport f (Category.comp_id f)]
  exact Adjunction.leftAdjointCompIso_id_comp
    (Modules.pullbackPushforwardAdjunction (𝟙 Y))
    (Modules.pullbackPushforwardAdjunction f) _ (Modules.pushforwardId Y) hmodule

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackIso_right_unit_transport {S : Scheme.{u}} {A C : AlgebraicSpace S}
    (p : C ⟶ C) (k l : A ⟶ C) (hp : p = 𝟙 C) (hl : l = k ≫ p)
    (L : C.Modules) (M : A.Modules) (i : (Modules.pullback k).obj L ≅ M) :
    (eqToIso (congrArg Modules.pullback
      ((hl.trans (congrArg (fun q => k ≫ q) hp)).trans (Category.comp_id k)))).symm.app L ≪≫
      (eqToIso (congrArg Modules.pullback hl)).app L ≪≫
      (Modules.pullbackCompIso k p).symm.app L ≪≫
      (Modules.pullback k).mapIso
        ((eqToIso (congrArg Modules.pullback hp)).app L ≪≫
          (Modules.pullbackIdIso C).app L) ≪≫ i = i := by
  have hunit := pullback_right_unit k
  subst p
  subst l
  simp only [eqToIso_refl]
  apply Iso.ext
  have hc := congrArg (fun e => e.inv.app L) hunit
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
    whiskerRight_app, Functor.leftUnitor_inv_app, eqToIso_refl, Iso.refl_inv,
    NatTrans.id_app] at hc
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, Functor.mapIso_hom]
  have hm : (Modules.pullback k).map ((Modules.pullbackIdIso C).inv.app L) ≫
      (Modules.pullback k).map ((Modules.pullbackIdIso C).hom.app L) = 𝟙 _ :=
    ((Modules.pullback k).map_comp _ _).symm.trans
      ((congrArg (Modules.pullback k).map (Iso.inv_hom_id_app (Modules.pullbackIdIso C) L)).trans
        ((Modules.pullback k).map_id _))
  calc
    _ = (𝟙 _ ≫ (Modules.pullbackCompIso k (𝟙 C)).inv.app L) ≫
        ((Modules.pullback k).map ((Modules.pullbackIdIso C).hom.app L) ≫ i.hom) :=
      (Category.assoc _ _ _).symm
    _ = (𝟙 _ ≫ (Modules.pullback k).map ((Modules.pullbackIdIso C).inv.app L)) ≫
        ((Modules.pullback k).map ((Modules.pullbackIdIso C).hom.app L) ≫ i.hom) :=
      congrArg (fun q => q ≫
        ((Modules.pullback k).map ((Modules.pullbackIdIso C).hom.app L) ≫ i.hom)) hc
    _ = 𝟙 _ ≫ ((Modules.pullback k).map ((Modules.pullbackIdIso C).inv.app L) ≫
        (Modules.pullback k).map ((Modules.pullbackIdIso C).hom.app L)) ≫ i.hom := by
      simp only [Category.assoc]
    _ = 𝟙 _ ≫ 𝟙 _ ≫ i.hom := congrArg (fun q => 𝟙 _ ≫ q ≫ i.hom) hm
    _ = i.hom := (Category.id_comp _).trans (Category.id_comp _)

end UnitLaws

set_option backward.isDefEq.respectTransparency false in
/-- Composing an identity on the left leaves a Picard morphism unchanged. -/
theorem Hom.id_comp {f : X ⟶ B} {x y : Object f} (α : Hom x y) :
    Hom.comp (Hom.id x) α = α := by
  rcases α with ⟨b, i⟩
  apply homMk_transport (Category.id_comp b)
  dsimp only [Hom.compIso, Hom.idIso, Hom.iso, Hom.base, Hom.id, homMk,
    CohStack.pullbackFiberMapCompIso, CohStack.pullbackFiberMapIdIso]
  simpa only [Iso.trans_assoc] using pullbackIso_left_unit_transport
    (CohStack.fiberMap f (𝟙 x.σ)) (CohStack.fiberMap f b)
    (CohStack.fiberMap f (𝟙 x.σ ≫ b)) (CohStack.fiberMap_id_eq f x.σ)
    (CohStack.fiberMap_comp_eq f (𝟙 x.σ) b) y.line x.line i

set_option backward.isDefEq.respectTransparency false in
/-- Composing an identity on the right leaves a Picard morphism unchanged. -/
theorem Hom.comp_id {f : X ⟶ B} {x y : Object f} (α : Hom x y) :
    Hom.comp α (Hom.id y) = α := by
  rcases α with ⟨b, i⟩
  apply homMk_transport (Category.comp_id b)
  dsimp only [Hom.compIso, Hom.idIso, Hom.iso, Hom.base, Hom.id, homMk,
    CohStack.pullbackFiberMapCompIso, CohStack.pullbackFiberMapIdIso]
  simpa only [Iso.trans_assoc] using pullbackIso_right_unit_transport
    (CohStack.fiberMap f (𝟙 y.σ)) (CohStack.fiberMap f b)
    (CohStack.fiberMap f (b ≫ 𝟙 y.σ)) (CohStack.fiberMap_id_eq f y.σ)
    (CohStack.fiberMap_comp_eq f b (𝟙 y.σ)) y.line x.line i

/-- Composition of Picard morphisms is associative. -/
theorem Hom.assoc {f : X ⟶ B} {w x y z : Object f}
    (α : Hom w x) (β : Hom x y) (γ : Hom y z) :
    Hom.comp (Hom.comp α β) γ = Hom.comp α (Hom.comp β γ) := sorry

/-- The category of invertible modules on scheme-valued fibers, with pullback
isomorphisms as morphisms. -/
def category (f : X ⟶ B) : CategoryTheory.Cat.{u + 1, u + 1} :=
  ⟨Object f, {
    Hom := Hom
    id := Hom.id
    comp := fun α β ↦ Hom.comp α β
    id_comp := Hom.id_comp
    comp_id := Hom.comp_id
    assoc := Hom.assoc
  }⟩

/-- The carrier of the Picard category. -/
abbrev Obj (f : X ⟶ B) : Type (u + 1) := category f

/-- Construct an object of the Picard category from an invertible module. -/
def ofLine {f : X ⟶ B} (σ : CohStack.SchemesOver B)
    (L : (CohStack.fiber f σ).Modules) [isInvertibleObject L] : Obj f :=
  Object.ofLine σ L

/-- The test scheme of `ofLine σ L` is `σ`. -/
theorem ofLine_σ {f : X ⟶ B} (σ : CohStack.SchemesOver B)
    (L : (CohStack.fiber f σ).Modules) [isInvertibleObject L] :
    (ofLine σ L).σ = σ := rfl

/-- The module of `ofLine σ L` is `L`. -/
theorem ofLine_line {f : X ⟶ B} (σ : CohStack.SchemesOver B)
    (L : (CohStack.fiber f σ).Modules) [isInvertibleObject L] :
    (ofLine σ L).line = L := rfl

/-- An object of `Obj f` is an invertible module on the corresponding fibre. -/
theorem Obj.spec {f : X ⟶ B} (x : Obj f) : isInvertibleObject x.line := x.invertible

/-- An object constructed from an invertible module has the supplied test scheme
and module, and its module is tensor-invertible. -/
theorem ofLine_spec {f : X ⟶ B} (σ : CohStack.SchemesOver B)
    (L : (CohStack.fiber f σ).Modules) [isInvertibleObject L] :
    (ofLine σ L).σ = σ ∧ (ofLine σ L).line = L ∧
      isInvertibleObject (ofLine σ L).line := ⟨rfl, rfl, (ofLine σ L).invertible⟩

/-- A Picard morphism constructed from a base map and a module isomorphism has
both supplied components. -/
theorem homMk_spec {f : X ⟶ B} {x y : Obj f} (base : x.σ ⟶ y.σ)
    (iso : (Modules.pullback (CohStack.fiberMap f base)).obj y.line ≅ x.line) :
    (homMk base iso).base = base ∧ (homMk base iso).iso = iso := ⟨rfl, rfl⟩

/-- The base map of an identity projects to the identity of the test scheme. -/
theorem pMapId {f : X ⟶ B} (x : Obj f) :
    (Hom.id x).base.left = 𝟙 x.σ.left := rfl

/-- The base map of a composite projects to the composite of the test scheme maps. -/
theorem pMapComp {f : X ⟶ B} {x y z : Obj f} (α : x ⟶ y) (β : y ⟶ z) :
    (Hom.comp α β).base.left = α.base.left ≫ β.base.left := rfl

/-- The projection `(T, g, L) ↦ T` from `Obj f` to `(Sch/S)`. -/
def p (f : X ⟶ B) : Obj f ⥤ Over S where
  obj x := x.σ.left
  map α := α.base.left
  map_id := pMapId
  map_comp := fun α β ↦ pMapComp α β

/-- The object part of `p` is the underlying scheme over `S`. -/
theorem p_obj {f : X ⟶ B} (x : Obj f) : (p f).obj x = x.σ.left := rfl

/-- The morphism part of `p` is the underlying morphism of schemes over `S`. -/
theorem p_map {f : X ⟶ B} {x y : Obj f} (α : x ⟶ y) :
    (p f).map α = α.base.left := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Given a base factorization, the invertible line maps have a unique factorization. -/
theorem Hom.existsUnique_comp {f : X ⟶ B} {a b c : Object f}
    (α : Hom a b) (τ : Hom c b) (h : c.σ ⟶ a.σ)
    (hh : h ≫ α.base = τ.base) :
    ∃! χ : Hom c a, χ.base = h ∧ Hom.comp χ α = τ := by
  rcases τ with ⟨k, eτ⟩
  change h ≫ α.base = k at hh
  subst k
  let comparison := (CohStack.pullbackFiberMapCompIso f h α.base).app b.line ≪≫
    (Modules.pullbackCompIso (CohStack.fiberMap f h)
      (CohStack.fiberMap f α.base)).symm.app b.line ≪≫
    (Modules.pullback (CohStack.fiberMap f h)).mapIso α.iso
  have comp_eq (i : (Modules.pullback (CohStack.fiberMap f h)).obj a.line ≅ c.line) :
      Hom.comp (homMk h i) α = homMk (h ≫ α.base) (comparison ≪≫ i) := by
    apply congrArg (homMk (h ≫ α.base))
    simp only [Hom.compIso, comparison, Hom.base, Hom.iso, homMk, Iso.trans_assoc]
  refine ⟨homMk h (comparison.symm ≪≫ eτ), ⟨rfl, ?_⟩, ?_⟩
  · rw [comp_eq]
    apply congrArg (homMk (h ≫ α.base))
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  · intro χ hχ
    rcases χ with ⟨k, i⟩
    rcases hχ with ⟨hk, hcomp⟩
    change k = h at hk
    subst k
    have hiso : comparison ≪≫ i = eτ := by
      have heq := (comp_eq i).symm.trans hcomp
      exact eq_of_heq (Sigma.mk.inj heq).2
    apply congrArg (homMk h)
    apply Iso.ext
    have heq : comparison.hom ≫ i.hom = eτ.hom := congrArg Iso.hom hiso
    calc
      i.hom = comparison.inv ≫ (comparison.hom ≫ i.hom) := by simp
      _ = comparison.inv ≫ eτ.hom := by rw [heq]

set_option backward.isDefEq.respectTransparency false in
/-- Every Picard arrow has the Cartesian universal property over its base map. -/
theorem p_isStronglyCartesian {f : X ⟶ B} {a b : Obj f} (α : a ⟶ b) :
    (p f).IsStronglyCartesian ((p f).map α) α := by
  refine { toIsHomLift := Functor.IsHomLift.map α, universal_property' := ?_ }
  intro c g τ hτ
  letI : (p f).IsHomLift (g ≫ α.base.left) τ := hτ
  have hb : τ.base.left = g ≫ α.base.left :=
    (IsHomLift.eq_of_isHomLift (p f) (g ≫ α.base.left) τ).symm
  let h : c.σ ⟶ a.σ := CostructuredArrow.homMk g (by
    rw [← CostructuredArrow.w α.base, ← Category.assoc,
      ← (ofOverFunctor S).map_comp, ← hb]
    exact CostructuredArrow.w τ.base)
  have hh : h ≫ α.base = τ.base := CostructuredArrow.hom_ext _ _ hb.symm
  obtain ⟨χ, ⟨hχ, hcomp⟩, huniq⟩ := Hom.existsUnique_comp α τ h hh
  refine ⟨χ, ⟨?_, hcomp⟩, ?_⟩
  · apply IsHomLift.of_fac' (p f) g χ rfl rfl
    simpa [p, h] using congrArg (fun k => k.left) hχ
  · intro ψ hψ
    apply huniq ψ
    refine ⟨?_, hψ.2⟩
    letI := hψ.1
    apply CostructuredArrow.hom_ext
    exact (IsHomLift.eq_of_isHomLift (p f) g ψ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The Picard projection is fibered in groupoids over `Over S`. -/
instance p_isFiberedInGroupoids (f : X ⟶ B) :
    Functor.IsFibered.InGroupoids (p f) := by
  refine { toIsFibered := ?_, all_isCartesian := ?_ }
  · apply Functor.IsFibered.of_exists_isStronglyCartesian
    intro b R g
    let σ : CohStack.SchemesOver B :=
      CostructuredArrow.mk ((ofOverFunctor S).map g ≫ b.σ.hom)
    let h : σ ⟶ b.σ := CostructuredArrow.homMk g
    letI : isInvertibleObject b.line := b.invertible
    letI := Modules.isInvertibleObject_pullback (CohStack.fiberMap f h) b.line
    let a : Obj f := ofLine σ ((Modules.pullback (CohStack.fiberMap f h)).obj b.line)
    let α : a ⟶ b := homMk h (Iso.refl _)
    exact ⟨a, α, p_isStronglyCartesian α⟩
  · intro a b α
    letI := p_isStronglyCartesian α
    exact Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian
      (p f) ((p f).map α) α

end AlgebraicGeometry.AlgebraicSpace.Picard
