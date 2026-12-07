module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.ChernClass
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.CategoryTheory.Sites.SheafCohomology.ConstantPullback
public import ReasLib.Topology.Sheaf.Pullback

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits CategoryTheory.Abelian

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LogarithmicForms

variable {X X' S S' : Scheme.{u}} {g : X' ⟶ X} {h : X ⟶ S} {h' : X' ⟶ S'}
variable {k : S' ⟶ S}

/-- Direct image of additive sheaves along the underlying map of schemes. -/
abbrev additivePushforward (g : X' ⟶ X) :=
  (TopologicalSpace.Opens.map g.base).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology X')

/-- Pullback of a units section by the actual map on structure-sheaf sections. -/
def unitsPullbackSection (g : X' ⟶ X) (U : X.Opensᵒᵖ)
    (x : (Sheaf.unitsAddSheaf X.sheaf).1.obj U) :
    (Sheaf.unitsAddSheaf X'.sheaf).1.obj
      ((TopologicalSpace.Opens.map g.base).op.obj U) :=
  Sheaf.unitsAddSheafSection X'.sheaf
    (Units.map (g.toLRSHom.toShHom.hom.c.app U).hom.toMonoidHom
      (Sheaf.unitsAddSheafUnit X.sheaf x))

/-- Reading out a pulled-back units section gives the structure-sheaf map. -/
theorem unitsPullbackSection_value (g : X' ⟶ X) (U : X.Opensᵒᵖ)
    (x : (Sheaf.unitsAddSheaf X.sheaf).1.obj U) :
    Sheaf.unitsAddSheafValue X'.sheaf (unitsPullbackSection g U x) =
      (g.toLRSHom.toShHom.hom.c.app U).hom (Sheaf.unitsAddSheafValue X.sheaf x) := by
  simp only [unitsPullbackSection, Sheaf.unitsAddSheafValue_section,
    Units.coe_map, Sheaf.unitsAddSheafUnit_val]
  rfl

/-- Units pullback preserves the additive zero (the multiplicative unit). -/
theorem unitsPullbackSection_zero (g : X' ⟶ X) (U : X.Opensᵒᵖ) :
    unitsPullbackSection g U 0 = 0 := by
  apply Sheaf.unitsAddSheafValue_injective X'.sheaf
  rw [unitsPullbackSection_value, Sheaf.unitsAddSheafValue_zero,
    Sheaf.unitsAddSheafValue_zero, map_one]

/-- Units pullback preserves the additive operation (multiplication of units). -/
theorem unitsPullbackSection_add (g : X' ⟶ X) (U : X.Opensᵒᵖ)
    (x y : (Sheaf.unitsAddSheaf X.sheaf).1.obj U) :
    unitsPullbackSection g U (x + y) =
      unitsPullbackSection g U x + unitsPullbackSection g U y := by
  apply Sheaf.unitsAddSheafValue_injective X'.sheaf
  rw [unitsPullbackSection_value, Sheaf.unitsAddSheafValue_add,
    Sheaf.unitsAddSheafValue_add, unitsPullbackSection_value,
    unitsPullbackSection_value, map_mul]

/-- The additive map on units sections. -/
def unitsPullbackSectionHom (g : X' ⟶ X) (U : X.Opensᵒᵖ) :
    (Sheaf.unitsAddSheaf X.sheaf).1.obj U →+
      (Sheaf.unitsAddSheaf X'.sheaf).1.obj
        ((TopologicalSpace.Opens.map g.base).op.obj U) where
  toFun := unitsPullbackSection g U
  map_zero' := unitsPullbackSection_zero g U
  map_add' := unitsPullbackSection_add g U

/-- The units maps commute with restriction because the structure-sheaf map does. -/
theorem unitsPullbackSection_naturality (g : X' ⟶ X) {U V : X.Opensᵒᵖ} (r : U ⟶ V) :
    (Sheaf.unitsAddSheaf X.sheaf).1.map r ≫
        AddCommGrpCat.ofHom (unitsPullbackSectionHom g V) =
      AddCommGrpCat.ofHom (unitsPullbackSectionHom g U) ≫
        ((additivePushforward g).obj (Sheaf.unitsAddSheaf X'.sheaf)).1.map r := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Sheaf.unitsAddSheafValue_injective X'.sheaf
  change Sheaf.unitsAddSheafValue X'.sheaf
      (unitsPullbackSection g V ((Sheaf.unitsAddSheaf X.sheaf).1.map r x)) =
    Sheaf.unitsAddSheafValue X'.sheaf
      ((Sheaf.unitsAddSheaf X'.sheaf).1.map
        ((TopologicalSpace.Opens.map g.base).op.map r) (unitsPullbackSection g U x))
  rw [unitsPullbackSection_value, Sheaf.unitsAddSheafValue_map,
    Sheaf.unitsAddSheafValue_map, unitsPullbackSection_value]
  exact ConcreteCategory.congr_hom (g.toLRSHom.toShHom.hom.c.naturality r)
    (Sheaf.unitsAddSheafValue X.sheaf x)

/-- The map on units induced by the actual structure-sheaf morphism. -/
def unitsSheafPullback (g : X' ⟶ X) :
    Sheaf.unitsAddSheaf X.sheaf ⟶
      (additivePushforward g).obj (Sheaf.unitsAddSheaf X'.sheaf) :=
  ObjectProperty.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom (unitsPullbackSectionHom g U)
      naturality := fun {_ _} r ↦ unitsPullbackSection_naturality g r }

/-- The underlying additive map of relative one-forms of the geometric de Rham map. -/
def ambientSheafPullback (sq : CommSq g h' h k) :
    additiveTerm h 1 ⟶ (additivePushforward g).obj (additiveTerm h' 1) :=
  (RingedSite.Hom.underlyingAbelianSheafFunctor.{u}
    (RingedSpace.DeRham.coefficientSite h.toLRSHom.toShHom)).map
      ((RingedSpace.DeRham.map
        (sq.map (Scheme.forgetToLocallyRingedSpace ⋙
          LocallyRingedSpace.forgetToSheafedSpace))).f 1)

/-- Pulling back a unit and then applying `dlog` agrees with pulling back its differential. -/
theorem ambientDlog_pullback (sq : CommSq g h' h k) :
    unitsSheafPullback g ≫ (additivePushforward g).map (ambientDlog h') =
      ambientDlog h ≫ ambientSheafPullback sq := sorry

/-- The map on logarithmic one-forms is the restriction of the geometric form map.
The image universal property fixes the restriction uniquely; no pullback data is supplied. -/
def logarithmicSheafPullback (sq : CommSq g h' h k) :
    (logarithmicForms h 1 : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ⟶
      (additivePushforward g).obj (logarithmicForms h' 1 : Sheaf (Opens.grothendieckTopology X') AddCommGrpCat.{u}) :=
  (imageSubobjectIso (ambientDlog h)).hom ≫
    image.map (Arrow.homMk'
      (f := ambientDlog h) (g := (additivePushforward g).map (ambientDlog h'))
      (unitsSheafPullback g) (ambientSheafPullback sq)
      (ambientDlog_pullback sq)) ≫
    image.lift (f := (additivePushforward g).map (ambientDlog h'))
      { I := (additivePushforward g).obj
          (logarithmicForms h' 1 : Sheaf (Opens.grothendieckTopology X') AddCommGrpCat.{u})
        m := (additivePushforward g).map (logarithmicForms h' 1).arrow
        e := (additivePushforward g).map (dlog h')
        fac := by rw [← Functor.map_comp, dlog_arrow] }

/-- The logarithmic restriction agrees with the actual ambient map. -/
theorem logarithmicSheafPullback_arrow (sq : CommSq g h' h k) :
    logarithmicSheafPullback sq ≫
        (additivePushforward g).map (logarithmicForms h' 1).arrow =
      (logarithmicForms h 1).arrow ≫ ambientSheafPullback sq := by
  dsimp only [logarithmicSheafPullback]
  simp only [Category.assoc]
  erw [image.lift_fac]
  erw [image.map_homMk'_ι]
  exact imageSubobject_arrow_assoc (ambientDlog h) (ambientSheafPullback sq)

/-- Geometric `dlog` naturality after restriction to the logarithmic subsheaves. -/
theorem dlog_pullback (sq : CommSq g h' h k) :
    dlog h ≫ logarithmicSheafPullback sq =
      unitsSheafPullback g ≫ (additivePushforward g).map (dlog h') := by
  apply (cancel_mono ((additivePushforward g).map (logarithmicForms h' 1).arrow)).1
  rw [Category.assoc, logarithmicSheafPullback_arrow, ← Category.assoc, dlog_arrow,
    Category.assoc, ← Functor.map_comp, dlog_arrow]
  exact (ambientDlog_pullback sq).symm

/-- A map into a direct image induces cohomology pullback by exact inverse image.
The source integer sheaf is transported by the canonical constant-sheaf isomorphism. -/
def sheafCohomologyPullback (g : X' ⟶ X)
    {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {B : Sheaf (Opens.grothendieckTopology X') AddCommGrpCat.{u}}
    (φ : A ⟶ (additivePushforward g).obj B) (q : ℕ) :
    Sheaf.H.{u} A q →+ Sheaf.H.{u} B q := by
  let F := TopologicalSpace.Opens.map g.base
  let J := Opens.grothendieckTopology X
  let K := Opens.grothendieckTopology X'
  let P := (additivePushforward g).leftAdjoint
  let Z : Sheaf J AddCommGrpCat.{u} :=
    (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let e := F.constantSheafPullbackIso J K (TopCat.Sheaf.topOpenIsTerminal X.toTopCat)
    (show IsTerminal (F.obj ⊤) from by
      change IsTerminal (⊤ : TopologicalSpace.Opens X')
      exact Preorder.isTerminalTop _)
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let ψ : P.obj A ⟶ B :=
    ((F.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).homEquiv A B).symm φ
  exact (Sheaf.H.map ψ q).comp
    (((Ext.mk₀ e.inv).precomp (P.obj A) (zero_add q)).comp
      (P.mapExtAddHom Z A q))

/-- Cohomology pullback respects a commuting square of coefficient morphisms. -/
theorem sheafCohomologyPullback_naturality (g : X' ⟶ X)
    {A A' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {B B' : Sheaf (Opens.grothendieckTopology X') AddCommGrpCat.{u}}
    (φ : A ⟶ (additivePushforward g).obj B)
    (φ' : A' ⟶ (additivePushforward g).obj B') (a : A ⟶ A') (b : B ⟶ B')
    (w : a ≫ φ' = φ ≫ (additivePushforward g).map b) (q : ℕ) :
    (sheafCohomologyPullback g φ' q).comp (Sheaf.H.map a q) =
      (Sheaf.H.map b q).comp (sheafCohomologyPullback g φ q) := by
  let F := TopologicalSpace.Opens.map g.base
  let J := Opens.grothendieckTopology X
  let K := Opens.grothendieckTopology X'
  let P := (additivePushforward g).leftAdjoint
  let adj := F.sheafAdjunctionContinuous AddCommGrpCat.{u} J K
  let e := F.constantSheafPullbackIso J K (TopCat.Sheaf.topOpenIsTerminal X.toTopCat)
    (show IsTerminal (F.obj ⊤) from by
      change IsTerminal (⊤ : TopologicalSpace.Opens X')
      exact Preorder.isTerminalTop _)
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let ψ := (adj.homEquiv A B).symm φ
  let ψ' := (adj.homEquiv A' B').symm φ'
  have hψ : P.map a ≫ ψ' = ψ ≫ b :=
    adj.homEquiv_naturality_right_square a φ' φ b w
  apply AddMonoidHom.ext
  intro x
  change (((Ext.mk₀ e.inv).comp
      ((x.comp (Ext.mk₀ a) (add_zero q)).mapExactFunctor P) (zero_add q)).comp
        (Ext.mk₀ ψ') (add_zero q)) =
    ((((Ext.mk₀ e.inv).comp (x.mapExactFunctor P) (zero_add q)).comp
        (Ext.mk₀ ψ) (add_zero q)).comp (Ext.mk₀ b) (add_zero q))
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  rw [hψ]

/-- Fixed geometric pullback on first units cohomology. -/
def unitsPullback (g : X' ⟶ X) :
    Sheaf.H.{u} (Sheaf.unitsAddSheaf X.sheaf) 1 →+
      Sheaf.H.{u} (Sheaf.unitsAddSheaf X'.sheaf) 1 :=
  sheafCohomologyPullback g (unitsSheafPullback g) 1

/-- Fixed geometric pullback on logarithmic first cohomology. -/
def logarithmicPullback (sq : CommSq g h' h k) : H h 1 1 →+ H h' 1 1 :=
  sheafCohomologyPullback g (logarithmicSheafPullback sq) 1

/-- The fixed cohomology pullbacks commute with logarithmic `dlog`. -/
theorem dlog_naturality (sq : CommSq g h' h k) :
    (logarithmicPullback sq).comp (Sheaf.H.map (dlog h) 1) =
      (Sheaf.H.map (dlog h') 1).comp (unitsPullback g) :=
  sheafCohomologyPullback_naturality g (unitsSheafPullback g)
    (logarithmicSheafPullback sq) (dlog h) (dlog h') (dlog_pullback sq) 1

/-- The geometric units pullback carries the generator-torsor class to the pulled-back
Picard class. -/
theorem picard_naturality (g : X' ⟶ X) :
    (unitsPullback g).comp
        (SheafOfModules.RingedSite.PicardGroup.cohomologyClass X.sheaf) =
      (SheafOfModules.RingedSite.PicardGroup.cohomologyClass X'.sheaf).comp
        (Scheme.Hom.picardPullback g) := sorry

/-- Naturality of logarithmic first Chern homomorphisms for the fixed geometric maps. -/
theorem firstChernHom_naturality (sq : CommSq g h' h k) :
    (logarithmicPullback sq).comp (firstChernHom h) =
      (firstChernHom h').comp (Scheme.Hom.picardPullback g) := by
  change (logarithmicPullback sq).comp
    ((Sheaf.H.map (dlog h) 1).comp _) = _
  rw [← AddMonoidHom.comp_assoc, dlog_naturality, AddMonoidHom.comp_assoc,
    picard_naturality, ← AddMonoidHom.comp_assoc]
  rfl

/-- Fixed geometric pullback carries the logarithmic first Chern class to that of the
module pullback. -/
theorem firstChernClass_naturality (sq : CommSq g h' h k)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    logarithmicPullback sq (firstChernClass h L) =
      firstChernClass h' ((Scheme.Modules.pullback g).obj L) := by
  change logarithmicPullback sq (firstChernHom h (Scheme.Modules.picardClass L)) = _
  have hc := DFunLike.congr_fun (firstChernHom_naturality sq) (Scheme.Modules.picardClass L)
  change logarithmicPullback sq (firstChernHom h (Scheme.Modules.picardClass L)) =
    firstChernHom h' (Scheme.Hom.picardPullback g (Scheme.Modules.picardClass L)) at hc
  rw [hc]
  rw [Scheme.Hom.picardPullback_apply_class]
  rfl

end AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
