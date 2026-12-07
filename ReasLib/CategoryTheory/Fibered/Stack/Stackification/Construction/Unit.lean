module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.DescentEffectivity
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.Basic

/-!
# The comparison into cover descent objects

The comparison maps an original fibre object to its descent datum on the maximal
cover. Restriction comparisons use the original pseudofunctor's actual
composition maps in both directions.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology

noncomputable section

universe u v uF vF

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})

/-- The comparison from the maximal-cover datum of a restriction to the
restriction of the maximal-cover datum uses the original composition inverse. -/
def unitReindexRaw {U V : C} (f : V ⟶ U) (x : F.obj (.mk (op U))) :
    RawHom J F (ofObject J F ((F.map f.op.toLoc).toFunctor.obj x))
      (pullbackObject J F f (ofObject J F x)) where
  cover := ⊤
  left := le_rfl
  right := le_rfl
  arrow :=
    { hom I := (F.mapComp' f.op.toLoc I.f.op.toLoc (I.f ≫ f).op.toLoc rfl).inv.toNatTrans.app x
      comm := by sorry }

/-- The reverse comparison uses the original composition map. -/
def unitReindexInverseRaw {U V : C} (f : V ⟶ U) (x : F.obj (.mk (op U))) :
    RawHom J F (pullbackObject J F f (ofObject J F x))
      (ofObject J F ((F.map f.op.toLoc).toFunctor.obj x)) where
  cover := ⊤
  left := le_rfl
  right := le_rfl
  arrow :=
    { hom I := (F.mapComp' f.op.toLoc I.f.op.toLoc (I.f ≫ f).op.toLoc rfl).hom.toNatTrans.app x
      comm := by sorry }

set_option backward.isDefEq.respectTransparency false in
/-- Both directions of the unit's restriction comparison are explicit classes. -/
def unitReindexIso {U V : C} (f : V ⟶ U) (x : F.obj (.mk (op U))) :
    ofObject J F ((F.map f.op.toLoc).toFunctor.obj x) ≅
      pullbackObject J F f (ofObject J F x) where
  hom := _root_.Quotient.mk'' (unitReindexRaw J F f x)
  inv := _root_.Quotient.mk'' (unitReindexInverseRaw J F f x)
  hom_inv_id := by
    apply _root_.Quotient.sound
    refine ⟨⊤, le_inf le_rfl le_rfl, le_top, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    exact Cat.Hom.inv_hom_id_toNatTrans_app
      (F.mapComp' f.op.toLoc I.f.op.toLoc (I.f ≫ f).op.toLoc rfl) x
  inv_hom_id := by
    apply _root_.Quotient.sound
    refine ⟨⊤, le_inf le_rfl le_rfl, le_top, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    exact Cat.Hom.hom_inv_id_toNatTrans_app
      (F.mapComp' f.op.toLoc I.f.op.toLoc (I.f ≫ f).op.toLoc rfl) x

set_option backward.isDefEq.respectTransparency false in
/-- The restriction comparisons are natural in the original fibre object. -/
def unitReindex {U V : C} (f : V ⟶ U) :
    (F.map f.op.toLoc).toFunctor ⋙ unitFunctor J F V ≅
      unitFunctor J F U ⋙ pullbackFunctor J F f :=
  NatIso.ofComponents (unitReindexIso J F f) (by
    intro x y φ
    apply _root_.Quotient.sound
    refine ⟨⊤, le_inf le_rfl le_rfl, le_inf le_rfl le_rfl, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    change (F.map I.f.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map φ) ≫
        (F.mapComp' f.op.toLoc I.f.op.toLoc (I.f ≫ f).op.toLoc rfl).inv.toNatTrans.app y =
      (F.mapComp' f.op.toLoc I.f.op.toLoc (I.f ≫ f).op.toLoc rfl).inv.toNatTrans.app x ≫
        (F.map (I.f ≫ f).op.toLoc).toFunctor.map φ
    exact (F.mapComp' f.op.toLoc I.f.op.toLoc (I.f ≫ f).op.toLoc rfl).inv.toNatTrans.naturality φ)

/-- Restrict the covering-family comparison along any further base map.
Both maps are obtained by restricting the explicit original transitions and
then using the native pseudofunctor composition maps of `unitReindexIso`. -/
def coveringFamilyReindexIso {ι : Type*} {U : C} {X : ι → C}
    (f : ∀ i, X i ⟶ U) (hf : Sieve.ofArrows X f ∈ J U) (D : F.DescentData f)
    (i : ι) {T : C} (r : T ⟶ X i) :
    pullbackObject J F r (pullbackObject J F (f i) (ofCoveringFamily J F f hf D)) ≅
      ofObject J F ((F.map r.op.toLoc).toFunctor.obj (D.obj i)) :=
  (pullbackFunctor J F r).mapIso (coveringFamilyLocalIso J F f hf D i) ≪≫
    (unitReindexIso J F r (D.obj i)).symm

/-- Computation of the forward map after further restriction. -/
theorem coveringFamilyReindexIso_hom {ι : Type*} {U : C} {X : ι → C}
    (f : ∀ i, X i ⟶ U) (hf : Sieve.ofArrows X f ∈ J U) (D : F.DescentData f)
    (i : ι) {T : C} (r : T ⟶ X i) :
    (coveringFamilyReindexIso J F f hf D i r).hom =
      (pullbackFunctor J F r).map (coveringFamilyLocalIso J F f hf D i).hom ≫
        (unitReindexIso J F r (D.obj i)).inv := rfl

/-- The original pseudofunctor maps to its descent completion through the
actual maximal-cover functors and the actual restriction comparisons. -/
def unitIndexedFunctor : Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor
    (𝟭 C) F (presheaf J F).toPseudofunctor' where
  app U := unitFunctor J F U
  naturality f := unitReindex J F f
  naturality_id := sorry
  naturality_comp := sorry

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion
