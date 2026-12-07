module

public import Mathlib.CategoryTheory.Core
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Colimit.VectorBundle
public import ReasLib.CategoryTheory.Functor.AsSmall
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Composition
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Identity

/-!
# Pullback on Frobenius-colimit module models

This module constructs pullback both on vector bundles and on finite locally free modules over
Frobenius-colimit structure sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.FrobeniusColimit

/-- Pullback along a scheme morphism preserves finite locally free module sheaves. -/
theorem vectorBundlesPullback_mapsTo {S T : Scheme.{u}} (f : T ⟶ S) :
    (fun E : S.Modules ↦ Scheme.Modules.IsFiniteLocallyFree E) ≤
      ObjectProperty.inverseImage
        (fun E : T.Modules ↦ Scheme.Modules.IsFiniteLocallyFree E)
        (Scheme.Modules.pullback f) := by
  intro E hE
  letI := hE
  exact Scheme.Modules.pullback_isFiniteLocallyFree f E

/-- Pullback along a scheme morphism, restricted to the small categories of vector bundles. -/
def vectorBundlesPullback {S T : Scheme.{u}} (f : T ⟶ S) :
    vectorBundles S ⥤ vectorBundles T :=
  AsSmall.down ⋙
    ObjectProperty.FullSubcategory.restrict
      (Scheme.Modules.pullback f) (vectorBundlesPullback_mapsTo f) ⋙
    AsSmall.up

/-- The underlying module of restricted vector-bundle pullback is ordinary module pullback. -/
theorem vectorBundlesPullback_obj {S T : Scheme.{u}} (f : T ⟶ S)
    (E : vectorBundles S) :
    (ULift.down ((vectorBundlesPullback f).obj E)).obj =
      (Scheme.Modules.pullback f).obj (ULift.down E).obj := by rfl

/-- A functor between Frobenius colimits is stagewise pullback along a scheme morphism when it
agrees with ordinary vector-bundle pullback at every Frobenius stage. -/
class IsStagewisePullback.{v} (p : ℕ) [Fact p.Prime] {S T : Scheme.{v}}
    [S.IsCharP p] [T.IsCharP p] (f : T ⟶ S)
    (G : vectorBundleColimit p S ⥤ vectorBundleColimit p T) : Prop where
  stageIso (n : ℕ) : Nonempty
    (stage p S n ⋙ G ≅ vectorBundlesPullback f ⋙ stage p T n)

/-- Stagewise pullback is equivalent to the existence of the displayed natural isomorphism at
every Frobenius stage. -/
theorem isStagewisePullback_iff (p : ℕ) [Fact p.Prime] {S T : Scheme.{u}}
    [S.IsCharP p] [T.IsCharP p] (f : T ⟶ S)
    (G : vectorBundleColimit p S ⥤ vectorBundleColimit p T) :
    IsStagewisePullback p f G ↔ ∀ n, Nonempty
      (stage p S n ⋙ G ≅ vectorBundlesPullback f ⋙ stage p T n) := by
  exact ⟨fun h ↦ h.stageIso, fun h ↦ ⟨h⟩⟩

/-- The identity functor is stagewise pullback along the identity scheme morphism. -/
instance instIsStagewisePullbackId (p : ℕ) [Fact p.Prime] (S : Scheme.{u})
    [S.IsCharP p] :
    IsStagewisePullback p (𝟙 S) (𝟭 (vectorBundleColimit p S)) := by
  let e : vectorBundlesPullback (𝟙 S) ≅ 𝟭 (vectorBundles S) :=
    Functor.asSmallMapIso.{u + 1}
      (ObjectProperty.FullSubcategory.restrict.natIso
        (vectorBundlesPullback_mapsTo (𝟙 S))
        (ObjectProperty.FullSubcategory.restrict.mapsToId _)
        (Scheme.Modules.pullbackId S)) ≪≫
      Functor.asSmallMapIso.{u + 1} (ObjectProperty.FullSubcategory.restrict.idIso _) ≪≫
      AsSmall.equiv.counitIso
  exact ⟨fun n ↦ ⟨(Functor.rightUnitor _) ≪≫
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight e.symm (stage p S n)⟩⟩

/-- A composite of stagewise pullback functors is stagewise pullback along the composite scheme
morphism. -/
instance instIsStagewisePullbackComp (p : ℕ) [Fact p.Prime]
    {S T U : Scheme.{u}} [S.IsCharP p] [T.IsCharP p] [U.IsCharP p]
    (f : T ⟶ S) (g : U ⟶ T)
    (F : vectorBundleColimit p S ⥤ vectorBundleColimit p T)
    (G : vectorBundleColimit p T ⥤ vectorBundleColimit p U)
    [IsStagewisePullback p f F] [IsStagewisePullback p g G] :
    IsStagewisePullback p (g ≫ f) (F ⋙ G) := by
  let e : vectorBundlesPullback (g ≫ f) ≅
      vectorBundlesPullback f ⋙ vectorBundlesPullback g :=
    Functor.asSmallMapIso.{u + 1}
      (ObjectProperty.FullSubcategory.restrict.natIso
        (vectorBundlesPullback_mapsTo (g ≫ f))
        (ObjectProperty.FullSubcategory.restrict.mapsToComp
          (vectorBundlesPullback_mapsTo f) (vectorBundlesPullback_mapsTo g))
        (Scheme.Modules.pullbackComp g f).symm) ≪≫
      Functor.asSmallMapIso.{u + 1}
        (ObjectProperty.FullSubcategory.restrict.compIso _ _
          (vectorBundlesPullback_mapsTo f) (vectorBundlesPullback_mapsTo g))
  constructor
  intro n
  obtain ⟨eF⟩ := IsStagewisePullback.stageIso (p := p) (f := f) (G := F) n
  obtain ⟨eG⟩ := IsStagewisePullback.stageIso (p := p) (f := g) (G := G) n
  exact ⟨(Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight eF G ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (vectorBundlesPullback f) eG ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.symm (stage p U n)⟩

namespace ModuleModel

/-- The space underlying a scheme, equipped with its Frobenius-colimit sheaf of rings. -/
def ringedSpace (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) [X.IsCharP p] :
    SheafedSpace RingCat.{u} where
  carrier := X
  presheaf := (ringSheaf p X).presheaf
  IsSheaf := (ringSheaf p X).2

/-- The underlying topological space of the Frobenius-colimit ringed space is the scheme's
underlying space. -/
theorem ringedSpace_carrier (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) [X.IsCharP p] :
    (ringedSpace p X : TopCat) = X := by rfl

/-- The structure sheaf of the Frobenius-colimit ringed space is the Frobenius-colimit sheaf. -/
theorem ringedSpace_sheaf (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) [X.IsCharP p] :
    (ringedSpace p X).sheaf = ringSheaf p X := by rfl

set_option backward.isDefEq.respectTransparency false in
/-- The maps from the Frobenius stages on the target to the pushforward of the colimit sheaf on
the source form a cocone. -/
theorem mapCocone_naturality (p : ℕ) [Fact p.Prime] {X Y : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] (f : X ⟶ Y) {i j : ℕ} (g : i ⟶ j) :
    (ringSheafDiagram p Y).map g ≫
        RingedSpace.Hom.toRingCatSheafHom f.toShHom ≫
          (TopCat.Sheaf.pushforward RingCat.{u} f.base).map (toRingSheaf p X j) =
      RingedSpace.Hom.toRingCatSheafHom f.toShHom ≫
          (TopCat.Sheaf.pushforward RingCat.{u} f.base).map (toRingSheaf p X i) ≫
        ((Functor.const ℕ).obj
          ((TopCat.Sheaf.pushforward RingCat.{u} f.base).obj (ringSheaf p X))).map g := by
  let H := TopCat.Sheaf.pushforward RingCat.{u} f.base
  let a : Y.ringCatSheaf ⟶ H.obj X.ringCatSheaf :=
    RingedSpace.Hom.toRingCatSheafHom f.toShHom
  have h : ringSheafMap p Y ≫ a = a ≫ H.map (ringSheafMap p X) := by
    apply Sheaf.hom_ext
    ext U s
    exact map_pow (f.app U.unop).hom s p
  let t : ringSheafDiagram p Y ⟶ (Functor.const ℕ).obj (H.obj (ringSheaf p X)) :=
    NatTrans.ofSequence (fun n ↦ a ≫ H.map (toRingSheaf p X n)) (by
      intro n
      simp only [ringSheafDiagram, Functor.ofSequence_map_homOfLE_succ]
      rw [← Category.assoc, h, Category.assoc, ← H.map_comp]
      have hn := (ringSheafCocone p X).w (homOfLE n.le_succ)
      change (ringSheafDiagram p X).map (homOfLE n.le_succ) ≫
        toRingSheaf p X (n + 1) = toRingSheaf p X n at hn
      simp only [ringSheafDiagram, Functor.ofSequence_map_homOfLE_succ] at hn
      rw [hn]
      exact (Category.comp_id (a ≫ H.map (toRingSheaf p X n))).symm)
  exact t.naturality g

/-- The cocone on the target's Frobenius diagram obtained by pushing forward the source's
Frobenius-colimit sheaf along a scheme morphism. -/
def mapCocone (p : ℕ) [Fact p.Prime] {X Y : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] (f : X ⟶ Y) : Cocone (ringSheafDiagram p Y) where
  pt := (TopCat.Sheaf.pushforward RingCat.{u} f.base).obj (ringSheaf p X)
  ι :=
    { app := fun n ↦ RingedSpace.Hom.toRingCatSheafHom f.toShHom ≫
        (TopCat.Sheaf.pushforward RingCat.{u} f.base).map (toRingSheaf p X n)
      naturality := fun {_ _} g ↦ mapCocone_naturality p f g }

/-- The leg of the induced Frobenius-colimit cocone at a specified stage. -/
theorem mapCocone_ι (p : ℕ) [Fact p.Prime] {X Y : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] (f : X ⟶ Y) (n : ℕ) :
    (mapCocone p f).ι.app n =
      RingedSpace.Hom.toRingCatSheafHom f.toShHom ≫
        (TopCat.Sheaf.pushforward RingCat.{u} f.base).map (toRingSheaf p X n) := by rfl

/-- A scheme morphism induces a morphism between the corresponding Frobenius-colimit ringed
spaces. -/
def map (p : ℕ) [Fact p.Prime] {X Y : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] (f : X ⟶ Y) : ringedSpace p X ⟶ ringedSpace p Y :=
  InducedCategory.homMk
    { base := f.base
      c := (ringSheafDesc p Y (mapCocone p f)).hom }

/-- The map on Frobenius-colimit structure sheaves commutes with every stage map. -/
theorem toRingSheaf_map (p : ℕ) [Fact p.Prime] {X Y : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] (f : X ⟶ Y) (n : ℕ) :
    toRingSheaf p Y n ≫
        (⟨(map p f).hom.c⟩ : ringSheaf p Y ⟶
          (TopCat.Sheaf.pushforward RingCat.{u} f.base).obj (ringSheaf p X)) =
      RingedSpace.Hom.toRingCatSheafHom f.toShHom ≫
        (TopCat.Sheaf.pushforward RingCat.{u} f.base).map (toRingSheaf p X n) :=
  (ringSheafCoconeIsColimit p Y).fac (mapCocone p f) n

/-- The underlying continuous map of the induced Frobenius-colimit ringed-space morphism is the
map underlying the scheme morphism. -/
theorem map_base (p : ℕ) [Fact p.Prime] {X Y : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] (f : X ⟶ Y) :
    (map p f).hom.base = f.base := by rfl

set_option backward.isDefEq.respectTransparency false in
/-- The Frobenius-colimit ringed-space construction preserves identity morphisms. -/
theorem map_id (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) [X.IsCharP p] :
    map p (𝟙 X) = 𝟙 (ringedSpace p X) := by
  apply SheafedSpace.ext (map p (𝟙 X)) (𝟙 _) (by rfl)
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  change (ringSheafDesc p X (mapCocone p (𝟙 X))).hom =
    (𝟙 (ringSheaf p X) : ringSheaf p X ⟶ ringSheaf p X).hom
  apply congrArg (fun a : ringSheaf p X ⟶ ringSheaf p X ↦ a.hom)
  apply (ringSheafCoconeIsColimit p X).hom_ext
  intro n
  calc
    _ = (mapCocone p (𝟙 X)).ι.app n :=
      (ringSheafCoconeIsColimit p X).fac (mapCocone p (𝟙 X)) n
    _ = _ := by
      change (𝟙 X.ringCatSheaf) ≫ toRingSheaf p X n = toRingSheaf p X n ≫ 𝟙 _
      simp only [Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The map on Frobenius-colimit sheaves respects composition of scheme morphisms. -/
theorem map_sheaf_comp (p : ℕ) [Fact p.Prime] {X Y Z : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] [Z.IsCharP p] (f : X ⟶ Y) (g : Y ⟶ Z) :
    (⟨(map p (f ≫ g)).hom.c⟩ : ringSheaf p Z ⟶
      (TopCat.Sheaf.pushforward RingCat.{u} (f ≫ g).base).obj (ringSheaf p X)) =
    (⟨(map p g).hom.c⟩ : ringSheaf p Z ⟶
      (TopCat.Sheaf.pushforward RingCat.{u} g.base).obj (ringSheaf p Y)) ≫
      (TopCat.Sheaf.pushforward RingCat.{u} g.base).map
        (⟨(map p f).hom.c⟩ : ringSheaf p Y ⟶
          (TopCat.Sheaf.pushforward RingCat.{u} f.base).obj (ringSheaf p X)) := by
  symm
  apply (ringSheafCoconeIsColimit p Z).uniq (mapCocone p (f ≫ g))
  intro n
  change toRingSheaf p Z n ≫
    ((⟨(map p g).hom.c⟩ : ringSheaf p Z ⟶
      (TopCat.Sheaf.pushforward RingCat.{u} g.base).obj (ringSheaf p Y)) ≫
      (TopCat.Sheaf.pushforward RingCat.{u} g.base).map
        (⟨(map p f).hom.c⟩ : ringSheaf p Y ⟶
          (TopCat.Sheaf.pushforward RingCat.{u} f.base).obj (ringSheaf p X))) = _
  rw [← Category.assoc, toRingSheaf_map, Category.assoc,
    ← Functor.map_comp, toRingSheaf_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The Frobenius-colimit ringed-space construction preserves composition. -/
theorem map_comp (p : ℕ) [Fact p.Prime] {X Y Z : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] [Z.IsCharP p] (f : X ⟶ Y) (g : Y ⟶ Z) :
    map p (f ≫ g) = map p f ≫ map p g := by
  apply SheafedSpace.ext (map p (f ≫ g)) (map p f ≫ map p g) (by rfl)
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  exact congrArg
    (fun a : ringSheaf p Z ⟶
      (TopCat.Sheaf.pushforward RingCat.{u} (f ≫ g).base).obj (ringSheaf p X) ↦ a.hom)
    (map_sheaf_comp p f g)

/-- Pullback along the induced Frobenius-colimit ringed-space morphism preserves finite locally
free module sheaves. -/
theorem pullback_mapsTo (p : ℕ) [Fact p.Prime] {X Y : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] (f : X ⟶ Y) :
    (fun E : SheafOfModules.{u} (ringSheaf p Y) ↦
      SheafOfModules.IsFiniteLocallyFree E) ≤
      ObjectProperty.inverseImage
        (fun E : SheafOfModules.{u} (ringSheaf p X) ↦
          SheafOfModules.IsFiniteLocallyFree E)
        (SheafOfModules.pullback
          (⟨(map p f).hom.c⟩ : ringSheaf p Y ⟶
            (TopCat.Sheaf.pushforward RingCat.{u} f.base).obj (ringSheaf p X))) := by
  intro E hE
  letI := hE
  exact SheafOfModules.pullback_isFiniteLocallyFree _ E

/-- Pullback along a scheme morphism on finite locally free modules over Frobenius-colimit
structure sheaves. -/
def pullback (p : ℕ) [Fact p.Prime] {X Y : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] (f : X ⟶ Y) :
    finiteLocallyFreeModules p Y ⥤ finiteLocallyFreeModules p X :=
  Functor.asSmall.{u + 1}
    (ObjectProperty.FullSubcategory.restrict
      (SheafOfModules.pullback
        (⟨(map p f).hom.c⟩ : ringSheaf p Y ⟶
          (TopCat.Sheaf.pushforward RingCat.{u} f.base).obj (ringSheaf p X)))
      (pullback_mapsTo p f))

/-- The underlying module of restricted pullback is ordinary module-sheaf pullback along the
induced Frobenius-colimit ringed-space morphism. -/
theorem pullback_obj (p : ℕ) [Fact p.Prime] {X Y : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] (f : X ⟶ Y)
    (E : finiteLocallyFreeModules p Y) :
    (ULift.down ((pullback p f).obj E)).obj =
      (SheafOfModules.pullback
        (⟨(map p f).hom.c⟩ : ringSheaf p Y ⟶
          (TopCat.Sheaf.pushforward RingCat.{u} f.base).obj (ringSheaf p X))).obj
        (ULift.down E).obj := by rfl

/-- The canonical identity comparison for restricted pullback over Frobenius-colimit sheaves. -/
def pullbackIdIso (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) [X.IsCharP p] :
    pullback p (𝟙 X) ≅ 𝟭 (finiteLocallyFreeModules p X) := by
  let ambient : SheafOfModules.pullback
      (⟨(map p (𝟙 X)).hom.c⟩ : ringSheaf p X ⟶
        (TopCat.Sheaf.pushforward RingCat.{u} (𝟙 X : X ⟶ X).base).obj (ringSheaf p X)) ≅
      𝟭 (SheafOfModules.{u} (ringSheaf p X)) :=
    by
      have h : (⟨(map p (𝟙 X)).hom.c⟩ : ringSheaf p X ⟶
          (TopCat.Sheaf.pushforward RingCat.{u} (𝟙 X : X ⟶ X).base).obj (ringSheaf p X)) =
          𝟙 (ringSheaf p X) := by
        apply (ringSheafCoconeIsColimit p X).hom_ext
        intro n
        calc
          _ = (mapCocone p (𝟙 X)).ι.app n :=
            (ringSheafCoconeIsColimit p X).fac (mapCocone p (𝟙 X)) n
          _ = _ := by
            change (𝟙 X.ringCatSheaf) ≫ toRingSheaf p X n = toRingSheaf p X n ≫ 𝟙 _
            simp only [Category.id_comp, Category.comp_id]
      exact eqToIso (congrArg (fun a ↦ SheafOfModules.pullback a) h) ≪≫
        SheafOfModules.pullbackId _
  exact Functor.asSmallMapIso
      (ObjectProperty.FullSubcategory.restrict.natIso
        (pullback_mapsTo p (𝟙 X))
        (ObjectProperty.FullSubcategory.restrict.mapsToId _) ambient) ≪≫
    Functor.asSmallMapIso (ObjectProperty.FullSubcategory.restrict.idIso _) ≪≫
    AsSmall.equiv.counitIso

/-- The canonical composition comparison for restricted pullback over Frobenius-colimit
sheaves. -/
def pullbackCompIso (p : ℕ) [Fact p.Prime] {X Y Z : Scheme.{u}}
    [X.IsCharP p] [Y.IsCharP p] [Z.IsCharP p] (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback p (f ≫ g) ≅ pullback p g ⋙ pullback p f := by
  let ambient := eqToIso (congrArg (fun a ↦ SheafOfModules.pullback.{u} a)
      (map_sheaf_comp p f g)) ≪≫
    (SheafOfModules.pullbackComp
      (⟨(map p g).hom.c⟩ : ringSheaf p Z ⟶
        (TopCat.Sheaf.pushforward RingCat.{u} g.base).obj (ringSheaf p Y))
      (⟨(map p f).hom.c⟩ : ringSheaf p Y ⟶
        (TopCat.Sheaf.pushforward RingCat.{u} f.base).obj (ringSheaf p X))).symm
  exact Functor.asSmallMapIso
      (ObjectProperty.FullSubcategory.restrict.natIso
        (pullback_mapsTo p (f ≫ g))
        (ObjectProperty.FullSubcategory.restrict.mapsToComp
          (pullback_mapsTo p g) (pullback_mapsTo p f)) ambient) ≪≫
    Functor.asSmallMapIso
      (ObjectProperty.FullSubcategory.restrict.compIso _ _
        (pullback_mapsTo p g) (pullback_mapsTo p f))

end ModuleModel

end AlgebraicGeometry.Scheme.FrobeniusColimit
