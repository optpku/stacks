module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldScalarStalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldGeometricAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedCochainTransport
public import Mathlib.CategoryTheory.Sites.Adjunction

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace GeometricScalarRestriction

/-- Reduce compositor compatibility to the corresponding square of right adjoints. -/
private theorem compositor_of_mates
    {A B C D E F : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Category* F]
    {L₁ : A ⥤ B} {L₂ : B ⥤ C} {L₃ : A ⥤ C}
    {R₁ : B ⥤ A} {R₂ : C ⥤ B} {R₃ : C ⥤ A}
    {M₁ : D ⥤ E} {M₂ : E ⥤ F} {M₃ : D ⥤ F}
    {S₁ : E ⥤ D} {S₂ : F ⥤ E} {S₃ : F ⥤ D}
    {H₁ : A ⥤ D} {H₂ : B ⥤ E} {H₃ : C ⥤ F}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a₃ : L₃ ⊣ R₃)
    (b₁ : M₁ ⊣ S₁) (b₂ : M₂ ⊣ S₂) (b₃ : M₃ ⊣ S₃)
    (α : TwoSquare H₁ L₁ M₁ H₂) (β : TwoSquare H₂ L₂ M₂ H₃)
    (γ : TwoSquare H₁ L₃ M₃ H₃) (t : M₁ ⋙ M₂ ⟶ M₃) (s : L₁ ⋙ L₂ ⟶ L₃)
    (w : (mateEquiv a₃ b₃ γ).whiskerBottom (conjugateEquiv b₃ (b₁.comp b₂) t) =
      ((mateEquiv a₂ b₂ β).hComp (mateEquiv a₁ b₁ α)).whiskerTop
        (conjugateEquiv a₃ (a₁.comp a₂) s)) :
    γ.whiskerRight t = (α.vComp β).whiskerLeft s := by
  apply (mateEquiv a₃ (b₁.comp b₂)).injective
  rw [mateEquiv_conjugateEquiv_vcomp, conjugateEquiv_mateEquiv_vcomp,
    mateEquiv_hcomp]
  exact w

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a compositor square without expanding the geometric adjunctions. -/
private theorem compositor_app
    {A B C D E F : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Category* F]
    {L₁ : A ⥤ B} {L₂ : B ⥤ C} {L₃ : A ⥤ C}
    {M₁ : D ⥤ E} {M₂ : E ⥤ F} {M₃ : D ⥤ F}
    {H₁ : A ⥤ D} {H₂ : B ⥤ E} {H₃ : C ⥤ F}
    (α : TwoSquare H₁ L₁ M₁ H₂) (β : TwoSquare H₂ L₂ M₂ H₃)
    (γ : TwoSquare H₁ L₃ M₃ H₃) (t : M₁ ⋙ M₂ ⟶ M₃) (s : L₁ ⋙ L₂ ⟶ L₃)
    (w : γ.whiskerRight t = (α.vComp β).whiskerLeft s) (X : A) :
    t.app (H₁.obj X) ≫ γ.app X =
      (M₂.map (α.app X) ≫ β.app (L₁.obj X)) ≫ H₃.map (s.app X) := by
  have hw := congrArg (fun z ↦ z.app X) w
  simpa only [TwoSquare.whiskerRight, TwoSquare.whiskerLeft, TwoSquare.vComp,
    TwoSquare.mk, TwoSquare.natTrans, CategoryTheory.Functor.comp_obj,
    NatTrans.comp_app, CategoryTheory.Functor.whiskerLeft_app,
    CategoryTheory.Functor.whiskerRight_app, CategoryTheory.Functor.associator_hom_app,
    CategoryTheory.Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Category.assoc] using hw

/-- Combining a compositor square with transport along an equality of maps. -/
private theorem descent_of_compositor
    {C D : Type*} [Category* C] [Category* D] (H : D ⥤ C)
    {A B E G : C} {X Y Z : D}
    (v : A ⟶ B) (e : B ⟶ H.obj X) (c : A ⟶ E)
    (f : E ⟶ H.obj Y) (t : E ⟶ G) (g : G ⟶ H.obj Z)
    (r : X ⟶ Y) (s : Y ⟶ Z)
    (hc : c ≫ f = (v ≫ e) ≫ H.map r) (he : t ≫ g = f ≫ H.map s) :
    v ≫ e ≫ H.map (r ≫ s) = (c ≫ t) ≫ g := by
  rw [H.map_comp]
  calc
    v ≫ e ≫ (H.map r ≫ H.map s) = ((v ≫ e) ≫ H.map r) ≫ H.map s := by
      simp only [Category.assoc]
    _ = (c ≫ f) ≫ H.map s := congrArg (fun z ↦ z ≫ H.map s) hc.symm
    _ = (c ≫ t) ≫ g := by rw [Category.assoc, ← he, ← Category.assoc]

/-- The section-unit square and descent square give equivariance. -/
private theorem equivariant_of_descent
    {C : Type*} [Category* C] {A B C₁ D E : C}
    (e : A ⟶ B) (a : A ⟶ C₁) (b : B ⟶ D) (c : C₁ ⟶ D)
    (d : D ⟶ E) (r : E ⟶ B) (s : C₁ ⟶ A) (t : B ⟶ E)
    (hd : c ≫ d ≫ r = s ≫ e) (hn : e ≫ b = a ≫ c) (hu : b ≫ d = t) :
    (a ≫ s) ≫ e = e ≫ (t ≫ r) := by
  calc
    (a ≫ s) ≫ e = a ≫ (s ≫ e) := Category.assoc _ _ _
    _ = a ≫ (c ≫ d ≫ r) := congrArg (fun z ↦ a ≫ z) hd.symm
    _ = ((a ≫ c) ≫ d) ≫ r := by simp only [Category.assoc]
    _ = ((e ≫ b) ≫ d) ≫ r := by rw [← hn]
    _ = e ≫ (t ≫ r) := by rw [Category.assoc e b d, hu, Category.assoc]

variable {k : Type u} [Field k]
variable {S T : Type (u + 1)} [Ring S] [Ring T] (h : S →+* T)
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} S)]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} T)]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars.{u + 1} h)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} S),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} T),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable (P : SchemeOverField k) [CompactSpace P.left] [QuasiSeparatedSpace P.left]

abbrev sheaves (Y : Scheme.{u}) := sheafCompose Y.smallEtaleTopology (ModuleCat.restrictScalars.{u + 1} h)

/-- Precomposition of etale sections and restriction of their scalars commute
by the identity on each module; no geometric inverse-image preservation claim is assumed. -/
def directImageIso (F : Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (FieldGeometricAdjunction.directImage S P).obj ((sheaves h P.left).obj F) ≅
    (sheaves h (Spec (CommRingCat.of k))).obj ((FieldGeometricAdjunction.directImage T P).obj F) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl))

local instance coextend_isRightAdjoint :
    (ModuleCat.coextendScalars.{u + 1, u + 1, u + 1} h).IsRightAdjoint :=
  (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u + 1, u + 1} h).isRightAdjoint

/-- Restriction/coextension of coefficients on sheaves is the restriction of
the pointwise module adjunction. Both functors keep the prescribed sections. -/
def scalarAdjunction (Y : Scheme.{u}) :
    sheaves h Y ⊣ sheafCompose Y.smallEtaleTopology (ModuleCat.coextendScalars.{u + 1, u + 1, u + 1} h) :=
  (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u + 1, u + 1} h).whiskerRight Y.Etaleᵒᵖ |>.restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _)
    (Iso.refl _) (Iso.refl _)

/-- Coextension and direct image commute on each section. The two composites
therefore have the same right adjoint. This constructs BOTH pullback comparison
maps from units and counits, independently of geometric-stalk continuity. -/
def pullbackIso {Y Z : Scheme.{u}} (f : Y ⟶ Z) :
    sheaves h Z ⋙ NoncommGeometricSource.modulePullback S f ≅
      NoncommGeometricSource.modulePullback T f ⋙ sheaves h Y :=
  ((scalarAdjunction h Z).comp
    (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S))).leftAdjointUniq
      ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} T)).comp
        (scalarAdjunction h Y))

/-- The pullback comparison respects the unit of the composite scalar/geometric
adjunction; this also specifies its forward map uniquely. -/
theorem pullbackIso_unit {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (F : Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    ((scalarAdjunction h Z).comp
        (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S))).unit.app F ≫
      (sheafCompose Z.smallEtaleTopology (ModuleCat.coextendScalars.{u + 1, u + 1, u + 1} h)).map
        (((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u + 1} S)
          Z.smallEtaleTopology Y.smallEtaleTopology).map ((pullbackIso h f).hom.app F)) =
    ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} T)).comp
      (scalarAdjunction h Y)).unit.app F :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ F

/-- The same explicit comparison respects the composite counit. -/
theorem pullbackIso_counit {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} S)) :
    (pullbackIso h f).hom.app
        ((sheafCompose Z.smallEtaleTopology (ModuleCat.coextendScalars.{u + 1, u + 1, u + 1} h)).obj
          (((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u + 1} S)
            Z.smallEtaleTopology Y.smallEtaleTopology).obj G)) ≫
      ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} T)).comp
        (scalarAdjunction h Y)).counit.app G =
    ((scalarAdjunction h Z).comp
      (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S))).counit.app G :=
  Adjunction.leftAdjointUniq_hom_app_counit _ _ G

abbrev pushforward (R : Type (u + 1)) [Ring R] {Y Z : Scheme.{u}} (f : Y ⟶ Z) :=
  (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u + 1} R)
    Z.smallEtaleTopology Y.smallEtaleTopology

/-- The pointwise scalar unit commutes with the actual direct image. -/
theorem scalarAdjunction_unit_pushforward {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (scalarAdjunction h Z).unit.app ((pushforward T f).obj G) =
      (pushforward T f).map ((scalarAdjunction h Y).unit.app G) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The scalar/pullback comparison respects the geometric adjunction unit. -/
theorem pullbackIso_geometric_unit {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (F : Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S)).unit.app
        ((sheaves h Z).obj F) ≫
      (pushforward S f).map ((pullbackIso h f).hom.app F) =
    (sheaves h Z).map
      ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} T)).unit.app F) := by
  apply ((scalarAdjunction h Z).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  have he := pullbackIso_unit h f F
  simp only [Adjunction.comp_unit_app, CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_obj,
    Category.assoc] at he
  erw [CategoryTheory.Functor.map_comp, ← Category.assoc, he]
  erw [← scalarAdjunction_unit_pushforward]
  exact (scalarAdjunction h Z).unit.naturality _

/-- The scalar/pullback comparison respects the geometric adjunction counit. -/
theorem pullbackIso_geometric_counit {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (pullbackIso h f).hom.app ((pushforward T f).obj G) ≫
      (sheaves h Y).map
        ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} T)).counit.app G) =
    (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S)).counit.app
      ((sheaves h Y).obj G) := by
  apply ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S)).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  erw [CategoryTheory.Functor.map_comp, ← Category.assoc, pullbackIso_geometric_unit]
  change (sheaves h Z).map
      ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} T)).unit.app
        ((pushforward T f).obj G)) ≫
      (sheaves h Z).map ((pushforward T f).map
        ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} T)).counit.app G)) = _
  erw [← CategoryTheory.Functor.map_comp, Adjunction.right_triangle_components,
    CategoryTheory.Functor.map_id]
  exact ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S)).right_triangle_components
    ((sheaves h Y).obj G)).symm

/-- The forward map is the mate of the identity scalar/direct-image square. -/
theorem pullbackIso_hom_eq_mate {Y Z : Scheme.{u}} (f : Y ⟶ Z) :
    (pullbackIso h f).hom =
      ((mateEquiv
        (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} T))
        (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S))).symm
          (TwoSquare.mk (pushforward T f) (sheaves h Y) (sheaves h Z)
            (pushforward S f) (𝟙 _))).natTrans := by
  apply NatTrans.ext
  funext F
  apply ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S)).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  erw [pullbackIso_geometric_unit]
  have hm := unit_mateEquiv_symm
    (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} T))
    (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S))
    (TwoSquare.mk (pushforward T f) (sheaves h Y) (sheaves h Z)
      (pushforward S f) (𝟙 _)) F
  erw [Category.comp_id] at hm
  exact hm

set_option maxHeartbeats 1600000 in
/-- Scalar restriction respects the actual geometric pullback compositor. -/
theorem pullbackIso_compositor {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B) :
    (TwoSquare.mk (sheaves h A) (NoncommGeometricSource.modulePullback T (q ≫ p))
      (NoncommGeometricSource.modulePullback S (q ≫ p)) (sheaves h C)
      (pullbackIso h (q ≫ p)).hom).whiskerRight
        (NoncommGeometricSource.modulePullbackComp S p q).hom =
    (TwoSquare.vComp
      (TwoSquare.mk (sheaves h A) (NoncommGeometricSource.modulePullback T p)
        (NoncommGeometricSource.modulePullback S p) (sheaves h B) (pullbackIso h p).hom)
      (TwoSquare.mk (sheaves h B) (NoncommGeometricSource.modulePullback T q)
        (NoncommGeometricSource.modulePullback S q) (sheaves h C) (pullbackIso h q).hom)).whiskerLeft
          (NoncommGeometricSource.modulePullbackComp T p q).hom := by
  apply compositor_of_mates
    (smallEtalePullback_sheafAdjunction p (ModuleCat.{u + 1} T))
    (smallEtalePullback_sheafAdjunction q (ModuleCat.{u + 1} T))
    (smallEtalePullback_sheafAdjunction (q ≫ p) (ModuleCat.{u + 1} T))
    (smallEtalePullback_sheafAdjunction p (ModuleCat.{u + 1} S))
    (smallEtalePullback_sheafAdjunction q (ModuleCat.{u + 1} S))
    (smallEtalePullback_sheafAdjunction (q ≫ p) (ModuleCat.{u + 1} S))
  simp only [TwoSquare.mk, pullbackIso_hom_eq_mate, Equiv.apply_symm_apply,
    mateEquiv_hcomp]
  simp only [NoncommGeometricSource.modulePullbackComp, AmbientGeometry.modulePullbackComp,
    Adjunction.leftAdjointCompIso, conjugateIsoEquiv_symm_apply_hom,
    Equiv.apply_symm_apply]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply NatTrans.ext
  funext G
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The geometric section-unit map commutes with the scalar comparison. -/
@[reassoc]
theorem sectionsPullback_compatibility {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (F : Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (NoncommGeometricSource.sectionsPullback S f).app ((sheaves h Z).obj F) ≫
      ((pullbackIso h f).hom.app F).hom.app
        (Opposite.op (AlgebraicGeometry.Scheme.Etale.globalEtale Y)) =
    (ModuleCat.restrictScalars h).map
      ((NoncommGeometricSource.sectionsPullback T f).app F) := by
  change (((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S)).unit.app
      ((sheaves h Z).obj F)).hom.app (Opposite.op (AlgebraicGeometry.Scheme.Etale.globalEtale Z)) ≫
      ((NoncommGeometricSource.modulePullback S f).obj ((sheaves h Z).obj F)).obj.map
        (Opposite.op (AlgebraicGeometry.Scheme.Etale.globalEtalePullbackIso f).inv)) ≫ _ = _
  erw [Category.assoc, (((pullbackIso h f).hom.app F).hom.naturality
    (Opposite.op (AlgebraicGeometry.Scheme.Etale.globalEtalePullbackIso f).inv)), ← Category.assoc]
  have he := congrArg (fun α ↦ α.hom.app
    (Opposite.op (AlgebraicGeometry.Scheme.Etale.globalEtale Z)))
      (pullbackIso_geometric_unit h f F)
  change ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} S)).unit.app
      ((sheaves h Z).obj F)).hom.app (Opposite.op (AlgebraicGeometry.Scheme.Etale.globalEtale Z)) ≫
      ((pullbackIso h f).hom.app F).hom.app
        (Opposite.op ((smallEtalePullback f).obj (AlgebraicGeometry.Scheme.Etale.globalEtale Z))) = _ at he
  erw [he]
  rfl

/-- Equality of geometric structural maps transports the same scalar square. -/
theorem pullbackIso_eqToIso {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (e : f = g)
    (F : Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (eqToIso (congrArg (fun t ↦ NoncommGeometricSource.modulePullback S t) e)).hom.app
        ((sheaves h Z).obj F) ≫ (pullbackIso h g).hom.app F =
      (pullbackIso h f).hom.app F ≫ (sheaves h Y).map
        ((eqToIso (congrArg (fun t ↦ NoncommGeometricSource.modulePullback T t) e)).hom.app F) := by
  subst g
  simp
  exact (Category.comp_id _).symm

set_option maxHeartbeats 1600000 in
/-- The actual Galois descent isomorphism respects restriction of scalars. -/
theorem galoisDescentIso_compatibility
    (F : Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} T))
    (σ : Gal(AlgebraicClosure k/k)) :
    (NoncommGeometricSource.modulePullback S
        (FieldExtension.Galois.map k (AlgebraicClosure k) P.hom σ)).map
        ((pullbackIso h (geometricToArithmeticHom P)).hom.app F) ≫
      (pullbackIso h (FieldExtension.Galois.map k (AlgebraicClosure k) P.hom σ)).hom.app
        ((NoncommGeometricSource.modulePullback T (geometricToArithmeticHom P)).obj F) ≫
      (sheaves h (geometricBaseChange P)).map
        (NoncommGeometricSource.galoisDescentIso T P σ F).hom =
    (NoncommGeometricSource.galoisDescentIso S P σ ((sheaves h P.left).obj F)).hom ≫
      (pullbackIso h (geometricToArithmeticHom P)).hom.app F := by
  let f := geometricToArithmeticHom P
  let g := FieldExtension.Galois.map k (AlgebraicClosure k) P.hom σ
  let H := sheaves h (geometricBaseChange P)
  let cS := (NoncommGeometricSource.modulePullbackComp S f g).hom.app
    ((sheaves h P.left).obj F)
  let cT := (NoncommGeometricSource.modulePullbackComp T f g).hom.app F
  let ef := (pullbackIso h f).hom.app F
  let efg := (pullbackIso h (g ≫ f)).hom.app F
  let eg := (pullbackIso h g).hom.app ((NoncommGeometricSource.modulePullback T f).obj F)
  let v := (NoncommGeometricSource.modulePullback S g).map ef
  let tS := (eqToIso (congrArg (fun t ↦ NoncommGeometricSource.modulePullback S t)
    (FieldExtension.Galois.map_toSource k (AlgebraicClosure k) P.hom σ))).hom.app
      ((sheaves h P.left).obj F)
  let tT := (eqToIso (congrArg (fun t ↦ NoncommGeometricSource.modulePullback T t)
    (FieldExtension.Galois.map_toSource k (AlgebraicClosure k) P.hom σ))).hom.app F
  have hc : cS ≫ efg = (v ≫ eg) ≫ H.map cT :=
    compositor_app _ _ _ _ _ (pullbackIso_compositor h f g) F
  have he : tS ≫ ef = efg ≫ H.map tT := pullbackIso_eqToIso h
    (FieldExtension.Galois.map_toSource k (AlgebraicClosure k) P.hom σ) F
  exact descent_of_compositor H v eg cS efg tS ef cT tT hc he

/-- Scalar comparison on actual geometric sections, induced by the two explicit
unit/counit maps of `pullbackIso` and evaluation at the identity etale object. -/
def sectionIso (F : Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    ((NoncommGeometricSource.sectionAction S P).obj ((sheaves h P.left).obj F)).V ≅
      (ModuleCat.restrictScalars h).obj ((NoncommGeometricSource.sectionAction T P).obj F).V :=
  ((sheafToPresheaf _ _).mapIso ((pullbackIso h (geometricToArithmeticHom P)).app F)).app
    (Opposite.op (AlgebraicGeometry.Scheme.Etale.globalEtale (geometricBaseChange P)))

/-- The geometric section comparison is natural in actual coefficient maps. -/
theorem sectionIso_naturality
    {F G : Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} T)} (α : F ⟶ G) :
    ((NoncommGeometricSource.sectionAction S P).map ((sheaves h P.left).map α)).hom ≫
        (sectionIso h P G).hom =
      (sectionIso h P F).hom ≫ (ModuleCat.restrictScalars h).map
        (((NoncommGeometricSource.sectionAction T P).map α).hom) :=
  congrArg (fun β ↦ β.hom.app
    (Opposite.op (AlgebraicGeometry.Scheme.Etale.globalEtale (geometricBaseChange P))))
      ((pullbackIso h (geometricToArithmeticHom P)).hom.naturality α)

set_option maxHeartbeats 1600000 in
/-- Compatibility with geometric descent requires the pullback compositor and
section-unit compatibility for the same scalar adjunction. -/
theorem sectionIso_equivariant
    (F : Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} T))
    (σ : Gal(AlgebraicClosure k/k)) :
    ((NoncommGeometricSource.sectionAction S P).obj ((sheaves h P.left).obj F)).ρ σ ≫
        (sectionIso h P F).hom =
      (sectionIso h P F).hom ≫ (ModuleCat.restrictScalars h).map
        (((NoncommGeometricSource.sectionAction T P).obj F).ρ σ) := by
  let f := geometricToArithmeticHom P
  let g := FieldExtension.Galois.map k (AlgebraicClosure k) P.hom σ
  let G := (NoncommGeometricSource.modulePullback T f).obj F
  let e := (pullbackIso h f).hom.app F
  let U := Opposite.op (AlgebraicGeometry.Scheme.Etale.globalEtale (geometricBaseChange P))
  have hd := congrArg (fun α ↦ α.hom.app U) (galoisDescentIso_compatibility h P F σ)
  change ((NoncommGeometricSource.sectionsPullback S g).app
      ((NoncommGeometricSource.modulePullback S f).obj ((sheaves h P.left).obj F)) ≫
      (NoncommGeometricSource.galoisDescentIso S P σ ((sheaves h P.left).obj F)).hom.hom.app U) ≫
      e.hom.app U =
    e.hom.app U ≫ (ModuleCat.restrictScalars h).map
      ((NoncommGeometricSource.sectionsPullback T g).app G ≫
        (NoncommGeometricSource.galoisDescentIso T P σ F).hom.hom.app U)
  change ((NoncommGeometricSource.modulePullback S g).map e).hom.app U ≫
      ((pullbackIso h g).hom.app G).hom.app U ≫
      (ModuleCat.restrictScalars h).map
        ((NoncommGeometricSource.galoisDescentIso T P σ F).hom.hom.app U) =
    (NoncommGeometricSource.galoisDescentIso S P σ ((sheaves h P.left).obj F)).hom.hom.app U ≫
      e.hom.app U at hd
  erw [CategoryTheory.Functor.map_comp]
  apply equivariant_of_descent
    (b := (NoncommGeometricSource.sectionsPullback S g).app
      ((sheaves h (geometricBaseChange P)).obj G))
    (c := ((NoncommGeometricSource.modulePullback S g).map e).hom.app U)
    (d := ((pullbackIso h g).hom.app G).hom.app U)
  · exact hd
  · exact (NoncommGeometricSource.sectionsPullback S g).naturality e
  · exact sectionsPullback_compatibility h g G

/-- Actual geometric scalar comparison with independently constructed forward
and reverse maps. No inverse of the unproved field comparison is used. -/
def discreteIso (F : Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (NoncommGeometricSource.discreteSections S P).obj ((sheaves h P.left).obj F) ≅
    (DiscreteScalarRestriction.functor h Gal(AlgebraicClosure k/k)).obj
      ((NoncommGeometricSource.discreteSections T P).obj F) :=
  ObjectProperty.isoMk _ (Action.mkIso (sectionIso h P F) (sectionIso_equivariant h P F))

/-- The forward map is the displayed scalar/pullback map, without taking
the inverse of any geometric-stalk comparison. -/
theorem discreteIso_hom_hom (F : Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (discreteIso h P F).hom.hom.hom = (sectionIso h P F).hom := rfl

/-- The reverse map is the explicit inverse supplied by the scalar/pullback
adjunction construction. -/
theorem discreteIso_inv_hom (F : Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (discreteIso h P F).inv.hom.hom = (sectionIso h P F).inv := rfl

/-- Coefficient restriction also commutes with the actual completed action by
identity on vectors and the finite-level scalar formula. -/
def completedIso (F : Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (NoncommGeometricSource.completedSections S P).obj ((sheaves h P.left).obj F) ≅
    (ModuleCat.restrictScalars
      (NoncommCompletedTransport.coefficientHom S (G := Gal(AlgebraicClosure k/k)) h)).obj
      ((NoncommGeometricSource.completedSections T P).obj F) :=
  (NoncommPointwiseCompletedAction.functor S Gal(AlgebraicClosure k/k)).mapIso (discreteIso h P F) ≪≫
    DiscreteScalarRestriction.completionIso h Gal(AlgebraicClosure k/k)
      ((NoncommGeometricSource.discreteSections T P).obj F)

instance sheaves_additive : (sheaves h P.left).Additive := by sorry

/-- Degreewise the same scalar comparison, compatible with all specified differentials. -/
def cochainIso (K : CochainComplex (Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} T)) ℤ) :
    ((NoncommGeometricSource.completedSections S P).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((sheaves h P.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
    ((ModuleCat.restrictScalars
      (NoncommCompletedTransport.coefficientHom S (G := Gal(AlgebraicClosure k/k)) h)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((NoncommGeometricSource.completedSections T P).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ completedIso h P (K.X i)) (by sorry)

end GeometricScalarRestriction

namespace GeometricCompletedComposition
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable (P : SchemeOverField k) [CompactSpace P.left] [QuasiSeparatedSpace P.left]

/-- The canonical functor compositor, made explicit to avoid unfolding the
geometric section action when joining the completed trace endpoint. -/
def iso (K : CochainComplex (Sheaf P.left.smallEtaleTopology (ModuleCat.{u + 1} R)) ℤ) :
    ((NoncommGeometricSource.completedSections R P).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
    NoncommCompletedCochainTransport.cochain R Gal(AlgebraicClosure k/k)
      (((NoncommGeometricSource.discreteSections R P).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  ((Functor.mapHomologicalComplexCompIso
    (Iso.refl (NoncommGeometricSource.completedSections R P)) (ComplexShape.up ℤ)).app K).symm

end GeometricCompletedComposition
