module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.ModuleProRealization
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.OverSpec
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pullback

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped ChangeOfRings

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {A' : Type u} [CommRing A'] [Algebra A A']

/-- The cartesian square of the inverse-image open used in Stacks 0EIS. -/
theorem extensionBaseChangeSquare (S : AffineAlgebraizationSetup A) :
    IsPullback (S.baseChangeOpenMap A') (S.baseChangeOpen A').ι S.U.ι
      (S.baseChangeMap A') := by
  dsimp [AffineAlgebraizationSetup.baseChangeOpenMap,
    AffineAlgebraizationSetup.baseChangeOpen]
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  exact isPullback_morphismRestrict _ _

theorem extensionBaseChangeOpen_quasiCompact (S : AffineAlgebraizationSetup A) :
    QuasiCompact (S.baseChangeOpen A').ι :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (extensionBaseChangeSquare (A' := A') S) (inferInstance : QuasiCompact S.U.ι)
attribute [local instance] extensionBaseChangeOpen_quasiCompact

/-- The canonical mate `f* j_* → j'_∗ g*` for the inverse-image open square.
No inverse is selected from the flat base-change theorem. -/
def extensionBaseChangeMap (S : AffineAlgebraizationSetup A) :
    QCoh.pushforward S.U.ι ⋙ QCoh.pullback (S.baseChangeMap A') ⟶
      QCoh.pullback (S.baseChangeOpenMap A') ⋙ QCoh.pushforward (S.baseChangeOpen A').ι :=
  QCoh.BaseChange.map (extensionBaseChangeSquare (A' := A') S).toCommSq

local instance extensionSourceOpen_isNoetherian (S : AffineAlgebraizationSetup A) : IsNoetherian S.U.toScheme where
  toCompactSpace := by
    change CompactSpace ↥(S.U : Set S.X)
    exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

/-- The inverse system with stages `f* j_* Fₙ`. -/
def extensionPushforwardSource (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) :
    ℕᵒᵖ ⥤ (S.baseChangeSpec A').Modules :=
  F.obj ⋙ coherentToQCoh S.U.toScheme ⋙ QCoh.pushforward S.U.ι ⋙
    QCoh.pullback (S.baseChangeMap A') ⋙ QCoh.inclusion (S.baseChangeSpec A')

/-- The inverse system with stages `j'_∗ g* Fₙ`. -/
def extensionPushforwardTarget (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) :
    ℕᵒᵖ ⥤ (S.baseChangeSpec A').Modules :=
  F.obj ⋙ coherentToQCoh S.U.toScheme ⋙ QCoh.pullback (S.baseChangeOpenMap A') ⋙
    QCoh.pushforward (S.baseChangeOpen A').ι ⋙ QCoh.inclusion (S.baseChangeSpec A')

/-- The stagewise flat-base-change comparison before imposing flatness.
Naturality includes compatibility with all internal transition maps. -/
def extensionPushforwardComparison (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) :
    extensionPushforwardSource (A' := A') S F ⟶ extensionPushforwardTarget S F :=
  Functor.whiskerRight (Functor.whiskerLeft (F.obj ⋙ coherentToQCoh S.U.toScheme)
    (extensionBaseChangeMap (A' := A') S)) (QCoh.inclusion (S.baseChangeSpec A'))

set_option maxHeartbeats 1000000 in
theorem extensionPushforwardComparison_app (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) (n : ℕ) :
    (extensionPushforwardComparison (A' := A') S F).app (op n) =
      ((extensionBaseChangeMap (A' := A') S).app
        ((coherentToQCoh S.U.toScheme).obj (F.obj.obj (op n)))).hom := rfl

set_option maxHeartbeats 1000000 in
theorem extensionPushforwardComparison_isIso [Module.Flat A A']
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) :
    IsIso (extensionPushforwardComparison (A' := A') S F) := by
  letI : Flat (S.baseChangeMap A') := S.baseChangeMap_flat A'
  letI : IsIso (extensionBaseChangeMap (A' := A') S) :=
    QCoh.BaseChange.map_isIso (extensionBaseChangeSquare (A' := A') S)
  haveI (n : ℕᵒᵖ) : IsIso
      ((extensionPushforwardComparison (A' := A') S F).app n) := by
    change IsIso ((QCoh.inclusion (S.baseChangeSpec A')).map
      ((extensionBaseChangeMap (A' := A') S).app
        ((coherentToQCoh S.U.toScheme).obj (F.obj.obj n))))
    exact Functor.map_isIso _ _
  exact NatIso.isIso_of_isIso_app _

def extensionPushforwardProComparison (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) :
    (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).obj (extensionPushforwardSource (A' := A') S F) ⟶
      (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).obj (extensionPushforwardTarget (A' := A') S F) :=
  (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).map (extensionPushforwardComparison (A' := A') S F)
theorem extensionPushforwardComparison_naturality (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    {i j : ℕ} (hij : i ≤ j) :
    (extensionPushforwardSource (A' := A') S F).map (homOfLE hij).op ≫
        (extensionPushforwardComparison (A' := A') S F).app (op i) =
      (extensionPushforwardComparison (A' := A') S F).app (op j) ≫
        (extensionPushforwardTarget (A' := A') S F).map (homOfLE hij).op :=
  (extensionPushforwardComparison (A' := A') S F).naturality _

theorem extensionPushforwardProComparison_isIso [Module.Flat A A']
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) :
    IsIso (extensionPushforwardProComparison (A' := A') S F) := by
  letI := extensionPushforwardComparison_isIso (A' := A') S F
  exact Functor.map_isIso _ _


set_option maxHeartbeats 1000000 in
/-- Transport the base-changed stages to any supplied pullback functor satisfying
its object and transition specifications. -/
def extensionPullbackStageComparison (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (P : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (hP : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) P) :
    extensionPushforwardTarget (A' := A') S F ⟶
      (P.obj F).obj ⋙
        (SheafOfModules.isCoherent (S.baseChangeOpen A').toScheme.ringCatSheaf).ι ⋙
        Modules.pushforward (S.baseChangeOpen A').ι where
  app n := (Modules.pushforward (S.baseChangeOpen A').ι).map
    (eqToHom (hP.obj_eq F n.unop).symm)
  naturality i j f := by
    change (Modules.pushforward (S.baseChangeOpen A').ι).map
        ((Modules.pullback (S.baseChangeOpenMap A')).map (F.obj.map f).hom) ≫
        (Modules.pushforward (S.baseChangeOpen A').ι).map
          (eqToHom (hP.obj_eq F j.unop).symm) =
      (Modules.pushforward (S.baseChangeOpen A').ι).map
          (eqToHom (hP.obj_eq F i.unop).symm) ≫
        (Modules.pushforward (S.baseChangeOpen A').ι).map
          ((P.obj F).obj.map f).hom
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [show ((P.obj F).obj.map f).hom =
        eqToHom (hP.obj_eq F i.unop) ≫
          (Modules.pullback (S.baseChangeOpenMap A')).map (F.obj.map f).hom ≫
          eqToHom (hP.obj_eq F j.unop).symm from
      hP.transitionMap_eq F (leOfHom f.unop)]
    exact ((eqToIso (hP.obj_eq F i.unop)).inv_hom_id_assoc
      ((Modules.pullback (S.baseChangeOpenMap A')).map (F.obj.map f).hom ≫
        eqToHom (hP.obj_eq F j.unop).symm)).symm

theorem extensionPullbackStageComparison_isIso (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (P : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (hP : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) P) :
    IsIso (extensionPullbackStageComparison (A' := A') S F P hP) := by
  haveI (n : ℕᵒᵖ) : IsIso
      ((extensionPullbackStageComparison (A' := A') S F P hP).app n) := by
    change IsIso ((Modules.pushforward (S.baseChangeOpen A').ι).map
      (eqToHom (hP.obj_eq F n.unop).symm))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The pro-comparison with the stages of a specified coherent-formal pullback. -/
def canonicalPushforwardBaseChangeComparison (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (P : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (hP : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) P) :
    (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).obj (extensionPushforwardSource (A' := A') S F) ⟶
      pushforwardProObject (S.baseChangeOpen A') (P.obj F) :=
  (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).map
    (extensionPushforwardComparison (A' := A') S F ≫
      extensionPullbackStageComparison (A' := A') S F P hP)

set_option maxHeartbeats 1000000 in
theorem canonicalPushforwardBaseChangeComparison_isIso [Module.Flat A A']
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (P : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (hP : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) P) :
    IsIso (canonicalPushforwardBaseChangeComparison (A' := A') S F P hP) := by
  letI := extensionPushforwardComparison_isIso (A' := A') S F
  letI := extensionPullbackStageComparison_isIso (A' := A') S F P hP
  exact Functor.map_isIso (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ)
    (extensionPushforwardComparison (A' := A') S F ≫
      extensionPullbackStageComparison (A' := A') S F P hP)

/-- Pull back a specified canonical-extension isomorphism as far as the system of
pulled-back associated global-section sheaves. This transports both supplied arrows;
it does not invert the flat-base-change comparison to the new global-section system. -/
noncomputable def canonicalExtensionPullbackIso (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (P : CoherentFormalModules S.X (idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (hP : IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (idealSheafDataOfIdealOnSpec S.I) P)
    (G : CoherentFormalModules S.X (idealSheafDataOfIdealOnSpec S.I))
    (e : (proFunctor (idealSheafDataOfIdealOnSpec S.I)).obj G ≅ sectionsProObject S F) :
    (moduleProFunctor (S.baseChangeIdealSheaf A')).obj (P.obj G) ≅
      (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).obj
        (sectionsSystem S F ⋙ (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).functor ⋙
          QCoh.pullback (S.baseChangeMap A') ⋙ QCoh.inclusion (S.baseChangeSpec A')) :=
  pullbackModuleProIso (S.baseChangeMap A') (idealSheafDataOfIdealOnSpec S.I) P hP G ≪≫
    Pro.mapPresentedIso
      (QCoh.pullback (S.baseChangeMap A') ⋙ QCoh.inclusion (S.baseChangeSpec A'))
      (G.obj ⋙ coherentToQCoh S.X)
      (sectionsSystem S F ⋙ (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).functor) e

/-! The remaining comparison is the degree-zero affine cohomology comparison written directly
on global sections.  The map is defined before its flatness theorem: its source is the scalar
extension of `H⁰(U,F)` and its target is `H⁰(U',g*F)`.  This keeps the canonical arrow visible
to clients and makes the later `asIso` use a named certificate for exactly this arrow. -/

section GlobalSectionsComparison

omit [IsNoetherianRing A]

set_option maxHeartbeats 1000000 in
theorem globalSections_scalar_functor_eq
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B)))) :
    Scheme.Hom.globalSectionsFunctor (h ≫ f) =
      Scheme.Hom.globalSectionsFunctor g ⋙
        ModuleCat.restrictScalars (algebraMap A B) := by
  have w : Scheme.Hom.globalSectionsMap (h ≫ f) =
      (Scheme.Hom.globalSectionsMap g).comp (algebraMap A B) := by
    exact congrArg CommRingCat.Hom.hom
      (Scheme.OverSpec.ringHomOfHom_comp (CommRingCat.ofHom (algebraMap A B))
        (T := Over.mk (h ≫ f)) (Over.homMk g sq.w.symm)).symm
  change RingedSpace.moduleGlobalSectionsFunctor Y.toRingedSpace ⋙
      ModuleCat.restrictScalars (Scheme.Hom.globalSectionsMap (h ≫ f)) = _
  rw [w]
  rfl

theorem globalSections_scalar_object_eq
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (F : X.Modules) :
    Scheme.Hom.globalSectionsMod (h ≫ f) ((Scheme.Modules.pullback h).obj F) =
      (ModuleCat.restrictScalars (algebraMap A B)).obj
        (Scheme.Hom.globalSectionsMod g ((Scheme.Modules.pullback h).obj F)) :=
  Functor.congr_obj (globalSections_scalar_functor_eq f g h sq) _

/-- Naturality of pullback on sections, including its affine-base scalar structure. -/
theorem globalSectionsPullbackLinear_naturality
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (h : Y ⟶ X)
    {F G : X.Modules} (t : F ⟶ G) :
    (Scheme.Hom.globalSectionsFunctor f).map t ≫
        Scheme.Modules.globalSectionsPullbackLinear f h G =
      Scheme.Modules.globalSectionsPullbackLinear f h F ≫
        (Scheme.Hom.globalSectionsFunctor (h ≫ f)).map
          ((Scheme.Modules.pullback h).map t) := by
  ext x
  exact congrArg (fun k : F ⟶ (Scheme.Modules.pushforward h).obj
      ((Scheme.Modules.pullback h).obj G) ↦ (Scheme.Modules.Hom.app k ⊤) x)
    ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.naturality t)

set_option backward.isDefEq.respectTransparency false in
theorem globalSections_scalar_naturality
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B)) (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    {F G : X.Modules} (t : F ⟶ G) :
    (Scheme.Hom.globalSectionsFunctor (h ≫ f)).map ((Scheme.Modules.pullback h).map t) ≫
        eqToHom (globalSections_scalar_object_eq f g h sq G) =
      eqToHom (globalSections_scalar_object_eq f g h sq F) ≫
        (ModuleCat.restrictScalars (algebraMap A B)).map
          ((Scheme.Hom.globalSectionsFunctor g).map ((Scheme.Modules.pullback h).map t)) := by
  simpa only [eqToHom_app, Functor.comp_obj, Functor.comp_map] using
    (eqToHom (globalSections_scalar_functor_eq f g h sq)).naturality
      ((Scheme.Modules.pullback h).map t)

noncomputable def globalSectionsBaseChangeHom
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (F : X.Modules) :
    (ModuleCat.extendScalars (algebraMap A B)).obj
        (Scheme.Hom.globalSectionsMod f F) ⟶
      Scheme.Hom.globalSectionsMod g ((Scheme.Modules.pullback h).obj F) :=
  let e := globalSections_scalar_object_eq f g h sq F
  let β : Scheme.Hom.globalSectionsMod (h ≫ f) ((Scheme.Modules.pullback h).obj F) ⟶
      (ModuleCat.restrictScalars (algebraMap A B)).obj
        (Scheme.Hom.globalSectionsMod g ((Scheme.Modules.pullback h).obj F)) :=
    eqToHom e
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _).symm
    (Scheme.Modules.globalSectionsPullbackLinear f h F ≫ β)

theorem globalSectionsBaseChangeHom_adjunction
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (F : X.Modules) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _
        (globalSectionsBaseChangeHom f g h sq F) =
      Scheme.Modules.globalSectionsPullbackLinear f h F ≫
        eqToHom (globalSections_scalar_object_eq f g h sq F) := by
  exact Equiv.apply_symm_apply _ _

theorem globalSectionsBaseChangeHom_one_tmul
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (F : X.Modules) (x : Scheme.Hom.globalSectionsMod f F) :
    globalSectionsBaseChangeHom f g h sq F ((1 : B) ⊗ₜ[A] x) =
      (eqToHom (globalSections_scalar_object_eq f g h sq F))
        (Scheme.Modules.globalSectionsPullbackLinear f h F x) := by
  change ((ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _
    (globalSectionsBaseChangeHom f g h sq F)) x = _
  rw [globalSectionsBaseChangeHom_adjunction]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The tensor comparison sends `b ⊗ x` to `b` times the pulled-back section. -/
theorem globalSectionsBaseChangeHom_tmul
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B)) (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (F : X.Modules) (b : B) (x : Scheme.Hom.globalSectionsMod f F) :
    globalSectionsBaseChangeHom f g h sq F (b ⊗ₜ[A,algebraMap A B] x) =
      b • (eqToHom (globalSections_scalar_object_eq f g h sq F))
        (Scheme.Modules.globalSectionsPullbackLinear f h F x) := by
  let z : (ModuleCat.extendScalars (algebraMap A B)).obj
      (Scheme.Hom.globalSectionsMod f F) := (1 : B) ⊗ₜ[A,algebraMap A B] x
  have hz : b • z = (b ⊗ₜ[A,algebraMap A B] x :
      (ModuleCat.extendScalars (algebraMap A B)).obj
        (Scheme.Hom.globalSectionsMod f F)) := by
    dsimp only [z]
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  calc
    _ = globalSectionsBaseChangeHom f g h sq F (b • z) :=
      congrArg (fun t ↦ globalSectionsBaseChangeHom f g h sq F t) hz.symm
    _ = b • globalSectionsBaseChangeHom f g h sq F z :=
      (globalSectionsBaseChangeHom f g h sq F).hom.map_smul b z
    _ = _ := congrArg (fun z ↦ b • z) (globalSectionsBaseChangeHom_one_tmul f g h sq F x)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical tensor comparison is natural in the module sheaf; in particular it
commutes with every transition map of an inverse system. No flatness is required. -/
def globalSectionsBaseChange
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B)) (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B)))) :
    Scheme.Hom.globalSectionsFunctor f ⋙ ModuleCat.extendScalars (algebraMap A B) ⟶
      Scheme.Modules.pullback h ⋙ Scheme.Hom.globalSectionsFunctor g where
  app F := globalSectionsBaseChangeHom f g h sq F
  naturality F G t := by
    refine (ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv_naturality_right_square
      ((Scheme.Hom.globalSectionsFunctor f).map t)
      (Scheme.Modules.globalSectionsPullbackLinear f h G ≫
        eqToHom (globalSections_scalar_object_eq f g h sq G))
      (Scheme.Modules.globalSectionsPullbackLinear f h F ≫
        eqToHom (globalSections_scalar_object_eq f g h sq F))
      ((Scheme.Hom.globalSectionsFunctor g).map ((Scheme.Modules.pullback h).map t)) ?_
    rw [← Category.assoc, globalSectionsPullbackLinear_naturality f h t, Category.assoc,
      globalSections_scalar_naturality f g h sq t]
    simp only [Category.assoc]

theorem globalSectionsBaseChangeHom_isIso
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [Module.Flat A B] [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] :
    IsIso (globalSectionsBaseChangeHom f g h sq F) := sorry

/-- Sheafification identifies pullback of associated sections with the sheaf associated
to the tensor comparison. Its forward map is available before imposing flatness. -/
def associatedGlobalSectionsBaseChangeHom
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B)) (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (F : X.Modules) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        ((AlgebraicGeometry.tilde.functor (CommRingCat.of A)).obj
          (Scheme.Hom.globalSectionsMod f F)) ⟶
      (AlgebraicGeometry.tilde.functor (CommRingCat.of B)).obj
        (Scheme.Hom.globalSectionsMod g ((Scheme.Modules.pullback h).obj F)) :=
  (AlgebraicGeometry.tilde.ChangeOfRings.Pullback.iso
      (CommRingCat.ofHom (algebraMap A B))).hom.app
      (Scheme.Hom.globalSectionsMod f F) ≫
    (AlgebraicGeometry.tilde.functor (CommRingCat.of B)).map
      (globalSectionsBaseChangeHom f g h sq F)

/-- The associated-sheaf Iso bridge, conditional on invertibility of the tensor comparison. -/
noncomputable def associatedGlobalSectionsBaseChangeIso
    {B : Type u} [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (F : X.Modules)
    [IsIso (globalSectionsBaseChangeHom f g h sq F)] :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        ((AlgebraicGeometry.tilde.functor (CommRingCat.of A)).obj
          (Scheme.Hom.globalSectionsMod f F)) ≅
      (AlgebraicGeometry.tilde.functor (CommRingCat.of B)).obj
        (Scheme.Hom.globalSectionsMod g ((Scheme.Modules.pullback h).obj F)) :=
  (AlgebraicGeometry.tilde.ChangeOfRings.Pullback.iso
      (CommRingCat.ofHom (algebraMap A B))).app
      (Scheme.Hom.globalSectionsMod f F) ≪≫
    (AlgebraicGeometry.tilde.functor (CommRingCat.of B)).mapIso
      (asIso (globalSectionsBaseChangeHom f g h sq F))

end GlobalSectionsComparison

section SectionsComparison

variable (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor
      (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)

set_option maxHeartbeats 1000000 in
/-- The canonical comparison `A' ⊗[A] H⁰(U,Fₙ) → H⁰(U',F'ₙ)`, as a morphism of
inverse systems. The last factor uses both specifications of the supplied pullback functor. -/
def sectionsTensorBaseChangeComparison :
    sectionsSystem S F ⋙ ModuleCat.extendScalars (algebraMap A A') ⟶
      (pullbackU.obj F).obj ⋙
        (SheafOfModules.isCoherent (S.baseChangeOpen A').toScheme.ringCatSheaf).ι ⋙
        Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι :=
  Functor.whiskerLeft
      (F.obj ⋙ (SheafOfModules.isCoherent S.U.toScheme.ringCatSheaf).ι)
      (globalSectionsBaseChange S.U.ι (S.baseChangeOpen A').ι
        (S.baseChangeOpenMap A') (extensionBaseChangeSquare (A' := A') S)) ≫
    (Functor.isoWhiskerRight
      (pullbackModuleStagesIso (S.baseChangeOpenMap A')
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)
        pullbackU h_pullbackU F).symm
      (Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι)).hom

theorem sectionsTensorBaseChangeComparison_app (n : ℕᵒᵖ) :
    (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU).app n =
      globalSectionsBaseChangeHom S.U.ι (S.baseChangeOpen A').ι
        (S.baseChangeOpenMap A') (extensionBaseChangeSquare (A' := A') S)
        (F.obj.obj n).obj ≫
      (Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι).map
        (h_pullbackU.objIso F n.unop).inv := rfl

set_option backward.isDefEq.respectTransparency false in
theorem sectionsTensorBaseChangeComparison_tmul (n : ℕᵒᵖ)
    (b : A') (x : (sectionsSystem S F).obj n) :
    (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU).app n
        (b ⊗ₜ[A,algebraMap A A'] x) =
      b • (Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι).map
        (h_pullbackU.objIso F n.unop).inv
        ((eqToHom (globalSections_scalar_object_eq S.U.ι (S.baseChangeOpen A').ι
          (S.baseChangeOpenMap A') (extensionBaseChangeSquare (A' := A') S)
          (F.obj.obj n).obj))
          (Scheme.Modules.globalSectionsPullbackLinear S.U.ι
            (S.baseChangeOpenMap A') (F.obj.obj n).obj x)) := by
  change (Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι).map
    (h_pullbackU.objIso F n.unop).inv
    (globalSectionsBaseChangeHom S.U.ι (S.baseChangeOpen A').ι
      (S.baseChangeOpenMap A') (extensionBaseChangeSquare (A' := A') S)
      (F.obj.obj n).obj (b ⊗ₜ[A,algebraMap A A'] x)) = _
  rw [globalSectionsBaseChangeHom_tmul]
  exact ((Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι).map
    (h_pullbackU.objIso F n.unop).inv).hom.map_smul b _

theorem sectionsTensorBaseChangeComparison_naturality {i j : ℕ} (hij : i ≤ j) :
    (ModuleCat.extendScalars (algebraMap A A')).map
        ((sectionsSystem S F).map (homOfLE hij).op) ≫
        (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU).app
          (op i) =
      (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU).app
          (op j) ≫
        (Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι).map
          ((pullbackU.obj F).obj.map (homOfLE hij).op).hom :=
  (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU).naturality _

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem sectionsTensorBaseChangeComparison_isIso [Module.Flat A A'] :
    IsIso (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU) := by
  haveI (n : ℕᵒᵖ) : IsIso
      ((sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU).app n) := by
    letI : (F.obj.obj n).obj.IsQuasicoherent :=
      ((coherentToQCoh S.U.toScheme).obj (F.obj.obj n)).property
    letI : IsIso (globalSectionsBaseChangeHom S.U.ι (S.baseChangeOpen A').ι
        (S.baseChangeOpenMap A') (extensionBaseChangeSquare (A' := A') S)
        (F.obj.obj n).obj) :=
      globalSectionsBaseChangeHom_isIso S.U.ι (S.baseChangeOpen A').ι
        (S.baseChangeOpenMap A') (extensionBaseChangeSquare (A' := A') S) (F.obj.obj n).obj
    exact (asIso (globalSectionsBaseChangeHom S.U.ι (S.baseChangeOpen A').ι
        (S.baseChangeOpenMap A') (extensionBaseChangeSquare (A' := A') S) (F.obj.obj n).obj) ≪≫
      (Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι).mapIso
        (h_pullbackU.objIso F n.unop).symm).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- Package the prescribed tensor map using a caller-supplied invertibility certificate.
This data bridge does not invoke the unproved flat-base-change theorem. -/
def sectionsTensorBaseChangeIso
    [IsIso (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU)] :
    sectionsSystem S F ⋙ ModuleCat.extendScalars (algebraMap A A') ≅
      (pullbackU.obj F).obj ⋙
        (SheafOfModules.isCoherent (S.baseChangeOpen A').toScheme.ringCatSheaf).ι ⋙
        Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι :=
  asIso (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU)

@[simp]
theorem sectionsTensorBaseChangeIso_hom
    [IsIso (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU)] :
    (sectionsTensorBaseChangeIso (A' := A') S F pullbackU h_pullbackU).hom =
      sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU := rfl

set_option maxHeartbeats 1000000 in
/-- The associated-sheaf comparison of the complete inverse systems, before flatness.
Affine change of rings is followed by sheafification of the canonical tensor comparison. -/
def sectionsBaseChangeStageComparison :
    (sectionsSystem S F ⋙ (AlgebraicGeometry.tildeEquiv
      (R := CommRingCat.of A)).functor ⋙ QCoh.pullback (S.baseChangeMap A') ⋙
      QCoh.inclusion (S.baseChangeSpec A')) ⟶
      ((pullbackU.obj F).obj ⋙
        (SheafOfModules.isCoherent (S.baseChangeOpen A').toScheme.ringCatSheaf).ι ⋙
        Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι ⋙
        (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A')).functor ⋙
        QCoh.inclusion (S.baseChangeSpec A')) :=
  Functor.whiskerLeft (sectionsSystem S F)
      (AlgebraicGeometry.tilde.ChangeOfRings.Pullback.iso
        (CommRingCat.ofHom (algebraMap A A'))).hom ≫
    Functor.whiskerRight
      (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU)
      (AlgebraicGeometry.tilde.functor (CommRingCat.of A'))

/-- The associated-sheaf identification, including its direction at every stage. -/
theorem sectionsBaseChangeStageComparison_app (n : ℕᵒᵖ) :
    (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU).app n =
      (AlgebraicGeometry.tilde.ChangeOfRings.Pullback.iso
        (CommRingCat.ofHom (algebraMap A A'))).hom.app ((sectionsSystem S F).obj n) ≫
      (AlgebraicGeometry.tilde.functor (CommRingCat.of A')).map
        ((sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU).app n) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem sectionsBaseChangeStageComparison_isIso [Module.Flat A A'] :
    IsIso (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU) := by
  letI := sectionsTensorBaseChangeComparison_isIso (A' := A') S F pullbackU h_pullbackU
  exact (Functor.isoWhiskerLeft (sectionsSystem S F)
      (AlgebraicGeometry.tilde.ChangeOfRings.Pullback.iso
        (CommRingCat.ofHom (algebraMap A A'))) ≪≫
    Functor.isoWhiskerRight
      (asIso (sectionsTensorBaseChangeComparison (A' := A') S F pullbackU h_pullbackU))
      (AlgebraicGeometry.tilde.functor (CommRingCat.of A'))).isIso_hom

end SectionsComparison

noncomputable def sectionsBaseChangeStageIso_app
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor
      (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    [IsIso (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU)]
    (n : ℕᵒᵖ) :
    ((sectionsSystem S F ⋙ (AlgebraicGeometry.tildeEquiv
      (R := CommRingCat.of A)).functor ⋙ QCoh.pullback (S.baseChangeMap A') ⋙
      QCoh.inclusion (S.baseChangeSpec A')).obj n) ≅
      (((pullbackU.obj F).obj ⋙
        (SheafOfModules.isCoherent (S.baseChangeOpen A').toScheme.ringCatSheaf).ι ⋙
        Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι ⋙
        (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A')).functor ⋙
        QCoh.inclusion (S.baseChangeSpec A')).obj n) :=
  (asIso (sectionsBaseChangeStageComparison (A' := A') S F
    pullbackU h_pullbackU)).app n

theorem sectionsBaseChangeStageIso_naturality
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor
      (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    [IsIso (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU)]
    {i j : ℕ} (fij : (op i ⟶ op j)) :
    ((sectionsSystem S F ⋙ (AlgebraicGeometry.tildeEquiv
        (R := CommRingCat.of A)).functor ⋙ QCoh.pullback (S.baseChangeMap A') ⋙
        QCoh.inclusion (S.baseChangeSpec A')).map fij) ≫
      (sectionsBaseChangeStageIso_app (A' := A') S F pullbackU h_pullbackU (op j)).hom =
      (sectionsBaseChangeStageIso_app (A' := A') S F pullbackU h_pullbackU (op i)).hom ≫
        (((pullbackU.obj F).obj ⋙
          (SheafOfModules.isCoherent (S.baseChangeOpen A').toScheme.ringCatSheaf).ι ⋙
          Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι ⋙
          (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A')).functor ⋙
          QCoh.inclusion (S.baseChangeSpec A')).map fij) :=
  (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU).naturality fij

noncomputable def sectionsBaseChangeStageIso
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor
      (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    [IsIso (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU)] :
    (sectionsSystem S F ⋙ (AlgebraicGeometry.tildeEquiv
      (R := CommRingCat.of A)).functor ⋙ QCoh.pullback (S.baseChangeMap A') ⋙
      QCoh.inclusion (S.baseChangeSpec A')) ≅
      ((pullbackU.obj F).obj ⋙
        (SheafOfModules.isCoherent (S.baseChangeOpen A').toScheme.ringCatSheaf).ι ⋙
        Scheme.Hom.globalSectionsFunctor (S.baseChangeOpen A').ι ⋙
        (AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A')).functor ⋙
        QCoh.inclusion (S.baseChangeSpec A')) :=
  NatIso.ofComponents
    (sectionsBaseChangeStageIso_app (A' := A') S F pullbackU h_pullbackU)
    (by
      intro i j f
      exact sectionsBaseChangeStageIso_naturality S F pullbackU h_pullbackU f)

noncomputable def sectionsBaseChangeProIso
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor
      (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    [IsIso (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU)] :
    (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).obj
        (sectionsSystem S F ⋙ (AlgebraicGeometry.tildeEquiv
          (R := CommRingCat.of A)).functor ⋙ QCoh.pullback (S.baseChangeMap A') ⋙
          QCoh.inclusion (S.baseChangeSpec A')) ≅
      sectionsModuleProObject (S.baseChangeOpen A') (pullbackU.obj F) :=
  (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).mapIso
    (sectionsBaseChangeStageIso (A' := A') S F pullbackU h_pullbackU)

/-- The named forward canonical-extension comparison. It is defined for every base change;
flatness is used only to certify invertibility. The supplied `e` is transported functorially. -/
noncomputable def canonicalExtension_flatBaseChange_hom
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (G : CoherentFormalModules S.X (Scheme.idealSheafDataOfIdealOnSpec S.I))
    (e : (proFunctor (Scheme.idealSheafDataOfIdealOnSpec S.I)).obj G ≅
      sectionsProObject S F) :
    (moduleProFunctor (S.baseChangeIdealSheaf A')).obj (pullbackX.obj G) ⟶
      sectionsModuleProObject (S.baseChangeOpen A') (pullbackU.obj F) :=
  (canonicalExtensionPullbackIso (A' := A') S F pullbackX h_pullbackX G e).hom ≫
    (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).map
      (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU)

/-- The comparison is the transported supplied realization followed by the associated-sheaf
flat-base-change map, in the source-to-target direction. -/
theorem canonicalExtension_flatBaseChange_hom_spec
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (G : CoherentFormalModules S.X (Scheme.idealSheafDataOfIdealOnSpec S.I))
    (e : (proFunctor (Scheme.idealSheafDataOfIdealOnSpec S.I)).obj G ≅
      sectionsProObject S F) :
    canonicalExtension_flatBaseChange_hom
        (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e =
      (canonicalExtensionPullbackIso (A' := A') S F pullbackX h_pullbackX G e).hom ≫
        (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).map
          (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU) := rfl

/-- The Iso bridge for the named comparison, conditional on a supplied certificate.
The Prop-valued flat-base-change theorem is deliberately not installed inside this data definition. -/
noncomputable def canonicalExtensionFlatBaseChangeIso
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor
      (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (G : CoherentFormalModules S.X (Scheme.idealSheafDataOfIdealOnSpec S.I))
    (e : (proFunctor (Scheme.idealSheafDataOfIdealOnSpec S.I)).obj G ≅
      sectionsProObject S F)
    [IsIso (canonicalExtension_flatBaseChange_hom
      (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e)] :
    (moduleProFunctor (S.baseChangeIdealSheaf A')).obj (pullbackX.obj G) ≅
      sectionsModuleProObject (S.baseChangeOpen A') (pullbackU.obj F) :=
  asIso (canonicalExtension_flatBaseChange_hom
    (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e)

/-- The Iso bridge has exactly the named comparison as its forward arrow. -/
@[simp]
theorem canonicalExtension_flatBaseChange_hom_eq
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (G : CoherentFormalModules S.X (Scheme.idealSheafDataOfIdealOnSpec S.I))
    (e : (proFunctor (Scheme.idealSheafDataOfIdealOnSpec S.I)).obj G ≅
      sectionsProObject S F)
    [IsIso (canonicalExtension_flatBaseChange_hom
      (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e)] :
    canonicalExtension_flatBaseChange_hom
        (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e =
      (canonicalExtensionFlatBaseChangeIso
        (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e).hom := rfl

variable [Module.Flat A A']

set_option backward.isDefEq.respectTransparency false in
theorem canonicalExtension_flatBaseChange_hom_isIso
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (G : CoherentFormalModules S.X (Scheme.idealSheafDataOfIdealOnSpec S.I))
    (e : (proFunctor (Scheme.idealSheafDataOfIdealOnSpec S.I)).obj G ≅
      sectionsProObject S F) :
    IsIso (canonicalExtension_flatBaseChange_hom
      (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e) := by
  letI := sectionsBaseChangeStageComparison_isIso (A' := A') S F pullbackU h_pullbackU
  exact (canonicalExtensionPullbackIso (A' := A') S F pullbackX h_pullbackX G e ≪≫
    (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).mapIso
      (asIso (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU))).isIso_hom

/-- The pullback of a coherent formal module realizing the global-section pro-object
realizes the global-section pro-object after flat affine base change. -/
theorem canonicalExtension_flatBaseChange (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (G : CoherentFormalModules S.X (Scheme.idealSheafDataOfIdealOnSpec S.I))
    (e : (proFunctor (Scheme.idealSheafDataOfIdealOnSpec S.I)).obj G ≅
      sectionsProObject S F) :
    IsIso (canonicalExtension_flatBaseChange_hom
      (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e) :=
  canonicalExtension_flatBaseChange_hom_isIso
    (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e

/-- Flat affine base change preserves canonical extension of a coherent formal module
from the inverse-image open to the ambient affine scheme. -/
theorem canonicallyExtends_flatBaseChange (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (h_extends : CanonicallyExtends S F) :
    CanonicallyExtendsTo (S.baseChangeIdealSheaf A')
      (sectionsModuleProObject (S.baseChangeOpen A') (pullbackU.obj F)) := by
  rcases (canonicallyExtends_iff S F).mp h_extends with ⟨G, ⟨e⟩⟩
  letI := canonicalExtension_flatBaseChange_hom_isIso
    (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e
  exact ⟨pullbackX.obj G, ⟨canonicalExtensionFlatBaseChangeIso
    (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e⟩⟩

end AlgebraicGeometry.Scheme.CoherentFormalModules
