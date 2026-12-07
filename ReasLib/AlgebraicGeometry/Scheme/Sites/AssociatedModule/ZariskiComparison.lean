module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CoefficientComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.EtaleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Associated modules and canonical site presentations

The open-range presentation of a scheme module is identified with its
pullback-sections presentation before passing to the small étale site.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry.Scheme.DerivedQCoh
open AlgebraicGeometry.Scheme.SiteRestriction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

/-- The exact pushforward from modules on the opens of a scheme to modules on
its canonical small Zariski ringed site. -/
def zariskiModulePushforward (X : Scheme.{u}) :
    X.Modules ⥤ₑ SheafOfModules.{u} (Zariski.Small.structureSheaf X) :=
  (opensToSmallZariskiModulePushforward X).comp
    (smallZariskiToZariskiSmallModulePushforward X)

set_option backward.privateInPublic true in
private def zariskiPresentationForward (X : Scheme.{u}) (F : X.Modules)
    (U : X.smallZariskiSite) :
    ((zariskiModulePushforward X).obj.obj F).val.obj (op U) →
      (sourceSmallZariskiView X F).val.obj (op U) :=
  fun s ↦
    (((@Modules.restrictFunctorIsoPullback _ _ U.hom U.prop).hom.app F).val.app
      (op ⊤))
      ((@Modules.restrictAppIso _ _ U.hom U.prop F ⊤).inv
        (F.presheaf.map
          (eqToHom (@Scheme.Hom.image_top_eq_opensRange _ _ U.hom U.prop)).op s))

set_option backward.privateInPublic true in
private def zariskiPresentationBackward (X : Scheme.{u}) (F : X.Modules)
    (U : X.smallZariskiSite) :
    (sourceSmallZariskiView X F).val.obj (op U) →
      ((zariskiModulePushforward X).obj.obj F).val.obj (op U) :=
  fun s ↦
    F.presheaf.map
      (eqToHom (@Scheme.Hom.image_top_eq_opensRange _ _ U.hom U.prop).symm).op
      ((@Modules.restrictAppIso _ _ U.hom U.prop F ⊤).hom
        (((@Modules.restrictFunctorIsoPullback _ _ U.hom U.prop).inv.app F).val.app
          (op ⊤) s))

set_option backward.privateInPublic true in
private theorem zariskiPresentationMaps_linear (X : Scheme.{u}) (F : X.Modules)
    (U : X.smallZariskiSite) :
    ((∀ s t, zariskiPresentationForward X F U (s + t) =
        zariskiPresentationForward X F U s + zariskiPresentationForward X F U t) ∧
      (∀ (r : (Zariski.Small.structureSheaf X).obj.obj (op U)) s,
        zariskiPresentationForward X F U (r • s) =
        r • zariskiPresentationForward X F U s)) ∧
    ((∀ s t, zariskiPresentationBackward X F U (s + t) =
        zariskiPresentationBackward X F U s + zariskiPresentationBackward X F U t) ∧
      (∀ (r : (Zariski.Small.structureSheaf X).obj.obj (op U)) s,
        zariskiPresentationBackward X F U (r • s) =
        r • zariskiPresentationBackward X F U s)) := sorry

set_option backward.privateInPublic true in
private theorem zariskiPresentationMaps_restriction (X : Scheme.{u}) (F : X.Modules)
    {U V : X.smallZariskiSiteᵒᵖ} (f : U ⟶ V) :
    (∀ s, zariskiPresentationForward X F V.unop
        (((zariskiModulePushforward X).obj.obj F).val.map f s) =
      (sourceSmallZariskiView X F).val.map f
        (zariskiPresentationForward X F U.unop s)) ∧
    (∀ s, zariskiPresentationBackward X F V.unop
        ((sourceSmallZariskiView X F).val.map f s) =
      (((zariskiModulePushforward X).obj.obj F).val.map f)
        (zariskiPresentationBackward X F U.unop s)) := sorry

set_option backward.privateInPublic true in
private theorem zariskiPresentationMaps_inverse (X : Scheme.{u}) (F : X.Modules)
    (U : X.smallZariskiSite) :
    (∀ s, zariskiPresentationBackward X F U (zariskiPresentationForward X F U s) = s) ∧
    (∀ s, zariskiPresentationForward X F U (zariskiPresentationBackward X F U s) = s) :=
  sorry

-- Local declaration justification (metaprogramming implementation): the exposed
-- isomorphism uses private section maps and their proof laws without publishing them.
set_option backward.privateInPublic true in
/-- Open-range sections of a module, with scalars identified by the canonical
global-functions isomorphism, are the global sections of its open pullbacks. -/
def zariskiPresentationIso (X : Scheme.{u}) (F : X.Modules) :
    (zariskiModulePushforward X).obj.obj F ≅ sourceSmallZariskiView X F where
  hom := ⟨{
    app U :=
      let source := ((zariskiModulePushforward X).obj.obj F).val.obj U
      let target := (sourceSmallZariskiView X F).val.obj U
      @ModuleCat.ofHom ((Zariski.Small.structureSheaf X).obj.obj U) _
        source target (ModuleCat.isAddCommGroup source) (ModuleCat.isModule source)
        (ModuleCat.isAddCommGroup target) (ModuleCat.isModule target) {
      toFun := zariskiPresentationForward X F U.unop
      map_add' := (zariskiPresentationMaps_linear X F U.unop).1.1
      map_smul' := (zariskiPresentationMaps_linear X F U.unop).1.2 }
    naturality {_ _} f := by
      ext s
      exact (zariskiPresentationMaps_restriction X F f).1 s }⟩
  inv := ⟨{
    app U :=
      let source := (sourceSmallZariskiView X F).val.obj U
      let target := ((zariskiModulePushforward X).obj.obj F).val.obj U
      @ModuleCat.ofHom ((Zariski.Small.structureSheaf X).obj.obj U) _
        source target (ModuleCat.isAddCommGroup source) (ModuleCat.isModule source)
        (ModuleCat.isAddCommGroup target) (ModuleCat.isModule target) {
      toFun := zariskiPresentationBackward X F U.unop
      map_add' := (zariskiPresentationMaps_linear X F U.unop).2.1
      map_smul' := (zariskiPresentationMaps_linear X F U.unop).2.2 }
    naturality {_ _} f := by
      ext s
      exact (zariskiPresentationMaps_restriction X F f).2 s }⟩
  hom_inv_id := by
    ext U s
    exact (zariskiPresentationMaps_inverse X F U.unop).1 s
  inv_hom_id := by
    ext U s
    exact (zariskiPresentationMaps_inverse X F U.unop).2 s

/-- The open-range and pullback-sections identification commutes with maps of
scheme modules. -/
theorem zariskiPresentationIso_naturality (X : Scheme.{u})
    {F G : X.Modules} (φ : F ⟶ G) :
    (zariskiModulePushforward X).obj.map φ ≫ (zariskiPresentationIso X G).hom =
      (zariskiPresentationIso X F).hom ≫
        (⟨(Modules.pullbackSectionsFunctor X.smallZariskiForget).map φ⟩ :
          sourceSmallZariskiView X F ⟶ sourceSmallZariskiView X G) := sorry

/-- The open range of small-Zariski base change is the inverse image open.
This equality specifies the section transport in the native direct-image square. -/
theorem zariskiPushforwardOpen {T S : Scheme.{u}} (f : T ⟶ S)
    (U : S.smallZariskiSite) :
    @Scheme.Hom.opensRange _ _ ((smallZariskiPullback f).obj U).hom
        ((smallZariskiPullback f).obj U).prop =
      f ⁻¹ᵁ @Scheme.Hom.opensRange _ _ U.hom U.prop := by
  letI := U.prop
  exact Scheme.Hom.opensRange_pullbackSnd U.hom f

/-- Transport a native direct-image section to the open range of its fibre product. -/
def zariskiNativePushforwardSection {T S : Scheme.{u}} (f : T ⟶ S)
    (F : T.Modules) (U : S.smallZariskiSite) :
    ((zariskiModulePushforward S).obj.obj ((Modules.pushforward f).obj F)).val.obj (op U) →
      ((Zariski.Small.ringedHom f).modulePushforward.obj
        ((zariskiModulePushforward T).obj.obj F)).val.obj (op U) :=
  fun s ↦ F.presheaf.map (eqToHom (zariskiPushforwardOpen f U)).op s

/-- The section transport is linear for the canonical maps on global functions. -/
theorem zariskiNativePushforwardSection_linear {T S : Scheme.{u}} (f : T ⟶ S)
    (F : T.Modules) (U : S.smallZariskiSite) :
    (∀ x y, zariskiNativePushforwardSection f F U (x + y) =
      zariskiNativePushforwardSection f F U x + zariskiNativePushforwardSection f F U y) ∧
    (∀ (r : (Zariski.Small.structureSheaf S).obj.obj (op U)) x,
      zariskiNativePushforwardSection f F U (r • x) =
        r • zariskiNativePushforwardSection f F U x) := sorry

/-- The specified transports commute with small-Zariski restriction. -/
theorem zariskiNativePushforwardSection_restriction {T S : Scheme.{u}} (f : T ⟶ S)
    (F : T.Modules) {U V : S.smallZariskiSiteᵒᵖ} (a : U ⟶ V) :
    ∀ x, zariskiNativePushforwardSection f F V.unop
        (((zariskiModulePushforward S).obj.obj ((Modules.pushforward f).obj F)).val.map a x) =
      ((Zariski.Small.ringedHom f).modulePushforward.obj
        ((zariskiModulePushforward T).obj.obj F)).val.map a
          (zariskiNativePushforwardSection f F U.unop x) := by
  intro x
  change (F.presheaf.map _ ≫ F.presheaf.map _) x =
    (F.presheaf.map _ ≫ F.presheaf.map _) x
  simp only [← Functor.map_comp]
  exact congrArg (fun a ↦ (F.presheaf.map a) x) (Subsingleton.elim _ _)

/-- The native scheme direct image and the small-Zariski direct image are
compared by restriction along the equality of inverse image opens. No
quasi-coherence or compactness hypothesis is needed for this square. -/
def zariskiNativePushforwardComparison {T S : Scheme.{u}} (f : T ⟶ S)
    (F : T.Modules) :
    (zariskiModulePushforward S).obj.obj ((Modules.pushforward f).obj F) ⟶
      (Zariski.Small.ringedHom f).modulePushforward.obj
        ((zariskiModulePushforward T).obj.obj F) where
  val := {
    app U :=
      let A := ((zariskiModulePushforward S).obj.obj ((Modules.pushforward f).obj F)).val.obj U
      let B := ((Zariski.Small.ringedHom f).modulePushforward.obj
        ((zariskiModulePushforward T).obj.obj F)).val.obj U
      @ModuleCat.ofHom _ _ (A : Type u) (B : Type u)
        A.isAddCommGroup (ModuleCat.isModule A) B.isAddCommGroup (ModuleCat.isModule B) {
          toFun := zariskiNativePushforwardSection f F U.unop
          map_add' := (zariskiNativePushforwardSection_linear f F U.unop).1
          map_smul' := (zariskiNativePushforwardSection_linear f F U.unop).2 }
    naturality := fun a ↦ by
      ext x
      exact zariskiNativePushforwardSection_restriction f F a x }

/-- Public computation of the direct-image comparison on a section. -/
@[simp] theorem zariskiNativePushforwardComparison_apply {T S : Scheme.{u}} (f : T ⟶ S)
    (F : T.Modules) (U : S.smallZariskiSite) (x) :
    (zariskiNativePushforwardComparison f F).val.app (op U) x =
      F.presheaf.map (eqToHom (zariskiPushforwardOpen f U)).op x := rfl

/-- Naturality in every native module morphism, before taking cohomology. -/
theorem zariskiNativePushforwardComparison_naturality {T S : Scheme.{u}} (f : T ⟶ S)
    {F G : T.Modules} (a : F ⟶ G) :
    (zariskiModulePushforward S).obj.map ((Modules.pushforward f).map a) ≫
        zariskiNativePushforwardComparison f G =
      zariskiNativePushforwardComparison f F ≫
        (Zariski.Small.ringedHom f).modulePushforward.map
          ((zariskiModulePushforward T).obj.map a) := by
  ext U x
  exact (PresheafOfModules.naturality_apply a.val
    (eqToHom (zariskiPushforwardOpen f U.unop)).op x).symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- D1: invertibility concerns the fixed section transport above. -/
theorem zariskiNativePushforwardComparison_isIso {T S : Scheme.{u}} (f : T ⟶ S)
    (F : T.Modules) : IsIso (zariskiNativePushforwardComparison f F) := by
  let A := (zariskiModulePushforward S).obj.obj ((Modules.pushforward f).obj F)
  let B := (Zariski.Small.ringedHom f).modulePushforward.obj
    ((zariskiModulePushforward T).obj.obj F)
  let e : A.val ≅ B.val := PresheafOfModules.isoMk (fun U ↦
    ModuleCat.isoMk
      (F.presheaf.mapIso (eqToIso (zariskiPushforwardOpen f U.unop)).op)
      (fun r ↦ by
        ext x
        exact ((zariskiNativePushforwardSection_linear f F U.unop).2 r x).symm))
    (fun {_ _} a ↦ (zariskiNativePushforwardComparison f F).val.naturality a)
  haveI : IsIso ((SheafOfModules.forget _).map (zariskiNativePushforwardComparison f F)) := by
    change IsIso e.hom
    infer_instance
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified natural direct-image square. The only inverse used is the
unique inverse of the displayed restriction map. -/
def zariskiNativePushforwardIso {T S : Scheme.{u}} (f : T ⟶ S) :
    Modules.pushforward f ⋙ (zariskiModulePushforward S).obj ≅
      (zariskiModulePushforward T).obj ⋙ (Zariski.Small.ringedHom f).modulePushforward :=
  NatIso.ofComponents (fun F ↦ by
    letI := zariskiNativePushforwardComparison_isIso f F
    exact asIso (zariskiNativePushforwardComparison f F))
    (fun a ↦ zariskiNativePushforwardComparison_naturality f a)

/-- The same direct-image comparison in pullback-sections coordinates, using
`zariskiPresentationIso` rather than a newly selected presentation. -/
def zariskiNativePushforwardPresentationIso {T S : Scheme.{u}} (f : T ⟶ S)
    (F : T.Modules) :
    sourceSmallZariskiView S ((Modules.pushforward f).obj F) ≅
      (Zariski.Small.ringedHom f).modulePushforward.obj (sourceSmallZariskiView T F) :=
  (zariskiPresentationIso S _).symm ≪≫ (zariskiNativePushforwardIso f).app F ≪≫
    (Zariski.Small.ringedHom f).modulePushforward.mapIso (zariskiPresentationIso T F)

/-- Degreewise native/small-Zariski comparison, for either natural or integer
cochain coordinates (and, more generally, any complex shape). -/
def zariskiNativePushforwardComplexIso {ι : Type*} (c : ComplexShape ι)
    {T S : Scheme.{u}} (f : T ⟶ S) :
    (Modules.pushforward f ⋙ (zariskiModulePushforward S).obj).mapHomologicalComplex c ≅
      ((zariskiModulePushforward T).obj ⋙
        (Zariski.Small.ringedHom f).modulePushforward).mapHomologicalComplex c :=
  NatIso.mapHomologicalComplex (zariskiNativePushforwardIso f) c

/-- The degree map is exactly the section map already specified above. -/
@[simp] theorem zariskiNativePushforwardComplexIso_hom_f {ι : Type*} (c : ComplexShape ι)
    {T S : Scheme.{u}} (f : T ⟶ S) (K : HomologicalComplex T.Modules c) (n : ι) :
    ((zariskiNativePushforwardComplexIso c f).hom.app K).f n =
      zariskiNativePushforwardComparison f (K.X n) := rfl

/-- Homology of the native direct-image square. The first factor is the
canonical homology comparison of the exact Zariski presentation functor. -/
def zariskiNativePushforwardHomologyIso {ι : Type*} (c : ComplexShape ι)
    {T S : Scheme.{u}} (f : T ⟶ S) (K : HomologicalComplex T.Modules c) (n : ι) :
    (zariskiModulePushforward S).obj.obj
        ((((Modules.pushforward f).mapHomologicalComplex c).obj K).homology n) ≅
      ((((zariskiModulePushforward T).obj ⋙
        (Zariski.Small.ringedHom f).modulePushforward).mapHomologicalComplex c).obj K).homology n :=
  (((((Modules.pushforward f).mapHomologicalComplex c).obj K).sc n).mapHomologyIso
    (zariskiModulePushforward S).obj).symm ≪≫
    (HomologicalComplex.homologyFunctor _ c n).mapIso
      ((zariskiNativePushforwardComplexIso c f).app K)

/-- The supplied native injective resolution computes the native higher direct
image in the small-Zariski presentation. This uses the actual right-derived
resolution comparison, with no selection from an existence proposition. -/
def zariskiNativeHigherDirectImageIsoResolution {T S : Scheme.{u}} (f : T ⟶ S)
    (F : T.Modules) (I : InjectiveResolution F) (i : ℕ) :
    (zariskiModulePushforward S).obj.obj
        (RingedSpace.Hom.higherDirectImageModule f.toShHom F i) ≅
      ((((zariskiModulePushforward T).obj ⋙
        (Zariski.Small.ringedHom f).modulePushforward).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj I.cocomplex).homology i :=
  (zariskiModulePushforward S).obj.mapIso
    (RingedSpace.Hom.HigherDirectImage.isoHomologyPushforward f.toShHom F I i) ≪≫
      zariskiNativePushforwardHomologyIso (ComplexShape.up ℕ) f I.cocomplex i

/-- The degree map from the extension of a pushed-forward natural complex to
the pushforward of its integer extension. Negative degrees are zero; nonnegative
degrees use only the specified extension coordinates. -/
def nativePushforwardExtensionDegree {T S : Scheme.{u}} (f : T ⟶ S)
    {F : T.Modules} (I : InjectiveResolution F) (n : ℤ) :
    ((((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex).extend ComplexShape.embeddingUpNat).X n ⟶
        (((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          I.cochainComplex).X n :=
  if hn : 0 ≤ n then
    (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat
      (Int.toNat_of_nonneg hn)).hom ≫
        (Modules.pushforward f).map (I.cochainComplexXIso n n.toNat
          (Int.toNat_of_nonneg hn)).inv
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- Extension transports the same differentials in nonnegative degrees. -/
theorem nativePushforwardExtensionDegree_comm {T S : Scheme.{u}} (f : T ⟶ S)
    {F : T.Modules} (I : InjectiveResolution F) (n m : ℤ) :
    ((((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex).extend ComplexShape.embeddingUpNat).d n m ≫
        nativePushforwardExtensionDegree f I m =
      nativePushforwardExtensionDegree f I n ≫
        (((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          I.cochainComplex).d n m := by
  by_cases hn : 0 ≤ n
  · by_cases hm : 0 ≤ m
    · simp only [nativePushforwardExtensionDegree, dif_pos hn, dif_pos hm]
      rw [HomologicalComplex.extend_d_eq _ _ (i := n.toNat) (j := m.toNat)
        (by simp [ComplexShape.embeddingUpNat, hn])
        (by simp [ComplexShape.embeddingUpNat, hm])]
      simp only [Functor.mapHomologicalComplex_obj_d]
      rw [I.cochainComplex_d n m n.toNat m.toNat
        (Int.toNat_of_nonneg hn) (Int.toNat_of_nonneg hm)]
      simp [Functor.map_comp, Category.assoc]
    · exact ((Modules.pushforward f).map_isZero
        (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 m (by omega))).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat n
      (by intro i; change (i : ℤ) ≠ n; omega)).eq_of_src _ _

/-- The specified comparison between natural and integer direct-image complexes. -/
def nativePushforwardExtensionMap {T S : Scheme.{u}} (f : T ⟶ S)
    {F : T.Modules} (I : InjectiveResolution F) :
    (((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex).extend ComplexShape.embeddingUpNat ⟶
        ((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          I.cochainComplex where
  f := nativePushforwardExtensionDegree f I
  comm' n m _ := (nativePushforwardExtensionDegree_comm f I n m).symm

set_option backward.isDefEq.respectTransparency false in
/-- D1: this is the fixed extension map, whose negative degrees are maps
between zero objects and whose other degrees are extension isomorphisms. -/
theorem nativePushforwardExtensionMap_isIso {T S : Scheme.{u}} (f : T ⟶ S)
    {F : T.Modules} (I : InjectiveResolution F) :
    IsIso (nativePushforwardExtensionMap f I) := by
  haveI : ∀ n, IsIso ((nativePushforwardExtensionMap f I).f n) := fun n ↦ by
    change IsIso (nativePushforwardExtensionDegree f I n)
    by_cases hn : 0 ≤ n
    · simp only [nativePushforwardExtensionDegree, dif_pos hn]
      change IsIso ((HomologicalComplex.extendXIso
        (((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
        ComplexShape.embeddingUpNat
        (i' := n) (i := n.toNat)
        (by simp [ComplexShape.embeddingUpNat, hn])).hom ≫
          (Modules.pushforward f).map (I.cochainComplexXIso n n.toNat
            (Int.toNat_of_nonneg hn)).inv)
      infer_instance
    · simp only [nativePushforwardExtensionDegree, dif_neg hn]
      apply Limits.isIso_of_source_target_iso_zero
      · exact (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat n
          (by intro i; change (i : ℤ) ≠ n; omega)).isoZero
      · exact ((Modules.pushforward f).map_isZero
          (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 n (by omega))).isoZero
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Native higher direct image in the integer homology coordinates used by
the ringed-topos derived API, for the supplied native resolution. -/
def nativeHigherDirectImageIntIso {T S : Scheme.{u}} (f : T ⟶ S)
    (F : T.Modules) (I : InjectiveResolution F) (i : ℕ) :
    RingedSpace.Hom.higherDirectImageModule f.toShHom F i ≅
      (((Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        I.cochainComplex).homology (i : ℤ) := by
  letI := nativePushforwardExtensionMap_isIso f I
  exact RingedSpace.Hom.HigherDirectImage.isoHomologyPushforward f.toShHom F I i ≪≫
    (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat
      (j := i) rfl).symm ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (i : ℤ)).mapIso
      (@asIso _ _ _ _ (nativePushforwardExtensionMap f I)
        (nativePushforwardExtensionMap_isIso f I))

/-- Étale pullback of the canonical Zariski module presentation is the
associated module on the standard small étale site after coefficient transport. -/
def etalePresentationIso (X : Scheme.{u}) (F : Scheme.QCoh X) :
    (etaleModulePresentation X).functor.obj
      ((epsilonModulePullback X).obj.obj ((zariskiModulePushforward X).obj.obj F.obj)) ≅
        (smallModuleFunctor X .etale).obj F := by
  let E : SheafOfModules.{u} (Etale.Small.structureSheaf X) :=
    ⟨Modules.PullbackSections.modulePresheaf (Scheme.Etale.forget X) F.obj,
      StandardSmall.modulePresheafIsSheaf .etale X F.obj⟩
  let a := (epsilonModulePullback X).obj.mapIso (zariskiPresentationIso X F.obj) ≪≫
    smallEtaleZariskiIso X (sourceSmallZariskiView X F.obj) ≪≫
    (@asIso _ _ _ _ (smallEtaleZariskiSheafComparison X F.obj)
      (smallEtaleZariskiSheafComparison_isIso X F.obj)) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction.{u} (R := Etale.Small.structureSheaf X)
      (𝟙 (Etale.Small.structureSheaf X).obj)).counit).app E
  refine (etaleModulePresentation X).functor.mapIso a ≪≫ ?_
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ ?_) ?_)
  · exact ModuleCat.isoMk (Iso.refl _) (by intros; rfl)
  · intro U V f
    ext s
    rfl

/-- The coefficient-transported étale presentation commutes with morphisms of
quasi-coherent modules. -/
theorem etalePresentationIso_naturality (X : Scheme.{u})
    {F G : Scheme.QCoh X} (φ : F ⟶ G) :
    (etaleModulePresentation X).functor.map
        ((epsilonModulePullback X).obj.map
          ((zariskiModulePushforward X).obj.map φ.hom)) ≫
      (etalePresentationIso X G).hom =
    (etalePresentationIso X F).hom ≫ (smallModuleFunctor X .etale).map φ := sorry

end AlgebraicGeometry.Scheme.AssociatedModule
