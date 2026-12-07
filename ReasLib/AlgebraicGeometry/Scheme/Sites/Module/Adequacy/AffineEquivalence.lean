module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Coreflection
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.AdequateCategory
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AdequateCategory
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.AffineEvaluation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineEvaluation.AffineBasis

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

/-- The full category of module sheaves on the big `τ`-site of `Spec A` whose
affine evaluation at the identity is tensor-adequate. -/
abbrev AffineAdeq (τ : StandardTopology) (A : CommRingCat.{u}) :=
  ObjectProperty.FullSubcategory
    (fun ℱ : RingedSite.ModuleCat.{u}
        (StandardTopology.Big.ringedSite τ (Scheme.Spec.obj (op A))) ↦
      ModuleValuedFunctor.TensorAdequate
        (affineEvaluation ℱ.val A (𝟙 (Scheme.Spec.obj (op A)))))

/-- On an affine base, a module sheaf is adequate precisely when its affine
evaluation at the identity is tensor-adequate. -/
theorem isAdequate_iff_affineEvaluationIdentity (τ : StandardTopology)
    (A : CommRingCat.{u})
    (ℱ : RingedSite.ModuleCat.{u}
      (StandardTopology.Big.ringedSite τ (Scheme.Spec.obj (op A)))) :
      @SheafOfModules.IsAdequate (Scheme.Spec.obj (op A)) τ
        ModuleValuedFunctor.tensorExtensionFunctor
        affineEvaluationBundled ℱ ↔
      ModuleValuedFunctor.TensorAdequate
        (affineEvaluation ℱ.val A (𝟙 (Scheme.Spec.obj (op A)))) := sorry

/-- Affine evaluation sends a morphism of module presheaves to the componentwise
linear morphism of module-valued functors. -/
noncomputable def affineEvaluationHom {A : CommRingCat.{u}}
    (f : Scheme.Spec.obj (op A) ⟶ S)
    {ℱ 𝒢 : PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ S).obj}
    (φ : ℱ ⟶ 𝒢) :
      ModuleValuedFunctor.Hom (affineEvaluation ℱ A f) (affineEvaluation 𝒢 A f) where
  app B := (ModuleCat.restrictScalars (affineObjectRingHom f B).hom).map
    (φ.app (op (affineObject f B)))
  naturality := sorry

/-- The component of `affineEvaluationHom f φ` at an `A`-algebra is restriction
of scalars applied to the corresponding component of `φ`. -/
theorem affineEvaluationHom_app {A : CommRingCat.{u}}
    (f : Scheme.Spec.obj (op A) ⟶ S)
    {ℱ 𝒢 : PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ S).obj}
    (φ : ℱ ⟶ 𝒢) (B : Under A) :
    (affineEvaluationHom f φ).app B =
      (ModuleCat.restrictScalars (affineObjectRingHom f B).hom).map
        (φ.app (op (affineObject f B))) := rfl

/-- Affine evaluation as a functor from module presheaves on the big site of `S`
to module-valued functors on `A`-algebras. -/
noncomputable def affineEvaluationFunctor (A : CommRingCat.{u})
    (f : Scheme.Spec.obj (op A) ⟶ S) :
    PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ S).obj ⥤
      ModuleValuedFunctor.bundled A where
  obj ℱ := affineEvaluation ℱ A f
  map φ := affineEvaluationHom f φ
  map_id := sorry
  map_comp := sorry

/-- The object map of `affineEvaluationFunctor A f` is affine evaluation. -/
theorem affineEvaluationFunctor_obj (A : CommRingCat.{u})
    (f : Scheme.Spec.obj (op A) ⟶ S)
    (ℱ : PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ S).obj) :
    (affineEvaluationFunctor A f).obj ℱ = affineEvaluation ℱ A f := rfl

/-- The morphism map in `affineEvaluationFunctor A f` is computed componentwise
by restriction of scalars. -/
theorem affineEvaluationFunctor_map_app (A : CommRingCat.{u})
    (f : Scheme.Spec.obj (op A) ⟶ S)
    {ℱ 𝒢 : PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ S).obj}
    (φ : ℱ ⟶ 𝒢) (B : Under A) :
    ((affineEvaluationFunctor A f).map φ).app B =
      (ModuleCat.restrictScalars (affineObjectRingHom f B).hom).map
        (φ.app (op (affineObject f B))) := rfl

/-- Affine evaluation as a functor from module sheaves on the big site of `S`. -/
noncomputable def affineEvaluationSheafFunctor (A : CommRingCat.{u})
    (f : Scheme.Spec.obj (op A) ⟶ S) :
    RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S) ⥤
      ModuleValuedFunctor.bundled A :=
  SheafOfModules.forget (StandardTopology.Big.structureSheaf τ S) ⋙
    affineEvaluationFunctor A f

/-- The object map of `affineEvaluationSheafFunctor A f` evaluates the underlying
module presheaf. -/
theorem affineEvaluationSheafFunctor_obj (A : CommRingCat.{u})
    (f : Scheme.Spec.obj (op A) ⟶ S)
    (ℱ : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S)) :
    (affineEvaluationSheafFunctor A f).obj ℱ = affineEvaluation ℱ.val A f := rfl

/-- The canonical affine-evaluation functor from adequate module sheaves on
`Spec A` to adequate module-valued functors on `A`-algebras. -/
noncomputable def affineEvaluationAdequate (τ : StandardTopology) (A : CommRingCat.{u}) :
    AffineAdeq τ A ⥤ ModuleValuedFunctor.TensorAdeq A :=
  ObjectProperty.lift
    (ModuleValuedFunctor.TensorAdequate (A := A))
    (ObjectProperty.ι
      (fun ℱ : RingedSite.ModuleCat.{u}
          (StandardTopology.Big.ringedSite τ (Scheme.Spec.obj (op A))) ↦
        ModuleValuedFunctor.TensorAdequate
          (affineEvaluation ℱ.val A (𝟙 (Scheme.Spec.obj (op A))))) ⋙
      affineEvaluationSheafFunctor A (𝟙 (Scheme.Spec.obj (op A))))
    (fun ℱ ↦ ℱ.property)

/-- On objects, `affineEvaluationAdequate τ A` is affine evaluation at the
identity of `Spec A`. -/
theorem affineEvaluationAdequate_obj (τ : StandardTopology) (A : CommRingCat.{u})
    (ℱ : AffineAdeq τ A) :
    ((affineEvaluationAdequate τ A).obj ℱ).obj =
      affineEvaluation ℱ.obj.val A (𝟙 (Scheme.Spec.obj (op A))) := rfl

/-- Affine evaluation induces an equivalence between affine-adequate module
sheaves and adequate module-valued functors. -/
noncomputable instance affineEvaluationAdequateIsEquivalence
    (τ : StandardTopology) (A : CommRingCat.{u}) :
    (affineEvaluationAdequate τ A).IsEquivalence := sorry

end SheafOfModules

namespace SheafOfModules.AffineAdeq

/-!
The construction below only sheafifies the sections extensions of **adequate**
functors.  It does not assert that Zariski sheafification is sheafification for a
finer topology on arbitrary presheaves.  On this input class affine descent makes
the explicit Zariski construction a sheafification for all five standard topologies.
All local reflectors are on the small category of opens of a scheme; in particular
no big-site `HasWeakSheafify` certificate is used to select data.
-/

/-- The algebra of functions on an open of a scheme over `Spec A`. -/
noncomputable def openSectionsAlgebra (A : CommRingCat.{u})
    (T : Over (Spec A)) (U : T.left.Opens) : Under A :=
  Under.mk ((Scheme.ΓSpecIso A).inv ≫ T.hom.appTop ≫
    T.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op)

/-- The canonical `A`-algebra `Γ(T, 𝒪_T)`. -/
noncomputable def sectionsAlgebra (A : CommRingCat.{u})
    (T : Over (Spec A)) : Under A := openSectionsAlgebra A T ⊤

@[simp] theorem sectionsAlgebra_hom (A : CommRingCat.{u}) (T : Over (Spec A)) :
    (sectionsAlgebra A T).hom = (Scheme.ΓSpecIso A).inv ≫ T.hom.appTop := by
  simp [sectionsAlgebra, openSectionsAlgebra]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of functions respects the map from the base ring. -/
theorem openSectionsRestriction_fac (A : CommRingCat.{u}) (T : Over (Spec A))
    {U V : T.left.Opens} (i : U ⟶ V) :
    (openSectionsAlgebra A T V).hom ≫ T.left.presheaf.map i.op =
      (openSectionsAlgebra A T U).hom := by
  simp only [openSectionsAlgebra, Under.mk_hom, Category.assoc]
  rw [← Functor.map_comp]
  rfl

/-- Restriction as an algebra homomorphism. -/
noncomputable def openSectionsRestriction (A : CommRingCat.{u}) (T : Over (Spec A))
    {U V : T.left.Opens} (i : U ⟶ V) :
    openSectionsAlgebra A T V ⟶ openSectionsAlgebra A T U :=
  Under.homMk (T.left.presheaf.map i.op) (openSectionsRestriction_fac A T i)

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of functions on opens respects the map from `A`. -/
theorem openSectionsMap_fac (A : CommRingCat.{u})
    {T T' : Over (Spec A)} (f : T ⟶ T') (U : T'.left.Opens) :
    (openSectionsAlgebra A T' U).hom ≫ f.left.app U =
      (openSectionsAlgebra A T (f.left ⁻¹ᵁ U)).hom := by
  change ((Scheme.ΓSpecIso A).inv ≫ T'.hom.appTop ≫
    T'.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) ≫ f.left.app U = _
  rw [Category.assoc, Category.assoc, f.left.naturality]
  rw [← Category.assoc T'.hom.appTop f.left.appTop,
    ← Scheme.Hom.comp_appTop, Over.w]
  rfl

/-- Pullback of functions on an open, as a map of `A`-algebras. -/
noncomputable def openSectionsMap (A : CommRingCat.{u})
    {T T' : Over (Spec A)} (f : T ⟶ T') (U : T'.left.Opens) :
    openSectionsAlgebra A T' U ⟶ openSectionsAlgebra A T (f.left ⁻¹ᵁ U) :=
  Under.homMk (f.left.app U) (openSectionsMap_fac A f U)

/-- `U ↦ F(Γ(U, 𝒪_U))` on the small category of opens of `T`. -/
noncomputable def openSectionsPresheaf (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) (T : Over (Spec A)) :
    T.left.PresheafOfModules where
  obj U := F.obj (openSectionsAlgebra A T U.unop)
  map i := F.map (openSectionsRestriction A T i.unop)
  map_id U := by
    ext x
    change F.map (openSectionsRestriction A T (𝟙 U.unop)) x = x
    rw [show openSectionsRestriction A T (𝟙 U.unop) = 𝟙 _ by
      apply Under.UnderMorphism.ext
      exact T.left.presheaf.map_id U]
    exact F.map_id _ x
  map_comp i j := by
    ext x
    change F.map (openSectionsRestriction A T (i ≫ j).unop) x =
      F.map (openSectionsRestriction A T j.unop)
        (F.map (openSectionsRestriction A T i.unop) x)
    rw [show openSectionsRestriction A T (i ≫ j).unop =
      openSectionsRestriction A T i.unop ≫ openSectionsRestriction A T j.unop by
        apply Under.UnderMorphism.ext
        exact T.left.presheaf.map_comp i j]
    exact F.map_comp _ _ x

set_option backward.isDefEq.respectTransparency false in
/-- Pullback on opens is a morphism of module presheaves. -/
theorem openSectionsPresheafMap_naturality (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) {T T' : Over (Spec A)} (f : T ⟶ T')
    {U V : T'.left.Opensᵒᵖ} (i : U ⟶ V) :
    (openSectionsPresheaf A F T').map i ≫
        (ModuleCat.restrictScalars (T'.left.ringCatSheaf.obj.map i).hom).map
          (F.map (openSectionsMap A f V.unop)) =
      F.map (openSectionsMap A f U.unop) ≫
        ((PresheafOfModules.pushforward f.left.toRingCatSheafHom.hom).obj
          (openSectionsPresheaf A F T)).map i := by
  ext x
  change F.map (openSectionsMap A f V.unop)
      (F.map (openSectionsRestriction A T' i.unop) x) =
    F.map (openSectionsRestriction A T ((TopologicalSpace.Opens.map f.left.base).map i.unop))
      (F.map (openSectionsMap A f U.unop) x)
  rw [← F.map_comp, ← F.map_comp]
  rw [show openSectionsRestriction A T' i.unop ≫ openSectionsMap A f V.unop =
    openSectionsMap A f U.unop ≫
      openSectionsRestriction A T ((TopologicalSpace.Opens.map f.left.base).map i.unop) by
        apply Under.UnderMorphism.ext
        exact f.left.naturality i]

/-- The map on local presheaves induced by a morphism over `Spec A`. -/
noncomputable def openSectionsPresheafMap (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) {T T' : Over (Spec A)} (f : T ⟶ T') :
    openSectionsPresheaf A F T' ⟶
      (PresheafOfModules.pushforward f.left.toRingCatSheafHom.hom).obj
        (openSectionsPresheaf A F T) where
  app U := F.map (openSectionsMap A f U.unop)
  naturality i := openSectionsPresheafMap_naturality A F f i

/-- Actual same-universe module sheafification on the small open-set site of `T`. -/
noncomputable def openSectionsSheaf (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) (T : Over (Spec A)) :
    SheafOfModules.{u} T.left.ringCatSheaf :=
  (PresheafOfModules.sheafification (𝟙 T.left.ringCatSheaf.obj)).obj
    (openSectionsPresheaf A F T)

/-- The local sheafification unit, provided by the actual small-site adjunction. -/
noncomputable def openSectionsUnit (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) (T : Over (Spec A)) :
    openSectionsPresheaf A F T ⟶ (openSectionsSheaf A F T).val :=
  (PresheafOfModules.sheafificationAdjunction
    (𝟙 T.left.ringCatSheaf.obj)).unit.app (openSectionsPresheaf A F T)

/-- Pullback on local sheafifications, obtained by the proved small-site universal property. -/
noncomputable def openSectionsSheafMap (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) {T T' : Over (Spec A)} (f : T ⟶ T') :
    openSectionsSheaf A F T' ⟶
      (SheafOfModules.pushforward f.left.toRingCatSheafHom).obj
        (openSectionsSheaf A F T) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 T'.left.ringCatSheaf.obj)).symm
    (openSectionsPresheafMap A F f ≫
      (PresheafOfModules.pushforward f.left.toRingCatSheafHom.hom).map
        (openSectionsUnit A F T))

/-- `F ↦ (T ↦ F(Γ(T)))` has the identity law on restrictions. -/
theorem sectionsExtension_map_id (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) (T : Over (Spec A)) :
    F.map (openSectionsMap A (𝟙 T) ⊤) =
      (ModuleCat.restrictScalarsId' _ (congrArg RingCat.Hom.hom
        ((StandardTopology.Big.structureSheaf .zariski (Spec A)).obj.map_id (op T)))).inv.app
          (F.obj (sectionsAlgebra A T)) := by
  ext x
  change F.map (openSectionsMap A (𝟙 T) ⊤) x = x
  rw [show openSectionsMap A (𝟙 T) ⊤ = 𝟙 _ by
    apply Under.UnderMorphism.ext
    exact Scheme.Hom.id_appTop]
  exact F.map_id _ x

/-- `F ↦ (T ↦ F(Γ(T)))` has the composition law on restrictions. -/
theorem sectionsExtension_map_comp (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) {T T' T'' : Over (Spec A)}
    (f : T ⟶ T') (g : T' ⟶ T'') (x : F.obj (sectionsAlgebra A T'')) :
    F.map (openSectionsMap A (f ≫ g) ⊤) x =
      F.map (openSectionsMap A f ⊤) (F.map (openSectionsMap A g ⊤) x) := by
  rw [show openSectionsMap A (f ≫ g) ⊤ =
    openSectionsMap A g ⊤ ≫ openSectionsMap A f ⊤ by
      apply Under.UnderMorphism.ext
      exact Scheme.Hom.comp_appTop f.left g.left]
  exact F.map_comp _ _ x

/-- The sections extension is a presheaf, with its genuine global-sections formula. -/
noncomputable def sectionsExtension (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) :
    PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ (Spec A)).obj where
  obj T := F.obj (sectionsAlgebra A T.unop)
  map f := F.map (openSectionsMap A f.unop ⊤)
  map_id T := sectionsExtension_map_id A F T.unop
  map_comp f g := by
    ext x
    exact sectionsExtension_map_comp A F g.unop f.unop x

/-- A morphism of module-valued functors acts on sections extensions componentwise. -/
noncomputable def sectionsExtensionHom (τ : StandardTopology) (A : CommRingCat.{u})
    {F G : ModuleValuedFunctor.bundled A} (φ : F ⟶ G) :
    sectionsExtension τ A F ⟶ sectionsExtension τ A G where
  app T := φ.app (sectionsAlgebra A T.unop)
  naturality f := by
    ext x
    exact (φ.naturality (openSectionsMap A f.unop ⊤) x).symm

/-- The functor with the formula `F(Γ(T, 𝒪_T))`, prior to sheafification. -/
noncomputable def sectionsExtensionFunctor (τ : StandardTopology) (A : CommRingCat.{u}) :
    ModuleValuedFunctor.bundled A ⥤
      PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ (Spec A)).obj where
  obj := sectionsExtension τ A
  map := sectionsExtensionHom τ A
  map_id F := by ext; rfl
  map_comp φ ψ := by ext; rfl

/-- Evaluation of the un-sheafified extension is the original module over global functions. -/
@[simp] theorem sectionsExtensionFunctor_obj_obj (τ : StandardTopology)
    (A : CommRingCat.{u}) (F : ModuleValuedFunctor.bundled A) (T : Over (Spec A)) :
    ((sectionsExtensionFunctor τ A).obj F).obj (op T) = F.obj (sectionsAlgebra A T) := rfl

/-- Morphisms of sections extensions are the original linear components. -/
@[simp] theorem sectionsExtensionFunctor_map_app (τ : StandardTopology)
    (A : CommRingCat.{u}) {F G : ModuleValuedFunctor.bundled A} (φ : F ⟶ G)
    (T : Over (Spec A)) :
    ((sectionsExtensionFunctor τ A).map φ).app (op T) =
      φ.app (sectionsAlgebra A T) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The local sheafification lift of an identity is the canonical pushforward unit. -/
theorem openSectionsSheafMap_id (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) (T : Over (Spec A)) :
    openSectionsSheafMap A F (𝟙 T) =
      (Scheme.Modules.pushforwardId T.left).inv.app (openSectionsSheaf A F T) := by
  apply (PresheafOfModules.sheafificationHomEquiv
    (𝟙 T.left.ringCatSheaf.obj)).injective
  rw [openSectionsSheafMap, Equiv.apply_symm_apply]
  change _ = (PresheafOfModules.sheafificationAdjunction
    (𝟙 T.left.ringCatSheaf.obj)).homEquiv _ _ _
  rw [Adjunction.homEquiv_unit]
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  change (openSectionsUnit A F T).app U
    (F.map (openSectionsMap A (𝟙 T) U.unop) x) =
      (openSectionsUnit A F T).app U x
  rw [show openSectionsMap A (𝟙 T) U.unop = 𝟙 _ by
    apply Under.UnderMorphism.ext
    exact Scheme.Hom.id_app U.unop]
  exact congrArg ((openSectionsUnit A F T).app U) (F.map_id _ x)

/-- Local Zariski sheafification respects identity restrictions. -/
theorem sectionsZariskiExtension_map_id (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) (T : Over (Spec A)) :
    (openSectionsSheafMap A F (𝟙 T)).val.app (op ⊤) =
      (ModuleCat.restrictScalarsId' _ (congrArg RingCat.Hom.hom
        ((StandardTopology.Big.structureSheaf .zariski (Spec A)).obj.map_id (op T)))).inv.app
          ((openSectionsSheaf A F T).val.obj (op ⊤)) := by
  rw [openSectionsSheafMap_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The defining commutative square of the local sheafification lift. -/
theorem openSectionsSheafMap_unit (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) {T T' : Over (Spec A)} (f : T ⟶ T') :
    openSectionsUnit A F T' ≫ (openSectionsSheafMap A F f).val =
      openSectionsPresheafMap A F f ≫
        (PresheafOfModules.pushforward f.left.toRingCatSheafHom.hom).map
          (openSectionsUnit A F T) :=
  Equiv.apply_symm_apply
    (PresheafOfModules.sheafificationHomEquiv (𝟙 T'.left.ringCatSheaf.obj)) _

set_option backward.isDefEq.respectTransparency false in
/-- Local sheafification lifts respect composition, with canonical pushforward transport. -/
theorem openSectionsSheafMap_comp (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) {T T' T'' : Over (Spec A)}
    (f : T ⟶ T') (g : T' ⟶ T'') :
    openSectionsSheafMap A F (f ≫ g) =
      openSectionsSheafMap A F g ≫
        (SheafOfModules.pushforward g.left.toRingCatSheafHom).map
          (openSectionsSheafMap A F f) ≫
        (Scheme.Modules.pushforwardComp f.left g.left).hom.app
          (openSectionsSheaf A F T) := by
  apply (PresheafOfModules.sheafificationHomEquiv
    (𝟙 T''.left.ringCatSheaf.obj)).injective
  rw [openSectionsSheafMap, Equiv.apply_symm_apply]
  change _ = (PresheafOfModules.sheafificationAdjunction
    (𝟙 T''.left.ringCatSheaf.obj)).homEquiv _ _ _
  rw [Adjunction.homEquiv_unit]
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  have hg := congrArg (fun ψ ↦ ψ.app U x) (openSectionsSheafMap_unit A F g)
  have hf := congrArg (fun ψ ↦ ψ.app (op (g.left ⁻¹ᵁ U.unop))
    (F.map (openSectionsMap A g U.unop) x)) (openSectionsSheafMap_unit A F f)
  change (openSectionsUnit A F T).app (op ((f ≫ g).left ⁻¹ᵁ U.unop))
      (F.map (openSectionsMap A (f ≫ g) U.unop) x) =
    (openSectionsSheafMap A F f).val.app (op (g.left ⁻¹ᵁ U.unop))
      ((openSectionsSheafMap A F g).val.app U ((openSectionsUnit A F T'').app U x))
  change (openSectionsSheafMap A F g).val.app U ((openSectionsUnit A F T'').app U x) =
    (openSectionsUnit A F T').app (op (g.left ⁻¹ᵁ U.unop))
      (F.map (openSectionsMap A g U.unop) x) at hg
  rw [hg]
  refine (congrArg ((openSectionsUnit A F T).app
    (op ((f ≫ g).left ⁻¹ᵁ U.unop))) ?_).trans hf.symm
  rw [show openSectionsMap A (f ≫ g) U.unop =
    openSectionsMap A g U.unop ≫ openSectionsMap A f (g.left ⁻¹ᵁ U.unop) by
      apply Under.UnderMorphism.ext
      exact Scheme.Hom.comp_app f.left g.left U.unop]
  exact F.map_comp _ _ x

/-- Local Zariski sheafification respects composite restrictions. -/
theorem sectionsZariskiExtension_map_comp (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) {T T' T'' : Over (Spec A)}
    (f : T ⟶ T') (g : T' ⟶ T'') (x : (openSectionsSheaf A F T'').val.obj (op ⊤)) :
    (openSectionsSheafMap A F (f ≫ g)).val.app (op ⊤) x =
      (openSectionsSheafMap A F f).val.app (op ⊤)
        ((openSectionsSheafMap A F g).val.app (op ⊤) x) := by
  rw [openSectionsSheafMap_comp]
  rfl

/-- The global presheaf obtained by local, same-universe Zariski sheafification. -/
noncomputable def sectionsZariskiExtension (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) :
    PresheafOfModules.{u} (StandardTopology.Big.structureSheaf τ (Spec A)).obj where
  obj T := (openSectionsSheaf A F T.unop).val.obj (op ⊤)
  map f := (openSectionsSheafMap A F f.unop).val.app (op ⊤)
  map_id T := sectionsZariskiExtension_map_id A F T.unop
  map_comp f g := by
    ext x
    exact sectionsZariskiExtension_map_comp A F g.unop f.unop x

/-- The local units commute with arbitrary scheme restrictions. -/
theorem sectionsZariskiUnit_naturality (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) {T T' : (Over (Spec A))ᵒᵖ} (f : T ⟶ T') :
    (sectionsExtension τ A F).map f ≫
        (ModuleCat.restrictScalars
          ((StandardTopology.Big.structureSheaf τ (Spec A)).obj.map f).hom).map
          ((openSectionsUnit A F T'.unop).app (op ⊤)) =
      (openSectionsUnit A F T.unop).app (op ⊤) ≫
        (sectionsZariskiExtension τ A F).map f := by
  have h := Equiv.apply_symm_apply
    (PresheafOfModules.sheafificationHomEquiv (𝟙 T.unop.left.ringCatSheaf.obj)
      (P := openSectionsPresheaf A F T.unop)
      (F := (SheafOfModules.pushforward f.unop.left.toRingCatSheafHom).obj
        (openSectionsSheaf A F T'.unop)))
    (openSectionsPresheafMap A F f.unop ≫
      (PresheafOfModules.pushforward f.unop.left.toRingCatSheafHom.hom).map
        (openSectionsUnit A F T'.unop))
  exact (congrArg (fun ψ ↦ ψ.app (op ⊤)) h).symm

/-- The genuine local sheafification units, evaluated on global sections. -/
noncomputable def sectionsZariskiUnit (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) :
    sectionsExtension τ A F ⟶ sectionsZariskiExtension τ A F where
  app T := (openSectionsUnit A F T.unop).app (op ⊤)
  naturality f := sectionsZariskiUnit_naturality τ A F f

/-- Adequate functors satisfy affine descent; their explicit local Zariski extension
is a sheaf for each of the five standard topologies. No presentation is selected. -/
theorem sectionsZariskiExtension_isSheaf (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A) :
    Presheaf.IsSheaf (τ.overTopology (Spec A))
      (sectionsZariskiExtension τ A F.obj).presheaf := sorry

/-- The actual same-universe sheaf associated to the sections extension of an adequate
functor. The input adequacy is essential for the finer topologies. -/
noncomputable def sectionsSheafification (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A) :
    RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)) where
  val := sectionsZariskiExtension τ A F.obj
  isSheaf := sectionsZariskiExtension_isSheaf τ A F

/-- The displayed unit has the module-valued universal property of `τ`-sheafification. -/
theorem sectionsSheafification_universal (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A))) :
    Function.Bijective (fun φ : sectionsSheafification τ A F ⟶ G ↦
      sectionsZariskiUnit τ A F.obj ≫ φ.val) := sorry


/-- A linear natural transformation acts on each local sections presheaf. -/
noncomputable def openSectionsHom (A : CommRingCat.{u})
    {F G : ModuleValuedFunctor.bundled A} (φ : F ⟶ G) (T : Over (Spec A)) :
    openSectionsPresheaf A F T ⟶ openSectionsPresheaf A G T where
  app U := φ.app (openSectionsAlgebra A T U.unop)
  naturality i := by
    ext x
    exact (φ.naturality (openSectionsRestriction A T i.unop) x).symm

/-- The map on the explicit local sheafifications, evaluated at the largest open. -/
noncomputable def sectionsZariskiHomApp (A : CommRingCat.{u})
    {F G : ModuleValuedFunctor.bundled A} (φ : F ⟶ G) (T : Over (Spec A)) :
    (openSectionsSheaf A F T).val.obj (op ⊤) ⟶
      (openSectionsSheaf A G T).val.obj (op ⊤) :=
  ((PresheafOfModules.sheafification (𝟙 T.left.ringCatSheaf.obj)).map
    (openSectionsHom A φ T)).val.app (op ⊤)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the local reflector with respect to a module-valued transformation. -/
theorem openSectionsSheafMap_naturality (A : CommRingCat.{u})
    {F G : ModuleValuedFunctor.bundled A} (φ : F ⟶ G)
    {T T' : Over (Spec A)} (f : T ⟶ T') :
    openSectionsSheafMap A F f ≫
        (SheafOfModules.pushforward f.left.toRingCatSheafHom).map
          ((PresheafOfModules.sheafification (𝟙 T.left.ringCatSheaf.obj)).map
            (openSectionsHom A φ T)) =
      (PresheafOfModules.sheafification (𝟙 T'.left.ringCatSheaf.obj)).map
          (openSectionsHom A φ T') ≫ openSectionsSheafMap A G f := by
  apply (PresheafOfModules.sheafificationHomEquiv
    (𝟙 T'.left.ringCatSheaf.obj)).injective
  change (PresheafOfModules.sheafificationAdjunction
    (𝟙 T'.left.ringCatSheaf.obj)).homEquiv _ _
      (openSectionsSheafMap A F f ≫
        (SheafOfModules.pushforward f.left.toRingCatSheafHom).map
          ((PresheafOfModules.sheafification (𝟙 T.left.ringCatSheaf.obj)).map
            (openSectionsHom A φ T))) =
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 T'.left.ringCatSheaf.obj)).homEquiv _ _
      ((PresheafOfModules.sheafification (𝟙 T'.left.ringCatSheaf.obj)).map
        (openSectionsHom A φ T') ≫ openSectionsSheafMap A G f)
  rw [Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_left]
  simp only [PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
    openSectionsSheafMap, Equiv.apply_symm_apply]
  have h := (PresheafOfModules.sheafificationAdjunction
    (𝟙 T.left.ringCatSheaf.obj)).unit.naturality (openSectionsHom A φ T)
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  have hU := congrArg (fun ψ ↦ ψ.app (op (f.left ⁻¹ᵁ U.unop))
    (F.map (openSectionsMap A f U.unop) x)) h
  exact hU.symm.trans
    (congrArg ((openSectionsUnit A G T).app (op (f.left ⁻¹ᵁ U.unop)))
      (φ.naturality (openSectionsMap A f U.unop) x).symm)

/-- Local sheafification maps commute with scheme restrictions. -/
theorem sectionsZariskiHom_naturality (τ : StandardTopology) (A : CommRingCat.{u})
    {F G : ModuleValuedFunctor.bundled A} (φ : F ⟶ G)
    {T T' : (Over (Spec A))ᵒᵖ} (f : T ⟶ T') :
    (sectionsZariskiExtension τ A F).map f ≫
        (ModuleCat.restrictScalars
          ((StandardTopology.Big.structureSheaf τ (Spec A)).obj.map f).hom).map
          (sectionsZariskiHomApp A φ T'.unop) =
      sectionsZariskiHomApp A φ T.unop ≫
        (sectionsZariskiExtension τ A G).map f := by
  exact congrArg (fun ψ ↦ ψ.val.app (op ⊤))
    (openSectionsSheafMap_naturality A φ f.unop)

/-- The explicit extension is functorial in `F`. -/
noncomputable def sectionsZariskiHom (τ : StandardTopology) (A : CommRingCat.{u})
    {F G : ModuleValuedFunctor.bundled A} (φ : F ⟶ G) :
    sectionsZariskiExtension τ A F ⟶ sectionsZariskiExtension τ A G where
  app T := sectionsZariskiHomApp A φ T.unop
  naturality f := sectionsZariskiHom_naturality τ A φ f

set_option backward.isDefEq.respectTransparency false in
/-- Actual module-sheaf sheafification of sections extensions of adequate functors,
at the original coefficient universe, for all five standard topologies. -/
noncomputable def sectionsSheafificationFunctor (τ : StandardTopology) (A : CommRingCat.{u}) :
    ModuleValuedFunctor.TensorAdeq A ⥤
      RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)) where
  obj := sectionsSheafification τ A
  map φ := ⟨sectionsZariskiHom τ A φ.hom⟩
  map_id F := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro T
    change ((PresheafOfModules.sheafification (𝟙 T.unop.left.ringCatSheaf.obj)).map
      (openSectionsHom A (𝟙 F.obj) T.unop)).val.app (op ⊤) = 𝟙 _
    rw [show openSectionsHom A (𝟙 F.obj) T.unop = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
    rfl
  map_comp φ ψ := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro T
    change ((PresheafOfModules.sheafification (𝟙 T.unop.left.ringCatSheaf.obj)).map
      (openSectionsHom A (φ.hom ≫ ψ.hom) T.unop)).val.app (op ⊤) = _
    rw [show openSectionsHom A (φ.hom ≫ ψ.hom) T.unop =
      openSectionsHom A φ.hom T.unop ≫ openSectionsHom A ψ.hom T.unop from rfl,
      CategoryTheory.Functor.map_comp]
    rfl

/-- The specified sheafification units are natural in the adequate functor. -/
theorem sectionsSheafificationUnit_naturality (τ : StandardTopology) (A : CommRingCat.{u})
    {F G : ModuleValuedFunctor.TensorAdeq A} (φ : F ⟶ G) :
    (sectionsExtensionFunctor τ A).map φ.hom ≫ sectionsZariskiUnit τ A G.obj =
      sectionsZariskiUnit τ A F.obj ≫
        ((sectionsSheafificationFunctor τ A).map φ).val := by
  apply PresheafOfModules.hom_ext
  intro T
  exact congrArg (fun ψ ↦ ψ.app (op ⊤))
    ((PresheafOfModules.sheafificationAdjunction
      (𝟙 T.unop.left.ringCatSheaf.obj)).unit.naturality
        (openSectionsHom A φ.hom T.unop))

/-- The unit from the genuine global-sections formula to its actual sheafification. -/
noncomputable def sectionsSheafificationUnit (τ : StandardTopology) (A : CommRingCat.{u}) :
    ObjectProperty.ι (ModuleValuedFunctor.TensorAdequate (A := A)) ⋙
        sectionsExtensionFunctor τ A ⟶
      sectionsSheafificationFunctor τ A ⋙
        SheafOfModules.forget (StandardTopology.Big.structureSheaf τ (Spec A)) where
  app F := sectionsZariskiUnit τ A F.obj
  naturality _ _ φ := sectionsSheafificationUnit_naturality τ A φ

/-- `B ≅ Γ(Spec B)` is a morphism of `A`-algebras, not just of rings. -/
theorem sectionsAffineAlgebraMap_fac (A : CommRingCat.{u}) (B : Under A) :
    B.hom ≫ (Scheme.ΓSpecIso B.right).inv =
      (sectionsAlgebra A (affineObject (𝟙 (Spec A)) B)).hom := by
  rw [sectionsAlgebra_hom]
  change B.hom ≫ (Scheme.ΓSpecIso B.right).inv =
    (Scheme.ΓSpecIso A).inv ≫ (Spec.map B.hom ≫ 𝟙 (Spec A)).appTop
  rw [Category.comp_id]
  exact Scheme.ΓSpecIso_inv_naturality B.hom

/-- The specified affine comparison uses the canonical global-sections map. -/
noncomputable def sectionsAffineAlgebraMap (A : CommRingCat.{u}) (B : Under A) :
    B ⟶ sectionsAlgebra A (affineObject (𝟙 (Spec A)) B) :=
  Under.homMk (Scheme.ΓSpecIso B.right).inv (sectionsAffineAlgebraMap_fac A B)

/-- Transition maps carry a commutative square of algebras to a commutative square on elements. -/
private theorem moduleMap_square {A : CommRingCat.{u}}
    (F : ModuleValuedFunctor.bundled A) {B C D E : Under A}
    (a : B ⟶ C) (b : C ⟶ E) (c : B ⟶ D) (d : D ⟶ E)
    (h : a ≫ b = c ≫ d) (x : F.obj B) :
    F.map b (F.map a x) = F.map d (F.map c x) := by
  have hab : (F.map (a ≫ b) x : F.obj E) = F.map b (F.map a x) := F.map_comp a b x
  have hcd : (F.map (c ≫ d) x : F.obj E) = F.map d (F.map c x) := F.map_comp c d x
  exact hab.symm.trans ((congrArg (fun k : B ⟶ E ↦ (F.map k x : F.obj E)) h).trans hcd)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from `F(B)` to sections on `Spec B` commutes with every algebra map. -/
theorem sectionsAffineComparison_naturality (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) {B B' : Under A} (g : B ⟶ B') (x : F.obj B) :
    (affineEvaluation (sectionsExtension τ A F) A (𝟙 (Spec A))).map g
        (F.map (sectionsAffineAlgebraMap A B) x) =
      F.map (sectionsAffineAlgebraMap A B') (F.map g x) := by
  let k := openSectionsMap A (affineObjectMap (𝟙 (Spec A)) g) ⊤
  have h : sectionsAffineAlgebraMap A B ≫ k = g ≫ sectionsAffineAlgebraMap A B' := by
    apply Under.UnderMorphism.ext
    exact (Scheme.ΓSpecIso_inv_naturality g.right).symm
  change F.map k (F.map (sectionsAffineAlgebraMap A B) x) =
    F.map (sectionsAffineAlgebraMap A B') (F.map g x)
  exact moduleMap_square F (sectionsAffineAlgebraMap A B) k g
    (sectionsAffineAlgebraMap A B') h x

/-- Module-valued affine comparison before sheafification. Its components are the genuine
transition maps of `F` along `B → Γ(Spec B)`. -/
noncomputable def sectionsAffineComparison (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A) :
    F ⟶ affineEvaluation (sectionsExtension τ A F) A (𝟙 (Spec A)) where
  app B := F.map (sectionsAffineAlgebraMap A B)
  naturality g x := sectionsAffineComparison_naturality τ A F g x

/-- The affine comparison after sheafification is the original comparison followed by
module-valued affine evaluation of the actual unit. -/
noncomputable def sectionsSheafificationComparison (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A) :
    F.obj ⟶ (affineEvaluationSheafFunctor (τ := τ) A (𝟙 (Spec A))).obj
      ((sectionsSheafificationFunctor τ A).obj F) :=
  sectionsAffineComparison τ A F.obj ≫
    affineEvaluationHom (τ := τ) (𝟙 (Spec A)) (sectionsZariskiUnit τ A F.obj)

/-- The post-sheafification comparison is linear over each algebra and uses its local
sheafification unit. -/
@[simp] theorem sectionsSheafificationComparison_app (τ : StandardTopology)
    (A : CommRingCat.{u}) (F : ModuleValuedFunctor.TensorAdeq A) (B : Under A) :
    (sectionsSheafificationComparison τ A F).app B =
      F.obj.map (sectionsAffineAlgebraMap A B) ≫
        (ModuleCat.restrictScalars (affineObjectRingHom (τ := τ) (𝟙 (Spec A)) B).hom).map
          ((sectionsZariskiUnit τ A F.obj).app (op (affineObject (𝟙 (Spec A)) B))) := rfl

/-- Naturality in every algebra morphism, with the specified module structures. -/
theorem sectionsSheafificationComparison_algebra_naturality (τ : StandardTopology)
    (A : CommRingCat.{u}) (F : ModuleValuedFunctor.TensorAdeq A)
    {B B' : Under A} (g : B ⟶ B') (x : F.obj.obj B) :
    ((affineEvaluationSheafFunctor (τ := τ) A (𝟙 (Spec A))).obj
      ((sectionsSheafificationFunctor τ A).obj F)).map g
        ((sectionsSheafificationComparison τ A F).app B x) =
      (sectionsSheafificationComparison τ A F).app B' (F.obj.map g x) :=
  (sectionsSheafificationComparison τ A F).naturality g x

set_option backward.isDefEq.respectTransparency false in
/-- The module-valued comparison is natural in the adequate functor. Naturality in the
algebra is already part of `sectionsSheafificationComparison`'s `Hom` type. -/
theorem sectionsSheafificationComparison_naturality (τ : StandardTopology)
    (A : CommRingCat.{u}) {F G : ModuleValuedFunctor.TensorAdeq A} (φ : F ⟶ G) :
    φ.hom ≫ sectionsSheafificationComparison τ A G =
      sectionsSheafificationComparison τ A F ≫
        (affineEvaluationSheafFunctor (τ := τ) A (𝟙 (Spec A))).map
          ((sectionsSheafificationFunctor τ A).map φ) := by
  apply ModuleValuedFunctor.hom_ext
  intro B
  ext x
  let T := affineObject (𝟙 (Spec A)) B
  have h := congrArg (fun ψ ↦ ψ.app (op T))
    (sectionsSheafificationUnit_naturality τ A φ)
  change (sectionsZariskiUnit τ A G.obj).app (op T)
      (G.obj.map (sectionsAffineAlgebraMap A B) (φ.hom.app B x)) =
    ((sectionsSheafificationFunctor τ A).map φ).val.app (op T)
      ((sectionsZariskiUnit τ A F.obj).app (op T)
        (F.obj.map (sectionsAffineAlgebraMap A B) x))
  rw [φ.hom.naturality (sectionsAffineAlgebraMap A B) x]
  exact ConcreteCategory.congr_hom h (F.obj.map (sectionsAffineAlgebraMap A B) x)

/-- The canonical unit comparison is invertible on affines for adequate functors.
Only this specified map is inverted; no kernel presentation or unspecified iso is chosen. -/
theorem sectionsSheafificationComparison_isIso (τ : StandardTopology)
    (A : CommRingCat.{u}) (F : ModuleValuedFunctor.TensorAdeq A) :
    IsIso (sectionsSheafificationComparison τ A F) := sorry

/-- The local sheafification unit, without an adequacy assumption. -/
noncomputable def localSectionsComparison
    (A : CommRingCat.{u}) (F : ModuleValuedFunctor.bundled A)
    (T : Over (Spec A)) (U : T.left.Opensᵒᵖ) :
    F.obj (openSectionsAlgebra A T U.unop) ⟶
      (openSectionsSheaf A F T).val.obj U :=
  (openSectionsUnit A F T).app U

/-- Local units commute with linear natural transformations. -/
theorem localSectionsComparison_naturality
    (A : CommRingCat.{u}) {F G : ModuleValuedFunctor.bundled A}
    (φ : F ⟶ G) (T : Over (Spec A)) (U : T.left.Opensᵒᵖ) :
    localSectionsComparison A F T U ≫
        ((PresheafOfModules.sheafification (𝟙 T.left.ringCatSheaf.obj)).map
          (openSectionsHom A φ T)).val.app U =
      φ.app (openSectionsAlgebra A T U.unop) ≫
        localSectionsComparison A G T U := by
  exact (congrArg (fun ψ ↦ ψ.app U)
    ((PresheafOfModules.sheafificationAdjunction
      (𝟙 T.left.ringCatSheaf.obj)).unit.naturality (openSectionsHom A φ T))).symm

/-- The genuine tensor-section comparison: extension of scalars to Γ(U)
followed by the local sheafification unit. No presentation is chosen.
This compares with the local sections sheafification, not with an independently
constructed associated quasi-coherent module. -/
noncomputable def tensorOpenSectionComparison
    (A : CommRingCat.{u}) (M : ModuleCat.{u} A)
    (T : Over (Spec A)) (U : T.left.Opensᵒᵖ) :
    (ModuleCat.extendScalars (openSectionsAlgebra A T U.unop).hom.hom).obj M ⟶
      (openSectionsSheaf A ((ModuleValuedFunctor.tensorExtensionFunctor A).obj M) T).val.obj U :=
  localSectionsComparison A ((ModuleValuedFunctor.tensorExtensionFunctor A).obj M) T U

/-- On each tensor, the comparison is exactly the local sheafification unit. -/
@[simp] theorem tensorOpenSectionComparison_apply
    (A : CommRingCat.{u}) (M : ModuleCat.{u} A)
    (T : Over (Spec A)) (U : T.left.Opensᵒᵖ)
    (x : (ModuleCat.extendScalars (openSectionsAlgebra A T U.unop).hom.hom).obj M) :
    tensorOpenSectionComparison A M T U x =
      (openSectionsUnit A ((ModuleValuedFunctor.tensorExtensionFunctor A).obj M) T).app U x := rfl

/-- Naturality of the tensor-section comparison in the original module. -/
theorem tensorOpenSectionComparison_naturality
    (A : CommRingCat.{u}) {M N : ModuleCat.{u} A} (f : M ⟶ N)
    (T : Over (Spec A)) (U : T.left.Opensᵒᵖ) :
    tensorOpenSectionComparison A M T U ≫
        ((PresheafOfModules.sheafification (𝟙 T.left.ringCatSheaf.obj)).map
          (openSectionsHom A ((ModuleValuedFunctor.tensorExtensionFunctor A).map f) T)).val.app U =
      (ModuleCat.extendScalars (openSectionsAlgebra A T U.unop).hom.hom).map f ≫
        tensorOpenSectionComparison A N T U :=
  localSectionsComparison_naturality A ((ModuleValuedFunctor.tensorExtensionFunctor A).map f) T U

/-- Lift a map defined on all opens through the proved small-site sheafification
adjunction. Constructing this input from affine restrictions remains a separate
basis-extension problem; this definition does not assert that it has been solved. -/
noncomputable def localSectionsLift
    (A : CommRingCat.{u}) (F : ModuleValuedFunctor.bundled A)
    (T : Over (Spec A)) (H : SheafOfModules.{u} T.left.ringCatSheaf)
    (φ : openSectionsPresheaf A F T ⟶ H.val) :
    openSectionsSheaf A F T ⟶ H :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 T.left.ringCatSheaf.obj)).symm φ

set_option backward.isDefEq.respectTransparency false in
/-- The lift computes to the given map on local generators. -/
theorem localSectionsLift_unit
    (A : CommRingCat.{u}) (F : ModuleValuedFunctor.bundled A)
    (T : Over (Spec A)) (H : SheafOfModules.{u} T.left.ringCatSheaf)
    (φ : openSectionsPresheaf A F T ⟶ H.val) :
    openSectionsUnit A F T ≫ (localSectionsLift A F T H φ).val = φ :=
  Equiv.apply_symm_apply
    (PresheafOfModules.sheafificationHomEquiv (𝟙 T.left.ringCatSheaf.obj)) φ

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to generators followed by local lifting recovers the morphism. -/
theorem localSectionsLift_restrict
    (A : CommRingCat.{u}) (F : ModuleValuedFunctor.bundled A)
    (T : Over (Spec A)) (H : SheafOfModules.{u} T.left.ringCatSheaf)
    (ψ : openSectionsSheaf A F T ⟶ H) :
    localSectionsLift A F T H (openSectionsUnit A F T ≫ ψ.val) = ψ := by
  exact Equiv.symm_apply_apply
    (PresheafOfModules.sheafificationHomEquiv (𝟙 T.left.ringCatSheaf.obj)) ψ

/-- The affinization map respects the specified map to `Spec A`. -/
theorem toAffinization_fac (A : CommRingCat.{u}) (T : Over (Spec A)) :
    T.left.toSpecΓ ≫ (affineObject (𝟙 (Spec A)) (sectionsAlgebra A T)).hom = T.hom := by
  change T.left.toSpecΓ ≫ (Spec.map (sectionsAlgebra A T).hom ≫ 𝟙 _) = _
  rw [sectionsAlgebra_hom, Spec.map_comp, Category.comp_id, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

/-- The canonical morphism to the affine scheme of global functions, over the base. -/
noncomputable def toAffinization (A : CommRingCat.{u}) (T : Over (Spec A)) :
    T ⟶ affineObject (𝟙 (Spec A)) (sectionsAlgebra A T) :=
  Over.homMk T.left.toSpecΓ (toAffinization_fac A T)

/-- Apply an affine transformation at `Γ(T)` and then restrict along
`T → Spec Γ(T)`. This is a formula, not a fullness preimage. -/
noncomputable def affineSeed (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (T : Over (Spec A)) :
    AddCommGrpCat.of (F.obj (sectionsAlgebra A T)) ⟶ G.val.presheaf.obj (op T) :=
  AddCommGrpCat.ofHom
    ((G.val.map (toAffinization A T).op).hom.toAddMonoidHom.comp
      (φ.app (sectionsAlgebra A T)).hom.toAddMonoidHom)

set_option backward.isDefEq.respectTransparency false in
/-- The open restriction and its global functions have the same `A`-algebra
structure under the canonical restriction isomorphism. -/
theorem openAlgebraToOver_fac (A : CommRingCat.{u}) (T : Over (Spec A))
    (U : T.left.Opens) :
    (openSectionsAlgebra A T U).hom ≫ U.topIso.inv =
      (sectionsAlgebra A ((AffineBasis.opensOver T).obj U)).hom := by
  rw [sectionsAlgebra_hom]
  change ((Scheme.ΓSpecIso A).inv ≫ T.hom.appTop ≫ T.left.presheaf.map _) ≫
    U.topIso.inv = (Scheme.ΓSpecIso A).inv ≫ (U.ι ≫ T.hom).appTop
  rw [Scheme.Hom.comp_appTop]
  simp only [Scheme.Opens.topIso, Functor.mapIso_inv,
    Scheme.Opens.ι_appTop, Category.assoc]
  congr 1
  rw [← Functor.map_comp]
  congr 1

/-- Transport functions on an open to global functions of its open subscheme. -/
noncomputable def openAlgebraToOver (A : CommRingCat.{u}) (T : Over (Spec A))
    (U : T.left.Opens) :
    openSectionsAlgebra A T U ⟶ sectionsAlgebra A ((AffineBasis.opensOver T).obj U) :=
  Under.homMk U.topIso.inv (openAlgebraToOver_fac A T U)

/-- The affine formula on every open. The source is the existing sections
presheaf, and the target is the actual restriction of the given sheaf. -/
noncomputable def affineOpenSeedApp (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (T : Over (Spec A))
    (U : T.left.Opensᵒᵖ) :
    (openSectionsPresheaf A F T).presheaf.obj U ⟶
      (AffineBasis.openRestriction τ G T).obj U :=
  AddCommGrpCat.ofHom
    ((affineSeed τ A F G φ ((AffineBasis.opensOver T).obj U.unop)).hom.comp
      (F.map (openAlgebraToOver A T U.unop)).hom.toAddMonoidHom)

set_option backward.isDefEq.respectTransparency false in
/-- The affine formula commutes with every morphism over the base. -/
theorem affineSeed_naturality (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F ⟶ affineEvaluation G.val A (𝟙 (Spec A)))
    {T T' : Over (Spec A)} (f : T ⟶ T') (x : F.obj (sectionsAlgebra A T')) :
    affineSeed τ A F G φ T (F.map (openSectionsMap A f ⊤) x) =
      G.val.map f.op (affineSeed τ A F G φ T' x) := by
  let k : sectionsAlgebra A T' ⟶ sectionsAlgebra A T := openSectionsMap A f ⊤
  have h : toAffinization A T ≫ affineObjectMap (𝟙 (Spec A)) k =
      f ≫ toAffinization A T' := by
    apply Over.OverMorphism.ext
    exact (Scheme.toSpecΓ_naturality f.left).symm
  have hn : G.val.map (affineObjectMap (𝟙 (Spec A)) k).op
      (φ.app (sectionsAlgebra A T') x) = φ.app (sectionsAlgebra A T) (F.map k x) :=
    φ.naturality k x
  change G.val.map (toAffinization A T).op (φ.app _ (F.map k x)) = _
  rw [← hn]
  change G.val.map (toAffinization A T).op
      (G.val.map (affineObjectMap (𝟙 (Spec A)) k).op (φ.app _ x)) =
    G.val.map f.op (G.val.map (toAffinization A T').op (φ.app _ x))
  rw [← G.val.map_comp_apply, ← G.val.map_comp_apply]
  exact G.val.congr_map_apply (congrArg Quiver.Hom.op h) _

set_option backward.isDefEq.respectTransparency false in
/-- The formulas on opens agree under restriction, by naturality of the
`Γ-Spec` unit and of the input affine transformation. -/
theorem affineOpenSeed_naturality (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (T : Over (Spec A))
    {U V : T.left.Opensᵒᵖ} (i : U ⟶ V) :
    (openSectionsPresheaf A F T).presheaf.map i ≫ affineOpenSeedApp τ A F G φ T V =
      affineOpenSeedApp τ A F G φ T U ≫ (AffineBasis.openRestriction τ G T).map i := by
  ext x
  let f := (AffineBasis.opensOver T).map i.unop
  have h : openSectionsRestriction A T i.unop ≫ openAlgebraToOver A T V.unop =
      openAlgebraToOver A T U.unop ≫ openSectionsMap A f ⊤ := by
    apply Under.UnderMorphism.ext
    change T.left.presheaf.map i ≫ V.unop.topIso.inv =
      U.unop.topIso.inv ≫ f.left.appTop
    exact (T.left.restrictFunctorΓ).inv.naturality i
  change affineSeed τ A F G φ _
      (F.map (openAlgebraToOver A T V.unop) (F.map (openSectionsRestriction A T i.unop) x)) =
    G.val.map f.op (affineSeed τ A F G φ _ (F.map (openAlgebraToOver A T U.unop) x))
  rw [moduleMap_square F _ _ _ _ h x]
  exact affineSeed_naturality τ A F G φ f _

/-- A morphism on all opens generated solely by the affine transformation. -/
noncomputable def affineOpenSeed (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (T : Over (Spec A)) :
    (openSectionsPresheaf A F T).presheaf ⟶ AffineBasis.openRestriction τ G T where
  app := affineOpenSeedApp τ A F G φ T
  naturality := fun _ _ i ↦ affineOpenSeed_naturality τ A F G φ T i

/-- Reconstruct the additive map on an arbitrary object by small-site
sheafification of the explicit affine formula, evaluated at the top open. -/
noncomputable def affineReconstructionAppAdd (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (T : Over (Spec A)) :
    (openSectionsSheaf A F T).val.presheaf.obj (op ⊤) ⟶ G.val.presheaf.obj (op T) :=
  (AffineBasis.openRestrictionLift τ G T (affineOpenSeed τ A F G φ T)).app (op ⊤) ≫
    AffineBasis.topSections τ G T

/-- The glued additive map is linear over the actual global-functions ring. -/
theorem affineReconstructionApp_smul (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (T : Over (Spec A))
    (r : (StandardTopology.Big.structureSheaf τ (Spec A)).obj.obj (op T))
    (x : (sectionsZariskiExtension τ A F).obj (op T)) :
    affineReconstructionAppAdd τ A F G φ T (r • x) =
      r • affineReconstructionAppAdd τ A F G φ T x := by
  sorry

/-- The reconstructed component, with its original coefficient ring. -/
noncomputable def affineReconstructionApp (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (T : Over (Spec A)) :
    (sectionsZariskiExtension τ A F).obj (op T) ⟶ G.val.obj (op T) :=
  @ModuleCat.ofHom ((StandardTopology.Big.structureSheaf τ (Spec A)).obj.obj (op T)) _
    ((sectionsZariskiExtension τ A F).obj (op T)) (G.val.obj (op T))
    ((sectionsZariskiExtension τ A F).obj (op T)).isAddCommGroup
    ((sectionsZariskiExtension τ A F).obj (op T)).isModule
    (G.val.obj (op T)).isAddCommGroup (G.val.obj (op T)).isModule
    { toFun := fun x ↦ affineReconstructionAppAdd τ A F G φ T x
      map_add' := fun x y ↦ map_add (affineReconstructionAppAdd τ A F G φ T).hom x y
      map_smul' := affineReconstructionApp_smul τ A F G φ T }

/-- The glued components commute with arbitrary maps of objects over `Spec A`. -/
theorem affineReconstruction_naturality (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F ⟶ affineEvaluation G.val A (𝟙 (Spec A)))
    {T T' : (Over (Spec A))ᵒᵖ} (f : T ⟶ T') :
    (sectionsZariskiExtension τ A F).map f ≫
        (ModuleCat.restrictScalars
          ((StandardTopology.Big.structureSheaf τ (Spec A)).obj.map f).hom).map
          (affineReconstructionApp τ A F G φ T'.unop) =
      affineReconstructionApp τ A F G φ T.unop ≫ G.val.map f := by
  sorry

/-- Reconstruct a module-sheaf morphism from its affine input. No result
morphism, inverse, or fullness certificate is an input to this construction. -/
noncomputable def affineReconstruction (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F.obj ⟶ affineEvaluation G.val A (𝟙 (Spec A))) :
    sectionsSheafification τ A F ⟶ G where
  val :=
    { app T := affineReconstructionApp τ A F.obj G φ T.unop
      naturality f := affineReconstruction_naturality τ A F.obj G φ f }

set_option backward.isDefEq.respectTransparency false in
/-- On local generators the reconstructed map is the explicit affine formula
on the top open, transported by the canonical top-open isomorphism. -/
theorem affineReconstruction_unit (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F.obj ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (T : Over (Spec A))
    (x : F.obj.obj (sectionsAlgebra A T)) :
    (affineReconstruction τ A F G φ).val.app (op T)
        ((sectionsZariskiUnit τ A F.obj).app (op T) x) =
      AffineBasis.topSections τ G T (affineOpenSeedApp τ A F.obj G φ T (op ⊤) x) := by
  change affineReconstructionAppAdd τ A F.obj G φ T
    ((openSectionsUnit A F.obj T).app (op ⊤) x) = _
  exact congrArg (AffineBasis.topSections τ G T)
    (congrArg (fun η ↦ η.app (op ⊤) x)
      (AffineBasis.openRestrictionLift_unit τ G T (affineOpenSeed τ A F.obj G φ T)))

set_option backward.isDefEq.respectTransparency false in
/-- The top-open transports cancel, leaving the formula on global functions. -/
theorem affineReconstruction_unit_seed (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F.obj ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (T : Over (Spec A))
    (x : F.obj.obj (sectionsAlgebra A T)) :
    (affineReconstruction τ A F G φ).val.app (op T)
        ((sectionsZariskiUnit τ A F.obj).app (op T) x) =
      affineSeed τ A F.obj G φ T x := by
  have h : openAlgebraToOver A T ⊤ ≫
      openSectionsMap A (AffineBasis.topOverIso T).inv ⊤ = 𝟙 (sectionsAlgebra A T) := by
    apply Under.UnderMorphism.ext
    change (⊤ : T.left.Opens).topIso.inv ≫ T.left.topIso.inv.appTop = 𝟙 _
    have hi : (⊤ : T.left.Opens).topIso.inv = T.left.topIso.hom.appTop := by
      simp only [Scheme.topIso_hom, Scheme.Opens.ι_appTop, Scheme.Opens.topIso,
        Functor.mapIso_inv]
      congr 1
    rw [hi, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
    simp
  rw [affineReconstruction_unit]
  change G.val.map (AffineBasis.topOverIso T).inv.op
    (affineSeed τ A F.obj G φ _ (F.obj.map (openAlgebraToOver A T ⊤) x)) = _
  rw [← affineSeed_naturality]
  have hc := F.obj.map_comp (openAlgebraToOver A T ⊤)
    (openSectionsMap A (AffineBasis.topOverIso T).inv ⊤) x
  rw [h] at hc
  exact congrArg (fun y ↦ affineSeed τ A F.obj G φ T y)
    (hc.symm.trans (F.obj.map_id (sectionsAlgebra A T) x))

set_option backward.isDefEq.respectTransparency false in
/-- The reconstructed map has the prescribed value on every affine algebra. -/
theorem affineReconstruction_evaluation (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F.obj ⟶ affineEvaluation G.val A (𝟙 (Spec A))) :
    sectionsSheafificationComparison τ A F ≫
      affineEvaluationHom (𝟙 (Spec A)) (affineReconstruction τ A F G φ).val = φ := by
  apply ModuleValuedFunctor.hom_ext
  intro B
  ext x
  let T := affineObject (𝟙 (Spec A)) B
  let k := sectionsAffineAlgebraMap A B
  change (affineReconstruction τ A F G φ).val.app (op T)
    ((sectionsZariskiUnit τ A F.obj).app (op T) (F.obj.map k x)) = φ.app B x
  rw [affineReconstruction_unit_seed]
  have hn := φ.naturality k x
  change G.val.map (toAffinization A T).op (φ.app _ (F.obj.map k x)) = _
  rw [← hn]
  change G.val.map (toAffinization A T).op
    (G.val.map (affineObjectMap (𝟙 (Spec A)) k).op (φ.app B x)) = _
  rw [← G.val.map_comp_apply]
  have h : toAffinization A T ≫ affineObjectMap (𝟙 (Spec A)) k = 𝟙 T := by
    apply Over.OverMorphism.ext
    exact toSpecΓ_SpecMap_ΓSpecIso_inv B.right
  rw [← op_comp, h, op_id, G.val.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a sheaf morphism to affines and reconstructing recovers it. -/
theorem affineReconstruction_restrict (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (ψ : sectionsSheafification τ A F ⟶ G) :
    affineReconstruction τ A F G (sectionsSheafificationComparison τ A F ≫
      affineEvaluationHom (𝟙 (Spec A)) ψ.val) = ψ := by
  apply (sectionsSheafification_universal τ A F G).injective
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  change (affineReconstruction τ A F G _).val.app U
    ((sectionsZariskiUnit τ A F.obj).app U x) =
      ψ.val.app U ((sectionsZariskiUnit τ A F.obj).app U x)
  rw [affineReconstruction_unit_seed]
  let T := U.unop
  let B := sectionsAlgebra A T
  let V := affineObject (𝟙 (Spec A)) B
  let k := sectionsAffineAlgebraMap A B
  change G.val.map (toAffinization A T).op
    (ψ.val.app (op V) ((sectionsZariskiUnit τ A F.obj).app (op V) (F.obj.map k x))) = _
  rw [← PresheafOfModules.naturality_apply ψ.val]
  change ψ.val.app U ((sectionsZariskiExtension τ A F.obj).map (toAffinization A T).op
    ((sectionsZariskiUnit τ A F.obj).app (op V) (F.obj.map k x))) = _
  rw [← PresheafOfModules.naturality_apply (sectionsZariskiUnit τ A F.obj)]
  have h : k ≫ openSectionsMap A (toAffinization A T) ⊤ = 𝟙 B := by
    apply Under.UnderMorphism.ext
    change (Scheme.ΓSpecIso B.right).inv ≫ T.left.toSpecΓ.appTop = 𝟙 _
    rw [Scheme.toSpecΓ_appTop]
    exact (Scheme.ΓSpecIso B.right).inv_hom_id
  change ψ.val.app U ((sectionsZariskiUnit τ A F.obj).app U
    (F.obj.map (openSectionsMap A (toAffinization A T) ⊤) (F.obj.map k x))) = _
  have hc := F.obj.map_comp k (openSectionsMap A (toAffinization A T) ⊤) x
  rw [h] at hc
  exact congrArg (fun y ↦ ψ.val.app U ((sectionsZariskiUnit τ A F.obj).app U y))
    (hc.symm.trans (F.obj.map_id B x))

/-- The Hom equivalence has an explicit inverse, rather than a preimage chosen
from an unproved fullness instance. The inverse laws are named obligations. -/
noncomputable def affineReconstructionHomEquiv (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A))) :
    (sectionsSheafification τ A F ⟶ G) ≃
      (F.obj ⟶ affineEvaluation G.val A (𝟙 (Spec A))) where
  toFun ψ := sectionsSheafificationComparison τ A F ≫
    affineEvaluationHom (𝟙 (Spec A)) ψ.val
  invFun := affineReconstruction τ A F G
  left_inv := affineReconstruction_restrict τ A F G
  right_inv := affineReconstruction_evaluation τ A F G

/-- Computation on the canonical affine generators. -/
theorem affineReconstruction_app (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F.obj ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (B : Under A)
    (x : F.obj.obj B) :
    (affineReconstruction τ A F G φ).val.app (op (affineObject (𝟙 (Spec A)) B))
      ((sectionsSheafificationComparison τ A F).app B x) = φ.app B x := by
  exact congrArg (fun ψ ↦ ψ.app B x) (affineReconstruction_evaluation τ A F G φ)

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction commutes with morphisms of the target sheaf. -/
theorem affineReconstruction_postcomp (τ : StandardTopology) (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.TensorAdeq A)
    {G H : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A))}
    (φ : F.obj ⟶ affineEvaluation G.val A (𝟙 (Spec A))) (ψ : G ⟶ H) :
    affineReconstruction τ A F H (φ ≫ affineEvaluationHom (𝟙 (Spec A)) ψ.val) =
      affineReconstruction τ A F G φ ≫ ψ := by
  apply (affineReconstructionHomEquiv τ A F H).injective
  change _ = sectionsSheafificationComparison τ A F ≫
    (affineEvaluationFunctor A (𝟙 (Spec A))).map
      ((affineReconstruction τ A F G φ).val ≫ ψ.val)
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc]
  exact (affineReconstruction_evaluation τ A F H _).trans
    (congrArg (fun k ↦ k ≫ affineEvaluationHom (𝟙 (Spec A)) ψ.val)
      (affineReconstruction_evaluation τ A F G φ)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction commutes with morphisms of adequate functors. -/
theorem affineReconstruction_precomp (τ : StandardTopology) (A : CommRingCat.{u})
    {F F' : ModuleValuedFunctor.TensorAdeq A} (f : F' ⟶ F)
    (G : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ (Spec A)))
    (φ : F.obj ⟶ affineEvaluation G.val A (𝟙 (Spec A))) :
    affineReconstruction τ A F' G (f.hom ≫ φ) =
      (sectionsSheafificationFunctor τ A).map f ≫ affineReconstruction τ A F G φ := by
  apply (affineReconstructionHomEquiv τ A F' G).injective
  change _ = sectionsSheafificationComparison τ A F' ≫
    (affineEvaluationFunctor A (𝟙 (Spec A))).map
      (((sectionsSheafificationFunctor τ A).map f).val ≫
        (affineReconstruction τ A F G φ).val)
  have hn := sectionsSheafificationComparison_naturality τ A f
  change f.hom ≫ sectionsSheafificationComparison τ A F =
    sectionsSheafificationComparison τ A F' ≫
      (affineEvaluationFunctor A (𝟙 (Spec A))).map
        ((sectionsSheafificationFunctor τ A).map f).val at hn
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← hn, Category.assoc]
  exact (affineReconstruction_evaluation τ A F' G _).trans
    (congrArg (fun k ↦ f.hom ≫ k) (affineReconstruction_evaluation τ A F G φ)).symm

/-- Adequacy is transported along the specified linear affine comparison.
The kernel presentation is eliminated only into this proposition. -/
theorem sectionsSheafification_adequate (τ : StandardTopology)
    (A : CommRingCat.{u}) (F : ModuleValuedFunctor.TensorAdeq A) :
    ModuleValuedFunctor.TensorAdequate
      (affineEvaluation ((sectionsSheafificationFunctor τ A).obj F).val A (𝟙 (Spec A))) := by
  rcases F.property with ⟨M, N, f, ⟨e⟩⟩
  exact ⟨M, N, f, ⟨(@asIso _ _ _ _ (sectionsSheafificationComparison τ A F)
    (sectionsSheafificationComparison_isIso τ A F)).symm ≪≫ e⟩⟩

/-- The linear affine comparison, natural simultaneously in `F` and in `A`-algebras. -/
noncomputable def sectionsSheafificationEvaluationIso (τ : StandardTopology)
    (A : CommRingCat.{u}) :
    ObjectProperty.ι (ModuleValuedFunctor.TensorAdequate (A := A)) ≅
      sectionsSheafificationFunctor τ A ⋙ affineEvaluationSheafFunctor (τ := τ) A (𝟙 (Spec A)) :=
  NatIso.ofComponents (fun F ↦
    @asIso _ _ _ _ (sectionsSheafificationComparison τ A F)
      (sectionsSheafificationComparison_isIso τ A F))
    (fun φ ↦ sectionsSheafificationComparison_naturality τ A φ)

variable {τ : StandardTopology}

/-- The inclusion of affine-adequate module sheaves into all module sheaves on
the big `τ`-site of `Spec A`. -/
noncomputable abbrev inclusion (τ : StandardTopology) (A : CommRingCat.{u}) :
    AffineAdeq τ A ⥤ RingedSite.ModuleCat.{u}
      (StandardTopology.Big.ringedSite τ (Scheme.Spec.obj (op A))) :=
  ObjectProperty.ι
    (fun ℱ : RingedSite.ModuleCat.{u}
        (StandardTopology.Big.ringedSite τ (Scheme.Spec.obj (op A))) ↦
      ModuleValuedFunctor.TensorAdequate
        (affineEvaluation ℱ.val A (𝟙 (Scheme.Spec.obj (op A)))))

/-- The object map of the affine-adequate inclusion is the underlying module
sheaf. -/
@[simp] theorem inclusion_obj (τ : StandardTopology) (A : CommRingCat.{u})
    (ℱ : AffineAdeq τ A) : (inclusion τ A).obj ℱ = ℱ.obj := rfl

/-- The affine-adequate inclusion has a right adjoint. -/
noncomputable instance inclusionIsLeftAdjoint (τ : StandardTopology)
    (A : CommRingCat.{u}) :
    (inclusion τ A).IsLeftAdjoint := sorry

/-- The counit of the affine-adequate inclusion's canonical adjunction is an
isomorphism on every included affine-adequate module sheaf. -/
noncomputable instance inclusionCounitAppIsIso (τ : StandardTopology)
    (A : CommRingCat.{u}) (ℱ : AffineAdeq τ A) :
    IsIso ((Adjunction.ofIsLeftAdjoint (inclusion τ A)).counit.app
      ((inclusion τ A).obj ℱ)) := by
  apply Adjunction.isIso_counit_app_of_iso
  exact Iso.refl _

end SheafOfModules.AffineAdeq
