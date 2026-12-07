module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass

/-!
# Pullback of invertible quotients of algebraic-space modules

An epimorphism onto an invertible module pulls back to an epimorphism onto the
actual pulled-back module. These maps descend to compatible-isomorphism classes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

open CategoryTheory.InvertibleQuotient

/-- Pullback preserves epimorphic quotient maps of algebraic-space modules. -/
theorem pullbackMap_epi (f : X ⟶ Y) {E : Y.Modules}
    (q : CategoryTheory.InvertibleQuotient E) :
    Epi ((Modules.pullback f).map q.hom) := by
  letI := q.hom_epi
  infer_instance

/-- Pull back the target and quotient morphism using the specified module functor. -/
def pullback (f : X ⟶ Y) {E : Y.Modules}
    (q : CategoryTheory.InvertibleQuotient E) :
    CategoryTheory.InvertibleQuotient ((Modules.pullback f).obj E) :=
  map (Modules.pullback f) (fun L h ↦ @Modules.isInvertibleObject_pullback S X Y f L h) q

/-- The quotient target is the actual pullback of the original target. -/
@[simp]
theorem pullback_object (f : X ⟶ Y) {E : Y.Modules}
    (q : CategoryTheory.InvertibleQuotient E) :
    (pullback f q).object = (Modules.pullback f).obj q.object := rfl

/-- The quotient morphism is the image of the original quotient morphism. -/
@[simp]
theorem pullback_hom (f : X ⟶ Y) {E : Y.Modules}
    (q : CategoryTheory.InvertibleQuotient E) :
    (pullback f q).hom = (Modules.pullback f).map q.hom := rfl

/-- Pullback preserves compatible target isomorphisms between invertible quotients. -/
theorem pullback_rel (f : X ⟶ Y) {E : Y.Modules}
    {q q' : CategoryTheory.InvertibleQuotient E} (h : Rel q q') :
    Rel (pullback f q) (pullback f q') :=
  map_rel (Modules.pullback f)
    (fun L h ↦ @Modules.isInvertibleObject_pullback S X Y f L h) h

/-- The actual quotient pullback descends to compatible-isomorphism classes. -/
def pullbackClass (f : X ⟶ Y) {E : Y.Modules} :
    IsoClass E → IsoClass ((Modules.pullback f).obj E) :=
  mapClass (Modules.pullback f)
    (fun L h ↦ @Modules.isInvertibleObject_pullback S X Y f L h)

/-- The class of a representative pulls back to the class of its actual pullback. -/
@[simp]
theorem pullbackClass_mk (f : X ⟶ Y) {E : Y.Modules}
    (q : CategoryTheory.InvertibleQuotient E) :
    pullbackClass f (IsoClass.mk q) = IsoClass.mk (pullback f q) := rfl

/-- Identity pullback agrees with source transport along the canonical comparison. -/
theorem pullbackClass_id {E : X.Modules} (q : IsoClass E) :
    pullbackClass (𝟙 X) q = precomposeIsoClass ((Modules.pullbackIdIso X).app E) q := by
  simpa only [pullbackClass, mapClass_id] using
    mapClass_natIso (Modules.pullback (𝟙 X)) (𝟭 X.Modules)
      (fun L h ↦ @Modules.isInvertibleObject_pullback S X X (𝟙 X) L h)
      (fun _ h ↦ h) (Modules.pullbackIdIso X) q

/-- Successive pullbacks agree with composite pullback through the canonical comparison. -/
theorem pullbackClass_comp {Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    {E : Z.Modules} (q : IsoClass E) :
    pullbackClass f (pullbackClass g q) =
      precomposeIsoClass ((Modules.pullbackCompIso f g).app E)
        (pullbackClass (f ≫ g) q) := by
  change mapClass _ _ (mapClass _ _ q) = _
  rw [mapClass_comp]
  exact mapClass_natIso _ _ _ _ (Modules.pullbackCompIso f g) q

end AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient
