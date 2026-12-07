module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass

/-!
# Pullback of invertible quotients

Invertible quotients of scheme modules and their compatible-isomorphism classes
pull back along morphisms of schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.InvertibleQuotient

variable {X Y Z : Scheme.{u}}

/-- Pullback preserves epimorphic quotient maps of scheme modules. -/
theorem pullbackMap_epi (f : X ⟶ Y) {E : Y.Modules}
    (q : InvertibleQuotient E) :
    Epi ((Scheme.Modules.pullback f).map q.hom) := by
  letI := q.hom_epi
  infer_instance

/-- Pulling back an invertible quotient gives an invertible quotient of the pulled-back
source module. -/
noncomputable def pullback (f : X ⟶ Y) {E : Y.Modules}
    (q : InvertibleQuotient E) :
    InvertibleQuotient ((Scheme.Modules.pullback f).obj E) :=
  map (Scheme.Modules.pullback f) (fun _ h ↦ Scheme.Modules.Invertible.pullback f h) q

/-- Pullback preserves compatible target isomorphisms between invertible quotients. -/
theorem pullback_rel (f : X ⟶ Y) {E : Y.Modules}
    {q q' : InvertibleQuotient E} (h : Rel q q') :
    Rel (pullback f q) (pullback f q') :=
  map_rel (Scheme.Modules.pullback f) (fun _ h ↦ Scheme.Modules.Invertible.pullback f h) h

/-- Pullback of invertible quotients descends to compatible-isomorphism classes. -/
noncomputable def pullbackClass (f : X ⟶ Y) {E : Y.Modules} :
    IsoClass E → IsoClass ((Scheme.Modules.pullback f).obj E) :=
  mapClass (Scheme.Modules.pullback f) (fun _ h ↦ Scheme.Modules.Invertible.pullback f h)

/-- Pullback after source transport preserves compatible target isomorphism. -/
theorem pullbackAlong_rel (f : X ⟶ Y) {E E' : Y.Modules} (e : E ≅ E')
    {q q' : InvertibleQuotient E'} (h : Rel q q') :
    Rel (pullback f (precomposeIso e q))
      (pullback f (precomposeIso e q')) :=
  pullback_rel f (precomposeIso_rel e h)

/-- Pullback along the identity agrees, up to source transport, with the original quotient
class. -/
theorem pullbackAlong_id_rel {E : X.Modules} (q : IsoClass E) :
    pullbackClass (𝟙 X) q =
      precomposeIsoClass ((Scheme.Modules.pullbackId X).app E) q := by
  simpa only [pullbackClass, mapClass_id] using
    mapClass_natIso (Scheme.Modules.pullback (𝟙 X)) (𝟭 X.Modules)
      (fun _ h ↦ Scheme.Modules.Invertible.pullback (𝟙 X) h) (fun _ h ↦ h)
      (Scheme.Modules.pullbackId X) q

/-- Successive pullbacks agree with pullback along the composite, after the canonical source
comparison. -/
theorem pullbackAlong_comp_rel (f : X ⟶ Y) (g : Y ⟶ Z) {E : Z.Modules}
    (q : IsoClass E) :
    pullbackClass f (pullbackClass g q) =
      precomposeIsoClass ((Scheme.Modules.pullbackComp f g).app E)
        (pullbackClass (f ≫ g) q) := by
  change mapClass _ _ (mapClass _ _ q) = _
  rw [mapClass_comp]
  exact mapClass_natIso _ _ _ _ (Scheme.Modules.pullbackComp f g) q

end CategoryTheory.InvertibleQuotient
