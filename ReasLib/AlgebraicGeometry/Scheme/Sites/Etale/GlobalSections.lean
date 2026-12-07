module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Subterminal
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GeometricPointSections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Submersive
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.GeometricallyConnected
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Global sections on the small étale site

Global étale objects, restriction of set-valued sections, and the open locus
where two global sections agree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

noncomputable section

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

-- Prefer canonical shape limits over the derived-diagram instances brought in
-- by the unit-germ interface.
attribute [local instance 3000] hasLimitOfHasLimitsOfShape

namespace AlgebraicGeometry.Scheme.Etale

/-- The identity object of the small étale site of a scheme. -/
abbrev globalEtale (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk _ (𝟙 X) inferInstance

/-- Base change of the identity étale object along a scheme morphism is isomorphic to
the identity étale object of its domain. -/
def globalEtalePullbackIso {S T : Scheme.{u}} (f : T ⟶ S) :
    (smallEtalePullback f).obj (globalEtale S) ≅ globalEtale T :=
  let e : pullback (𝟙 S) f ≅ T := asIso (pullback.snd (𝟙 S) f)
  MorphismProperty.Over.isoMk e (by
    change pullback.snd (𝟙 S) f = pullback.snd (𝟙 S) f
    rfl)

/-- The usual Type-valued pointwise Kan extension, with its colimits fixed
explicitly to avoid searching the derived-diagram instances. -/
theorem globalSections_hasLeftKanExtension {S T : Scheme.{u}} (f : T ⟶ S)
    (P : S.Etaleᵒᵖ ⥤ Type (u + 1)) : (smallEtalePullback f).op.HasLeftKanExtension P := by
  letI : (smallEtalePullback f).op.HasPointwiseLeftKanExtension P :=
    fun (V : T.Etaleᵒᵖ) => by
      letI : Small.{u + 1} (CostructuredArrow (smallEtalePullback f).op V) := small_self _
      exact Types.hasColimit (CostructuredArrow.proj (smallEtalePullback f).op V ⋙ P)
  exact Functor.HasLeftKanExtension.mk _
    (Functor.pointwiseLeftKanExtensionUnit (smallEtalePullback f).op P)

/-- Continuous pushforward for the coefficients used here is a right adjoint,
via the usual pointwise Type-valued Kan extension and sheafification. The
specialized instance prevents unrelated derived-diagram instance searches. -/
instance (priority := 3000) globalSections_pushforward_isRightAdjoint
    {S T : Scheme.{u}} (f : T ⟶ S) :
    ((smallEtalePullback f).sheafPushforwardContinuous (Type (u + 1))
      S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint := by
  letI : ∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
      (smallEtalePullback f).op.HasLeftKanExtension P :=
    fun P => globalSections_hasLeftKanExtension f P
  exact (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (smallEtalePullback f) (Type (u + 1))
      S.smallEtaleTopology T.smallEtaleTopology).isRightAdjoint

/-- Restriction of a global section along a scheme morphism, obtained from the
unit of the inverse-image/direct-image adjunction. -/
def restrictGlobalSection {S T : Scheme.{u}} (f : T ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (σ : F.obj.obj (op (globalEtale S))) :
    (((smallEtalePullback f).sheafPullback (Type (u + 1))
        S.smallEtaleTopology T.smallEtaleTopology).obj F).obj.obj
      (op (globalEtale T)) := by
  letI : ∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
      (smallEtalePullback f).op.HasLeftKanExtension P :=
    fun P => globalSections_hasLeftKanExtension f P
  exact
    (((smallEtalePullback f).sheafPullback (Type (u + 1))
          S.smallEtaleTopology T.smallEtaleTopology).obj F).obj.map
      (op (globalEtalePullbackIso f).inv)
      (((sheafToPresheaf S.smallEtaleTopology (Type (u + 1))).map
          ((smallEtalePullback_sheafAdjunction f (Type (u + 1))).unit.app F)).app
        (op (globalEtale S)) σ)

/-- The unique map from an étale object to the identity object. -/
def globalEtaleFrom {S : Scheme.{u}} (U : S.Etale) : U ⟶ globalEtale S :=
  MorphismProperty.Over.homMk U.hom (Category.comp_id _)

@[simp]
theorem globalEtaleFrom_naturality {S : Scheme.{u}} {U V : S.Etale} (f : U ⟶ V) :
    f ≫ globalEtaleFrom V = globalEtaleFrom U := by
  apply MorphismProperty.Over.Hom.ext
  change f.left ≫ V.hom = U.hom
  exact MorphismProperty.Over.w f

/-- A global section as a map from the terminal sheaf. Its components are the
ordinary restrictions along the structural morphisms of étale objects. -/
def globalSectionAsHom {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) :
    ⊤_ (Sheaf S.smallEtaleTopology (Type (u + 1))) ⟶ F where
  hom :=
    { app := fun U => ↾fun _ => F.obj.map (globalEtaleFrom U.unop).op s
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro x
        dsimp
        rw [← Functor.map_comp_apply]
        have h := congrArg Quiver.Hom.op (globalEtaleFrom_naturality f.unop)
        exact congrArg (fun k => F.obj.map k s) h.symm }

/-- The subterminal sheaf on which two global sections agree. -/
def globalSectionsEqualitySheaf {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) :
    Sheaf S.smallEtaleTopology (Type (u + 1)) :=
  equalizer (globalSectionAsHom F s) (globalSectionAsHom F t)

instance globalSectionsEqualitySheaf_mono_terminal {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) :
    Mono (terminal.from (globalSectionsEqualitySheaf F s t)) := by
  have h : terminal.from (globalSectionsEqualitySheaf F s t) =
      equalizer.ι (globalSectionAsHom F s) (globalSectionAsHom F t) :=
    terminalIsTerminal.hom_ext _ _
  rw [h]
  infer_instance

/-- The equality open is the union of the images of the étale objects on which
the two sections agree, rather than a choice of a representing open. -/
def globalSectionsEqualityOpen {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) : S.Opens :=
  etaleSectionLocus (globalSectionsEqualitySheaf F s t)

/-- Evaluation of the equalizer has a section exactly when the two ordinary
restrictions agree. -/
theorem globalSectionsEqualitySheaf_nonempty_iff {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) (U : S.Etale) :
    Nonempty ((globalSectionsEqualitySheaf F s t).obj.obj (op U)) ↔
      F.obj.map (globalEtaleFrom U).op s = F.obj.map (globalEtaleFrom U).op t := by
  let E := sheafToPresheaf S.smallEtaleTopology (Type (u + 1)) ⋙
    (CategoryTheory.evaluation S.Etaleᵒᵖ (Type (u + 1))).obj (op U)
  let e := PreservesEqualizer.iso E (globalSectionAsHom F s) (globalSectionAsHom F t) ≪≫
    Types.equalizerIso (E.map (globalSectionAsHom F s)) (E.map (globalSectionAsHom F t))
  constructor
  · rintro ⟨x⟩
    exact (e.hom x).property
  · intro h
    let x : E.obj (⊤_ (Sheaf S.smallEtaleTopology (Type (u + 1)))) :=
      (PreservesTerminal.iso E).inv ((terminal.from PUnit.{u + 2}) PUnit.unit)
    exact ⟨e.inv ⟨x, h⟩⟩

/-- On the small étale site, the explicit open has the required factorization
criterion for the ordinary restrictions of the two sections. -/
theorem globalSectionsEqualityOpen_image_iff {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) (U : S.Etale) :
    etaleObjectImage U ≤ globalSectionsEqualityOpen F s t ↔
      F.obj.map (globalEtaleFrom U).op s = F.obj.map (globalEtaleFrom U).op t :=
  (nonempty_sections_iff_image_le_locus (globalSectionsEqualitySheaf F s t) U).symm.trans
    (globalSectionsEqualitySheaf_nonempty_iff F s t U)

/-- The explicit equality open represents the equality sheaf. -/
theorem globalSectionsEqualityOpen_represents {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) :
    Nonempty (globalSectionsEqualitySheaf F s t ≅
      S.smallEtaleTopology.sheafifiedRepresentable
        (Etale.mk (globalSectionsEqualityOpen F s t).ι)) :=
  etaleSectionLocus_represents (globalSectionsEqualitySheaf F s t)

/-- Pointwise formula for the equality open as a union of étale images. -/
theorem mem_globalSectionsEqualityOpen {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) (x : S) :
    x ∈ globalSectionsEqualityOpen F s t ↔
      ∃ U : S.Etale,
        F.obj.map (globalEtaleFrom U).op s = F.obj.map (globalEtaleFrom U).op t ∧
          ∃ y : U.left, U.hom y = x := by
  simp only [globalSectionsEqualityOpen, mem_etaleSectionLocus,
    globalSectionsEqualitySheaf_nonempty_iff]

/-- Restriction of global étale sections along a universally submersive scheme morphism with
geometrically connected fibres is bijective. -/
theorem restrictGlobalSection_bijective_of_submersive_geometricallyConnected
    {X S : Scheme.{u}} (f : X ⟶ S) [UniversallySubmersive f]
    (h_geomConnected : ∀ y : S, GeometricallyConnected (f.fiberToSpecResidueField y))
    [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
    [∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :
    Function.Bijective (restrictGlobalSection f F) := sorry

/-- Restriction of global étale sections along a flat quasi-compact scheme morphism
with geometrically connected fibres is bijective. -/
theorem restrictGlobalSection_bijective_of_flat_geometricallyConnected
    {T S : Scheme.{u}} (f : T ⟶ S) [Flat f] [QuasiCompact f]
    [GeometricallyConnected f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :
    Function.Bijective (restrictGlobalSection f F) := sorry

/-- Global étale sections are equivalent to their pullbacks along a universally submersive scheme
morphism with geometrically connected fibres, with forward map `restrictGlobalSection`. -/
noncomputable def restrictGlobalSectionEquiv_of_submersive_geometricallyConnected
    {X S : Scheme.{u}} (f : X ⟶ S) [UniversallySubmersive f]
    (h_geomConnected : ∀ y : S, GeometricallyConnected (f.fiberToSpecResidueField y))
    [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
    [∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :
    F.obj.obj (op (globalEtale S)) ≃
      (((smallEtalePullback f).sheafPullback (Type (u + 1))
          S.smallEtaleTopology X.smallEtaleTopology).obj F).obj.obj
        (op (globalEtale X)) :=
  Equiv.ofBijective (restrictGlobalSection f F)
    (restrictGlobalSection_bijective_of_submersive_geometricallyConnected f
      h_geomConnected F)

/-- The equivalence of global étale sections along a universally submersive morphism with
geometrically connected fibres applies as the canonical restriction map. -/
theorem restrictGlobalSectionEquiv_of_submersive_geometricallyConnected_apply
    {X S : Scheme.{u}} (f : X ⟶ S) [UniversallySubmersive f]
    (h_geomConnected : ∀ y : S, GeometricallyConnected (f.fiberToSpecResidueField y))
    [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
    [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
    [∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (σ : F.obj.obj (op (globalEtale S))) :
    restrictGlobalSectionEquiv_of_submersive_geometricallyConnected f
        h_geomConnected F σ =
      restrictGlobalSection f F σ := rfl

/-- The canonical lift of a geometric point to the identity étale object. -/
def globalEtalePoint {S : Scheme.{u}} (x : GeometricPoint S) :
    x.toSmallEtalePoint.fiber.obj (globalEtale S) :=
  Over.homMk x.hom (Category.comp_id _)

/-- The germ of a global section at a geometric point. -/
def globalSectionGerm {S : Scheme.{u}} (x : GeometricPoint S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) : stalk.{u, u + 1} x F.obj :=
  x.toSmallEtalePoint.toPresheafFiber _ (globalEtalePoint x) F.obj s

/-- The specified restriction by the inverse-image unit has the expected germ.
The comparison is the canonical inverse of the named unit-germ map. -/
theorem restrictGlobalSection_germ {S T : Scheme.{u}} (f : T ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) (x : GeometricPoint T) :
    (@etaleInverseImageStalkIso.{u, u + 1} T S f inferInstance
      (fun P => globalSections_hasLeftKanExtension f P) F x).hom
      (globalSectionGerm x
        (((smallEtalePullback f).sheafPullback (Type (u + 1))
          S.smallEtaleTopology T.smallEtaleTopology).obj F)
        (restrictGlobalSection f F s)) =
      globalSectionGerm (etalePullbackGeometricPoint f x) F s := by
  have hpoint : x.toSmallEtalePoint.fiber.map (globalEtalePullbackIso f).inv
      (globalEtalePoint x) =
      etalePullbackPointLift f x (globalEtale S)
        (globalEtalePoint (etalePullbackGeometricPoint f x)) := by
    apply Over.OverMorphism.ext
    change x.hom ≫ inv (pullback.snd (𝟙 S) f) =
      pullback.lift (x.hom ≫ f) x.hom _
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback_inv_snd_fst_of_left_isIso,
        IsIso.inv_hom_id, IsIso.inv_id, Category.comp_id, pullback.lift_fst, pullback.lift_snd]
  unfold globalSectionGerm restrictGlobalSection
  erw [x.toSmallEtalePoint.toPresheafFiber_w_apply
    (globalEtalePullbackIso f).inv (globalEtalePoint x), hpoint]
  exact congrArg (fun k => k s)
    (@etaleInverseImageStalkIso_unit_germ.{u, u + 1} T S f inferInstance
      (fun P => globalSections_hasLeftKanExtension f P) F x (globalEtale S)
      (globalEtalePoint (etalePullbackGeometricPoint f x)))

/-- The germ of the specified restricted section is the inverse transport of
its original germ. This is the inverse form of `restrictGlobalSection_germ`. -/
theorem globalSectionGerm_restrict {S T : Scheme.{u}} (f : T ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) (x : GeometricPoint T) :
    globalSectionGerm x
      (((smallEtalePullback f).sheafPullback (Type (u + 1))
        S.smallEtaleTopology T.smallEtaleTopology).obj F)
      (restrictGlobalSection f F s) =
      (@etaleInverseImageStalkIso.{u, u + 1} T S f inferInstance
        (fun P => globalSections_hasLeftKanExtension f P) F x).inv
        (globalSectionGerm (etalePullbackGeometricPoint f x) F s) := by
  rw [← restrictGlobalSection_germ f F s x]
  exact ((@etaleInverseImageStalkIso.{u, u + 1} T S f inferInstance
    (fun P => globalSections_hasLeftKanExtension f P) F x).hom_inv_id_apply _).symm

/-- Germs commute with the actual component map of a sheaf morphism. -/
theorem globalSectionGerm_map {S : Scheme.{u}}
    {F G : Sheaf S.smallEtaleTopology (Type (u + 1))} (α : F ⟶ G)
    (s : F.obj.obj (op (globalEtale S))) (x : GeometricPoint S) :
    globalSectionGerm x G (α.hom.app (op (globalEtale S)) s) =
      x.toSmallEtalePoint.presheafFiber.map α.hom (globalSectionGerm x F s) := by
  exact (x.toSmallEtalePoint.toPresheafFiber_naturality_apply
    α.hom (globalEtale S) (globalEtalePoint x) s).symm

/-- The explicit equality open is precisely the locus of equal geometric germs. -/
theorem mem_globalSectionsEqualityOpen_iff_germ_eq {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) (x : GeometricPoint S) :
    x.image ∈ globalSectionsEqualityOpen F s t ↔
      globalSectionGerm x F s = globalSectionGerm x F t := by
  letI : LocallySmall.{u} S.Etale := locallySmall_self _
  constructor
  · intro hx
    obtain ⟨U, heq, y, hy⟩ := (mem_globalSectionsEqualityOpen F s t x.image).mp hx
    letI : Field x.K := x.field
    letI : IsAlgClosed x.K := x.isAlgClosed
    letI : AlgebraicGeometry.Etale U.hom := U.prop
    obtain ⟨a, ha, _⟩ := exists_fac_of_etale_of_isSepClosed U.hom x.hom y hy
    let b : x.toSmallEtalePoint.fiber.obj U := Over.homMk a ha
    have hb : x.toSmallEtalePoint.fiber.map (globalEtaleFrom U) b =
        globalEtalePoint x := by
      apply Over.OverMorphism.ext
      exact ha
    have h := congrArg (x.toSmallEtalePoint.toPresheafFiber U b F.obj) heq
    simpa only [globalSectionGerm, x.toSmallEtalePoint.toPresheafFiber_w_apply, hb] using h
  · intro h
    unfold globalSectionGerm at h
    obtain ⟨U, i, a, _, heq⟩ :=
      (x.toSmallEtalePoint.toPresheafFiber_eq_iff' (P := F.obj) (globalEtale S)
        (globalEtalePoint x) s t).mp h
    have hi : i = globalEtaleFrom U := by
      apply MorphismProperty.Over.Hom.ext
      change i.left = U.hom
      simpa using MorphismProperty.Over.w i
    refine (mem_globalSectionsEqualityOpen F s t x.image).mpr ⟨U, hi ▸ heq, a.left (default : Spec (.of x.K)), ?_⟩
    exact congrArg (fun k : Spec (.of x.K) ⟶ S => k default) a.w

/-- Geometric points test predicates on every underlying scheme point, using
an algebraic closure of its residue field. -/
theorem forall_geometricPoint_image_iff (S : Scheme.{u}) (P : S → Prop) :
    (∀ x : GeometricPoint S, P x.image) ↔ ∀ y : S, P y := by
  constructor
  · intro h y
    let Ω := AlgebraicClosure (S.residueField y)
    let f := (Scheme.SpecToEquivOfField Ω S).symm
      ⟨y, CommRingCat.ofHom (algebraMap (S.residueField y) Ω)⟩
    have hf : f default = y := by simp [f]
    exact hf ▸ h (GeometricPoint.of Ω f)
  · intro h x
    exact h x.image

/-- Equality of global sections can be tested on their geometric germs. -/
theorem globalSections_eq_iff_germs {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) :
    s = t ↔ ∀ x : GeometricPoint S, globalSectionGerm x F s = globalSectionGerm x F t := by
  refine ⟨fun h _ => congrArg _ h, fun h => ?_⟩
  have hmem : ∀ y : S, y ∈ globalSectionsEqualityOpen F s t :=
    (forall_geometricPoint_image_iff S _).mp
      (fun x => (mem_globalSectionsEqualityOpen_iff_germ_eq F s t x).mpr (h x))
  have heq := (globalSectionsEqualityOpen_image_iff F s t (globalEtale S)).mp
    (fun _ _ => hmem _)
  have hid : globalEtaleFrom (globalEtale S) = 𝟙 (globalEtale S) := by
    apply MorphismProperty.Over.Hom.ext
    rfl
  simpa [hid] using heq

/-- A morphism factors through an open exactly when its image lies in that open. -/
theorem factors_open_iff {S T : Scheme.{u}} (f : T ⟶ S) (W : S.Opens) :
    (∃ g : T ⟶ W, g ≫ W.ι = f) ↔ ∀ x : T, f x ∈ W := by
  constructor
  · rintro ⟨g, rfl⟩ x
    exact (g x).property
  · intro h
    exact ⟨IsOpenImmersion.lift W.ι f (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨f x, h x⟩, rfl⟩), IsOpenImmersion.lift_fac _ _ _⟩

/-- An arbitrary scheme morphism factors through the explicit equality open
exactly when the two sections have equal pullbacks under the specified
`restrictGlobalSection` map. -/
theorem globalSectionsEqualityOpen_factor_iff {S T : Scheme.{u}}
    (f : T ⟶ S) (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) :
    let W := globalSectionsEqualityOpen F s t
    (∃ g : T ⟶ W, g ≫ W.ι = f) ↔
      restrictGlobalSection f F s = restrictGlobalSection f F t := by
  dsimp only
  rw [factors_open_iff, ← forall_geometricPoint_image_iff,
    globalSections_eq_iff_germs]
  apply forall_congr'
  intro x
  have hmem := mem_globalSectionsEqualityOpen_iff_germ_eq F s t
    (etalePullbackGeometricPoint f x)
  change f x.image ∈ globalSectionsEqualityOpen F s t ↔ _ at hmem
  rw [hmem, ← restrictGlobalSection_germ f F s x, ← restrictGlobalSection_germ f F t x]
  exact (@etaleInverseImageStalkIso.{u, u + 1} T S f inferInstance
      (fun P => globalSections_hasLeftKanExtension f P) F x).toEquiv.injective.eq_iff

/-- Two global sections of a set-valued sheaf on the small étale site agree after
pullback along exactly the morphisms factoring through a unique open subscheme. -/
theorem existsUnique_open_of_eq_sections {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) :
    ∃! W : S.Opens,
      ∀ {T : Scheme.{u}} (f : T ⟶ S),
        (∃ g : T ⟶ W, g ≫ W.ι = f) ↔
          restrictGlobalSection f F s = restrictGlobalSection f F t := by
  refine ⟨globalSectionsEqualityOpen F s t, fun f =>
    globalSectionsEqualityOpen_factor_iff f F s t, ?_⟩
  intro W hW
  apply le_antisymm
  · have h := (globalSectionsEqualityOpen_factor_iff W.ι F s t).mpr
      ((hW W.ι).mp ⟨𝟙 _, Category.id_comp _⟩)
    intro x hx
    exact (factors_open_iff W.ι _).mp h ⟨x, hx⟩
  · have h := (hW (globalSectionsEqualityOpen F s t).ι).mpr
      ((globalSectionsEqualityOpen_factor_iff (globalSectionsEqualityOpen F s t).ι F s t).mp
        ⟨𝟙 _, Category.id_comp _⟩)
    intro x hx
    exact (factors_open_iff _ W).mp h ⟨x, hx⟩

/-- The explicit equality open commutes with arbitrary base change, using the
actual inverse-image sheaf and the specified pullbacks of both sections. -/
theorem globalSectionsEqualityOpen_baseChange {S T : Scheme.{u}}
    (f : T ⟶ S) (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : F.obj.obj (op (globalEtale S))) :
    let Ff := ((smallEtalePullback f).sheafPullback (Type (u + 1))
      S.smallEtaleTopology T.smallEtaleTopology).obj F
    globalSectionsEqualityOpen Ff
        (restrictGlobalSection f F s) (restrictGlobalSection f F t) =
      (TopologicalSpace.Opens.map f.base).obj (globalSectionsEqualityOpen F s t) := by
  dsimp only
  ext y
  apply (forall_geometricPoint_image_iff T (fun y =>
    y ∈ globalSectionsEqualityOpen
        (((smallEtalePullback f).sheafPullback (Type (u + 1))
          S.smallEtaleTopology T.smallEtaleTopology).obj F)
        (restrictGlobalSection f F s) (restrictGlobalSection f F t) ↔
      y ∈ (TopologicalSpace.Opens.map f.base).obj (globalSectionsEqualityOpen F s t))).mp ?_ y
  intro x
  change x.image ∈ globalSectionsEqualityOpen _ _ _ ↔
    f x.image ∈ globalSectionsEqualityOpen F s t
  rw [mem_globalSectionsEqualityOpen_iff_germ_eq]
  have hmem := mem_globalSectionsEqualityOpen_iff_germ_eq F s t
    (etalePullbackGeometricPoint f x)
  change f x.image ∈ globalSectionsEqualityOpen F s t ↔ _ at hmem
  rw [hmem, ← restrictGlobalSection_germ f F s x, ← restrictGlobalSection_germ f F t x]
  exact (@etaleInverseImageStalkIso.{u, u + 1} T S f inferInstance
    (fun P => globalSections_hasLeftKanExtension f P) F x).toEquiv.injective.eq_iff.symm

/-- A coefficient gives the specified constant global section by sheafification. -/
def constantGlobalSection (S : Scheme.{u}) (A : Type (u + 1)) (a : A) :
    ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A).obj.obj
      (op (globalEtale S)) :=
  (toSheafify S.smallEtaleTopology ((Functor.const S.Etaleᵒᵖ).obj A)).app
    (op (globalEtale S)) a

/-- At every geometric point, the germs of the specified constant sections
identify the coefficient set with the stalk of the actual constant sheaf. -/
theorem constantGlobalSection_germ_bijective {S : Scheme.{u}}
    (A : Type (u + 1)) (x : GeometricPoint S) :
    Function.Bijective (fun a : A => globalSectionGerm x
      ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A)
      (constantGlobalSection S A a)) := by
  letI : LocallySmall.{u} S.Etale := locallySmall_self _
  let P : S.Etaleᵒᵖ ⥤ Type (u + 1) := (Functor.const S.Etaleᵒᵖ).obj A
  let η := toSheafify S.smallEtaleTopology P
  let p := x.toSmallEtalePoint
  have hraw : Function.Bijective
      (p.toPresheafFiber (globalEtale S) (globalEtalePoint x) P) := by
    constructor
    · intro a b hab
      obtain ⟨U, i, c, _, h⟩ :=
        (p.toPresheafFiber_eq_iff' (P := P) (globalEtale S) (globalEtalePoint x) a b).mp hab
      exact h
    · intro z
      obtain ⟨U, b, a, ha⟩ := p.toPresheafFiber_jointly_surjective (P := P) z
      have hb : p.fiber.map (globalEtaleFrom U) b = globalEtalePoint x := by
        apply Over.OverMorphism.ext
        exact b.w
      refine ⟨a, ?_⟩
      rw [← ha]
      have hw := p.toPresheafFiber_w (globalEtaleFrom U) b P
      change 𝟙 A ≫ p.toPresheafFiber U b P =
        p.toPresheafFiber (globalEtale S) (p.fiber.map (globalEtaleFrom U) b) P at hw
      rw [Category.id_comp, hb] at hw
      exact congrArg (fun k : A ⟶ p.presheafFiber.obj P => k a) hw.symm
  have hη : Function.Bijective (p.presheafFiber.map η) :=
    (isIso_iff_bijective _).mp inferInstance
  have hcomp := hη.comp hraw
  change Function.Bijective (fun a : A =>
    p.toPresheafFiber (globalEtale S) (globalEtalePoint x) (sheafify S.smallEtaleTopology P)
      (η.app (op (globalEtale S)) a))
  simp_rw [← p.toPresheafFiber_naturality_apply η (globalEtale S) (globalEtalePoint x)]
  exact hcomp

/-- Equality of sections of the actual constant étale sheaf is a clopen locus.
The proof uses its sheafification germs, with no locally constant input data. -/
theorem globalSectionsEqualityOpen_constant_isClopen {S : Scheme.{u}}
    (A : Type (u + 1))
    (s t : ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A).obj.obj
      (op (globalEtale S))) :
    IsClopen (globalSectionsEqualityOpen
      ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A) s t : Set S) := by
  let F := (constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A
  let V : S.Opens := ⨆ (a : A) (b : A) (_ : a ≠ b),
    globalSectionsEqualityOpen F s (constantGlobalSection S A a) ⊓
      globalSectionsEqualityOpen F t (constantGlobalSection S A b)
  have hV : (globalSectionsEqualityOpen F s t : Set S)ᶜ = (V : Set S) := by
    apply Set.ext
    refine (forall_geometricPoint_image_iff S _).mp ?_
    intro x
    change (x.image ∉ globalSectionsEqualityOpen F s t) ↔ x.image ∈ V
    simp only [V, TopologicalSpace.Opens.mem_iSup, TopologicalSpace.Opens.mem_inf]
    simp only [mem_globalSectionsEqualityOpen_iff_germ_eq]
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (constantGlobalSection_germ_bijective A x).2
        (globalSectionGerm x F s)
      obtain ⟨b, hb⟩ := (constantGlobalSection_germ_bijective A x).2
        (globalSectionGerm x F t)
      refine ⟨a, b, ?_, ha.symm, hb.symm⟩
      intro hab
      exact h (ha.symm.trans (hab ▸ hb))
    · rintro ⟨a, b, hab, hs, ht⟩ heq
      exact hab ((constantGlobalSection_germ_bijective A x).1
        (hs.symm.trans (heq.trans ht)))
  refine ⟨?_, (globalSectionsEqualityOpen F s t).isOpen⟩
  exact isOpen_compl_iff.mp (hV.symm ▸ V.isOpen)

/-- On a connected scheme, a section of the actual constant sheaf is determined
by its germ at one geometric point. -/
theorem constantGlobalSections_eq_of_germ_eq {S : Scheme.{u}} [PreconnectedSpace S]
    (A : Type (u + 1))
    (s t : ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A).obj.obj
      (op (globalEtale S)))
    (x : GeometricPoint S) (h : globalSectionGerm x _ s = globalSectionGerm x _ t) :
    s = t := by
  let F := (constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A
  have hu := (globalSectionsEqualityOpen_constant_isClopen A s t).eq_univ
    ⟨x.image, (mem_globalSectionsEqualityOpen_iff_germ_eq F s t x).mpr h⟩
  apply (globalSections_eq_iff_germs F s t).mpr
  intro y
  apply (mem_globalSectionsEqualityOpen_iff_germ_eq F s t y).mp
  change y.image ∈ (globalSectionsEqualityOpen F s t : Set S)
  rw [hu]
  trivial

/-- Every section of a constant étale sheaf on a connected scheme has exactly
one coefficient value. Nonemptiness is needed for uniqueness of that value. -/
theorem constantGlobalSections_existsUnique_value {S : Scheme.{u}} [ConnectedSpace S]
    (A : Type (u + 1))
    (s : ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A).obj.obj
      (op (globalEtale S))) :
    ∃! a : A, s = constantGlobalSection S A a := by
  obtain ⟨y⟩ := (inferInstance : Nonempty S)
  let Ω := AlgebraicClosure (S.residueField y)
  let x : GeometricPoint S := GeometricPoint.of Ω
    ((Scheme.SpecToEquivOfField Ω S).symm
      ⟨y, CommRingCat.ofHom (algebraMap (S.residueField y) Ω)⟩)
  obtain ⟨a, ha⟩ := (constantGlobalSection_germ_bijective A x).2
    (globalSectionGerm x _ s)
  refine ⟨a, constantGlobalSections_eq_of_germ_eq A _ _ x ha.symm, ?_⟩
  intro b hb
  apply (constantGlobalSection_germ_bijective A x).1
  exact (congrArg (globalSectionGerm x _) hb).symm.trans ha.symm

/-- The equality locus is unchanged by the specified isomorphism of sheaves. -/
theorem globalSectionsEqualityOpen_map_iso {S : Scheme.{u}}
    {F G : Sheaf S.smallEtaleTopology (Type (u + 1))} (e : F ≅ G)
    (s t : F.obj.obj (op (globalEtale S))) :
    globalSectionsEqualityOpen G
      (e.hom.hom.app (op (globalEtale S)) s)
      (e.hom.hom.app (op (globalEtale S)) t) = globalSectionsEqualityOpen F s t := by
  apply TopologicalSpace.Opens.ext
  ext x
  erw [mem_globalSectionsEqualityOpen, mem_globalSectionsEqualityOpen]
  apply exists_congr
  intro U
  apply and_congr_left
  intro _
  erw [← e.hom.hom.naturality_apply, ← e.hom.hom.naturality_apply]
  exact (asIso (e.hom.hom.app (op U))).toEquiv.injective.eq_iff

attribute [local instance] globalSections_hasLeftKanExtension

/-- The canonical comparison between inverse image of a constant set sheaf and
that same constant sheaf, obtained from the two constant-section adjunctions. -/
def constantEtalePullbackIso {S T : Scheme.{u}} (f : T ⟶ S) (A : Type (u + 1)) :
    ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj
      ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A)) ≅
    (constantSheaf T.smallEtaleTopology (Type (u + 1))).obj A :=
  let terminal := MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) S
  let imageTerminal := IsTerminal.ofIso
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) T)
    (globalEtalePullbackIso f).symm
  let sourceAdj := (constantSheafAdj S.smallEtaleTopology (Type (u + 1)) terminal).comp
    ((smallEtalePullback f).sheafAdjunctionContinuous (Type (u + 1))
      S.smallEtaleTopology T.smallEtaleTopology)
  let targetAdj := constantSheafAdj T.smallEtaleTopology (Type (u + 1)) imageTerminal
  (sourceAdj.leftAdjointUniq targetAdj).app A

/-- The canonical coefficient-to-stalk.{u, u + 1} isomorphism of the actual constant sheaf. -/
def constantGlobalSectionStalkIso {S : Scheme.{u}} (A : Type (u + 1))
    (x : GeometricPoint S) :
    A ≅ stalk.{u, u + 1} x ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A).obj := by
  let e : A ⟶ stalk.{u, u + 1} x
      ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A).obj :=
    ↾fun a => globalSectionGerm x _ (constantGlobalSection S A a)
  letI : IsIso e := (isIso_iff_bijective e).mpr
    (constantGlobalSection_germ_bijective A x)
  exact asIso e

/-- Evaluation of a genuine constant-sheaf section at a geometric point. -/
def constantGlobalSectionValue {S : Scheme.{u}} (A : Type (u + 1))
    (s : ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A).obj.obj
      (op (globalEtale S))) (x : GeometricPoint S) : A :=
  (constantGlobalSectionStalkIso A x).inv (globalSectionGerm x _ s)

/-- Evaluating a specified constant section returns its original coefficient. -/
@[simp]
theorem constantGlobalSectionValue_constant {S : Scheme.{u}} (A : Type (u + 1))
    (a : A) (x : GeometricPoint S) :
    constantGlobalSectionValue A (constantGlobalSection S A a) x = a :=
  (constantGlobalSectionStalkIso A x).hom_inv_id_apply a

/-- The specified evaluation recovers the germ, independently of connectedness. -/
theorem constantGlobalSectionValue_germ {S : Scheme.{u}} (A : Type (u + 1))
    (s : ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A).obj.obj
      (op (globalEtale S))) (x : GeometricPoint S) :
    globalSectionGerm x _ (constantGlobalSection S A (constantGlobalSectionValue A s x)) =
      globalSectionGerm x _ s :=
  (constantGlobalSectionStalkIso A x).inv_hom_id_apply _

/-- On a connected scheme, the value at a geometric point recovers the entire section. -/
theorem constantGlobalSectionValue_spec {S : Scheme.{u}} [PreconnectedSpace S]
    (A : Type (u + 1))
    (s : ((constantSheaf S.smallEtaleTopology (Type (u + 1))).obj A).obj.obj
      (op (globalEtale S))) (x : GeometricPoint S) :
    s = constantGlobalSection S A (constantGlobalSectionValue A s x) :=
  constantGlobalSections_eq_of_germ_eq A _ _ x (constantGlobalSectionValue_germ A s x).symm


/-- Successive restrictions agree with restriction along the composite under
the canonical inverse-image comparison obtained by mating base change. -/
theorem restrictGlobalSection_comp {S T U : Scheme.{u}}
    (f : T ⟶ S) (g : U ⟶ T)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) :
    letI : ∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
        (smallEtalePullback f).op.HasLeftKanExtension P :=
      fun P => globalSections_hasLeftKanExtension f P
    letI : ∀ P : T.Etaleᵒᵖ ⥤ Type (u + 1),
        (smallEtalePullback g).op.HasLeftKanExtension P :=
      fun P => globalSections_hasLeftKanExtension g P
    letI : ∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
        (smallEtalePullback (g ≫ f)).op.HasLeftKanExtension P :=
      fun P => globalSections_hasLeftKanExtension (g ≫ f) P
    let Ff := ((smallEtalePullback f).sheafPullback (Type (u + 1))
      S.smallEtaleTopology T.smallEtaleTopology).obj F
    (((etaleInverseImageCompIsoOfCoefficients.{u, u + 1} f g).hom.app F).hom.app
        (op (globalEtale U)))
        (restrictGlobalSection g Ff (restrictGlobalSection f F s)) =
      restrictGlobalSection (g ≫ f) F s := by
  letI : ∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
      (smallEtalePullback f).op.HasLeftKanExtension P :=
    fun P => globalSections_hasLeftKanExtension f P
  letI : ∀ P : T.Etaleᵒᵖ ⥤ Type (u + 1),
      (smallEtalePullback g).op.HasLeftKanExtension P :=
    fun P => globalSections_hasLeftKanExtension g P
  letI : ∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
      (smallEtalePullback (g ≫ f)).op.HasLeftKanExtension P :=
    fun P => globalSections_hasLeftKanExtension (g ≫ f) P
  dsimp only
  let Ff := ((smallEtalePullback f).sheafPullback (Type (u + 1))
    S.smallEtaleTopology T.smallEtaleTopology).obj F
  let H := ((smallEtalePullback g).sheafPullback (Type (u + 1))
    T.smallEtaleTopology U.smallEtaleTopology).obj Ff
  let K := ((smallEtalePullback (g ≫ f)).sheafPullback (Type (u + 1))
    S.smallEtaleTopology U.smallEtaleTopology).obj F
  let a := (globalEtalePullbackIso f).inv
  let b := (globalEtalePullbackIso g).inv
  let c := (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).inv.app
    (globalEtale S)
  let e := (etaleInverseImageCompIsoOfCoefficients.{u, u + 1} f g).hom.app F
  have hn :
      etaleSectionsPullbackOn.{u, u + 1} g Ff (globalEtale T)
          (Ff.obj.map a.op (etaleSectionsPullbackOn.{u, u + 1} f F (globalEtale S) s)) =
        H.obj.map ((smallEtalePullback g).map a).op
          (etaleSectionsPullbackOn.{u, u + 1} g Ff
            ((smallEtalePullback f).obj (globalEtale S))
            (etaleSectionsPullbackOn.{u, u + 1} f F (globalEtale S) s)) :=
    congrArg (fun k => k (etaleSectionsPullbackOn.{u, u + 1} f F (globalEtale S) s))
      (etaleSectionsPullbackOn_restrict.{u, u + 1} g Ff a)
  have he (V W : U.Etale) (i : V ⟶ W) (t : H.obj.obj (op W)) :
      e.hom.app (op V) (H.obj.map i.op t) = K.obj.map i.op (e.hom.app (op W) t) :=
    congrArg (fun k => k t) (e.hom.naturality i.op)
  have hu :
      e.hom.app (op ((smallEtalePullback g).obj ((smallEtalePullback f).obj (globalEtale S))))
          (etaleSectionsPullbackOn.{u, u + 1} g Ff
            ((smallEtalePullback f).obj (globalEtale S))
            (etaleSectionsPullbackOn.{u, u + 1} f F (globalEtale S) s)) =
        K.obj.map c.op (etaleSectionsPullbackOn.{u, u + 1} (g ≫ f) F (globalEtale S) s) :=
    congrArg (fun k => k s)
      (etaleInverseImageCompIsoOfCoefficients_unit.{u, u + 1} f g F (globalEtale S))
  have hmap : b ≫ (smallEtalePullback g).map a ≫ c =
      (globalEtalePullbackIso (g ≫ f)).inv := by
    apply (cancel_mono (globalEtalePullbackIso (g ≫ f)).hom).mp
    apply MorphismProperty.Over.Hom.ext
    change _ ≫ pullback.snd (𝟙 S) (g ≫ f) = _
    exact (MorphismProperty.Over.w (b ≫ (smallEtalePullback g).map a ≫ c)).trans
      (MorphismProperty.Over.w (globalEtalePullbackIso (g ≫ f)).inv).symm
  change e.hom.app (op (globalEtale U))
      (H.obj.map b.op (etaleSectionsPullbackOn.{u, u + 1} g Ff (globalEtale T)
        (Ff.obj.map a.op (etaleSectionsPullbackOn.{u, u + 1} f F (globalEtale S) s)))) =
    K.obj.map (globalEtalePullbackIso (g ≫ f)).inv.op
      (etaleSectionsPullbackOn.{u, u + 1} (g ≫ f) F (globalEtale S) s)
  rw [hn, he _ _ b, he _ _ ((smallEtalePullback g).map a), hu]
  have h := congrArg (fun i => K.obj.map i.op
    (etaleSectionsPullbackOn.{u, u + 1} (g ≫ f) F (globalEtale S) s)) hmap
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at h
  exact h

/-- Composition of global restrictions, expressed in the public inverse-image types. -/
theorem restrictGlobalSection_comp_apply {S T U : Scheme.{u}}
    (f : T ⟶ S) (g : U ⟶ T)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) :
    ((etaleInverseImageCompIsoOfCoefficients.{u, u + 1} f g).app F).hom.hom.app _
      (restrictGlobalSection g ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F)
        (restrictGlobalSection f F s)) = restrictGlobalSection (g ≫ f) F s := by
  exact restrictGlobalSection_comp f g F s

/-- Sections over the specified geometric point identify with the original stalk:
identity germ, inverse-image stalk comparison, then identity-point transport. -/
def geometricPointInverseImageSectionsStalkIso {S : Scheme.{u}}
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :
    (((Sheaf.smallEtaleInverseImage x.hom (Type (u + 1))).obj F).obj.obj
      (op (globalEtale (Spec (.of x.K))))) ≅ stalk.{u, u + 1} x F.obj := by
  letI : IsAlgClosed x.K := x.isAlgClosed
  let H := (Sheaf.smallEtaleInverseImage x.hom (Type (u + 1))).obj F
  letI := identityStalkGermLarge_app_isIso.{u, u + 1} x.K H
  refine asIso ((identityStalkGermLarge.{u, u + 1} x.K).app H) ≪≫
    etaleInverseImageStalkIso.{u, u + 1} x.hom F (idGeometricPoint x) ≪≫ eqToIso ?_
  change stalk.{u, u + 1} (etalePullbackGeometricPoint x.hom (idGeometricPoint x)) F.obj =
    stalk.{u, u + 1} x F.obj
  congr 1

/-- The actual iterated inverse image on the geometric fibre. -/
abbrev geometricFiberInverseImageSheaf {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :=
  (Sheaf.smallEtaleInverseImage (pullback.fst f x.hom) (Type (u + 1))).obj
    ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F)

/-- The fibre comparison uses composition, the pullback square, the inverse of
 the specified constant-sheaf counit, sections-to-stalk, and constant pullback. -/
def geometricFiberInverseImageConstantIso {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :
    geometricFiberInverseImageSheaf f x F ≅
      (constantSheaf (pullback f x.hom).smallEtaleTopology (Type (u + 1))).obj
        (stalk.{u, u + 1} x F.obj) := by
  letI : IsAlgClosed x.K := x.isAlgClosed
  let p := pullback.fst f x.hom
  let q := pullback.snd f x.hom
  let L := Sheaf.smallEtaleInverseImage q (Type (u + 1))
  let H := (Sheaf.smallEtaleInverseImage x.hom (Type (u + 1))).obj F
  let ε := (etaleConstantSheafAdjWithCoefficients (Spec (.of x.K))
    (Type (u + 1))).counit.app H
  letI : IsIso ε := etaleConstantSheafWithCoefficients_counit_isIso.{u, u + 1} x.K H
  exact (etaleInverseImageCompIsoOfCoefficients.{u, u + 1} f p).app F ≪≫
    (eqToIso (congrArg (fun k =>
      (Sheaf.smallEtaleInverseImage k (Type (u + 1))).obj F)
      (pullback.condition (f := f) (g := x.hom)))) ≪≫
    ((etaleInverseImageCompIsoOfCoefficients.{u, u + 1} x.hom q).app F).symm ≪≫
    L.mapIso (asIso ε).symm ≪≫
    L.mapIso ((constantSheaf (Spec (.of x.K)).smallEtaleTopology (Type (u + 1))).mapIso
      (geometricPointInverseImageSectionsStalkIso x F)) ≪≫
    constantEtalePullbackIso q (stalk.{u, u + 1} x F.obj)

/-- Restrict a genuine inverse-image section to the fibre, then apply the
specified comparison to the constant sheaf. -/
def geometricFiberConstantSection {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    ((constantSheaf (pullback f x.hom).smallEtaleTopology (Type (u + 1))).obj
      (stalk.{u, u + 1} x F.obj)).obj.obj (op (globalEtale (pullback f x.hom))) :=
  (geometricFiberInverseImageConstantIso f x F).hom.hom.app _
    (restrictGlobalSection (pullback.fst f x.hom) _ s)

/-- The value of a restricted section at a geometric point of the fibre. -/
def geometricFiberSectionValue {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) (z : GeometricPoint (pullback f x.hom)) :
    stalk.{u, u + 1} x F.obj :=
  constantGlobalSectionValue _ (geometricFiberConstantSection f x F s) z

/-- Evaluation recovers the germ of the actual restricted section under the
specified sheaf comparison and the coefficient-to-stalk isomorphism. -/
theorem geometricFiberSectionValue_germ {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) (z : GeometricPoint (pullback f x.hom)) :
    (constantGlobalSectionStalkIso (stalk.{u, u + 1} x F.obj) z).hom
      (geometricFiberSectionValue f x F s z) =
    z.toSmallEtalePoint.presheafFiber.map (geometricFiberInverseImageConstantIso f x F).hom.hom
      (globalSectionGerm z _ (restrictGlobalSection (pullback.fst f x.hom) _ s)) := by
  change (constantGlobalSectionStalkIso _ z).hom
    ((constantGlobalSectionStalkIso _ z).inv
      (globalSectionGerm z _ (geometricFiberConstantSection f x F s))) = _
  rw [Iso.inv_hom_id_apply]
  exact globalSectionGerm_map _ _ z

/-- Evaluation expressed using the original section's germ on X and the
inverse-image stalk comparison for the fibre projection. -/
theorem geometricFiberSectionValue_stalk {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) (z : GeometricPoint (pullback f x.hom)) :
    geometricFiberSectionValue f x F s z =
      (constantGlobalSectionStalkIso (stalk.{u, u + 1} x F.obj) z).inv
        (z.toSmallEtalePoint.presheafFiber.map (geometricFiberInverseImageConstantIso f x F).hom.hom
          ((etaleInverseImageStalkIso.{u, u + 1} (pullback.fst f x.hom)
            ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F) z).inv
            (globalSectionGerm (etalePullbackGeometricPoint (pullback.fst f x.hom) z) _ s))) := by
  unfold geometricFiberSectionValue constantGlobalSectionValue
  congr 1
  change globalSectionGerm z _
    ((geometricFiberInverseImageConstantIso f x F).hom.hom.app _
      (restrictGlobalSection (pullback.fst f x.hom) _ s)) = _
  rw [globalSectionGerm_map, globalSectionGerm_restrict]

/-- Restriction by the specified inverse-image unit commutes with sheaf morphisms. -/
theorem restrictGlobalSection_map {S T : Scheme.{u}} (f : T ⟶ S)
    {F G : Sheaf S.smallEtaleTopology (Type (u + 1))} (α : F ⟶ G)
    (s : F.obj.obj (op (globalEtale S))) :
    ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).map α).hom.app _
        (restrictGlobalSection f F s) =
      restrictGlobalSection f G (α.hom.app _ s) := by
  unfold restrictGlobalSection
  erw [NatTrans.naturality_apply]
  exact congrArg (fun k =>
    (((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj G).obj.map
      (op (globalEtalePullbackIso f).inv)) (k s))
    (congrArg (fun k => k.hom.app (op (globalEtale S)))
      ((smallEtalePullback_sheafAdjunction f (Type (u + 1))).unit.naturality α)).symm

/-- A coefficient map carries specified constant sections to the corresponding constant sections. -/
theorem constantGlobalSection_map (S : Scheme.{u}) {A B : Type (u + 1)}
    (k : A ⟶ B) (a : A) :
    ((constantSheaf S.smallEtaleTopology (Type (u + 1))).map k).hom.app _
      (constantGlobalSection S A a) = constantGlobalSection S B (k a) := by
  exact (congrArg (fun η => η.app (op (globalEtale S)) a)
    (toSheafify_naturality S.smallEtaleTopology ((Functor.const S.Etaleᵒᵖ).map k))).symm

/-- The specified constant pullback comparison preserves constant sections, by unit
compatibility of `leftAdjointUniq`. -/
theorem constantEtalePullbackIso_constant {S T : Scheme.{u}} (f : T ⟶ S)
    (A : Type (u + 1)) (a : A) :
    (constantEtalePullbackIso f A).hom.hom.app _
      (restrictGlobalSection f _ (constantGlobalSection S A a)) =
      constantGlobalSection T A a := by
  let terminal := MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) S
  let imageTerminal := IsTerminal.ofIso
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) T)
    (globalEtalePullbackIso f).symm
  let sourceAdj := (constantSheafAdj S.smallEtaleTopology (Type (u + 1)) terminal).comp
    ((smallEtalePullback f).sheafAdjunctionContinuous (Type (u + 1))
      S.smallEtaleTopology T.smallEtaleTopology)
  let targetAdj := constantSheafAdj T.smallEtaleTopology (Type (u + 1)) imageTerminal
  have h := congrArg (fun k => k a)
    (sourceAdj.unit_leftAdjointUniq_hom_app targetAdj A)
  change ((constantEtalePullbackIso f A).hom.hom.app _)
    ((((smallEtalePullback f).sheafAdjunctionContinuous (Type (u + 1))
      S.smallEtaleTopology T.smallEtaleTopology).unit.app _).hom.app _
      (constantGlobalSection S A a)) =
    (toSheafify T.smallEtaleTopology ((Functor.const T.Etaleᵒᵖ).obj A)).app
      (op ((smallEtalePullback f).obj (globalEtale S))) a at h
  unfold restrictGlobalSection
  erw [NatTrans.naturality_apply, h]
  exact ((toSheafify T.smallEtaleTopology ((Functor.const T.Etaleᵒᵖ).obj A)).naturality_apply
    (op (globalEtalePullbackIso f).inv) a).symm

/-- The specified sections-to-stalk comparison sends a restricted section to its
original geometric germ. -/
theorem geometricPointInverseImageSectionsStalkIso_restrict {S : Scheme.{u}}
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) :
    (geometricPointInverseImageSectionsStalkIso x F).hom (restrictGlobalSection x.hom F s) =
      globalSectionGerm x F s := by
  unfold geometricPointInverseImageSectionsStalkIso
  dsimp only [Iso.trans_hom, asIso_hom, ConcreteCategory.comp_apply]
  have hx : etalePullbackGeometricPoint x.hom (idGeometricPoint x) = x :=
    imagePoint_idGeometricPoint x
  change (eqToIso (congrArg (fun y => stalk.{u, u + 1} y F.obj) hx)).hom
    ((etaleInverseImageStalkIso.{u, u + 1} x.hom F (idGeometricPoint x)).hom
      (globalSectionGerm (idGeometricPoint x) _ (restrictGlobalSection x.hom F s))) = _
  rw [restrictGlobalSection_germ]
  have transport (y z : GeometricPoint S) (h : y = z) :
      (eqToIso (congrArg (fun w => stalk.{u, u + 1} w F.obj) h)).hom
        (globalSectionGerm y F s) = globalSectionGerm z F s := by
    subst z
    rfl
  exact transport _ _ hx

/-- When the specified constant-sheaf counit is invertible, its inverse on global
sections is the constant section, by the right triangle identity. -/
theorem constantSheafCounit_inv_section (S : Scheme.{u})
    (H : Sheaf S.smallEtaleTopology (Type (u + 1)))
    [IsIso ((etaleConstantSheafAdjWithCoefficients S (Type (u + 1))).counit.app H)]
    (t : H.obj.obj (op (globalEtale S))) :
    (inv ((etaleConstantSheafAdjWithCoefficients S (Type (u + 1))).counit.app H)).hom.app _ t =
      constantGlobalSection S _ t := by
  let adj := etaleConstantSheafAdjWithCoefficients S (Type (u + 1))
  let ε := adj.counit.app H
  apply (asIso (ε.hom.app (op (globalEtale S)))).toEquiv.injective
  have h := congrArg (fun k => k t) (adj.right_triangle_components H)
  change ε.hom.app _ ((inv ε).hom.app _ t) = ε.hom.app _ (adj.unit.app _ t)
  exact ((((sheafSections S.smallEtaleTopology (Type (u + 1))).obj
    (op (globalEtale S))).mapIso (asIso ε)).inv_hom_id_apply t).trans h.symm

/-- Restriction is compatible with transport along an equality of scheme morphisms. -/
theorem restrictGlobalSection_eqToIso {S T : Scheme.{u}} (f g : T ⟶ S) (h : f = g)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) :
    (eqToIso (congrArg (fun k => (Sheaf.smallEtaleInverseImage k
      (Type (u + 1))).obj F) h)).hom.hom.app _ (restrictGlobalSection f F s) =
      restrictGlobalSection g F s := by
  subst g
  rfl

/-- The first three specified comparisons identify the iterated fibre inverse
image with inverse image from the geometric spectrum. -/
def geometricFiberPointPullbackIso {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :
    geometricFiberInverseImageSheaf f x F ≅
      (Sheaf.smallEtaleInverseImage (pullback.snd f x.hom) (Type (u + 1))).obj
        ((Sheaf.smallEtaleInverseImage x.hom (Type (u + 1))).obj F) :=
  (etaleInverseImageCompIsoOfCoefficients.{u, u + 1} f (pullback.fst f x.hom)).app F ≪≫
    eqToIso (congrArg (fun k => (Sheaf.smallEtaleInverseImage k (Type (u + 1))).obj F)
      (pullback.condition (f := f) (g := x.hom))) ≪≫
    ((etaleInverseImageCompIsoOfCoefficients.{u, u + 1} x.hom (pullback.snd f x.hom)).app F).symm

/-- Pull back the inverse of the specified counit and the sections-to-stalk
comparison, then use the specified constant pullback comparison. -/
def geometricPointConstantPullbackIso {S T : Scheme.{u}} (x : GeometricPoint S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (q : T ⟶ Spec (.of x.K)) :
    (Sheaf.smallEtaleInverseImage q (Type (u + 1))).obj
        ((Sheaf.smallEtaleInverseImage x.hom (Type (u + 1))).obj F) ≅
      (constantSheaf T.smallEtaleTopology (Type (u + 1))).obj (stalk.{u, u + 1} x F.obj) := by
  letI : IsAlgClosed x.K := x.isAlgClosed
  let L := Sheaf.smallEtaleInverseImage q (Type (u + 1))
  let H := (Sheaf.smallEtaleInverseImage x.hom (Type (u + 1))).obj F
  let ε := (etaleConstantSheafAdjWithCoefficients (Spec (.of x.K))
    (Type (u + 1))).counit.app H
  letI : IsIso ε := etaleConstantSheafWithCoefficients_counit_isIso.{u, u + 1} x.K H
  exact L.mapIso (asIso ε).symm ≪≫
    L.mapIso ((constantSheaf (Spec (.of x.K)).smallEtaleTopology (Type (u + 1))).mapIso
      (geometricPointInverseImageSectionsStalkIso x F)) ≪≫
    constantEtalePullbackIso q (stalk.{u, u + 1} x F.obj)

/-- The original specified fibre comparison factors through inverse image from
the geometric spectrum. This is an equality of the original morphisms. -/
theorem geometricFiberInverseImageConstantIso_hom_factor {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :
    (geometricFiberInverseImageConstantIso f x F).hom =
      (geometricFiberPointPullbackIso f x F).hom ≫
        (geometricPointConstantPullbackIso x F (pullback.snd f x.hom)).hom := by
  simp only [geometricFiberInverseImageConstantIso, geometricFiberPointPullbackIso,
    geometricPointConstantPullbackIso, Iso.trans_hom, Category.assoc]

/-- The first comparison satisfies the forward composition triangle. -/
theorem geometricFiberPointPullbackIso_hom_comp {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :
    (geometricFiberPointPullbackIso f x F).hom ≫
        ((etaleInverseImageCompIsoOfCoefficients.{u, u + 1} x.hom
          (pullback.snd f x.hom)).app F).hom =
      ((etaleInverseImageCompIsoOfCoefficients.{u, u + 1} f
        (pullback.fst f x.hom)).app F).hom ≫
      (eqToIso (congrArg (fun k => (Sheaf.smallEtaleInverseImage k (Type (u + 1))).obj F)
        (pullback.condition (f := f) (g := x.hom)))).hom := by
  simp only [geometricFiberPointPullbackIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The specified constant comparison on any scheme over the geometric spectrum
sends a restricted section to the constant section with its specified stalk value. -/
theorem geometricPointConstantPullbackIso_restrict {S T : Scheme.{u}} (x : GeometricPoint S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (q : T ⟶ Spec (.of x.K))
    (t : ((Sheaf.smallEtaleInverseImage x.hom (Type (u + 1))).obj F).obj.obj
      (op (globalEtale (Spec (.of x.K))))) :
    (geometricPointConstantPullbackIso x F q).hom.hom.app _ (restrictGlobalSection q _ t) =
      constantGlobalSection T _ ((geometricPointInverseImageSectionsStalkIso x F).hom t) := by
  letI : IsAlgClosed x.K := x.isAlgClosed
  let L := Sheaf.smallEtaleInverseImage q (Type (u + 1))
  let H := (Sheaf.smallEtaleInverseImage x.hom (Type (u + 1))).obj F
  let ε := (etaleConstantSheafAdjWithCoefficients (Spec (.of x.K))
    (Type (u + 1))).counit.app H
  letI : IsIso ε := etaleConstantSheafWithCoefficients_counit_isIso.{u, u + 1} x.K H
  change (constantEtalePullbackIso q _).hom.hom.app _
    ((L.map ((constantSheaf (Spec (.of x.K)).smallEtaleTopology (Type (u + 1))).map
      (geometricPointInverseImageSectionsStalkIso x F).hom)).hom.app _
      ((L.map (inv ε)).hom.app _ (restrictGlobalSection q H t))) = _
  erw [restrictGlobalSection_map q (inv ε) t]
  erw [constantSheafCounit_inv_section (Spec (.of x.K)) H t]
  erw [restrictGlobalSection_map q
    ((constantSheaf (Spec (.of x.K)).smallEtaleTopology (Type (u + 1))).map
      (geometricPointInverseImageSectionsStalkIso x F).hom) _]
  erw [constantGlobalSection_map (Spec (.of x.K))
    (geometricPointInverseImageSectionsStalkIso x F).hom t]
  exact constantEtalePullbackIso_constant q _ _

private theorem globalSections_comp_apply {S : Scheme.{u}}
    {A B C : Sheaf S.smallEtaleTopology (Type (u + 1))}
    (a : A ⟶ B) (b : B ⟶ C) (t : A.obj.obj (op (globalEtale S))) :
    (a ≫ b).hom.app (op (globalEtale S)) t =
      b.hom.app (op (globalEtale S)) (a.hom.app (op (globalEtale S)) t) := rfl

private theorem section_eq_of_iso_triangle {S : Scheme.{u}}
    {A B C D : Sheaf S.smallEtaleTopology (Type (u + 1))}
    (α : A ⟶ B) (β : A ⟶ C) (γ : C ⟶ D) (δ : B ≅ D)
    (h : α ≫ δ.hom = β ≫ γ) (U : S.Etale)
    (a : A.obj.obj (op U)) (b : B.obj.obj (op U))
    (c : C.obj.obj (op U)) (d : D.obj.obj (op U))
    (hβ : β.hom.app (op U) a = c) (hγ : γ.hom.app (op U) c = d)
    (hδ : δ.hom.hom.app (op U) b = d) : α.hom.app (op U) a = b := by
  let e := ((sheafSections S.smallEtaleTopology (Type (u + 1))).obj (op U)).mapIso δ
  apply e.toEquiv.injective
  change δ.hom.hom.app (op U) (α.hom.app (op U) a) = δ.hom.hom.app (op U) b
  have ht : δ.hom.hom.app (op U) (α.hom.app (op U) a) =
      γ.hom.app (op U) (β.hom.app (op U) a) :=
    congrArg (fun k : A ⟶ D => k.hom.app (op U) a) h
  exact ht.trans ((congrArg (fun t => γ.hom.app (op U) t) hβ).trans (hγ.trans hδ.symm))

set_option maxHeartbeats 2000000 in
/-- The fibre-to-point comparison preserves the restriction of a base section. -/
theorem geometricFiberPointPullbackIso_restrict {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) :
    (geometricFiberPointPullbackIso f x F).hom.hom.app _
      (restrictGlobalSection (pullback.fst f x.hom) _ (restrictGlobalSection f F s)) =
    restrictGlobalSection (pullback.snd f x.hom) _ (restrictGlobalSection x.hom F s) := by
  let p := pullback.fst f x.hom
  let q := pullback.snd f x.hom
  exact section_eq_of_iso_triangle (S := pullback f x.hom)
    (geometricFiberPointPullbackIso f x F).hom
    ((etaleInverseImageCompIsoOfCoefficients.{u, u + 1} f p).app F).hom
    (eqToIso (congrArg (fun k => (Sheaf.smallEtaleInverseImage k (Type (u + 1))).obj F)
      (pullback.condition (f := f) (g := x.hom)))).hom
    ((etaleInverseImageCompIsoOfCoefficients.{u, u + 1} x.hom q).app F)
    (geometricFiberPointPullbackIso_hom_comp f x F) (globalEtale (pullback f x.hom))
    (restrictGlobalSection p _ (restrictGlobalSection f F s))
    (restrictGlobalSection q _ (restrictGlobalSection x.hom F s))
    (restrictGlobalSection (p ≫ f) F s) (restrictGlobalSection (q ≫ x.hom) F s)
    (restrictGlobalSection_comp_apply f p F s)
    (restrictGlobalSection_eqToIso (p ≫ f) (q ≫ x.hom)
      (pullback.condition (f := f) (g := x.hom)) F s)
    (restrictGlobalSection_comp_apply x.hom q F s)

/-- The specified fibre comparison carries the restriction of a section on the
base to the constant section with coefficient its original geometric germ. -/
theorem geometricFiberConstantSection_restrict {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) :
    geometricFiberConstantSection f x F (restrictGlobalSection f F s) =
      constantGlobalSection (pullback f x.hom) _ (globalSectionGerm x F s) := by
  unfold geometricFiberConstantSection
  rw [geometricFiberInverseImageConstantIso_hom_factor]
  rw [globalSections_comp_apply]
  rw [geometricFiberPointPullbackIso_restrict, geometricPointConstantPullbackIso_restrict,
    geometricPointInverseImageSectionsStalkIso_restrict]

/-- Evaluating a section restricted from the base gives its germ at the base
geometric point, for every geometric point of the fibre. -/
@[simp]
theorem geometricFiberSectionValue_restrict {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : F.obj.obj (op (globalEtale S))) (z : GeometricPoint (pullback f x.hom)) :
    geometricFiberSectionValue f x F (restrictGlobalSection f F s) z =
      globalSectionGerm x F s := by
  unfold geometricFiberSectionValue
  rw [geometricFiberConstantSection_restrict, constantGlobalSectionValue_constant]

/-- On a preconnected fibre a single geometric germ determines the original
restricted section (before transport to the constant sheaf). -/
theorem geometricFiber_restrict_eq_of_germ_eq {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) [PreconnectedSpace ↥(pullback f x.hom)]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) (z : GeometricPoint (pullback f x.hom))
    (h : globalSectionGerm z _ (restrictGlobalSection (pullback.fst f x.hom) _ s) =
      globalSectionGerm z _ (restrictGlobalSection (pullback.fst f x.hom) _ t)) :
    restrictGlobalSection (pullback.fst f x.hom) _ s =
      restrictGlobalSection (pullback.fst f x.hom) _ t := by
  let e := geometricFiberInverseImageConstantIso f x F
  apply (asIso (e.hom.hom.app (op (globalEtale _)))).toEquiv.injective
  apply constantGlobalSections_eq_of_germ_eq _ _ _ z
  change globalSectionGerm z _ (e.hom.hom.app _
    (restrictGlobalSection (pullback.fst f x.hom) _ s)) =
      globalSectionGerm z _ (e.hom.hom.app _
        (restrictGlobalSection (pullback.fst f x.hom) _ t))
  rw [globalSectionGerm_map, globalSectionGerm_map, h]

/-- Every restricted section has a unique coefficient on a connected geometric
fibre; connectedness includes the nonemptiness needed for uniqueness. -/
theorem geometricFiberConstantSection_existsUnique_value {X S : Scheme.{u}}
    (f : X ⟶ S) (x : GeometricPoint S) [ConnectedSpace ↥(pullback f x.hom)]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    ∃! a : stalk.{u, u + 1} x F.obj,
      geometricFiberConstantSection f x F s =
        constantGlobalSection (pullback f x.hom) _ a :=
  constantGlobalSections_existsUnique_value _ _

/-- At a specified point of a preconnected fibre, evaluation recovers the
whole transported section. -/
theorem geometricFiberSectionValue_spec {X S : Scheme.{u}} (f : X ⟶ S)
    (x : GeometricPoint S) [PreconnectedSpace ↥(pullback f x.hom)]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) (z : GeometricPoint (pullback f x.hom)) :
    geometricFiberConstantSection f x F s =
      constantGlobalSection (pullback f x.hom) _ (geometricFiberSectionValue f x F s z) :=
  constantGlobalSectionValue_spec _ _ z

/-- Equality becomes clopen after the specified geometric-fibre comparison. -/
theorem globalSectionsEqualityOpen_isClopen_geometricFiber
    {X S : Scheme.{u}} (f : X ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    ∀ ybar : GeometricPoint S,
      IsClopen (f.geometricFiberToX ybar ⁻¹'
        (globalSectionsEqualityOpen
          ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F) s t : Set X)) := by
  intro x
  let H := (Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F
  let q := pullback.fst f x.hom
  have hbase := globalSectionsEqualityOpen_baseChange q H s t
  have hiso := globalSectionsEqualityOpen_map_iso
    (geometricFiberInverseImageConstantIso f x F)
    (restrictGlobalSection q H s) (restrictGlobalSection q H t)
  have hc := globalSectionsEqualityOpen_constant_isClopen (stalk.{u, u + 1} x F.obj)
    (geometricFiberConstantSection f x F s) (geometricFiberConstantSection f x F t)
  rw [show globalSectionsEqualityOpen _ (geometricFiberConstantSection f x F s)
      (geometricFiberConstantSection f x F t) = _ from hiso, hbase] at hc
  have hp := hc.preimage (pullbackSymmetry x.hom f).hom.continuous
  change IsClopen (((pullbackSymmetry x.hom f).hom ≫ q) ⁻¹'
    (globalSectionsEqualityOpen H s t : Set X)) at hp
  simpa only [q, pullbackSymmetry_hom_comp_fst] using hp

/- Equality of sections of an inverse-image sheaf is saturated on every
   geometrically connected fibre. -/
theorem globalSectionsEqualityOpen_isFiberSaturated
    {X S : Scheme.{u}} (f : X ⟶ S)
    [GeometricallyConnected f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    f.IsFiberSaturated
      (globalSectionsEqualityOpen
        ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F) s t : Set X) := by
  apply f.isFiberSaturated_of_isClopen_geometricFiber
  exact globalSectionsEqualityOpen_isClopen_geometricFiber f F s t

/- The descended open is the actual image supplied by `descentOpen`; its
   openness therefore comes from the quotient topology, while the set being
   descended is the explicit equality open above. -/
def descendedSectionsEqualityOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [Submersive f]
    [GeometricallyConnected f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) : S.Opens :=
  f.descentOpen
    (globalSectionsEqualityOpen
      ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F) s t)
    (globalSectionsEqualityOpen_isFiberSaturated f F s t)

@[simp]
theorem mem_descendedSectionsEqualityOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [Submersive f]
    [GeometricallyConnected f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) (y : S) :
    y ∈ descendedSectionsEqualityOpen f F s t ↔
      ∃ x ∈ globalSectionsEqualityOpen
        ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F) s t, f x = y :=
  f.mem_descentOpen _ _ y

theorem existsUnique_open_of_inverseImage_sections_eq
    {X S : Scheme.{u}} (f : X ⟶ S) [Submersive f]
    [GeometricallyConnected f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    ∃! V : S.Opens,
      f ⁻¹ᵁ V = globalSectionsEqualityOpen
        ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F) s t :=
  f.existsUnique_open_of_isFiberSaturated _
    (globalSectionsEqualityOpen_isFiberSaturated f F s t)

@[simp]
theorem preimage_descendedSectionsEqualityOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [Submersive f]
    [GeometricallyConnected f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    f ⁻¹ᵁ descendedSectionsEqualityOpen f F s t =
      globalSectionsEqualityOpen
        ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F) s t := by
  exact f.preimage_descentOpen _ (globalSectionsEqualityOpen_isFiberSaturated f F s t)

theorem globalSectionsEqualityOpen_isFiberSaturated_preimage_of_commSq
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g' : X' ⟶ X)
    (f' : X' ⟶ S') (g : S' ⟶ S) (sq : CommSq g' f' f g)
    [GeometricallyConnected f]
    {W : Set X} (hW : f.IsFiberSaturated W) :
    f'.IsFiberSaturated (g' ⁻¹' W) :=
  f.isFiberSaturated_preimage_of_commSq g' f' g sq hW

theorem descendedSectionsEqualityOpen_preimage_of_commSq
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g' : X' ⟶ X)
    (f' : X' ⟶ S') (g : S' ⟶ S) (sq : CommSq g' f' f g)
    [Submersive f] [Submersive f'] [GeometricallyConnected f]
    (W : X.Opens)
    (hW : f.IsFiberSaturated (W : Set X)) :
    f'.descentOpen (g' ⁻¹ᵁ W)
      (f.isFiberSaturated_preimage_of_commSq g' f' g sq hW) =
      g ⁻¹ᵁ f.descentOpen W hW := by
  exact f.descentOpen_preimage_of_commSq g' f' g sq W hW

theorem descendedSectionsEqualityOpen_inf_preimage
    {X S : Scheme.{u}} (f : X ⟶ S) [Submersive f]
    (W : X.Opens) (hW : f.IsFiberSaturated (W : Set X)) (V : S.Opens) :
    f.descentOpen (W ⊓ f ⁻¹ᵁ V)
      (f.isFiberSaturated_inter hW (f.isFiberSaturated_preimage V)) =
      f.descentOpen W hW ⊓ V := by
  exact f.descentOpen_inf_preimage W hW V


/-- The specified comparison for inverse images around a commutative square.
Its only equality transport is the equation of that square. -/
def sectionsCommSqInverseImageIso
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g' : X' ⟶ X)
    (f' : X' ⟶ S') (g : S' ⟶ S) (sq : CommSq g' f' f g)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :
    (Sheaf.smallEtaleInverseImage g' (Type (u + 1))).obj
      ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F) ≅
    (Sheaf.smallEtaleInverseImage f' (Type (u + 1))).obj
      ((Sheaf.smallEtaleInverseImage g (Type (u + 1))).obj F) :=
  (etaleInverseImageCompIsoOfCoefficients.{u, u + 1} f g').app F ≪≫
    eqToIso (congrArg (fun k => (Sheaf.smallEtaleInverseImage k (Type (u + 1))).obj F)
      sq.w) ≪≫
    ((etaleInverseImageCompIsoOfCoefficients.{u, u + 1} g f').app F).symm

/-- Restrict the section and transport it by the specified square comparison. -/
def sectionsCommSqRestrict
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g' : X' ⟶ X)
    (f' : X' ⟶ S') (g : S' ⟶ S) (sq : CommSq g' f' f g)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    ((Sheaf.smallEtaleInverseImage f' (Type (u + 1))).obj
      ((Sheaf.smallEtaleInverseImage g (Type (u + 1))).obj F)).obj.obj
      (op (globalEtale X')) :=
  (sectionsCommSqInverseImageIso f g' f' g sq F).hom.hom.app _
    (restrictGlobalSection g' _ s)

/-- Equality opens for actual transported sections commute with the square. -/
theorem globalSectionsEqualityOpen_sectionsCommSqRestrict
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g' : X' ⟶ X)
    (f' : X' ⟶ S') (g : S' ⟶ S) (sq : CommSq g' f' f g)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    globalSectionsEqualityOpen
      ((Sheaf.smallEtaleInverseImage f' (Type (u + 1))).obj
        ((Sheaf.smallEtaleInverseImage g (Type (u + 1))).obj F))
      (sectionsCommSqRestrict f g' f' g sq F s)
      (sectionsCommSqRestrict f g' f' g sq F t) =
    g' ⁻¹ᵁ globalSectionsEqualityOpen
      ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F) s t := by
  exact (globalSectionsEqualityOpen_map_iso (sectionsCommSqInverseImageIso f g' f' g sq F)
    _ _).trans (globalSectionsEqualityOpen_baseChange g' _ s t)

/-- Saturation for the actual sections transported around any commutative square. -/
theorem globalSectionsEqualityOpen_isFiberSaturated_sectionsCommSqRestrict
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g' : X' ⟶ X)
    (f' : X' ⟶ S') (g : S' ⟶ S) (sq : CommSq g' f' f g)
    [GeometricallyConnected f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    f'.IsFiberSaturated (globalSectionsEqualityOpen
      ((Sheaf.smallEtaleInverseImage f' (Type (u + 1))).obj
        ((Sheaf.smallEtaleInverseImage g (Type (u + 1))).obj F))
      (sectionsCommSqRestrict f g' f' g sq F s)
      (sectionsCommSqRestrict f g' f' g sq F t) : Set X') := by
  rw [globalSectionsEqualityOpen_sectionsCommSqRestrict]
  exact f.isFiberSaturated_preimage_of_commSq g' f' g sq
    (globalSectionsEqualityOpen_isFiberSaturated f F s t)

/-- Descent for actual transported sections; both vertical maps are submersive.
The new vertical map need not have geometrically connected fibres. -/
theorem descendedSectionsEqualityOpen_preimage_of_commSq_sections
    {X S X' S' : Scheme.{u}} (f : X ⟶ S) (g' : X' ⟶ X)
    (f' : X' ⟶ S') (g : S' ⟶ S) (sq : CommSq g' f' f g)
    [Submersive f] [Submersive f'] [GeometricallyConnected f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    f'.descentOpen (globalSectionsEqualityOpen
      ((Sheaf.smallEtaleInverseImage f' (Type (u + 1))).obj
        ((Sheaf.smallEtaleInverseImage g (Type (u + 1))).obj F))
      (sectionsCommSqRestrict f g' f' g sq F s)
      (sectionsCommSqRestrict f g' f' g sq F t))
      (globalSectionsEqualityOpen_isFiberSaturated_sectionsCommSqRestrict f g' f' g sq F s t) =
    g ⁻¹ᵁ descendedSectionsEqualityOpen f F s t := by
  symm
  apply f'.descentOpen_unique
  rw [← Scheme.Hom.comp_preimage, ← sq.w, Scheme.Hom.comp_preimage,
    preimage_descendedSectionsEqualityOpen, globalSectionsEqualityOpen_sectionsCommSqRestrict]

/-- Restriction to a base open, with sections in the actual restricted inverse-image sheaf. -/
theorem descendedSectionsEqualityOpen_morphismRestrict
    {X S : Scheme.{u}} (f : X ⟶ S) [Submersive f] [GeometricallyConnected f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) (V : S.Opens) :
    let sq : CommSq (f ⁻¹ᵁ V).ι (f ∣_ V) f V.ι := ⟨(morphismRestrict_ι f V).symm⟩
    let FV := (Sheaf.smallEtaleInverseImage V.ι (Type (u + 1))).obj F
    let sV := sectionsCommSqRestrict f (f ⁻¹ᵁ V).ι (f ∣_ V) V.ι sq F s
    let tV := sectionsCommSqRestrict f (f ⁻¹ᵁ V).ι (f ∣_ V) V.ι sq F t
    descendedSectionsEqualityOpen (f ∣_ V) FV sV tV =
      V.ι ⁻¹ᵁ descendedSectionsEqualityOpen f F s t := by
  dsimp only
  symm
  apply (f ∣_ V).descentOpen_unique
  rw [globalSectionsEqualityOpen_sectionsCommSqRestrict,
    ← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage,
    preimage_descendedSectionsEqualityOpen]

/-- An ordinary chart section as a global section of its actual inverse image.
The chart identification is the identity on the underlying scheme. -/
def etaleChartSection {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (U : S.Etale)
    (s : F.obj.obj (op U)) :
    ((Sheaf.smallEtaleInverseImage U.hom (Type (u + 1))).obj F).obj.obj
      (op (globalEtale U.left)) :=
  ((etaleRestrictionIsoInverseImage U.hom (Type (u + 1))).hom.app F).hom.app _
    (F.obj.map (MorphismProperty.Over.homMk (𝟙 U.left)
      (show (𝟙 U.left) ≫ U.hom = (𝟙 U.left) ≫ U.hom from rfl)).op s)

/-- Realizing the ordinary restriction of a global section gives its specified
inverse-image restriction, rather than an unspecified comparison. -/
theorem etaleChartSection_global {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (U : S.Etale)
    (s : F.obj.obj (op (globalEtale S))) :
    etaleChartSection F U (F.obj.map (globalEtaleFrom U).op s) =
      restrictGlobalSection U.hom F s := by
  let R := (etaleRestriction U.hom).obj (globalEtale U.left)
  let i : R ⟶ U := MorphismProperty.Over.homMk (𝟙 U.left) (by simp [R])
  let j := (etaleRestrictionSiteAdjunction U.hom).unit.app (globalEtale U.left)
  let H := (Sheaf.smallEtaleInverseImage U.hom (Type (u + 1))).obj F
  let η := ((smallEtalePullback_sheafAdjunction U.hom (Type (u + 1))).unit.app F).hom
  have hj : j ≫ (smallEtalePullback U.hom).map (globalEtaleFrom R) =
      (globalEtalePullbackIso U.hom).inv := by
    apply (cancel_mono (globalEtalePullbackIso U.hom).hom).mp
    apply MorphismProperty.Over.Hom.ext
    change _ ≫ pullback.snd (𝟙 S) U.hom = _
    exact (MorphismProperty.Over.w (j ≫ (smallEtalePullback U.hom).map
      (globalEtaleFrom R))).trans
        (MorphismProperty.Over.w (globalEtalePullbackIso U.hom).inv).symm
  have hi : i ≫ globalEtaleFrom U = globalEtaleFrom R :=
    globalEtaleFrom_naturality i
  unfold etaleChartSection
  rw [etaleRestrictionIsoInverseImage_hom_app]
  change H.obj.map j.op (η.app (op R)
    (F.obj.map i.op (F.obj.map (globalEtaleFrom U).op s))) = _
  rw [← Functor.map_comp_apply, ← op_comp, hi]
  have hn := congrArg (fun k => k s)
    (etaleSectionsPullbackOn_restrict.{u, u + 1} U.hom F (globalEtaleFrom R))
  change η.app (op R) (F.obj.map (globalEtaleFrom R).op s) =
    H.obj.map ((smallEtalePullback U.hom).map (globalEtaleFrom R)).op
      (η.app (op (globalEtale S)) s) at hn
  erw [hn]
  erw [← Functor.map_comp_apply, ← op_comp, hj]
  rfl

/-- The realized chart section has exactly the original pointed chart germ. -/
theorem etaleChartSection_germ {S : Scheme.{u}}
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (U : S.Etale)
    (s : F.obj.obj (op U)) (z : GeometricPoint U.left) :
    (etaleInverseImageStalkIso.{u, u + 1} U.hom F z).hom
      (globalSectionGerm z _ (etaleChartSection F U s)) =
    (etalePullbackGeometricPoint U.hom z).toSmallEtalePoint.toPresheafFiber U
      (Over.homMk z.hom rfl) F.obj s := by
  let R := (etaleRestriction U.hom).obj (globalEtale U.left)
  let i : R ⟶ U := MorphismProperty.Over.homMk (𝟙 U.left) (by simp [R])
  let j := (etaleRestrictionSiteAdjunction U.hom).unit.app (globalEtale U.left)
  let a : (etalePullbackGeometricPoint U.hom z).toSmallEtalePoint.fiber.obj R :=
    Over.homMk z.hom (by
      change z.hom ≫ ((𝟙 U.left) ≫ U.hom) = z.hom ≫ U.hom
      simp)
  have hj : z.toSmallEtalePoint.fiber.map j (globalEtalePoint z) =
      etalePullbackPointLift U.hom z R a := by
    apply Over.OverMorphism.ext
    change z.hom ≫ pullback.lift (𝟙 U.left) (𝟙 U.left) _ =
      pullback.lift z.hom z.hom _
    apply pullback.hom_ext <;> simp
  unfold etaleChartSection
  rw [etaleRestrictionIsoInverseImage_hom_app]
  change (etaleInverseImageStalkIso.{u, u + 1} U.hom F z).hom
    (z.toSmallEtalePoint.toPresheafFiber _ (globalEtalePoint z)
      ((Sheaf.smallEtaleInverseImage U.hom (Type (u + 1))).obj F).obj
      (((Sheaf.smallEtaleInverseImage U.hom (Type (u + 1))).obj F).obj.map j.op
        (etaleSectionsPullbackOn.{u, u + 1} U.hom F R (F.obj.map i.op s)))) = _
  erw [z.toSmallEtalePoint.toPresheafFiber_w_apply, hj]
  have hu := congrArg (fun k => k (F.obj.map i.op s))
    (etaleInverseImageStalkIso_unit_germ.{u, u + 1} U.hom F z R a)
  refine hu.trans ?_
  erw [(etalePullbackGeometricPoint U.hom z).toSmallEtalePoint.toPresheafFiber_w_apply]
  congr 1

/-- Pullback of the local representative on the actual fibre product commutes
with every further scheme refinement, under the specified composite comparison. -/
theorem etaleChartSection_actual_baseChange_refine
    {X S : Scheme.{u}} (f : X ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (U : S.Etale)
    (s : F.obj.obj (op U))
    {Z : Scheme.{u}} (a : Z ⟶ pullback f U.hom) :
    let FU := (Sheaf.smallEtaleInverseImage U.hom (Type (u + 1))).obj F
    let p := pullback.snd f U.hom
    (((etaleInverseImageCompIsoOfCoefficients.{u, u + 1} p a).hom.app FU).hom.app
      (op (globalEtale Z)))
      (restrictGlobalSection a _ (restrictGlobalSection p FU (etaleChartSection F U s))) =
      restrictGlobalSection (a ≫ p) FU (etaleChartSection F U s) := by
  exact restrictGlobalSection_comp _ _ _ _

/-- The local representative on the actual fibre product has its prescribed
germ at every geometric point of that fibre product. -/
theorem etaleChartSection_actual_baseChange_germ
    {X S : Scheme.{u}} (f : X ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (U : S.Etale)
    (s : F.obj.obj (op U)) (z : GeometricPoint (pullback f U.hom)) :
    let FU := (Sheaf.smallEtaleInverseImage U.hom (Type (u + 1))).obj F
    (etaleInverseImageStalkIso.{u, u + 1} (pullback.snd f U.hom) FU z).hom
      (globalSectionGerm z _
        (restrictGlobalSection (pullback.snd f U.hom) FU (etaleChartSection F U s))) =
      globalSectionGerm (etalePullbackGeometricPoint (pullback.snd f U.hom) z) FU
        (etaleChartSection F U s) := by
  exact restrictGlobalSection_germ _ _ _ _

/-- Composing the two stalk comparisons recovers the original local chart germ
on the actual fibre product, with no extra equality assumption. -/
theorem etaleChartSection_actual_baseChange_source_germ
    {X S : Scheme.{u}} (f : X ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) (U : S.Etale)
    (s : F.obj.obj (op U)) (z : GeometricPoint (pullback f U.hom)) :
    let p := etalePullbackGeometricPoint (pullback.snd f U.hom) z
    let FU := (Sheaf.smallEtaleInverseImage U.hom (Type (u + 1))).obj F
    (etaleInverseImageStalkIso.{u, u + 1} U.hom F p).hom
      ((etaleInverseImageStalkIso.{u, u + 1} (pullback.snd f U.hom) FU z).hom
        (globalSectionGerm z _
          (restrictGlobalSection (pullback.snd f U.hom) FU (etaleChartSection F U s)))) =
    (etalePullbackGeometricPoint U.hom p).toSmallEtalePoint.toPresheafFiber U
      (Over.homMk p.hom rfl) F.obj s := by
  dsimp only
  rw [restrictGlobalSection_germ, etaleChartSection_germ]

/-- Surjectivity of the scheme morphism suffices for injectivity on sections. -/
theorem restrictGlobalSection_injective_of_surjective
    {X S : Scheme.{u}} (f : X ⟶ S) [Surjective f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1))) :
    Function.Injective (restrictGlobalSection f F) := by
  intro s t h
  have hf := (globalSectionsEqualityOpen_factor_iff f F s t).mpr h
  have hm := (factors_open_iff f _).mp hf
  apply (globalSections_eq_iff_germs F s t).mpr
  intro x
  apply (mem_globalSectionsEqualityOpen_iff_germ_eq F s t x).mp
  obtain ⟨y, hy⟩ := f.surjective x.image
  exact hy ▸ hm y

/-- Local lifts are exactly sections whose unit pullback on the actual
base-changed chart agrees with the given global section upstairs. -/
def globalSectionLocalLifts {X S : Scheme.{u}} (f : X ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) : Subfunctor F.obj where
  obj U := {s | etaleSectionsPullbackOn.{u, u + 1} f F U.unop s =
    ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.map
      (globalEtaleFrom ((smallEtalePullback f).obj U.unop)).op t}
  map := by
    intro U V i s hs
    change etaleSectionsPullbackOn.{u, u + 1} f F V.unop (F.obj.map i s) = _
    have hn := congrArg (fun k => k s)
      (etaleSectionsPullbackOn_restrict.{u, u + 1} f F i.unop)
    change etaleSectionsPullbackOn.{u, u + 1} f F V.unop (F.obj.map i s) =
      ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.map
        ((smallEtalePullback f).map i.unop).op
          (etaleSectionsPullbackOn.{u, u + 1} f F U.unop s) at hn
    rw [hn]
    erw [hs, ← Functor.map_comp_apply, ← op_comp, globalEtaleFrom_naturality]

/-- The canonical map from the local-lift presheaf to the terminal presheaf. -/
def globalSectionLocalLiftsToUnit {X S : Scheme.{u}} (f : X ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) :
    (globalSectionLocalLifts f F t).toFunctor ⟶
      (Functor.const S.Etaleᵒᵖ).obj PUnit.{u + 2} where
  app _ := ↾fun _ => PUnit.unit

/-- Membership at the identity chart is precisely the global lifting equation. -/
theorem mem_globalSectionLocalLifts_global {X S : Scheme.{u}} (f : X ⟶ S)
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) (s : F.obj.obj (op (globalEtale S))) :
    s ∈ (globalSectionLocalLifts f F t).obj (op (globalEtale S)) ↔
      restrictGlobalSection f F s = t := by
  let H := (Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F
  have hfrom : globalEtaleFrom ((smallEtalePullback f).obj (globalEtale S)) =
      (globalEtalePullbackIso f).hom := by
    apply MorphismProperty.Over.Hom.ext
    rfl
  change etaleSectionsPullbackOn.{u, u + 1} f F (globalEtale S) s =
    H.obj.map (globalEtaleFrom _).op t ↔ _
  rw [hfrom]
  have hsec : restrictGlobalSection f F s =
      H.obj.map (globalEtalePullbackIso f).inv.op
        (etaleSectionsPullbackOn.{u, u + 1} f F (globalEtale S) s) := by
    rfl
  constructor
  · intro h
    rw [hsec, h, ← Functor.map_comp_apply, ← op_comp]
    simp
  · intro h
    have hh := congrArg (H.obj.map (globalEtalePullbackIso f).hom.op) h
    rw [hsec, ← Functor.map_comp_apply, ← op_comp] at hh
    simpa using hh

/-- An equality of germs descends to a neighborhood of the base point when
equality is saturated on the geometric fibres. -/
theorem exists_open_restrictGlobalSection_eq_of_germ_eq
    {X S : Scheme.{u}} (f : X ⟶ S) [Submersive f] [GeometricallyConnected f]
    (F : Sheaf S.smallEtaleTopology (Type (u + 1)))
    (s t : ((Sheaf.smallEtaleInverseImage f (Type (u + 1))).obj F).obj.obj
      (op (globalEtale X))) (x : GeometricPoint X)
    (h : globalSectionGerm x _ s = globalSectionGerm x _ t) :
    ∃ V : S.Opens, f x.image ∈ V ∧
      restrictGlobalSection (f ⁻¹ᵁ V).ι _ s =
        restrictGlobalSection (f ⁻¹ᵁ V).ι _ t := by
  let V := descendedSectionsEqualityOpen f F s t
  refine ⟨V, ?_, ?_⟩
  · exact (mem_descendedSectionsEqualityOpen f F s t _).mpr
      ⟨x.image, (mem_globalSectionsEqualityOpen_iff_germ_eq _ s t x).mpr h, rfl⟩
  · apply (globalSectionsEqualityOpen_factor_iff _ _ s t).mp
    apply (factors_open_iff _ _).mpr
    intro y
    have hy : y.val ∈ f ⁻¹ᵁ V := y.property
    exact (show f ⁻¹ᵁ V ≤ globalSectionsEqualityOpen _ s t from
      le_of_eq (preimage_descendedSectionsEqualityOpen f F s t)) hy


end AlgebraicGeometry.Scheme.Etale

end
