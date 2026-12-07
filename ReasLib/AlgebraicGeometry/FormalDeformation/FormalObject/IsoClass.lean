module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Elements
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Hull
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Existence
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth.IsoClass
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth.Properties
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber

/-!
# Hom-universe lift of fibrewise isomorphism classes

The category `overline F` associated to a cofibered groupoid
`p : F ⥤ ArtinianLocalAlgCat Λ k` is the Hom-universe lift of the category of
elements of `fiberIsoClassCopresheaf p`. The canonical based morphism
`toIsoClassULift p` is the Hom-universe lift of `toIsoClass`, and
`FormalObject.isoClass` is the image of a formal object along that morphism.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type (u + 1)} [Category.{u + 1} F]

noncomputable section

namespace CategoryTheory.Functor

/-- Hom-universe lift of the category of elements of the fibrewise
isomorphism-class functor, matching the object/hom constraint of `FormalObject`. -/
abbrev isoClassTotal (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsFibered.InGroupoids p.op] :
    Type (u + 1) :=
  ULiftHom.{u + 1} (fiberIsoClassCopresheaf p).Elements

/-- `isoClassTotal p` is the Hom-universe lift of `(fiberIsoClassCopresheaf p).Elements`. -/
theorem isoClassTotal_eq (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsFibered.InGroupoids p.op] :
    isoClassTotal p = ULiftHom.{u + 1} (fiberIsoClassCopresheaf p).Elements := rfl

/-- Projection of the Hom-universe lift of fibrewise isomorphism classes to `C_Λ`. -/
def isoClassProjection (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsFibered.InGroupoids p.op] :
    isoClassTotal p ⥤ ArtinianLocalAlgCat Λ k :=
  (ULiftHom.down : isoClassTotal p ⥤ (fiberIsoClassCopresheaf p).Elements) ⋙
    CategoryOfElements.π (fiberIsoClassCopresheaf p)

/-- `isoClassProjection p` is `CategoryOfElements.π` after Hom-universe forgetful. -/
theorem isoClassProjection_eq (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [IsFibered.InGroupoids p.op] :
    isoClassProjection p =
      (ULiftHom.down : isoClassTotal p ⥤ (fiberIsoClassCopresheaf p).Elements) ⋙
        CategoryOfElements.π (fiberIsoClassCopresheaf p) := rfl

/-- The Hom-universe lift of the category of fibrewise isomorphism classes is cofibered
in groupoids over `C_Λ`. -/
instance instIsFiberedInGroupoids_isoClassProjection_op
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsFibered.InGroupoids p.op] :
    IsFibered.InGroupoids (isoClassProjection p).op :=
  by
    change Functor.IsFibered.InGroupoids
      ((ULiftHom.down : isoClassTotal p ⥤ (fiberIsoClassCopresheaf p).Elements) ⋙
        CategoryOfElements.π (fiberIsoClassCopresheaf p)).op
    exact Functor.uliftHomProjection_op_inGroupoids
      (CategoryOfElements.π (fiberIsoClassCopresheaf p))

/-- If `p` is a predeformation category, then so is `isoClassProjection p`. -/
instance instIsPredeformationCategory_isoClassProjection
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsFibered.InGroupoids p.op]
    [IsPredeformationCategory p] :
    IsPredeformationCategory (isoClassProjection p) where
  nonempty_residueFiber := by
    obtain ⟨x⟩ := IsPredeformationCategory.nonempty_residueFiber (p := p)
    exact ⟨⟨ULiftHom.objUp ⟨_, Quotient.mk'' x⟩, rfl⟩⟩
  unique_residueHom := by
    rintro ⟨⟨A, a⟩, ha⟩ ⟨⟨B, b⟩, hb⟩
    change A = ArtinianLocalAlgCat.residue Λ k at ha
    change B = ArtinianLocalAlgCat.residue Λ k at hb
    subst A B
    have hab : a = b :=
      @Subsingleton.elim ((fiberIsoClassFunctor p).obj (ArtinianLocalAlgCat.residue Λ k))
        inferInstance a b
    subst b
    refine ⟨⟨𝟙 _⟩, ⟨?_⟩⟩
    intro f g
    apply Subtype.ext
    apply ULift.ext
    apply Subtype.ext
    exact (@IsHomLift.fac' _ _ _ _ (isoClassProjection p) _ _ _ _
      (𝟙 (ArtinianLocalAlgCat.residue Λ k)) f.val f.property).trans
        (@IsHomLift.fac' _ _ _ _ (isoClassProjection p) _ _ _ _
          (𝟙 (ArtinianLocalAlgCat.residue Λ k)) g.val g.property).symm

end CategoryTheory.Functor

namespace CategoryTheory.BasedFunctor

variable (p : F ⥤ ArtinianLocalAlgCat Λ k) [Functor.IsFibered.InGroupoids p.op]

/-- The lifted canonical fibre-class functor commutes strictly with the base projection. -/
theorem toIsoClassULift_over :
    (toIsoClassFunctor p ⋙
      (ULiftHom.up :
        (Functor.fiberIsoClassCopresheaf p).Elements ⥤ Functor.isoClassTotal p)) ⋙
      Functor.isoClassProjection p = p :=
  rfl

/-- The Hom-universe lift of `toIsoClass p`, as a based morphism
`F ⟶ overline F` over `ArtinianLocalAlgCat Λ k`. -/
def toIsoClassULift :
    BasedCategory.ofFunctor p ⥤ᵇ BasedCategory.ofFunctor (Functor.isoClassProjection p) :=
  ofFunctor
    (toIsoClassFunctor p ⋙
      (ULiftHom.up :
        (Functor.fiberIsoClassCopresheaf p).Elements ⥤ Functor.isoClassTotal p))
    (toIsoClassULift_over p)

/-- On objects, `toIsoClassULift p` is `toIsoClassFunctor p` followed by `ULiftHom.objUp`. -/
theorem toIsoClassULift_obj (x : F) :
    (toIsoClassULift p).obj x = ULiftHom.objUp ((toIsoClassFunctor p).obj x) := rfl

/-- The canonical morphism `toIsoClassULift p` lies strictly over `ArtinianLocalAlgCat Λ k`. -/
theorem toIsoClassULift_comp_π :
    (toIsoClassULift p).toFunctor ⋙ Functor.isoClassProjection p = p :=
  (toIsoClassULift p).w

/-- The Hom-universe lift of `toIsoClass p` is smooth. -/
instance instIsSmooth_toIsoClassULift : IsSmooth (toIsoClassULift p) where
  exists_lift := by
    intro B A f hf y x α hα
    obtain ⟨x', β, γ, hβ, hγ, hcomm⟩ :=
      IsSmooth.exists_lift (φ := toIsoClass p) f hf α.down
        ((Functor.isHomLift_uliftHomProjection_iff _ _ _).mp hα)
    refine ⟨x', β, ⟨γ⟩, hβ,
      (Functor.isHomLift_uliftHomProjection_iff _ _ _).mpr hγ, ?_⟩
    exact congrArg ULift.up hcomm

/-- The canonical morphism identifies isomorphism classes in every standard fibre.
The inverse reads the element coordinate, transported along the fibre equality. -/
theorem toIsoClassULift_fiber_bijective (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [Functor.IsFibered.InGroupoids p.op] (U : ArtinianLocalAlgCat Λ k) :
    Function.Bijective ((toIsoClassULift p).fiberFunctor U).isoClassesMap := by
  let value : (Functor.isoClassProjection p).Fiber U →
      (Functor.fiberIsoClassCopresheaf p).obj U := fun x ↦
    cast (congrArg (Functor.fiberIsoClassCopresheaf p).obj x.property) x.val.objDown.2
  have hvalue {x y : (Functor.isoClassProjection p).Fiber U} (f : x ⟶ y) :
      value x = value y := by
    rcases x with ⟨⟨A, a⟩, ha⟩
    rcases y with ⟨⟨B, b⟩, hb⟩
    change A = U at ha
    change B = U at hb
    subst A B
    have hf : f.val.down.val = 𝟙 U :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (Functor.isoClassProjection p)
        (ULiftHom.objUp ⟨U, a⟩) (ULiftHom.objUp ⟨U, b⟩) (𝟙 U) f.val f.property).symm
    have h := f.val.down.property
    rw [hf] at h
    change a = b
    exact ((Functor.fiberIsoClassCopresheaf p).map_id_apply U a).symm.trans h
  let decode : isomorphismClasses.obj
      (Cat.of ((Functor.isoClassProjection p).Fiber U)) →
        (Functor.fiberIsoClassCopresheaf p).obj U :=
    Quotient.lift value (fun _ _ ⟨e⟩ ↦ hvalue e.hom)
  have hleft (a : (Functor.fiberIsoClassCopresheaf p).obj U) :
      decode (((toIsoClassULift p).fiberFunctor U).isoClassesMap a) = a := by
    refine Quotient.inductionOn a (fun x ↦ ?_)
    rcases x with ⟨x, hx⟩
    cases hx
    rfl
  have hright (b : isomorphismClasses.obj
      (Cat.of ((Functor.isoClassProjection p).Fiber U))) :
      ((toIsoClassULift p).fiberFunctor U).isoClassesMap (decode b) = b := by
    refine Quotient.inductionOn b (fun y ↦ ?_)
    rcases y with ⟨⟨A, a⟩, ha⟩
    change A = U at ha
    subst A
    refine Quotient.inductionOn a (fun x ↦ ?_)
    rcases x with ⟨x, hx⟩
    cases hx
    rfl
  exact ⟨fun a b h ↦ (hleft a).symm.trans ((congrArg decode h).trans (hleft b)),
    fun b ↦ ⟨decode b, hright b⟩⟩

end CategoryTheory.BasedFunctor

namespace CategoryTheory.Functor

/-- The map on tangent spaces induced by `toIsoClassULift p` at the dual numbers. -/
def isoClassTangentMap (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [IsFibered.InGroupoids p.op] [IsPredeformationCategory p] :
    tangentSpace p → tangentSpace (isoClassProjection p) :=
  ((BasedFunctor.toIsoClassULift p).fiberFunctor
    (ArtinianLocalAlgCat.dualNumber Λ k)).isoClassesMap

/-- The canonical morphism `F ⟶ overline F` identifies tangent spaces. -/
theorem isoClassTangentMap_bijective (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [IsFibered.InGroupoids p.op] [IsPredeformationCategory p] :
    Function.Bijective (isoClassTangentMap p) :=
  BasedFunctor.toIsoClassULift_fiber_bijective p (ArtinianLocalAlgCat.dualNumber Λ k)

end CategoryTheory.Functor

namespace FormalObject

variable {p : F ⥤ ArtinianLocalAlgCat Λ k}

/-- Stage `n` of the image of `ξ` in the Hom-universe lift of fibrewise
isomorphism classes. -/
def isoClassStage [Functor.IsFibered.InGroupoids p.op] (ξ : FormalObject p) (n : ℕ) :
    Functor.isoClassTotal p :=
  (BasedFunctor.toIsoClassULift p).obj (ξ.system.family n)

/-- `isoClassStage ξ n` is the image of stage `n` of `ξ` under `toIsoClassULift p`. -/
theorem isoClassStage_eq [Functor.IsFibered.InGroupoids p.op] (ξ : FormalObject p) (n : ℕ) :
    isoClassStage ξ n = (BasedFunctor.toIsoClassULift p).obj (ξ.system.family n) := rfl

/-- Successor transition of `isoClassStage`. -/
def isoClassStageMap [Functor.IsFibered.InGroupoids p.op] (ξ : FormalObject p) (n : ℕ) :
    isoClassStage ξ (n + 1) ⟶ isoClassStage ξ n :=
  (BasedFunctor.toIsoClassULift p).map (ξ.system.stepMap n)

/-- `isoClassStageMap` is the image of the successor transition of `ξ` under
`toIsoClassULift p`. -/
theorem isoClassStageMap_eq [Functor.IsFibered.InGroupoids p.op] (ξ : FormalObject p) (n : ℕ) :
    isoClassStageMap ξ n = (BasedFunctor.toIsoClassULift p).map (ξ.system.stepMap n) := rfl

/-- The mapped inverse-system stages lie over the original base truncations. -/
theorem isoClass_over_obj [Functor.IsFibered.InGroupoids p.op] (ξ : FormalObject p)
    (n : ℕ) :
    (Functor.isoClassProjection p).obj
        (SequentialInverseSystem.family
          (ξ.system ⋙ (BasedFunctor.toIsoClassULift p).toFunctor) n) =
      ξ.base.truncation n :=
  by
    change (Functor.isoClassProjection p).obj
      ((BasedFunctor.toIsoClassULift p).obj (ξ.system.family n)) = _
    exact (BasedFunctor.toIsoClassULift p).w_obj _ |>.trans (ξ.over_obj n)

/-- The mapped successor transitions lift the original base truncation maps. -/
theorem isoClass_over_step [Functor.IsFibered.InGroupoids p.op] (ξ : FormalObject p)
    (n : ℕ) :
    (Functor.isoClassProjection p).IsHomLift (ξ.base.truncationMap n)
      (SequentialInverseSystem.stepMap
        (ξ.system ⋙ (BasedFunctor.toIsoClassULift p).toFunctor) n) :=
  by
    change (Functor.isoClassProjection p).IsHomLift (ξ.base.truncationMap n)
      ((BasedFunctor.toIsoClassULift p).map (ξ.system.stepMap n))
    exact (BasedFunctor.isHomLift_iff (BasedFunctor.toIsoClassULift p) _ _).mpr
      (ξ.over_step n)

/-- The image of a formal object in the Hom-universe lift of fibrewise isomorphism classes. -/
def isoClass [Functor.IsFibered.InGroupoids p.op] (ξ : FormalObject p) :
    FormalObject (Functor.isoClassProjection p) :=
  ⟨ξ.base, ξ.system ⋙ (BasedFunctor.toIsoClassULift p).toFunctor,
    isoClass_over_obj ξ, isoClass_over_step ξ⟩

/-- Mapping a formal object to fibrewise isomorphism classes preserves the complete
local base. -/
theorem isoClass_base [Functor.IsFibered.InGroupoids p.op] (ξ : FormalObject p) :
    (isoClass ξ).base = ξ.base := rfl

/-- Mapping a formal object to fibrewise isomorphism classes whiskers its inverse
system with `toIsoClassULift p`. -/
theorem isoClass_system [Functor.IsFibered.InGroupoids p.op] (ξ : FormalObject p) :
    (isoClass ξ).system = ξ.system ⋙ (BasedFunctor.toIsoClassULift p).toFunctor := rfl

/-- If `φ` represents `ξ`, then `φ ⋙ toIsoClassULift p` represents `isoClass ξ`. -/
theorem isoClass_represents [Functor.IsFibered.InGroupoids p.op] (ξ : FormalObject p)
    (φ : BasedCategory.ofFunctor (CompleteLocalAlgCat.identityProjection ξ.base) ⥤ᵇ
      BasedCategory.ofFunctor p)
    (hφ : Represents ξ φ) :
    Represents (isoClass ξ) (φ ⋙ BasedFunctor.toIsoClassULift p) :=
  by
    obtain ⟨stageIso, over, compat⟩ := hφ
    refine ⟨fun n ↦ (BasedFunctor.toIsoClassULift p).toFunctor.mapIso (stageIso n), ?_, ?_⟩
    · intro n
      exact (BasedFunctor.isHomLift_iff (BasedFunctor.toIsoClassULift p) _ _).mpr (over n)
    · intro n
      change (BasedFunctor.toIsoClassULift p).map
          (φ.map (CompleteLocalAlgCat.identityStageMap ξ.base n)) ≫
            (BasedFunctor.toIsoClassULift p).map (stageIso n).hom =
        (BasedFunctor.toIsoClassULift p).map (stageIso (n + 1)).hom ≫
          (BasedFunctor.toIsoClassULift p).map (ξ.system.stepMap n)
      simpa only [← Functor.map_comp] using
        congrArg (BasedFunctor.toIsoClassULift p).toFunctor.map (compat n)

end FormalObject


variable {p : F ⥤ ArtinianLocalAlgCat Λ k}

namespace FormalObject

/-- Passage to fibrewise isomorphism classes commutes with the differential. -/
theorem differential_isoClass [Functor.IsPredeformationCategory p]
    (ξ : FormalObject p) :
    differential (isoClass ξ) = Functor.isoClassTangentMap p ∘ differential ξ := by
  funext D
  let δ := toDualNumberHom ξ D
  let β := (Functor.IsPreFibered.pullbackMap (over_obj_op ξ 1) δ.op).unop
  let γ := (Functor.IsPreFibered.pullbackMap (over_obj_op (isoClass ξ) 1) δ.op).unop
  have unopLift {G : Type (u + 1)} [Category.{u + 1} G]
      {q : G ⥤ ArtinianLocalAlgCat Λ k} {A B : (ArtinianLocalAlgCat Λ k)ᵒᵖ}
      {x y : Gᵒᵖ} {f : A ⟶ B} {g : x ⟶ y}
      (h : q.op.IsHomLift f g) : q.IsHomLift f.unop g.unop := by
    cases h
    exact IsHomLift.map _ _
  have hβ : p.IsHomLift δ β :=
    unopLift (@Functor.IsCartesian.toIsHomLift _ _ _ _ p.op _ _ _ _ δ.op
      (Functor.IsPreFibered.pullbackMap (over_obj_op ξ 1) δ.op)
      (Functor.IsPreFibered.pullbackMap.IsCartesian (over_obj_op ξ 1) δ.op))
  have hmap : (Functor.isoClassProjection p).IsHomLift δ
      ((BasedFunctor.toIsoClassULift p).map β) :=
    (BasedFunctor.isHomLift_iff (BasedFunctor.toIsoClassULift p) δ β).mpr hβ
  have hγ : (Functor.isoClassProjection p).IsHomLift δ γ :=
    unopLift (@Functor.IsCartesian.toIsHomLift _ _ _ _ (Functor.isoClassProjection p).op
      _ _ _ _ δ.op
      (Functor.IsPreFibered.pullbackMap (over_obj_op (isoClass ξ) 1) δ.op)
      (Functor.IsPreFibered.pullbackMap.IsCartesian (over_obj_op (isoClass ξ) 1) δ.op))
  let s : (Functor.isoClassProjection p).Fiber (ξ.base.truncation 1) :=
    Functor.Fiber.mk (isoClass_over_obj ξ 1)
  let x : p.Fiber (ArtinianLocalAlgCat.dualNumber Λ k) :=
    Functor.Fiber.mk (pushforwardDualNumber_obj ξ D)
  let y : (Functor.isoClassProjection p).Fiber (ArtinianLocalAlgCat.dualNumber Λ k) :=
    Functor.Fiber.mk (pushforwardDualNumber_obj (isoClass ξ) D)
  have hm := @Functor.fiberIsoClassFunctor.map_eq_of_isHomLift _ _ _ _
    (Functor.isoClassProjection p) (Functor.instIsFiberedInGroupoids_isoClassProjection_op p)
    _ _ δ s ((BasedFunctor.toIsoClassULift p).fiberFunctor _ |>.obj x)
    ((BasedFunctor.toIsoClassULift p).map β) hmap
  have hn := @Functor.fiberIsoClassFunctor.map_eq_of_isHomLift _ _ _ _
    (Functor.isoClassProjection p) (Functor.instIsFiberedInGroupoids_isoClassProjection_op p)
    _ _ δ s y γ hγ
  exact hn.symm.trans hm

/-- If a formal object satisfies `BijectiveDifferential`, then so does its image in
the category of fibrewise isomorphism classes. -/
theorem bijectiveDifferential_isoClass [Functor.IsPredeformationCategory p]
    (ξ : FormalObject p) (h : BijectiveDifferential ξ) :
    BijectiveDifferential (isoClass ξ) := by
  unfold BijectiveDifferential
  rw [differential_isoClass]
  exact (Functor.isoClassTangentMap_bijective p).comp h

/-- If `ξ` is a versal formal object of a predeformation category
`p`, then its image `isoClass ξ` in `isoClassProjection p` is versal. -/
instance instIsVersal_isoClass [Functor.IsPredeformationCategory p]
    (ξ : FormalObject p) [IsVersal ξ] : IsVersal (isoClass ξ) :=
  by
    obtain ⟨φ, hφ, hsmooth⟩ := IsVersal.spec ξ
    refine ⟨φ ⋙ BasedFunctor.toIsoClassULift p, isoClass_represents ξ φ hφ, ?_⟩
    exact @BasedFunctor.instIsSmooth_comp Λ k _ _ _ _ _
      (BasedCategory.ofFunctor (CompleteLocalAlgCat.identityProjection ξ.base))
      (BasedCategory.ofFunctor p)
      (BasedCategory.ofFunctor (Functor.isoClassProjection p))
      (elementsProjectionULift_op_inGroupoids _)
      (inferInstanceAs (Functor.IsFibered.InGroupoids p.op))
      (Functor.instIsFiberedInGroupoids_isoClassProjection_op p)
      φ (BasedFunctor.toIsoClassULift p) hsmooth
      (BasedFunctor.instIsSmooth_toIsoClassULift p)

/-- If `ξ` is a hull, then so is its image in the category of fibrewise isomorphism
classes. -/
instance instIsHull_isoClass [Functor.IsPredeformationCategory p]
    (ξ : FormalObject p) [IsHull ξ] : IsHull (isoClass ξ) :=
  { bijective_differential := bijectiveDifferential_isoClass ξ (IsHull.spec ξ) }

/-- If `ξ` is versal and `BijectiveDifferential ξ` holds, then
`isoClass ξ` is a hull of `isoClassProjection p`. -/
theorem isHull_isoClass [Functor.IsPredeformationCategory p]
    (ξ : FormalObject p) [IsVersal ξ] (h : BijectiveDifferential ξ) :
    IsHull (isoClass ξ) :=
  { bijective_differential := bijectiveDifferential_isoClass ξ h }

/-- A predeformation category satisfying Schlessinger's conditions with finite-dimensional
canonical tangent space has a hull after passage to fibrewise isomorphism classes,
provided the residue field is separable over the residue image. -/
theorem exists_isHull_isoClass [Functor.IsPredeformationCategory p]
    [Functor.HasSchlessingerS1 p] [Functor.HasSchlessingerS2 p]
    [FiniteDimensional k
      ((Functor.fiberIsoClassFunctor p).obj (ArtinianLocalAlgCat.dualNumber Λ k))]
    [Algebra.IsSeparable (Algebra.residueImage Λ k) k] :
    ∃ ξ : FormalObject (Functor.isoClassProjection p), IsHull ξ :=
  by
    obtain ⟨ξ, hminimal, hbijective⟩ := exists_isMinimalVersal_bijectiveDifferential (p := p)
    letI := hminimal
    exact ⟨isoClass ξ, isHull_isoClass ξ hbijective⟩

end FormalObject

end
