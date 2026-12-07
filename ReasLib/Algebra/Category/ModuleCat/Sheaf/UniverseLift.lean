module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.UniverseLift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.RingTheory.FreeRing
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v u' v' w'
namespace SheafOfModules.UniverseLift

/-!  The coefficient universe used below is large enough to contain the objects and
the arrows of a site whose carrier is `Type (u + 1)` and whose category lives in
`Type u`.  These certificates are constructive consequences of the usual type and
ring limits; callers therefore do not have to provide endpoint existence data. -/

theorem hasSheafify {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C) : HasSheafify J (Type (u + 1)) := by
  infer_instance

theorem pointwiseRight {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (P : Cᵒᵖ ⥤ Type (u + 1)) :
    F.op.HasPointwiseRightKanExtension P := by
  intro V
  letI : HasLimitsOfShape (StructuredArrow V F.op) (Type (u + 1)) := by
    infer_instance
  infer_instance

/-- Explicit ULift of the supplied ring homomorphism. -/
def ringHom {R S : RingCat.{u}} (f : R ⟶ S) :
    RingCat.of (ULift.{u+1} R) ⟶ RingCat.of (ULift.{u+1} S) :=
  RingCat.ofHom
    { toFun := fun x => ULift.up (f.hom x.down)
      map_zero' := congrArg ULift.up f.hom.map_zero
      map_one' := congrArg ULift.up f.hom.map_one
      map_add' := fun x y => congrArg ULift.up (f.hom.map_add x.down y.down)
      map_mul' := fun x y => congrArg ULift.up (f.hom.map_mul x.down y.down) }

/-- Both ring carriers and ring homomorphisms are the actual ULift data. -/
def ringFunctor : RingCat.{u} ⥤ RingCat.{u + 1} where
  obj R := RingCat.of (ULift.{u+1} R)
  map f := ringHom f
  map_id R := by ext x; rfl
  map_comp f g := by ext x; rfl

/-- Evaluation on the generator of the free ring exhibits underlying sections
as a representable functor, even for limits larger than the ring universe. -/
private def ringForgetIso :
    coyoneda.obj (Opposite.op (RingCat.of (FreeRing PUnit.{u + 1}))) ≅
      CategoryTheory.forget RingCat.{u} :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso
    { toFun := fun f ↦ f.hom (FreeRing.of PUnit.unit)
      invFun := fun r ↦ RingCat.ofHom (FreeRing.lift (fun _ ↦ r))
      left_inv := fun f ↦ by
        apply RingCat.hom_ext
        apply FreeRing.hom_ext
        intro x
        cases x
        exact FreeRing.lift_of _ _
      right_inv := fun r ↦ FreeRing.lift_of _ _ })
    (fun f ↦ by ext g; rfl)

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u})

/-- Lifting the displayed ring sheaf preserves its sheaf law; all carriers
and gluing functions are the ordinary ULift of the given sheaf. -/
theorem ring_isSheaf : Presheaf.IsSheaf J (R.obj ⋙ ringFunctor) := by
  -- Representability supplies preservation without assuming large limits in RingCat.{u}.
  letI : PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget RingCat.{u}) :=
    preservesLimits_of_natIso ringForgetIso
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _
    (CategoryTheory.forget RingCat.{u + 1})]
  change Presheaf.IsSheaf J
    ((R.obj ⋙ CategoryTheory.forget RingCat.{u}) ⋙ uliftFunctor.{u + 1})
  rw [isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_comp_uliftFunctor J
    ((isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf J R.obj
        (CategoryTheory.forget RingCat.{u}) R.property))

def ring : Sheaf J RingCat.{u+1} := ⟨R.obj ⋙ ringFunctor, ring_isSheaf R⟩

instance liftedModule (M : SheafOfModules.{u} R) (V : Cᵒᵖ) :
    Module ((ring R).obj.obj V) (ULift.{u+1} (M.val.obj V)) :=
  inferInstanceAs (Module (ULift.{u+1} (R.obj.obj V)) (ULift.{u+1} (M.val.obj V)))

set_option backward.isDefEq.respectTransparency false in
/-- Lift module carriers, scalar action, restriction and morphisms explicitly. -/
def presheaf (M : SheafOfModules.{u} R) : PresheafOfModules.{u+1} (ring R).obj where
  obj V := ModuleCat.of ((ring R).obj.obj V) (ULift.{u+1} (M.val.obj V))
  map {V W} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((ring R).obj.map f).hom).obj
      (ModuleCat.of ((ring R).obj.obj W) (ULift.{u+1} (M.val.obj W))))
    { toFun := fun x => ULift.up (M.val.map f x.down)
      map_add' := by intros; apply ULift.ext; exact (M.val.map f).hom.map_add _ _
      map_smul' := by intros; apply ULift.ext; exact M.val.map_smul f _ _ }
  map_id V := by
    ext x
    exact congrArg ULift.up (ConcreteCategory.congr_hom (M.val.presheaf.map_id V) x.down)
  map_comp f g := by
    ext x
    exact congrArg ULift.up (M.val.map_comp_apply f g x.down)

/-- The actual lifted additive presheaf is a sheaf by ULift of the given
unique amalgamation; this proposition selects no new module data. -/
theorem module_isSheaf (M : SheafOfModules.{u} R) :
    Presheaf.IsSheaf J (presheaf R M).presheaf := by
  let e : (presheaf R M).presheaf ≅
      M.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u+1} :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)
  apply (Presheaf.isSheaf_of_iso_iff e).mpr
  exact Presheaf.isSheaf_comp_of_isSheaf J M.val.presheaf
    AddCommGrpCat.uliftFunctor M.isSheaf

def obj (M : SheafOfModules.{u} R) : SheafOfModules.{u+1} (ring R) :=
  ⟨presheaf R M, module_isSheaf R M⟩

def map {M N : SheafOfModules.{u} R} (f : M ⟶ N) : obj R M ⟶ obj R N where
  val :=
    { app V := ModuleCat.ofHom
        { toFun := fun x => ULift.up (f.val.app V x.down)
          map_add' := by intros; apply ULift.ext; exact (f.val.app V).hom.map_add _ _
          map_smul' := by intros; apply ULift.ext; exact (f.val.app V).hom.map_smul _ _ }
      naturality := fun g ↦ by
        ext x
        exact congrArg ULift.up (PresheafOfModules.naturality_apply f.val g x.down) }

def functor : SheafOfModules.{u} R ⥤ SheafOfModules.{u+1} (ring R) where
  obj := obj R
  map := map R
  map_id := by intro M; ext V x; rfl
  map_comp := by intro M N P f g; ext V x; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The lift is fully faithful on module morphisms.  The inverse on homs is the
literal `ULift.down` map applied after the lifted morphism to `ULift.up` sections. -/
def fullyFaithfulLift (R : Sheaf J RingCat.{u}) : (functor R).FullyFaithful where
  preimage {M N} f :=
    { val :=
        { app V := ModuleCat.ofHom
            { toFun := fun x => (f.val.app V (ULift.up x)).down
              map_add' := by
                intros x y
                exact congrArg ULift.down ((f.val.app V).hom.map_add (ULift.up x) (ULift.up y))
              map_smul' := by
                intros r x
                exact congrArg ULift.down
                  (map_smul (f.val.app V).hom
                    (show (ring R).obj.obj V from ULift.up r) (ULift.up x)) }
          naturality := by
            intro V W g
            ext x
            exact congrArg (fun k => (k.hom (ULift.up x)).down)
              (f.val.naturality g) } }
  map_preimage f := by
    ext V x
    exact ULift.up_down (f.val.app V x)
  preimage_map f := by
    ext V x
    rfl

/-- The additive sheaf underlying a lifted module is the ordinary coefficient
lift of its original additive sheaf. Both components are identity maps on ULift. -/
def toSheafULiftIso :
    functor R ⋙ toSheaf (ring R) ≅
      toSheaf R ⋙ sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents (fun M =>
    (fullyFaithfulSheafToPresheaf J _).preimageIso
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)))
    (by intro M N f; ext V x; rfl)

/-- Coefficient lifting of additive sheaves preserves finite limits, computed
on the original section carriers. -/
theorem abelianSheafCompose_preservesFiniteLimits :
    PreservesFiniteLimits (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  letI : PreservesFiniteLimits
      (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙ sheafToPresheaf J _) := by
    change PreservesFiniteLimits
      (sheafToPresheaf J AddCommGrpCat.{u} ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u})
    exact comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J _)

/-- ULift of type-valued sheaves preserves finite limits in arbitrary site
and coefficient universes. The sheaf law and all limit maps are supplied by
mathlib's actual ULift functor. -/
theorem typeSheafCompose_preservesFiniteLimits
    {D : Type u'} [Category.{v'} D] (K : GrothendieckTopology D) :
    PreservesFiniteLimits (sheafCompose K uliftFunctor.{w', v}) := by
  letI : PreservesFiniteLimits
      (sheafCompose K uliftFunctor.{w', v} ⋙ sheafToPresheaf K _) := by
    change PreservesFiniteLimits
      (sheafToPresheaf K (Type v) ⋙
        (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w', v})
    exact comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf K _)

/-- Finite limits of module sheaves are detected on their underlying additive
sheaves: evaluate first, then use that the forgetful functor on modules reflects limits. -/
theorem toSheaf_reflectsFiniteLimits
    {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
    (R' : Sheaf J' RingCat.{w'}) : ReflectsFiniteLimits (toSheaf.{v} R') := by
  constructor
  intro I _ _
  constructor
  intro F
  constructor
  intro c hc
  constructor
  apply isLimitOfReflects (forget R')
  apply PresheafOfModules.evaluationJointlyReflectsLimits
  intro V
  apply isLimitOfReflects (forget₂ (ModuleCat.{v} (R'.obj.obj V)) AddCommGrpCat.{v})
  exact isLimitOfPreserves
    (sheafToPresheaf J' AddCommGrpCat.{v} ⋙ (CategoryTheory.evaluation _ _).obj V) hc

/-- The explicit module universe lift is left exact. -/
theorem functor_preservesFiniteLimits : PreservesFiniteLimits (functor R) := by
  letI := abelianSheafCompose_preservesFiniteLimits (J := J)
  letI := toSheaf_reflectsFiniteLimits (ring R)
  letI := comp_preservesFiniteLimits (toSheaf R)
    (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u})
  letI : PreservesFiniteLimits (functor R ⋙ toSheaf (ring R)) :=
    preservesFiniteLimits_of_natIso (toSheafULiftIso R).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (toSheaf (ring R))

/-- No implicit reinterpretation of carriers: sections are literally ULift. -/
theorem obj_carrier (M : SheafOfModules.{u} R) (V : Cᵒᵖ) :
    ((obj R M).val.obj V : Type (u+1)) = ULift.{u+1} (M.val.obj V) := rfl

theorem restriction_up (M : SheafOfModules.{u} R) {V W : Cᵒᵖ} (f : V ⟶ W)
    (x : M.val.obj V) : (obj R M).val.map f (ULift.up x) = ULift.up (M.val.map f x) := rfl

theorem map_up {M N : SheafOfModules.{u} R} (f : M ⟶ N) (V : Cᵒᵖ) (x : M.val.obj V) :
    ((functor R).map f).val.app V (ULift.up x) = ULift.up (f.val.app V x) := rfl

/-- Lifting an already specified presheaf ring map applies ULift to that map. -/
def ringMap {D : Type (u+1)} [Category.{u} D] (F : C ⥤ D)
    {K : GrothendieckTopology D} (T : Sheaf K RingCat.{u})
    (η : F.op ⋙ T.obj ⟶ R.obj) : F.op ⋙ (ring T).obj ⟶ (ring R).obj :=
  Functor.whiskerRight η ringFunctor

end SheafOfModules.UniverseLift

/-! ## Fixed coefficients and arbitrary section universes

This interface changes only section carriers. In particular, taking the lift
universe to be `max u v` embeds sections in universe `w` into `max u v w`,
without changing the ring sheaf or imposing bounds on the site universes.
-/
namespace SheafOfModules.UniverseLift.FixedCoefficients

universe r s t uC vC

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{r})

set_option backward.isDefEq.respectTransparency false in
/-- An epimorphism of module sheaves is locally surjective. Only weak
sheafification and its local bijectivity are needed: the pointwise cokernel
vanishes locally because its sheafification is killed by the epimorphism. -/
theorem isLocallySurjective_of_epi
    [HasWeakSheafify J AddCommGrpCat.{s}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{s}]
    {M N : SheafOfModules.{s} R} (f : M ⟶ N) [Epi f] :
    PresheafOfModules.IsLocallySurjective J f.val := by
  let Q := cokernel f.val
  let p : N.val ⟶ Q := cokernel.π f.val
  let a := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let g : N ⟶ (PresheafOfModules.sheafification (𝟙 R.obj)).obj Q :=
    ⟨p ≫ a.unit.app Q⟩
  have hfg : f ≫ g = 0 := by
    apply SheafOfModules.hom_ext
    change f.val ≫ p ≫ a.unit.app Q = 0
    rw [← Category.assoc, cokernel.condition, zero_comp]
  have hg : g = 0 := (cancel_epi f).mp (by simpa using hfg)
  have hp : p ≫ a.unit.app Q = 0 := congrArg SheafOfModules.Hom.val hg
  constructor
  intro X y
  have hy : (CategoryTheory.toSheafify J Q.presheaf).app (Opposite.op X)
      (p.app (Opposite.op X) y) =
      (CategoryTheory.toSheafify J Q.presheaf).app (Opposite.op X) 0 := by
    have hp' : (PresheafOfModules.toPresheaf R.obj).map p ≫
        CategoryTheory.toSheafify J Q.presheaf = 0 := by
      simpa only [a, Functor.map_comp,
        PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app,
        Functor.map_zero] using congrArg (PresheafOfModules.toPresheaf R.obj).map hp
    have h := ConcreteCategory.congr_hom (congr_app hp' (Opposite.op X)) y
    change (CategoryTheory.toSheafify J Q.presheaf).app (Opposite.op X)
      (p.app (Opposite.op X) y) = 0 at h
    simpa only [map_zero] using h
  refine J.superset_covering ?_
    (Presheaf.equalizerSieve_mem J (CategoryTheory.toSheafify J Q.presheaf) _ _ hy)
  intro Y i hi
  have he : (ShortComplex.mk f.val p (cokernel.condition f.val)).Exact :=
    ShortComplex.exact_cokernel f.val
  have he' := he.map (PresheafOfModules.evaluation R.obj (Opposite.op Y))
  apply (ShortComplex.moduleCat_exact_iff _).mp he'
  change p.app (Opposite.op Y) (N.val.map i.op y) = 0
  rw [PresheafOfModules.naturality_apply p i.op y]
  change Q.map i.op (p.app (Opposite.op X) y) = Q.map i.op 0 at hi
  exact hi.trans (map_zero _)

/-- The additive presheaf of the fixed-coefficient lift is the ordinary
additive ULift. This comparison has identity components on lifted sections. -/
def underlyingPresheafIso (M : PresheafOfModules.{s} R.obj) :
    ((PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).obj M).presheaf ≅
      M.presheaf ⋙ AddCommGrpCat.uliftFunctor.{t, s} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- Transport the sheaf condition without lifting the coefficients. -/
theorem isSheaf (M : PresheafOfModules.{s} R.obj)
    (hM : Presheaf.IsSheaf J M.presheaf) :
    Presheaf.IsSheaf J
      ((PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).obj M).presheaf := by
  apply (Presheaf.isSheaf_of_iso_iff (underlyingPresheafIso.{r, s, t} R M)).mpr
  exact Presheaf.isSheaf_comp_of_isSheaf J M.presheaf
    AddCommGrpCat.uliftFunctor hM

/-- Lift the sections of a module sheaf, keeping the given ring sheaf fixed. -/
def functor : SheafOfModules.{s} R ⥤ SheafOfModules.{max s t} R where
  obj M := ⟨(PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).obj M.val,
    isSheaf R M.val M.isSheaf⟩
  map f := ⟨(PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).map f.val⟩
  map_id M := by ext X x; rfl
  map_comp f g := by ext X x; rfl

/-- Descent on sheaf morphisms uses the existing explicit presheaf descent. -/
def homDown {M N : SheafOfModules.{s} R}
    (f : (functor.{r, s, t} R).obj M ⟶ (functor.{r, s, t} R).obj N) : M ⟶ N :=
  ⟨PresheafOfModules.UniverseLift.homDown R.obj f.val⟩

/-- The two inverse laws are inherited from the presheaf lift. -/
def fullyFaithfulFunctor : (functor.{r, s, t} R).FullyFaithful where
  preimage := homDown R
  map_preimage f := by
    apply SheafOfModules.hom_ext
    exact (PresheafOfModules.UniverseLift.fullyFaithfulFunctor R.obj).map_preimage f.val
  preimage_map f := by
    apply SheafOfModules.hom_ext
    exact (PresheafOfModules.UniverseLift.fullyFaithfulFunctor R.obj).preimage_map f.val

instance : (functor.{r, s, t} R).Full := (fullyFaithfulFunctor R).full
instance : (functor.{r, s, t} R).Faithful := (fullyFaithfulFunctor R).faithful

/-- Carrier lifting respects addition on the given component functions. -/
instance functor_additive : (functor.{r, s, t} R).Additive where
  map_add := by intros; ext X x; rfl

/-- The underlying additive sheaf comparison is the identity on lifted sections. -/
def toSheafULiftIso :
    functor.{r, s, t} R ⋙ toSheaf R ≅
      toSheaf R ⋙ sheafCompose J AddCommGrpCat.uliftFunctor.{t, s} :=
  NatIso.ofComponents (fun M =>
    (fullyFaithfulSheafToPresheaf J _).preimageIso
      (underlyingPresheafIso.{r, s, t} R M.val))
    (by intro M N f; ext X x; rfl)

/-- Finite limits of the carrier lift are computed on the original sections;
no bound on the object universe of the site is required. -/
theorem functor_preservesFiniteLimits :
    PreservesFiniteLimits (functor.{r, s, t} R) := by
  letI : PreservesFiniteLimits
      (sheafCompose J AddCommGrpCat.uliftFunctor.{t, s} ⋙ sheafToPresheaf J _) := by
    change PreservesFiniteLimits
      (sheafToPresheaf J AddCommGrpCat.{s} ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{t, s})
    exact comp_preservesFiniteLimits _ _
  letI : PreservesFiniteLimits (sheafCompose J AddCommGrpCat.uliftFunctor.{t, s}) :=
    preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J _)
  letI : ReflectsFiniteLimits (toSheaf.{max s t} R) :=
    UniverseLift.toSheaf_reflectsFiniteLimits R
  letI : PreservesFiniteLimits
      (toSheaf R ⋙ sheafCompose J AddCommGrpCat.uliftFunctor.{t, s}) :=
    comp_preservesFiniteLimits _ _
  letI : PreservesFiniteLimits (functor.{r, s, t} R ⋙ toSheaf R) :=
    preservesFiniteLimits_of_natIso (toSheafULiftIso.{r, s, t} R).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (toSheaf R)

/-- Epimorphisms remain locally surjective after literal carrier lifting.
Only sheafification in the original section universe is used. -/
theorem functor_preservesEpimorphisms
    [HasWeakSheafify J AddCommGrpCat.{s}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{s}] :
    (functor.{r, s, t} R).PreservesEpimorphisms where
  preserves {M N} f _ := by
    letI := isLocallySurjective_of_epi R f
    letI : Sheaf.IsLocallySurjective
        ((toSheaf R).map ((functor.{r, s, t} R).map f)) := by
      constructor
      intro X y
      apply J.superset_covering _
        (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R.obj).map f.val) y.down)
      rintro Y a ⟨x, hx⟩
      exact ⟨ULift.up x, ULift.ext _ _ hx⟩
    exact (toSheaf R).epi_of_epi_map inferInstance

/-- Exactness of the fixed-coefficient carrier lift: local surjectivity gives
epimorphisms, while sectionwise limits give kernels. -/
theorem functor_preservesHomology
    [HasSheafify J AddCommGrpCat.{s}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{s}]
    [HasSheafify J AddCommGrpCat.{max s t}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max s t}] :
    (functor.{r, s, t} R).PreservesHomology := by
  letI := functor_preservesFiniteLimits.{r, s, t} R
  letI := functor_preservesEpimorphisms.{r, s, t} R
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Evaluation commutes with lifting by the identity on lifted modules. -/
def evaluationIso (X : Cᵒᵖ) :
    functor.{r, s, t} R ⋙ SheafOfModules.evaluation R X ≅
      SheafOfModules.evaluation R X ⋙ ModuleCat.uliftFunctor.{t, s} (R.obj.obj X) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

@[simp]
theorem obj_carrier (M : SheafOfModules.{s} R) (X : Cᵒᵖ) :
    (((functor.{r, s, t} R).obj M).val.obj X : Type (max s t)) =
      ULift.{t} (M.val.obj X) := rfl

@[simp]
theorem restriction_up (M : SheafOfModules.{s} R) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : M.val.obj X) :
    ((functor.{r, s, t} R).obj M).val.map f (ULift.up x) =
      ULift.up (M.val.map f x) := rfl

@[simp]
theorem map_up {M N : SheafOfModules.{s} R} (f : M ⟶ N) (X : Cᵒᵖ)
    (x : M.val.obj X) :
    ((functor.{r, s, t} R).map f).val.app X (ULift.up x) =
      ULift.up (f.val.app X x) := rfl

@[simp]
theorem homDown_app {M N : SheafOfModules.{s} R}
    (f : (functor.{r, s, t} R).obj M ⟶ (functor.{r, s, t} R).obj N)
    (X : Cᵒᵖ) (x : M.val.obj X) :
    (homDown R f).val.app X x = (f.val.app X (ULift.up x)).down := rfl

/-- The section lift also reflects the sheaf condition. Full faithfulness is
used here only to reflect limits, not to claim that a large object descends. -/
theorem isSheaf_of_lift (M : PresheafOfModules.{s} R.obj)
    (hM : Presheaf.IsSheaf J
      ((PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).obj M).presheaf) :
    Presheaf.IsSheaf J M.presheaf := by
  apply Presheaf.isSheaf_of_isSheaf_comp J M.presheaf
    AddCommGrpCat.uliftFunctor.{t, s}
  exact (Presheaf.isSheaf_of_iso_iff (underlyingPresheafIso.{r, s, t} R M)).mp hM

section Shrink

variable (M : SheafOfModules.{max s t} R) [∀ X, Small.{s} (M.val.obj X)]

/-- The pointwise shrink is a sheaf: its lift is isomorphic to the supplied
large sheaf by the actual `Shrink.linearEquiv` maps. -/
theorem shrink_isSheaf : Presheaf.IsSheaf J
    (PresheafOfModules.UniverseLift.shrinkObj.{r, s, t} R.obj M.val).presheaf := by
  apply isSheaf_of_lift.{r, s, t} R
  exact (Presheaf.isSheaf_of_iso_iff
    ((PresheafOfModules.toPresheaf R.obj).mapIso
      (PresheafOfModules.UniverseLift.liftShrinkIso.{r, s, t} R.obj M.val))).mpr M.isSheaf

/-- Descend a pointwise-small module sheaf, including its restrictions and
scalar actions. The smallness certificates are required explicitly. -/
def shrinkObj : SheafOfModules.{s} R :=
  ⟨PresheafOfModules.UniverseLift.shrinkObj.{r, s, t} R.obj M.val,
    shrink_isSheaf R M⟩

/-- The lift of the descended sheaf recovers the original sheaf. Neither
direction is selected from an unproved essential-surjectivity assertion. -/
def liftShrinkIso : (functor.{r, s, t} R).obj (shrinkObj R M) ≅ M :=
  (SheafOfModules.fullyFaithfulForget R).preimageIso
    (PresheafOfModules.UniverseLift.liftShrinkIso.{r, s, t} R.obj M.val)

@[simp]
theorem liftShrinkIso_hom_app (X : Cᵒᵖ)
    (x : ((functor.{r, s, t} R).obj (shrinkObj R M)).val.obj X) :
    (liftShrinkIso R M).hom.val.app X x = (equivShrink (M.val.obj X)).symm x.down := rfl

@[simp]
theorem liftShrinkIso_inv_app (X : Cᵒᵖ) (x : M.val.obj X) :
    (liftShrinkIso R M).inv.val.app X x = ULift.up (equivShrink (M.val.obj X) x) := rfl

/-- Shrink a morphism by conjugating with the same section equivalences. -/
def shrinkMap {M N : SheafOfModules.{max s t} R}
    [∀ X, Small.{s} (M.val.obj X)] [∀ X, Small.{s} (N.val.obj X)] (f : M ⟶ N) :
    shrinkObj R M ⟶ shrinkObj R N :=
  ⟨PresheafOfModules.UniverseLift.shrinkMap R.obj f.val⟩

@[reassoc]
theorem liftShrinkIso_naturality {M N : SheafOfModules.{max s t} R}
    [∀ X, Small.{s} (M.val.obj X)] [∀ X, Small.{s} (N.val.obj X)] (f : M ⟶ N) :
    (functor.{r, s, t} R).map (shrinkMap R f) ≫ (liftShrinkIso R N).hom =
      (liftShrinkIso R M).hom ≫ f := by
  apply SheafOfModules.hom_ext
  exact PresheafOfModules.UniverseLift.liftShrinkIso_naturality R.obj f.val

@[simp]
theorem shrinkMap_id : shrinkMap R (𝟙 M) = 𝟙 (shrinkObj R M) := by
  apply SheafOfModules.hom_ext
  exact PresheafOfModules.UniverseLift.shrinkMap_id R.obj M.val

@[reassoc]
theorem shrinkMap_comp {M N P : SheafOfModules.{max s t} R}
    [∀ X, Small.{s} (M.val.obj X)] [∀ X, Small.{s} (N.val.obj X)]
    [∀ X, Small.{s} (P.val.obj X)] (f : M ⟶ N) (g : N ⟶ P) :
    shrinkMap R (f ≫ g) = shrinkMap R f ≫ shrinkMap R g := by
  apply SheafOfModules.hom_ext
  exact PresheafOfModules.UniverseLift.shrinkMap_comp R.obj f.val g.val

end Shrink

/-- A subobject of a pointwise-small sheaf has pointwise-small sections.
Evaluation preserves monomorphisms, so no smallness of the site is needed. -/
theorem small_sections_of_mono {M N : SheafOfModules.{max s t} R}
    (f : M ⟶ N) [Mono f] [∀ X, Small.{s} (N.val.obj X)] (X : Cᵒᵖ) :
    Small.{s} (M.val.obj X) := by
  have hf : Function.Injective (f.val.app X) :=
    (ModuleCat.mono_iff_injective ((evaluation R X).map f)).mp inferInstance
  exact small_of_injective hf

/-- An injective sheaf in the original section universe extends across every
upper-universe monomorphism with pointwise-small target. The source descends
by injectivity on sections, and both comparisons use the specified shrink maps.
This does not assert that an arbitrary upper-universe sheaf is small. -/
theorem factors_of_small {I : SheafOfModules.{s} R} [Injective I]
    {M N : SheafOfModules.{max s t} R}
    (g : M ⟶ (functor.{r, s, t} R).obj I) (f : M ⟶ N) [Mono f]
    [∀ X, Small.{s} (N.val.obj X)] :
    ∃ h : N ⟶ (functor.{r, s, t} R).obj I, f ≫ h = g := by
  letI (X : Cᵒᵖ) : Small.{s} (M.val.obj X) := small_sections_of_mono R f X
  let F := functor.{r, s, t} R
  let eM := liftShrinkIso.{r, s, t} R M
  let eN := liftShrinkIso.{r, s, t} R N
  let a := shrinkMap.{r, s, t} R f
  have ha : F.map a = eM.hom ≫ f ≫ eN.inv := by
    apply (cancel_mono eN.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact liftShrinkIso_naturality R f
  haveI : Mono (F.map a) := by
    rw [ha]
    infer_instance
  haveI : Mono a := F.mono_of_mono_map inferInstance
  let b := homDown.{r, s, t} R (eM.hom ≫ g)
  obtain ⟨h, hh⟩ := Injective.factors b a
  refine ⟨eN.inv ≫ F.map h, ?_⟩
  apply (cancel_epi eM.hom).mp
  calc
    eM.hom ≫ (f ≫ (eN.inv ≫ F.map h)) = F.map a ≫ F.map h := by
      rw [ha]
      simp only [Category.assoc]
    _ = F.map (a ≫ h) := (F.map_comp a h).symm
    _ = F.map b := congrArg F.map hh
    _ = eM.hom ≫ g := (fullyFaithfulFunctor.{r, s, t} R).map_preimage _

/-- A pointwise-small separator suffices for carrier lifting to preserve
injective objects. The Grothendieck-category criterion tests only subobjects
of this separator, so `factors_of_small` supplies every required extension.
The separator and its size bound are hypotheses, not selected data. -/
theorem functor_preservesInjectives_of_small_separator
    [Abelian (SheafOfModules.{max s t} R)]
    [IsGrothendieckAbelian.{w'} (SheafOfModules.{max s t} R)]
    (G : SheafOfModules.{max s t} R) [∀ X, Small.{s} (G.val.obj X)]
    (hG : IsSeparator G) :
    (functor.{r, s, t} R).PreservesInjectiveObjects where
  injective_obj {I} hI := by
    letI := hI
    rw [injective_iff_rlp_monomorphisms_zero,
      ← IsGrothendieckAbelian.generatingMonomorphisms_rlp hG]
    rintro A B f ⟨K⟩
    constructor
    intro g k sq
    obtain ⟨h, hh⟩ := factors_of_small.{r, s, t} R g K.arrow
    refine ⟨⟨{ l := h, fac_left := hh, fac_right := ?_ }⟩⟩
    exact (isZero_zero _).eq_of_tgt _ _

section Sheafification

variable [HasWeakSheafify J AddCommGrpCat.{s}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{s}]
  [HasWeakSheafify J AddCommGrpCat.{max s t}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max s t}]

omit [HasWeakSheafify J AddCommGrpCat.{s}]
  [HasWeakSheafify J AddCommGrpCat.{max s t}] in
set_option backward.isDefEq.respectTransparency false in
/-- Literal lifting preserves local bijectivity, hence additive sheafification,
without a bound on either universe of the site. -/
theorem additiveLift_preservesSheafification :
    J.PreservesSheafification AddCommGrpCat.uliftFunctor.{t, s} := by
  constructor
  intro P Q f hf
  letI : Presheaf.IsLocallyInjective J f := hf.isLocallyInjective
  letI : Presheaf.IsLocallySurjective J f := hf.isLocallySurjective
  let g := Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{t, s}
  haveI : Presheaf.IsLocallyInjective J g := by
    constructor
    intro X x y h
    have h' : f.app X x.down = f.app X y.down := congrArg ULift.down h
    apply J.superset_covering _ (Presheaf.equalizerSieve_mem J f x.down y.down h')
    intro Y a ha
    exact ULift.ext _ _ ha
  haveI : Presheaf.IsLocallySurjective J g := by
    constructor
    intro X y
    apply J.superset_covering _ (Presheaf.imageSieve_mem J f y.down)
    rintro Y a ⟨x, hx⟩
    exact ⟨ULift.up x, ULift.ext _ _ hx⟩
  exact J.W_of_isLocallyBijective g

/-- The module comparison is the transpose of the literal lift of the original
sheafification unit. Its source and target, and its normalization, are specified. -/
def sheafificationComparison (P : PresheafOfModules.{s} R.obj) :
    (PresheafOfModules.sheafification.{max s t} (𝟙 R.obj)).obj
        ((PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).obj P) ⟶
      (functor.{r, s, t} R).obj
        ((PresheafOfModules.sheafification.{s} (𝟙 R.obj)).obj P) :=
  (PresheafOfModules.sheafificationHomEquiv.{max s t} (𝟙 R.obj)).symm
    ((PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).map
      ((PresheafOfModules.sheafificationAdjunction.{s} (𝟙 R.obj)).unit.app P))

set_option backward.isDefEq.respectTransparency false in
/-- The underlying comparison is the additive sheafification/lift comparison.
Invertibility follows from local bijectivity, not full faithfulness of the lift. -/
theorem sheafificationComparison_isIso (P : PresheafOfModules.{s} R.obj) :
    IsIso (sheafificationComparison.{r, s, t} R P) := by
  letI := additiveLift_preservesSheafification.{s, t} (J := J)
  rw [← isIso_iff_of_reflects_iso _ (toSheaf R)]
  change IsIso ((toSheaf R).map
    ((PresheafOfModules.sheafificationHomEquiv.{max s t} (𝟙 R.obj)).symm _))
  rw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  change IsIso ((sheafComposeNatTrans J AddCommGrpCat.uliftFunctor.{t, s}
    (sheafificationAdjunction J AddCommGrpCat.{s})
    (sheafificationAdjunction J AddCommGrpCat.{max s t})).app P.presheaf)
  infer_instance

/-- Sheafification of lifted sections has an actual inverse comparison with
the lift of the original sheafification. The isomorphism certificate is proved. -/
def sheafificationIso (P : PresheafOfModules.{s} R.obj) :
    (PresheafOfModules.sheafification.{max s t} (𝟙 R.obj)).obj
        ((PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).obj P) ≅
      (functor.{r, s, t} R).obj
        ((PresheafOfModules.sheafification.{s} (𝟙 R.obj)).obj P) := by
  letI := sheafificationComparison_isIso.{r, s, t} R P
  exact asIso (sheafificationComparison.{r, s, t} R P)

@[reassoc]
theorem sheafificationIso_unit (P : PresheafOfModules.{s} R.obj) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        ((PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).obj P) ≫
        (sheafificationIso.{r, s, t} R P).hom.val =
      (PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).map
        ((PresheafOfModules.sheafificationAdjunction.{s} (𝟙 R.obj)).unit.app P) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem sheafificationIso_inv_unit (P : PresheafOfModules.{s} R.obj) :
    (PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).map
        ((PresheafOfModules.sheafificationAdjunction.{s} (𝟙 R.obj)).unit.app P) ≫
        (sheafificationIso.{r, s, t} R P).inv.val =
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        ((PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).obj P) := by
  rw [← sheafificationIso_unit, Category.assoc]
  change _ ≫ ((sheafificationIso.{r, s, t} R P).hom ≫
    (sheafificationIso.{r, s, t} R P).inv).val = _
  rw [Iso.hom_inv_id]
  exact Category.comp_id _

/-- A size bound for the actual large sheafification, obtained from the proved
comparison with the small sheafification. No smallness certificate is assumed. -/
theorem small_sheafification_lift (P : PresheafOfModules.{s} R.obj) (X : Cᵒᵖ) :
    Small.{s} (((PresheafOfModules.sheafification.{max s t} (𝟙 R.obj)).obj
      ((PresheafOfModules.UniverseLift.functor.{r, s, t} R.obj).obj P)).val.obj X) := by
  let e := (SheafOfModules.evaluation R X).mapIso (sheafificationIso.{r, s, t} R P)
  letI : Small.{s} ((SheafOfModules.evaluation R X).obj
      ((functor.{r, s, t} R).obj
        ((PresheafOfModules.sheafification.{s} (𝟙 R.obj)).obj P))) := by
    change Small.{s} (ULift.{t}
      (((PresheafOfModules.sheafification.{s} (𝟙 R.obj)).obj P).val.obj X))
    infer_instance
  exact small_of_injective (f := e.hom) ((ConcreteCategory.bijective_of_isIso e.hom).1)

end Sheafification

section Pushforward

universe uD vD

variable {R} {D : Type uD} [Category.{vD} D] {K : GrothendieckTopology D}
  {F : C ⥤ D} [F.IsContinuous J K] {S : Sheaf J RingCat.{r}}
  {T : Sheaf K RingCat.{r}}
  (f : S ⟶ (F.sheafPushforwardContinuous RingCat.{r} J K).obj T)

/-- Pushforward commutes with the literal section lift, including its scalar
action. The comparison is the identity on `ULift` carriers. -/
def pushforwardIso :
    pushforward.{s} f ⋙ functor.{r, s, t} S ≅
      functor.{r, s, t} T ⋙ pushforward.{max s t} f :=
  NatIso.ofComponents (fun N ↦ (SheafOfModules.fullyFaithfulForget S).preimageIso
    ((PresheafOfModules.UniverseLift.pushforwardIso.{r, s, t} f.hom).app N.val))
    (by intro M N a; ext X x; rfl)

variable [(pushforward.{s} f).IsRightAdjoint]
  [(pushforward.{max s t} f).IsRightAdjoint]

/-- The universe comparison is the transpose of the lifted original unit. -/
def pullbackComparison (M : SheafOfModules.{s} S) :
    (pullback.{max s t} f).obj ((functor.{r, s, t} S).obj M) ⟶
      (functor.{r, s, t} T).obj ((pullback.{s} f).obj M) :=
  ((pullbackPushforwardAdjunction.{max s t} f).homEquiv _ _).symm
    ((functor.{r, s, t} S).map ((pullbackPushforwardAdjunction.{s} f).unit.app M) ≫
      (pushforwardIso.{r, s, t} f).hom.app ((pullback.{s} f).obj M))

@[reassoc]
theorem unit_pullbackComparison (M : SheafOfModules.{s} S) :
    (pullbackPushforwardAdjunction.{max s t} f).unit.app ((functor.{r, s, t} S).obj M) ≫
        (pushforward.{max s t} f).map (pullbackComparison.{r, s, t} f M) =
      (functor.{r, s, t} S).map ((pullbackPushforwardAdjunction.{s} f).unit.app M) ≫
        (pushforwardIso.{r, s, t} f).hom.app ((pullback.{s} f).obj M) :=
  ((pullbackPushforwardAdjunction.{max s t} f).homEquiv _ _).apply_symm_apply _

@[simp]
theorem pullbackComparison_unit_app (M : SheafOfModules.{s} S) (X : Cᵒᵖ)
    (m : M.val.obj X) :
    (pullbackComparison.{r, s, t} f M).val.app (F.op.obj X)
      (((pullbackPushforwardAdjunction.{max s t} f).unit.app
        ((functor.{r, s, t} S).obj M)).val.app X (ULift.up m)) =
      ULift.up (((pullbackPushforwardAdjunction.{s} f).unit.app M).val.app X m) :=
  congrArg (fun a ↦ a.val.app X (ULift.up m)) (unit_pullbackComparison f M)

/-- Descent into an already specified small target uses the two adjunctions
and the explicit `ULift.down` map on homs. -/
def pullbackComparisonDesc {M : SheafOfModules.{s} S} {N : SheafOfModules.{s} T}
    (h : (pullback.{max s t} f).obj ((functor.{r, s, t} S).obj M) ⟶
      (functor.{r, s, t} T).obj N) : (pullback.{s} f).obj M ⟶ N :=
  ((pullbackPushforwardAdjunction.{s} f).homEquiv _ _).symm
    (homDown S (((pullbackPushforwardAdjunction.{max s t} f).homEquiv _ _ h) ≫
      (pushforwardIso.{r, s, t} f).inv.app N))

@[reassoc]
theorem pullbackComparisonDesc_fac {M : SheafOfModules.{s} S} {N : SheafOfModules.{s} T}
    (h : (pullback.{max s t} f).obj ((functor.{r, s, t} S).obj M) ⟶
      (functor.{r, s, t} T).obj N) :
    pullbackComparison.{r, s, t} f M ≫
      (functor.{r, s, t} T).map (pullbackComparisonDesc.{r, s, t} f h) = h := by
  have he := ((pullbackPushforwardAdjunction.{s} f).homEquiv _ _).apply_symm_apply
    (homDown S (((pullbackPushforwardAdjunction.{max s t} f).homEquiv _ _ h) ≫
      (pushforwardIso.{r, s, t} f).inv.app N))
  rw [Adjunction.homEquiv_unit] at he
  apply ((pullbackPushforwardAdjunction.{max s t} f).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  ext X x
  rcases x with ⟨m⟩
  change ULift.up ((pullbackComparisonDesc.{r, s, t} f h).val.app (F.op.obj X)
    ((pullbackComparison.{r, s, t} f M).val.app (F.op.obj X)
      (((pullbackPushforwardAdjunction.{max s t} f).unit.app
        ((functor.{r, s, t} S).obj M)).val.app X (ULift.up m))).down) = _
  rw [pullbackComparison_unit_app]
  have hh := congrArg (fun a ↦ a.val.app X m) he
  change (pullbackComparisonDesc.{r, s, t} f h).val.app (F.op.obj X)
    (((pullbackPushforwardAdjunction.{s} f).unit.app M).val.app X m) =
    (h.val.app (F.op.obj X)
      (((pullbackPushforwardAdjunction.{max s t} f).unit.app
        ((functor.{r, s, t} S).obj M)).val.app X (ULift.up m))).down at hh
  exact (congrArg ULift.up hh).trans (ULift.up_down _)

@[simp]
theorem pullbackComparisonDesc_map {M : SheafOfModules.{s} S} {N : SheafOfModules.{s} T}
    (g : (pullback.{s} f).obj M ⟶ N) :
    pullbackComparisonDesc.{r, s, t} f
      (pullbackComparison.{r, s, t} f M ≫ (functor.{r, s, t} T).map g) = g := by
  apply ((pullbackPushforwardAdjunction.{s} f).homEquiv _ _).injective
  rw [pullbackComparisonDesc, Equiv.apply_symm_apply]
  simp only [Adjunction.homEquiv_unit]
  ext X m
  change (((functor.{r, s, t} T).map g).val.app (F.op.obj X)
    ((pullbackComparison.{r, s, t} f M).val.app (F.op.obj X)
      (((pullbackPushforwardAdjunction.{max s t} f).unit.app
        ((functor.{r, s, t} S).obj M)).val.app X (ULift.up m)))).down = _
  rw [pullbackComparison_unit_app]
  rfl

variable (M : SheafOfModules.{s} S)
  [∀ X, Small.{s}
    (((pullback.{max s t} f).obj ((functor.{r, s, t} S).obj M)).val.obj X)]

/-- With actual pointwise smallness, descend the large pullback itself and
transpose its recovery map. This supplies an inverse to the specified comparison. -/
def pullbackComparisonInvOfSmall :
    (functor.{r, s, t} T).obj ((pullback.{s} f).obj M) ⟶
      (pullback.{max s t} f).obj ((functor.{r, s, t} S).obj M) :=
  (functor.{r, s, t} T).map (pullbackComparisonDesc.{r, s, t} f
      (liftShrinkIso.{r, s, t} T
        ((pullback.{max s t} f).obj ((functor.{r, s, t} S).obj M))).inv) ≫
    (liftShrinkIso.{r, s, t} T
      ((pullback.{max s t} f).obj ((functor.{r, s, t} S).obj M))).hom

@[reassoc (attr := simp)]
theorem pullbackComparison_hom_inv_id :
    pullbackComparison.{r, s, t} f M ≫ pullbackComparisonInvOfSmall f M = 𝟙 _ := by
  rw [pullbackComparisonInvOfSmall, ← Category.assoc, pullbackComparisonDesc_fac,
    Iso.inv_hom_id]

@[reassoc (attr := simp)]
theorem pullbackComparison_inv_hom_id :
    pullbackComparisonInvOfSmall.{r, s, t} f M ≫ pullbackComparison f M = 𝟙 _ := by
  let e := liftShrinkIso.{r, s, t} T
    ((pullback.{max s t} f).obj ((functor.{r, s, t} S).obj M))
  let d := pullbackComparisonDesc.{r, s, t} f e.inv
  let k := homDown.{r, s, t} T (e.hom ≫ pullbackComparison.{r, s, t} f M)
  have hk : (functor.{r, s, t} T).map k = e.hom ≫ pullbackComparison f M :=
    (fullyFaithfulFunctor.{r, s, t} T).map_preimage _
  have h : pullbackComparison f M ≫ (functor.{r, s, t} T).map (d ≫ k) =
      pullbackComparison f M ≫ (functor.{r, s, t} T).map (𝟙 _) := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, pullbackComparisonDesc_fac,
      hk, Iso.inv_hom_id_assoc, CategoryTheory.Functor.map_id, Category.comp_id]
  have hdk : d ≫ k = 𝟙 _ :=
    (pullbackComparisonDesc_map.{r, s, t} f (d ≫ k)).symm.trans
      ((congrArg (pullbackComparisonDesc.{r, s, t} f) h).trans
        (pullbackComparisonDesc_map.{r, s, t} f (𝟙 _)))
  change (functor.{r, s, t} T).map d ≫ e.hom ≫ pullbackComparison f M = 𝟙 _
  rw [← hk, ← CategoryTheory.Functor.map_comp, hdk, CategoryTheory.Functor.map_id]

/-- Smallness is what turns Hom descent into object descent. Both inverse
laws refer to the original, unit-normalized comparison. -/
def pullbackComparisonIsoOfSmall :
    (pullback.{max s t} f).obj ((functor.{r, s, t} S).obj M) ≅
      (functor.{r, s, t} T).obj ((pullback.{s} f).obj M) where
  hom := pullbackComparison.{r, s, t} f M
  inv := pullbackComparisonInvOfSmall.{r, s, t} f M
  hom_inv_id := pullbackComparison_hom_inv_id.{r, s, t} f M
  inv_hom_id := pullbackComparison_inv_hom_id.{r, s, t} f M

/-- The constructed inverse also preserves the specified adjunction units. -/
@[reassoc]
theorem pullbackComparisonIsoOfSmall_inv_unit :
    ((functor.{r, s, t} S).map ((pullbackPushforwardAdjunction.{s} f).unit.app M) ≫
      (pushforwardIso.{r, s, t} f).hom.app ((pullback.{s} f).obj M)) ≫
        (pushforward.{max s t} f).map (pullbackComparisonIsoOfSmall.{r, s, t} f M).inv =
      (pullbackPushforwardAdjunction.{max s t} f).unit.app ((functor.{r, s, t} S).obj M) := by
  erw [← unit_pullbackComparison.{r, s, t} f M, Category.assoc,
    ← CategoryTheory.Functor.map_comp]
  change _ ≫ (pushforward.{max s t} f).map
    ((pullbackComparisonIsoOfSmall.{r, s, t} f M).hom ≫
      (pullbackComparisonIsoOfSmall.{r, s, t} f M).inv) = _
  rw [Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

end Pushforward

end SheafOfModules.UniverseLift.FixedCoefficients
