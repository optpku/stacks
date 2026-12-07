module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.LogPole.ResidueSequence
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.DifferentialGraded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Multiplication
public import ReasLib.Algebra.Homology.Embedding.UpNatMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.RingedSpace.DeRham.LogPole.Canonical

/-- The local logarithmic generator, regarded before restriction of scalars as a section of
`Ω^p_[X/S] ⊗ 𝒪_X(Y)`. -/
noncomputable def formGeneratorSection {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] : ∀ (p : ℕ) (g : Generator f i p),
      (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom p)
        (poleLine i)).val.obj (Opposite.op (generatorOpen f i p g))
  | 0, g =>
      ((((ρ_ (RingedSpace.DeRham.form f.toLRSHom.toShHom 0)).inv ≫
        tensorHom (𝟙 _) (poleUnitSectionHom i))).val.app (Opposite.op g.1)).hom g.2
  | p + 1, Sum.inl g =>
      ((((ρ_ (RingedSpace.DeRham.form f.toLRSHom.toShHom (p + 1))).inv ≫
        tensorHom (𝟙 _) (poleUnitSectionHom i))).val.app (Opposite.op g.1)).hom g.2
  | p + 1, Sum.inr g =>
      SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op g.1)
        (dlogNumeratorSection f i p g) g.2.2.1

/-- The generated subobject of simple-pole forms containing the ordinary and `dlog`
generators. -/
noncomputable def formSubobject {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    Subobject (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom p) (poleLine i)) :=
  SheafOfModules.Subobject.generatedBySections _ (generatorOpen f i p)
    (formGeneratorSection f i p)

/-- The `𝒪_X`-module sheaf `Ω^p_[X/S](log Y)`. -/
noncomputable abbrev form {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) : X.Modules :=
  Subobject.underlying.obj (formSubobject f i p)

/-- The inclusion of logarithmic forms into forms with a simple pole. -/
noncomputable def formInclusion {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    form f i p ⟶ tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom p) (poleLine i) :=
  (formSubobject f i p).arrow

instance formInclusion_mono {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) : Mono (formInclusion f i p) :=
  inferInstanceAs (Mono (formSubobject f i p).arrow)

/-- The ordinary relative `p`-forms map to simple-pole forms by multiplication with the
canonical section of `𝒪_X(Y)`. -/
noncomputable def ordinaryFormToPole {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    RingedSpace.DeRham.form f.toLRSHom.toShHom p ⟶
      tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom p) (poleLine i) :=
  (ρ_ (RingedSpace.DeRham.form f.toLRSHom.toShHom p)).inv ≫
    tensorHom (𝟙 _) (poleUnitSectionHom i)

/-- The ordinary form is one of the specified local logarithmic generators. -/
noncomputable def ordinaryFormToPoleLift {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    RingedSpace.DeRham.form f.toLRSHom.toShHom p ⟶ form f i p := by
  refine SheafOfModules.Subobject.homOfSectionLifts (formSubobject f i p)
    (ordinaryFormToPole f i p) ?_ ?_
  · intro U x
    cases p with
    | zero =>
      exact SheafOfModules.Subobject.generatedBySections.generator _
        (generatorOpen f i 0) (formGeneratorSection f i 0) ⟨U.unop, x⟩
    | succ n =>
      exact SheafOfModules.Subobject.generatedBySections.generator _
        (generatorOpen f i (n + 1)) (formGeneratorSection f i (n + 1))
        (Sum.inl ⟨U.unop, x⟩)
  · intro U x
    cases p with
    | zero =>
      exact SheafOfModules.Subobject.generatedBySections.generator_arrow _
        (generatorOpen f i 0) (formGeneratorSection f i 0) ⟨U.unop, x⟩
    | succ n =>
      exact SheafOfModules.Subobject.generatedBySections.generator_arrow _
        (generatorOpen f i (n + 1)) (formGeneratorSection f i (n + 1))
        (Sum.inl ⟨U.unop, x⟩)

/-- The explicit ordinary-form lift has the prescribed ambient inclusion. -/
@[reassoc (attr := simp)]
theorem ordinaryFormToPoleLift_arrow {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    ordinaryFormToPoleLift f i p ≫ (formSubobject f i p).arrow =
      ordinaryFormToPole f i p :=
  SheafOfModules.Subobject.homOfSectionLifts_arrow _ _ _ _

/-- The ordinary-form map factors through the generated logarithmic-form subobject. -/
theorem ordinaryFormToPole_factors {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    (formSubobject f i p).Factors (ordinaryFormToPole f i p) :=
  (Subobject.factors_iff _ _).mpr
    ⟨ordinaryFormToPoleLift f i p, ordinaryFormToPoleLift_arrow f i p⟩

/-- The `𝒪_X`-linear inclusion of ordinary forms into logarithmic forms. -/
noncomputable def ordinaryFormInclusion {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    RingedSpace.DeRham.form f.toLRSHom.toShHom p ⟶ form f i p :=
  ordinaryFormToPoleLift f i p

/-- A pair of mutually inverse scalar-restriction maps between the `𝒪_X`-linear and
`f⁻¹𝒪_S`-linear logarithmic terms. -/
abbrev FormRestrictionPair {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :=
  (((SheafOfModules.RingedSite.restrictionAlong
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).obj (form f i p) ⟶
        (term f i p : Modules f.toLRSHom.toShHom)) ×
    ((term f i p : Modules f.toLRSHom.toShHom) ⟶
      (SheafOfModules.RingedSite.restrictionAlong
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).obj (form f i p)))

/-- The restriction pair is inverse in both directions and is compatible with the inclusions
into the simple-pole sheaf. -/
def IsFormRestrictionPair {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) (e : FormRestrictionPair f i p) : Prop :=
  e.1 ≫ e.2 = 𝟙 _ ∧ e.2 ≫ e.1 = 𝟙 _ ∧
    e.1 ≫ (term f i p).arrow =
      (SheafOfModules.RingedSite.restrictionAlong
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).map (formInclusion f i p)

/-- Multiplication of a logarithmic generator by an arbitrary local function. -/
noncomputable def formGeneratorSMul {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] : ∀ (p : ℕ) (g : Generator f i p),
      X.sheaf.obj.obj (Opposite.op (generatorOpen f i p g)) → Generator f i p
  | 0, g, r => ⟨g.1,
      (show X.sheaf.obj.obj (Opposite.op g.1) from r) •
        (show (RingedSpace.DeRham.form f.toLRSHom.toShHom 0).val.obj
          (Opposite.op g.1) from g.2)⟩
  | p + 1, Sum.inl g, r => Sum.inl ⟨g.1,
      (show X.sheaf.obj.obj (Opposite.op g.1) from r) •
        (show (RingedSpace.DeRham.form f.toLRSHom.toShHom (p + 1)).val.obj
          (Opposite.op g.1) from g.2)⟩
  | _ + 1, Sum.inr g, r =>
      Sum.inr ⟨g.1, g.2.1, g.2.2.1,
        ⟨(show X.sheaf.obj.obj (Opposite.op g.1) from r) • g.2.2.2.val,
          g.2.2.2.property⟩⟩

/-- Scalar multiplication changes only the ordinary form in a generator. -/
theorem formGeneratorSMul_open {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) (g : Generator f i p)
    (r : X.sheaf.obj.obj (Opposite.op (generatorOpen f i p g))) :
    generatorOpen f i p (formGeneratorSMul f i p g r) = generatorOpen f i p g := by
  cases p with
  | zero => rfl
  | succ p => cases g <;> rfl

/-- The simple-pole generator formula is linear in its ordinary-form argument. -/
theorem formGeneratorSection_smul {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) (g : Generator f i p)
    (r : X.sheaf.obj.obj (Opposite.op (generatorOpen f i p g))) :
    HEq (formGeneratorSection f i p (formGeneratorSMul f i p g r))
      (r • formGeneratorSection f i p g) := by
  cases p with
  | zero =>
      change X.sheaf.obj.obj (Opposite.op g.1) at r
      exact heq_of_eq (map_smul
        ((((ρ_ (RingedSpace.DeRham.form f.toLRSHom.toShHom 0)).inv ≫
          tensorHom (𝟙 _) (poleUnitSectionHom i)).val.app (Opposite.op g.1)).hom) r
          (show (RingedSpace.DeRham.form f.toLRSHom.toShHom 0).val.obj
            (Opposite.op g.1) from g.2))
  | succ p =>
      cases g with
      | inl g =>
          change X.sheaf.obj.obj (Opposite.op g.1) at r
          exact heq_of_eq (map_smul
            ((((ρ_ (RingedSpace.DeRham.form f.toLRSHom.toShHom (p + 1))).inv ≫
              tensorHom (𝟙 _) (poleUnitSectionHom i)).val.app (Opposite.op g.1)).hom) r
              (show (RingedSpace.DeRham.form f.toLRSHom.toShHom (p + 1)).val.obj
                (Opposite.op g.1) from g.2))
      | inr g =>
          change X.sheaf.obj.obj (Opposite.op g.1) at r
          let U := Opposite.op g.1
          let da : (RingedSpace.DeRham.form f.toLRSHom.toShHom 1).val.obj U :=
            SheafOfModules.RingedSite.DeRham.basicForm
              (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) 1 U 1
                (fun _ => localEquation i g.1 g.2.1)
          let w : (RingedSpace.DeRham.form f.toLRSHom.toShHom p).val.obj U →ₗ[
              X.sheaf.obj.obj U]
              (RingedSpace.DeRham.form f.toLRSHom.toShHom (p + 1)).val.obj U :=
            ((eqToHom (congrArg
              (fun q : ℕ => RingedSpace.DeRham.form f.toLRSHom.toShHom q)
                (Nat.one_add p))).val.app U).hom.comp
              (((SheafOfModules.RingedSite.DeRham.formWedge
                (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) 1 p).val.app U).hom.comp
                  (tensorSectionRight (G := RingedSpace.DeRham.form f.toLRSHom.toShHom p)
                    X.sheaf U da))
          let L : (RingedSpace.DeRham.form f.toLRSHom.toShHom p).val.obj U →ₗ[
              X.sheaf.obj.obj U]
              (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom (p + 1))
                (poleLine i)).val.obj U :=
            ((tensorSectionLinear X.sheaf
              (RingedSpace.DeRham.form f.toLRSHom.toShHom (p + 1)) (poleLine i) U).flip
                g.2.2.1).comp w
          exact heq_of_eq (map_smul L r g.2.2.2.val)

/-- The two generator formulas agree after forgetting the larger scalar action. -/
theorem formGeneratorSection_restrict {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) (g : Generator f i p) :
    formGeneratorSection f i p g = generatorSection f i p g := by
  cases p with
  | zero => rfl
  | succ p => cases g <;> rfl

/-- Reciprocal local equations remain reciprocal after restriction to a smaller open. -/
theorem dlogGenerator_restrict_reciprocal {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) (g : DlogGenerator f i p)
    (V : X.Opens) (a : V ⟶ g.1) :
    IsReciprocal i V
      (((Subobject.underlying.obj (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.map
        a.op) g.2.1)
      (((poleLine i).val.map a.op) g.2.2.1) := by
  let e := @Scheme.effectiveCartierDivisorEvaluationHom _ inferInstance
    (RingedSpace.Hom.idealSheafSubobject i.toShHom) (idealSheafSubobjectTensorRight i)
  change (e.val.app (Opposite.op V))
    (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op V) _ _) =
      (1 : X.sheaf.obj.obj (Opposite.op V))
  rw [← tensorSection_map X.sheaf a.op, PresheafOfModules.naturality_apply]
  change ((SheafOfModules.unit X.ringCatSheaf).val.map a.op)
    ((e.val.app (Opposite.op g.1)) (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op g.1)
      g.2.1 g.2.2.1)) = (1 : X.sheaf.obj.obj (Opposite.op V))
  rw [show (e.val.app (Opposite.op g.1))
    (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op g.1) g.2.1 g.2.2.1) =
      (1 : X.sheaf.obj.obj (Opposite.op g.1)) from g.2.2.2.property]
  exact map_one (X.sheaf.obj.map a.op).hom

/-- Restrict a local logarithmic generator, retaining its actual local equation and reciprocal. -/
noncomputable def formGeneratorRestrict {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] : ∀ (p : ℕ) (g : Generator f i p)
      (V : X.Opens), (V ⟶ generatorOpen f i p g) → Generator f i p
  | 0, g, V, a => ⟨V, ((RingedSpace.DeRham.term f.toLRSHom.toShHom 0).val.map a.op) g.2⟩
  | p + 1, Sum.inl g, V, a =>
      Sum.inl ⟨V, ((RingedSpace.DeRham.term f.toLRSHom.toShHom (p + 1)).val.map a.op) g.2⟩
  | p + 1, Sum.inr g, V, a =>
      Sum.inr ⟨V,
        ((Subobject.underlying.obj (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.map
          a.op) g.2.1,
        ((poleLine i).val.map a.op) g.2.2.1,
        ⟨((RingedSpace.DeRham.form f.toLRSHom.toShHom p).val.map a.op) g.2.2.2.val,
          dlogGenerator_restrict_reciprocal f i p g V a⟩⟩

/-- Restriction of a generator changes its supporting open to the specified smaller open. -/
theorem formGeneratorRestrict_open {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) (g : Generator f i p)
    (V : X.Opens) (a : V ⟶ generatorOpen f i p g) :
    generatorOpen f i p (formGeneratorRestrict f i p g V a) = V := by
  cases p with
  | zero => rfl
  | succ p => cases g <;> rfl

private theorem localEquation_map {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (U V : X.Opens) (a : V ⟶ U)
    (x : (Subobject.underlying.obj
      (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.obj (Opposite.op U)) :
    localEquation i V ((Subobject.underlying.obj
      (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.map a.op x) =
      X.sheaf.obj.map a.op (localEquation i U x) :=
  PresheafOfModules.naturality_apply
    (RingedSpace.Hom.idealSheafSubobject i.toShHom).arrow.val a.op x

private theorem basicOneForm_map {S X : Scheme.{u}} (f : X ⟶ S)
    (U V : X.Opens) (a : V ⟶ U) (x : X.sheaf.obj.obj (Opposite.op U)) :
    (RingedSpace.DeRham.form f.toLRSHom.toShHom 1).val.map a.op
        (SheafOfModules.RingedSite.DeRham.basicForm
          (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) 1 (Opposite.op U) 1
            (fun _ ↦ x)) =
      SheafOfModules.RingedSite.DeRham.basicForm
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) 1 (Opposite.op V) 1
          (fun _ ↦ X.sheaf.obj.map a.op x) := by
  let φ := RingedSpace.DeRham.structureMap f.toLRSHom.toShHom
  let P := PresheafOfModules.DeRham.form φ.hom 1
  let e := (moduleSheafificationUnit X.sheaf).app P
  have hb : P.map a.op (PresheafOfModules.DeRham.basic φ.hom 1 (Opposite.op U) 1
      (fun _ ↦ x)) =
      PresheafOfModules.DeRham.basic φ.hom 1 (Opposite.op V) 1
        (fun _ ↦ X.sheaf.obj.map a.op x) := by
    change CommRingCat.DeRham.formMapApp (PresheafOfModules.DeRham.square φ.hom a.op) 1
      (CommRingCat.DeRham.basic _ 1 1 (fun _ ↦ x)) = _
    rw [CommRingCat.DeRham.formMapApp_basic, map_one]
    rfl
  exact (PresheafOfModules.naturality_apply e a.op _).symm.trans
    (congrArg (fun z ↦ e.app (Opposite.op V) z) hb)

/-- The local simple-pole formula commutes with restriction of its equation and form. -/
theorem formGeneratorSection_map {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) (g : Generator f i p)
    (V : X.Opens) (a : V ⟶ generatorOpen f i p g) :
    HEq (formGeneratorSection f i p (formGeneratorRestrict f i p g V a))
      (((tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom p) (poleLine i)).val.map
        a.op) (formGeneratorSection f i p g)) := by
  cases p with
  | zero =>
      exact heq_of_eq (PresheafOfModules.naturality_apply
        (ordinaryFormToPole f i 0).val a.op g.2)
  | succ p =>
      cases g with
      | inl g =>
          exact heq_of_eq (PresheafOfModules.naturality_apply
            (ordinaryFormToPole f i (p + 1)).val a.op g.2)
      | inr g =>
          let φ := RingedSpace.DeRham.structureMap f.toLRSHom.toShHom
          let g' : DlogGenerator f i p :=
            ⟨V, (Subobject.underlying.obj
              (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.map a.op g.2.1,
              (poleLine i).val.map a.op g.2.2.1,
              ⟨(RingedSpace.DeRham.form f.toLRSHom.toShHom p).val.map a.op g.2.2.2.val,
                dlogGenerator_restrict_reciprocal f i p g V a⟩⟩
          let da := SheafOfModules.RingedSite.DeRham.basicForm φ 1 (Opposite.op g.1) 1
            (fun _ ↦ localEquation i g.1 g.2.1)
          let da' := SheafOfModules.RingedSite.DeRham.basicForm φ 1 (Opposite.op V) 1
            (fun _ ↦ localEquation i V g'.2.1)
          have hb : da' = (RingedSpace.DeRham.form f.toLRSHom.toShHom 1).val.map a.op da :=
            (congrArg (fun z ↦ SheafOfModules.RingedSite.DeRham.basicForm φ 1
              (Opposite.op V) 1 (fun _ ↦ z)) (localEquation_map i g.1 V a g.2.1)).trans
                (basicOneForm_map f g.1 V a (localEquation i g.1 g.2.1)).symm
          let w := SheafOfModules.RingedSite.DeRham.formWedge φ 1 p
          have hr : rawDlogNumeratorSection f i p g' =
              (RingedSpace.DeRham.form f.toLRSHom.toShHom (1 + p)).val.map a.op
                (rawDlogNumeratorSection f i p g) := by
            exact ((congrArg (fun z ↦ w.val.app (Opposite.op V) z)
              ((congrArg (fun z ↦ SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op V) z
                ((RingedSpace.DeRham.form f.toLRSHom.toShHom p).val.map a.op
                  g.2.2.2.val)) hb).trans
                    (tensorSection_map X.sheaf a.op da g.2.2.2.val).symm)).trans
                      (PresheafOfModules.naturality_apply w.val a.op _))
          let e := eqToHom (congrArg
            (fun n ↦ RingedSpace.DeRham.form f.toLRSHom.toShHom n) (Nat.one_add p))
          have hn : dlogNumeratorSection f i p g' =
              (RingedSpace.DeRham.form f.toLRSHom.toShHom (p + 1)).val.map a.op
                (dlogNumeratorSection f i p g) :=
            (congrArg (fun z ↦ e.val.app (Opposite.op V) z) hr).trans
              (PresheafOfModules.naturality_apply e.val a.op _)
          apply heq_of_eq
          exact (congrArg (fun z ↦ SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op V) z
            ((poleLine i).val.map a.op g.2.2.1)) hn).trans
              (tensorSection_map X.sheaf a.op (dlogNumeratorSection f i p g) g.2.2.1).symm

/-- The restricted larger-ring span is contained in the relative logarithmic term, because
ordinary forms and dlog wedges are already closed under all local functions. -/
theorem restrictedForm_le_term {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    SheafOfModules.Subobject.restrictScalarsSubobject
        (SheafOfModules.RingedSite.ringSheafMap (J := Opens.grothendieckTopology X)
          (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)) (formSubobject f i p) ≤
      term f i p := by
  have h := SheafOfModules.Subobject.restrictScalars_generatedBySections_le_of_smul
    (SheafOfModules.RingedSite.ringSheafMap (J := Opens.grothendieckTopology X)
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom))
    _ (generatorOpen f i p) (formGeneratorSection f i p)
    (fun g V a => ⟨formGeneratorRestrict f i p g V a, formGeneratorRestrict_open f i p g V a,
      formGeneratorSection_map f i p g V a⟩)
    (fun g r => ⟨formGeneratorSMul f i p g r, formGeneratorSMul_open f i p g r,
      formGeneratorSection_smul f i p g r⟩)
  simpa only [formSubobject, term,
    ← funext (formGeneratorSection_restrict f i p)] using h

/-- Conversely, every relative generator lifts to the restricted larger-ring span. -/
theorem term_le_restrictedForm {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    term f i p ≤ SheafOfModules.Subobject.restrictScalarsSubobject
      (SheafOfModules.RingedSite.ringSheafMap (J := Opens.grothendieckTopology X)
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)) (formSubobject f i p) := by
  have h := SheafOfModules.Subobject.generatedBySections_le_restrictScalars
    (SheafOfModules.RingedSite.ringSheafMap (J := Opens.grothendieckTopology X)
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom))
    _ (generatorOpen f i p) (formGeneratorSection f i p)
  simpa only [formSubobject, term,
    ← funext (formGeneratorSection_restrict f i p)] using h

/-- Scalar restriction preserves the displayed logarithmic-form inclusion. -/
instance restrictedFormInclusion_mono {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    Mono ((SheafOfModules.RingedSite.restrictionAlong
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).map (formInclusion f i p)) := by
  change Mono ((SheafOfModules.restrictScalars
    (SheafOfModules.RingedSite.ringSheafMap (J := Opens.grothendieckTopology X)
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom))).map (formSubobject f i p).arrow)
  exact SheafOfModules.Subobject.restrictScalars_subobject_arrow_mono _ _

/-- The fixed forward comparison is the map of subobjects induced by their inclusions
in the same simple-pole sheaf. -/
noncomputable def formRestrictionHom {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    (SheafOfModules.RingedSite.restrictionAlong
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).obj (form f i p) ⟶
        (term f i p : Modules f.toLRSHom.toShHom) :=
  Subobject.ofMkLE
    ((SheafOfModules.RingedSite.restrictionAlong
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).map (formInclusion f i p))
    (term f i p) (restrictedForm_le_term f i p)

/-- The backward comparison is the opposite inclusion of the same generated subobjects. -/
noncomputable def formRestrictionInv {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    (term f i p : Modules f.toLRSHom.toShHom) ⟶
      (SheafOfModules.RingedSite.restrictionAlong
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).obj (form f i p) :=
  Subobject.ofLEMk (term f i p)
    ((SheafOfModules.RingedSite.restrictionAlong
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).map (formInclusion f i p))
    (term_le_restrictedForm f i p)

/-- The forward comparison commutes with the simple-pole inclusions. -/
@[simp] theorem formRestrictionHom_arrow {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    formRestrictionHom f i p ≫ (term f i p).arrow =
      (SheafOfModules.RingedSite.restrictionAlong
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).map (formInclusion f i p) :=
  Subobject.ofMkLE_arrow _

/-- The backward comparison commutes with the simple-pole inclusions. -/
@[simp] theorem formRestrictionInv_arrow {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    formRestrictionInv f i p ≫
        (SheafOfModules.RingedSite.restrictionAlong
          (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).map (formInclusion f i p) =
      (term f i p).arrow :=
  Subobject.ofLEMk_comp _

/-- The fixed comparison sends each larger-ring generator to its relative generator lift. -/
@[simp] theorem formRestrictionHom_generator {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) (g : Generator f i p) :
    ((formRestrictionHom f i p).val.app (Opposite.op (generatorOpen f i p g)))
        (SheafOfModules.Subobject.generatedBySections.generator
          _ (generatorOpen f i p) (formGeneratorSection f i p) g) =
      generatorLift f i p g := by
  apply SheafOfModules.Subobject.inclusionApp_injective (term f i p)
    (Opposite.op (generatorOpen f i p g))
  rw [generatorLift_arrow]
  change (((formRestrictionHom f i p ≫ (term f i p).arrow).val.app
    (Opposite.op (generatorOpen f i p g)))) _ = _
  rw [formRestrictionHom_arrow]
  exact (SheafOfModules.Subobject.generatedBySections.generator_arrow
    _ (generatorOpen f i p) (formGeneratorSection f i p) g).trans
      (formGeneratorSection_restrict f i p g)

/-- Compatibility with the ambient inclusion determines the forward comparison uniquely. -/
theorem formRestrictionHom_unique {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ)
    (a : (SheafOfModules.RingedSite.restrictionAlong
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).obj (form f i p) ⟶
        (term f i p : Modules f.toLRSHom.toShHom))
    (ha : a ≫ (term f i p).arrow =
      (SheafOfModules.RingedSite.restrictionAlong
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).map (formInclusion f i p)) :
    a = formRestrictionHom f i p := by
  apply (cancel_mono (term f i p).arrow).mp
  exact ha.trans (formRestrictionHom_arrow f i p).symm

/-- Both comparison maps are fixed by the inclusions of the generated subobjects. -/
noncomputable def formRestrictionPair {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) : FormRestrictionPair f i p :=
  ⟨formRestrictionHom f i p, formRestrictionInv f i p⟩

/-- The comparison maps compose to the identity on restricted forms. -/
theorem formRestrictionPair_hom_inv {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    (formRestrictionPair f i p).1 ≫ (formRestrictionPair f i p).2 = 𝟙 _ := by
  apply (cancel_mono ((SheafOfModules.RingedSite.restrictionAlong
    (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).map (formInclusion f i p))).mp
  change (formRestrictionHom f i p ≫ formRestrictionInv f i p) ≫ _ = _
  simp only [Category.assoc, formRestrictionInv_arrow, formRestrictionHom_arrow,
    Category.id_comp]

/-- The comparison maps compose to the identity on canonical terms. -/
theorem formRestrictionPair_inv_hom {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    (formRestrictionPair f i p).2 ≫ (formRestrictionPair f i p).1 = 𝟙 _ := by
  apply (cancel_mono (term f i p).arrow).mp
  change (formRestrictionInv f i p ≫ formRestrictionHom f i p) ≫ _ = _
  simp only [Category.assoc, formRestrictionHom_arrow, formRestrictionInv_arrow,
    Category.id_comp]

/-- The constructed pair satisfies the inverse and inclusion laws. -/
theorem formRestrictionPair_spec {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    IsFormRestrictionPair f i p (formRestrictionPair f i p) :=
  ⟨formRestrictionPair_hom_inv f i p, formRestrictionPair_inv_hom f i p,
    formRestrictionHom_arrow f i p⟩

/-- Restriction of scalars identifies the generated logarithmic forms. -/
theorem exists_formRestrictionPair {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    ∃ e : FormRestrictionPair f i p, IsFormRestrictionPair f i p e :=
  ⟨formRestrictionPair f i p, formRestrictionPair_spec f i p⟩

/-- Restriction of scalars identifies the logarithmic forms and the canonical terms. -/
noncomputable def formRestrictionIso {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :
    (SheafOfModules.RingedSite.restrictionAlong
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).obj (form f i p) ≅
        (term f i p : Modules f.toLRSHom.toShHom) where
  hom := (formRestrictionPair f i p).1
  inv := (formRestrictionPair f i p).2
  hom_inv_id := formRestrictionPair_hom_inv f i p
  inv_hom_id := formRestrictionPair_inv_hom f i p

/-- Families of `𝒪_X`-bilinear homogeneous products on logarithmic forms. -/
abbrev WedgeFamily {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] :=
  ∀ p q : ℕ, tensorObj (form f i p) (form f i q) ⟶ form f i (p + q)

/-- An ordinary local form, viewed as one of the chosen logarithmic generators. -/
def ordinaryGenerator {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] : ∀ p : ℕ, OrdinaryGenerator f p → Generator f i p
  | 0, g => g
  | _ + 1, g => Sum.inl g

/-- The canonical lift of an ordinary local form to the logarithmic term over the same open. -/
noncomputable def ordinaryGeneratorLift {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] : ∀ (p : ℕ) (g : OrdinaryGenerator f p),
      (term f i p : Modules f.toLRSHom.toShHom).val.obj (Opposite.op g.1)
  | 0, g => generatorLift f i 0 g
  | p + 1, g => generatorLift f i (p + 1) (Sum.inl g)

/-- The ordinary generator obtained by wedging two ordinary local forms on the same open. -/
noncomputable def ordinaryWedgeGenerator {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p q : ℕ) (g : OrdinaryGenerator f p)
    (η : (RingedSpace.DeRham.term f.toLRSHom.toShHom q).val.obj (Opposite.op g.1)) :
    OrdinaryGenerator f (p + q) :=
  ⟨g.1,
    ((SheafOfModules.RingedSite.DeRham.formWedge
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) p q).val.app
        (Opposite.op g.1)).hom
      (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op g.1) g.2 η)⟩

/-- The `dlog` generator obtained by wedging a `dlog` generator on the left with an
ordinary local form on the same open. -/
noncomputable def dlogWedgeOrdinaryGenerator {S X Y : Scheme.{u}} (f : X ⟶ S)
    (i : Y ⟶ X) [IsEffectiveCartierDivisor i] (p q : ℕ) (g : DlogGenerator f i p)
    (η : (RingedSpace.DeRham.term f.toLRSHom.toShHom q).val.obj (Opposite.op g.1)) :
    DlogGenerator f i (p + q) :=
  ⟨g.1, g.2.1, g.2.2.1, ⟨
    ((SheafOfModules.RingedSite.DeRham.formWedge
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) p q).val.app
        (Opposite.op g.1)).hom
      (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op g.1)
        g.2.2.2.val η), g.2.2.2.property⟩⟩

/-- The `dlog` generator obtained by wedging an ordinary local form on the left with a
`dlog` generator on the same open, including the Koszul sign. -/
noncomputable def ordinaryWedgeDlogGenerator {S X Y : Scheme.{u}} (f : X ⟶ S)
    (i : Y ⟶ X) [IsEffectiveCartierDivisor i] (p q : ℕ) (g : DlogGenerator f i q)
    (ω : (RingedSpace.DeRham.term f.toLRSHom.toShHom p).val.obj (Opposite.op g.1)) :
    DlogGenerator f i (p + q) :=
  ⟨g.1, g.2.1, g.2.2.1, ⟨
    ((-1 : ℤ) ^ p) •
      ((SheafOfModules.RingedSite.DeRham.formWedge
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) p q).val.app
          (Opposite.op g.1)).hom
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op g.1)
          ω g.2.2.2.val), g.2.2.2.property⟩⟩

/-- The regular ratio of a local equation and a reciprocal local equation. -/
noncomputable def equationRatio {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (U : X.Opens)
    (a : (Subobject.underlying.obj
      (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.obj (Opposite.op U))
    (binv : (poleLine i).val.obj (Opposite.op U)) :
    X.sheaf.val.obj (Opposite.op U) :=
  (((@Scheme.effectiveCartierDivisorEvaluationHom _ inferInstance
      (RingedSpace.Hom.idealSheafSubobject i.toShHom)
      (idealSheafSubobjectTensorRight i)).val.app (Opposite.op U)).hom
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U) a binv))

/-- The ordinary one-form `dlog(b / a)` determined by two reciprocal local equations. -/
noncomputable def dlogRatioSection {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (U : X.Opens)
    (a b : (Subobject.underlying.obj
      (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.obj (Opposite.op U))
    (ainv binv : (poleLine i).val.obj (Opposite.op U)) :
    (RingedSpace.DeRham.form f.toLRSHom.toShHom 1).val.obj (Opposite.op U) :=
  equationRatio i U a binv •
    SheafOfModules.RingedSite.DeRham.basicForm
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) 1 (Opposite.op U) 1
        (fun _ ↦ equationRatio i U b ainv)

/-- The ordinary factor in the product of two `dlog` generators on one open subset. -/
noncomputable def dlogWedgeDlogFormSection {S X Y : Scheme.{u}} (f : X ⟶ S)
    (i : Y ⟶ X) [IsEffectiveCartierDivisor i] (p q : ℕ) (U : X.Opens)
    (a b : (Subobject.underlying.obj
      (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.obj (Opposite.op U))
    (ainv binv : (poleLine i).val.obj (Opposite.op U))
    (ω : (RingedSpace.DeRham.form f.toLRSHom.toShHom p).val.obj (Opposite.op U))
    (η : (RingedSpace.DeRham.form f.toLRSHom.toShHom q).val.obj (Opposite.op U)) :
    (RingedSpace.DeRham.form f.toLRSHom.toShHom (p + q + 1)).val.obj
      (Opposite.op U) :=
  ((eqToHom (congrArg
    (fun n : ℕ ↦ RingedSpace.DeRham.form f.toLRSHom.toShHom n)
      (Nat.succ_add p q))).val.app (Opposite.op U)).hom
    (((SheafOfModules.RingedSite.DeRham.formWedge
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) (p + 1) q).val.app
        (Opposite.op U)).hom
      (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U)
        (((SheafOfModules.RingedSite.DeRham.formWedge
          (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) p 1).val.app
            (Opposite.op U)).hom
          (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U) ω
            (dlogRatioSection f i U a b ainv binv))) η))

/-- The `dlog` generator representing the product of two `dlog` generators on one open
subset, using `dlog(b) = dlog(a) + dlog(b / a)`. -/
noncomputable def dlogWedgeDlogGenerator {S X Y : Scheme.{u}} (f : X ⟶ S)
    (i : Y ⟶ X) [IsEffectiveCartierDivisor i] (p q : ℕ) (U : X.Opens)
    (a b : (Subobject.underlying.obj
      (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.obj (Opposite.op U))
    (ainv binv : (poleLine i).val.obj (Opposite.op U))
    (ω : Subtype fun _ : (RingedSpace.DeRham.form f.toLRSHom.toShHom p).val.obj
      (Opposite.op U) ↦ IsReciprocal i U a ainv)
    (η : Subtype fun _ : (RingedSpace.DeRham.form f.toLRSHom.toShHom q).val.obj
      (Opposite.op U) ↦ IsReciprocal i U b binv) :
    DlogGenerator f i (p + q + 1) :=
  ⟨U, a, ainv, ⟨dlogWedgeDlogFormSection f i p q U a b ainv binv ω.val η.val,
    ω.property⟩⟩

/-- Restrict an ordinary generator, including its ordinary factor. -/
noncomputable def ordinaryGeneratorOn {S X : Scheme.{u}} (f : X ⟶ S) (p : ℕ)
    (g : OrdinaryGenerator f p) (V : X.Opens) (j : V ⟶ g.1) :
    OrdinaryGenerator f p :=
  ⟨V, (RingedSpace.DeRham.term f.toLRSHom.toShHom p).val.map j.op g.2⟩

/-- Restrict a logarithmic generator using the actual restrictions of its three sections. -/
noncomputable def dlogGeneratorOn {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) (g : DlogGenerator f i p)
    (V : X.Opens) (j : V ⟶ g.1) : DlogGenerator f i p :=
  ⟨V, (Subobject.underlying.obj
      (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.map j.op g.2.1,
    (poleLine i).val.map j.op g.2.2.1,
    ⟨(RingedSpace.DeRham.form f.toLRSHom.toShHom p).val.map j.op g.2.2.2.val,
      dlogGenerator_restrict_reciprocal f i p g V j⟩⟩

/-- The specified local generator in the `𝒪_X`-linear generated subobject. -/
noncomputable def formGeneratorLift {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) (g : Generator f i p) :
    (form f i p).val.obj (Opposite.op (generatorOpen f i p g)) :=
  SheafOfModules.Subobject.generatedBySections.generator _ (generatorOpen f i p)
    (formGeneratorSection f i p) g

/-- The lift of an ordinary generator, retaining its supporting open definitionally. -/
noncomputable def ordinaryFormGeneratorLift {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] : ∀ (p : ℕ) (g : OrdinaryGenerator f p),
      (form f i p).val.obj (Opposite.op g.1)
  | 0, g => formGeneratorLift f i 0 g
  | p + 1, g => formGeneratorLift f i (p + 1) (Sum.inl g)

/-- Product of two ordinary generators on the same open, with the canonical lift. -/
noncomputable def ordinaryPairSection {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p q : ℕ) (V : X.Opens)
    (ω : (RingedSpace.DeRham.term f.toLRSHom.toShHom p).val.obj (Opposite.op V))
    (η : (RingedSpace.DeRham.term f.toLRSHom.toShHom q).val.obj (Opposite.op V)) :
    (form f i (p + q)).val.obj (Opposite.op V) :=
  ordinaryFormGeneratorLift f i (p + q) (ordinaryWedgeGenerator f i p q ⟨V, ω⟩ η)

/-- The local product with a `dlog` generator on the left. -/
noncomputable def dlogOrdinaryPairSection {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p q : ℕ) (g : DlogGenerator f i p)
    (η : (RingedSpace.DeRham.term f.toLRSHom.toShHom q).val.obj (Opposite.op g.1)) :
    (form f i ((p + 1) + q)).val.obj (Opposite.op g.1) :=
  ((eqToHom (congrArg (form f i) (Nat.succ_add p q).symm)).val.app (Opposite.op g.1))
    (formGeneratorLift f i (p + q + 1)
      (Sum.inr (dlogWedgeOrdinaryGenerator f i p q g η)))

/-- The local product with a `dlog` generator on the right, including its Koszul sign. -/
noncomputable def ordinaryDlogPairSection {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p q : ℕ) (g : DlogGenerator f i q)
    (ω : (RingedSpace.DeRham.term f.toLRSHom.toShHom p).val.obj (Opposite.op g.1)) :
    (form f i (p + (q + 1))).val.obj (Opposite.op g.1) :=
  formGeneratorLift f i (p + q + 1)
    (Sum.inr (ordinaryWedgeDlogGenerator f i p q g ω))

/-- The local product of two logarithmic generators on a common open. -/
noncomputable def dlogPairSection {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p q : ℕ) (V : X.Opens)
    (a b : (Subobject.underlying.obj
      (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.obj (Opposite.op V))
    (ainv binv : (poleLine i).val.obj (Opposite.op V))
    (ω : Subtype fun _ : (RingedSpace.DeRham.form f.toLRSHom.toShHom p).val.obj
      (Opposite.op V) ↦ IsReciprocal i V a ainv)
    (η : Subtype fun _ : (RingedSpace.DeRham.form f.toLRSHom.toShHom q).val.obj
      (Opposite.op V) ↦ IsReciprocal i V b binv) :
    (form f i ((p + 1) + (q + 1))).val.obj (Opposite.op V) :=
  ((eqToHom (congrArg (form f i) (by omega : p + q + 2 = (p + 1) + (q + 1)))).val.app
    (Opposite.op V))
    (formGeneratorLift f i (p + q + 2)
      (Sum.inr (dlogWedgeDlogGenerator f i p q V a b ainv binv ω η)))

/-- Evaluate the four source wedge formulas on a specified common open. -/
noncomputable def generatorPairSectionOnCommonOpen {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] : ∀ (p q : ℕ) (g : Generator f i p)
      (h : Generator f i q) (V : X.Opens), (V ⟶ generatorOpen f i p g) →
      (V ⟶ generatorOpen f i q h) → (form f i (p + q)).val.obj (Opposite.op V)
  | 0, 0, g, h, V, a, b =>
      ordinaryPairSection f i 0 0 V (ordinaryGeneratorOn f 0 g V a).2
        (ordinaryGeneratorOn f 0 h V b).2
  | 0, q + 1, g, Sum.inl h, V, a, b =>
      ordinaryPairSection f i 0 (q + 1) V (ordinaryGeneratorOn f 0 g V a).2
        (ordinaryGeneratorOn f (q + 1) h V b).2
  | 0, q + 1, g, Sum.inr h, V, a, b =>
      ordinaryDlogPairSection f i 0 q (dlogGeneratorOn f i q h V b)
        (ordinaryGeneratorOn f 0 g V a).2
  | p + 1, 0, Sum.inl g, h, V, a, b =>
      ordinaryPairSection f i (p + 1) 0 V (ordinaryGeneratorOn f (p + 1) g V a).2
        (ordinaryGeneratorOn f 0 h V b).2
  | p + 1, q + 1, Sum.inl g, Sum.inl h, V, a, b =>
      ordinaryPairSection f i (p + 1) (q + 1) V (ordinaryGeneratorOn f (p + 1) g V a).2
        (ordinaryGeneratorOn f (q + 1) h V b).2
  | p + 1, q + 1, Sum.inl g, Sum.inr h, V, a, b =>
      ordinaryDlogPairSection f i (p + 1) q (dlogGeneratorOn f i q h V b)
        (ordinaryGeneratorOn f (p + 1) g V a).2
  | p + 1, 0, Sum.inr g, h, V, a, b =>
      dlogOrdinaryPairSection f i p 0 (dlogGeneratorOn f i p g V a)
        (ordinaryGeneratorOn f 0 h V b).2
  | p + 1, q + 1, Sum.inr g, Sum.inl h, V, a, b =>
      dlogOrdinaryPairSection f i p (q + 1) (dlogGeneratorOn f i p g V a)
        (ordinaryGeneratorOn f (q + 1) h V b).2
  | p + 1, q + 1, Sum.inr g, Sum.inr h, V, a, b =>
      let g' := dlogGeneratorOn f i p g V a
      let h' := dlogGeneratorOn f i q h V b
      dlogPairSection f i p q V g'.2.1 h'.2.1 g'.2.2.1 h'.2.2.1 g'.2.2.2 h'.2.2.2

/-- The generator product is determined by the four formulas on the intersection of
its supporting opens, and extended to every common open by the actual restriction map. -/
noncomputable def generatorPairSection {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] : ∀ (p q : ℕ) (g : Generator f i p)
      (h : Generator f i q) (V : X.Opens), (V ⟶ generatorOpen f i p g) →
      (V ⟶ generatorOpen f i q h) → (form f i (p + q)).val.obj (Opposite.op V) :=
  fun p q g h V a b ↦
    (form f i (p + q)).val.map (homOfLE (le_inf a.le b.le)).op
      (generatorPairSectionOnCommonOpen f i p q g h
        (generatorOpen f i p g ⊓ generatorOpen f i q h)
        (homOfLE inf_le_left) (homOfLE inf_le_right))

/-- On the intersection of the two supporting opens the product is the prescribed
ordinary/ordinary, dlog/ordinary, ordinary/dlog or dlog/dlog formula. -/
theorem generatorPairSection_intersection {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p q : ℕ) (g : Generator f i p) (h : Generator f i q) :
    generatorPairSection f i p q g h
        (generatorOpen f i p g ⊓ generatorOpen f i q h)
        (homOfLE inf_le_left) (homOfLE inf_le_right) =
      generatorPairSectionOnCommonOpen f i p q g h
        (generatorOpen f i p g ⊓ generatorOpen f i q h)
        (homOfLE inf_le_left) (homOfLE inf_le_right) := by
  unfold generatorPairSection
  have e : (homOfLE (le_inf inf_le_left inf_le_right) :
      (generatorOpen f i p g ⊓ generatorOpen f i q h) ⟶
        (generatorOpen f i p g ⊓ generatorOpen f i q h)) = 𝟙 _ := Subsingleton.elim _ _
  rw [e, op_id, PresheafOfModules.map_id] <;> rfl

/-- The specified generator product commutes with restriction of the common open. -/
theorem generatorPairSection_natural {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p q : ℕ) (g : Generator f i p) (h : Generator f i q)
    {V W : X.Opens} (a : W ⟶ V) (b : V ⟶ generatorOpen f i p g)
    (c : V ⟶ generatorOpen f i q h) :
    (form f i (p + q)).val.map a.op (generatorPairSection f i p q g h V b c) =
      generatorPairSection f i p q g h W (a ≫ b) (a ≫ c) := by
  simp only [generatorPairSection, ← PresheafOfModules.map_comp_apply, ← op_comp]
  apply PresheafOfModules.congr_map_apply
  exact Subsingleton.elim _ _

/-- The actual map on the tensor product of the two free local presentations. -/
noncomputable def wedgeFromGenerators {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p q : ℕ) :=
  SheafOfModules.Subobject.generatedBySections.fromTensorGenerators X.sheaf
    (generatorOpen f i p) (generatorOpen f i q) (fun g h ↦
      SheafOfModules.Subobject.generatedBySections.localFreePairMap X.sheaf
        (generatorOpen f i p g) (generatorOpen f i q h)
        (generatorPairSection f i p q g h)
        (fun a b c ↦ generatorPairSection_natural f i p q g h a b c))

/-- Restriction to two free local summands recovers the specified generator-pair map. -/
@[reassoc]
theorem wedgeFromGenerators_ι {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p q : ℕ) (g : Generator f i p)
    (h : Generator f i q) :
    tensorHom
        (CategoryTheory.Limits.Sigma.ι (fun g ↦
          SheafOfModules.Subobject.generatedBySections.localFree
            (𝒪 := X.ringCatSheaf) (generatorOpen f i p g)) g)
        (CategoryTheory.Limits.Sigma.ι (fun h ↦
          SheafOfModules.Subobject.generatedBySections.localFree
            (𝒪 := X.ringCatSheaf) (generatorOpen f i q h)) h) ≫
      wedgeFromGenerators f i p q =
        SheafOfModules.Subobject.generatedBySections.localFreePairMap X.sheaf
          (generatorOpen f i p g) (generatorOpen f i q h)
          (generatorPairSection f i p q g h)
          (fun a b c ↦ generatorPairSection_natural f i p q g h a b c) :=
  SheafOfModules.Subobject.generatedBySections.fromTensorGenerators_ι X.sheaf
    (generatorOpen f i p) (generatorOpen f i q) _ g h

/-- The local wedge formulas kill the relations of the tensor presentation. -/
theorem wedgeFromGenerators_relations {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p q : ℕ) :
    CategoryTheory.Limits.kernel.ι
        (SheafOfModules.Subobject.generatedBySections.tensorPresentation X.sheaf
          (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom p) (poleLine i))
          (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom q) (poleLine i))
          (generatorOpen f i p) (generatorOpen f i q)
          (formGeneratorSection f i p) (formGeneratorSection f i q)) ≫
      wedgeFromGenerators f i p q = 0 := sorry

/-- Transport an `𝒪_X`-bilinear logarithmic product to the canonical `f⁻¹𝒪_S`-linear terms. -/
noncomputable def restrictedWedgeComponent {S X Y : Scheme.{u}} (f : X ⟶ S)
    (i : Y ⟶ X) [IsEffectiveCartierDivisor i] (μ : WedgeFamily f i) (p q : ℕ) :
    tensorObj (term f i p : Modules f.toLRSHom.toShHom) (term f i q) ⟶
      (term f i (p + q) : Modules f.toLRSHom.toShHom) :=
  tensorHom (formRestrictionIso f i p).inv (formRestrictionIso f i q).inv ≫
    SheafOfModules.RingedSite.Restriction.tensorComparison
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) (form f i p) (form f i q) ≫
    (SheafOfModules.RingedSite.restrictionAlong
      (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)).map (μ p q) ≫
    (formRestrictionIso f i (p + q)).hom

/-- A logarithmic product family has the source formulas on ordinary and `dlog` generators. -/
def HasWedgeGeneratorEquations {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (μ : WedgeFamily f i) : Prop :=
  (∀ (p q : ℕ) (g : OrdinaryGenerator f p)
      (η : (RingedSpace.DeRham.term f.toLRSHom.toShHom q).val.obj (Opposite.op g.1)),
    ((restrictedWedgeComponent f i μ p q).val.app (Opposite.op g.1)).hom
        (SheafOfModules.RingedSite.tensorSection
          (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom) (Opposite.op g.1)
          (ordinaryGeneratorLift f i p g)
          (ordinaryGeneratorLift f i q ⟨g.1, η⟩)) =
      ordinaryGeneratorLift f i (p + q) (ordinaryWedgeGenerator f i p q g η)) ∧
  ((∀ (p q : ℕ) (g : DlogGenerator f i p)
      (η : (RingedSpace.DeRham.term f.toLRSHom.toShHom q).val.obj (Opposite.op g.1)),
    HEq (((restrictedWedgeComponent f i μ (p + 1) q).val.app
        (Opposite.op g.1)).hom
          (SheafOfModules.RingedSite.tensorSection
            (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom) (Opposite.op g.1)
            (generatorLift f i (p + 1) (Sum.inr g))
            (ordinaryGeneratorLift f i q ⟨g.1, η⟩)))
      (generatorLift f i (p + q + 1)
        (Sum.inr (dlogWedgeOrdinaryGenerator f i p q g η)))) ∧
  (∀ (p q : ℕ) (g : DlogGenerator f i q)
      (ω : (RingedSpace.DeRham.term f.toLRSHom.toShHom p).val.obj (Opposite.op g.1)),
    HEq (((restrictedWedgeComponent f i μ p (q + 1)).val.app
        (Opposite.op g.1)).hom
          (SheafOfModules.RingedSite.tensorSection
            (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom) (Opposite.op g.1)
            (ordinaryGeneratorLift f i p ⟨g.1, ω⟩)
            (generatorLift f i (q + 1) (Sum.inr g))))
      (generatorLift f i (p + q + 1)
        (Sum.inr (ordinaryWedgeDlogGenerator f i p q g ω))))) ∧
  (∀ (p q : ℕ) (U : X.Opens)
      (a b : (Subobject.underlying.obj
        (RingedSpace.Hom.idealSheafSubobject i.toShHom)).val.obj (Opposite.op U))
      (ainv binv : (poleLine i).val.obj (Opposite.op U))
      (ω : Subtype fun _ : (RingedSpace.DeRham.form f.toLRSHom.toShHom p).val.obj
        (Opposite.op U) ↦ IsReciprocal i U a ainv)
      (η : Subtype fun _ : (RingedSpace.DeRham.form f.toLRSHom.toShHom q).val.obj
        (Opposite.op U) ↦ IsReciprocal i U b binv),
    HEq (((restrictedWedgeComponent f i μ (p + 1) (q + 1)).val.app
        (Opposite.op U)).hom
          (SheafOfModules.RingedSite.tensorSection
            (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom) (Opposite.op U)
            (generatorLift f i (p + 1) (Sum.inr ⟨U, a, ainv, ω⟩))
            (generatorLift f i (q + 1) (Sum.inr ⟨U, b, binv, η⟩))))
      (generatorLift f i (p + q + 2)
        (Sum.inr (dlogWedgeDlogGenerator f i p q U a b ainv binv ω η))))

/-- A logarithmic product family extends the ordinary exterior product, has the explicit
ordinary and `dlog` generator formulas, and obeys the graded Leibniz rule. -/
def IsWedgeFamily {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (μ : WedgeFamily f i) : Prop :=
  (∀ p q : ℕ,
    tensorHom (ordinaryFormInclusion f i p) (ordinaryFormInclusion f i q) ≫ μ p q =
      SheafOfModules.RingedSite.DeRham.formWedge
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) p q ≫
          ordinaryFormInclusion f i (p + q)) ∧
  HasWedgeGeneratorEquations f i μ ∧
  (∀ p q : ℕ,
    restrictedWedgeComponent f i μ p q ≫ differential f i h_defined (p + q) =
      (differential f i h_defined p ▷ (term f i q : Modules f.toLRSHom.toShHom)) ≫
          restrictedWedgeComponent f i μ (p + 1) q ≫
          eqToHom (congrArg (fun n ↦ (term f i n : Modules f.toLRSHom.toShHom))
            (Nat.succ_add p q)) +
        ((-1 : ℤ) ^ p) •
          (((term f i p : Modules f.toLRSHom.toShHom) ◁
              differential f i h_defined q) ≫
            restrictedWedgeComponent f i μ p (q + 1) ≫
            eqToHom (congrArg (fun n ↦ (term f i n : Modules f.toLRSHom.toShHom))
              (Nat.add_succ p q))))

/-- The canonical logarithmic wedge, descended from its explicit local generator formulas. -/
noncomputable def wedgeFamily {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) : WedgeFamily f i :=
  fun p q ↦ SheafOfModules.Subobject.generatedBySections.tensorDesc X.sheaf
    (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom p) (poleLine i))
    (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom q) (poleLine i))
    (generatorOpen f i p) (generatorOpen f i q)
    (formGeneratorSection f i p) (formGeneratorSection f i q)
    (wedgeFromGenerators f i p q) (wedgeFromGenerators_relations f i h_defined p q)

/-- The logarithmic product has the prescribed free-presentation formula. -/
theorem wedgeFamily_presentation {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p q : ℕ) :
    SheafOfModules.Subobject.generatedBySections.tensorPresentation X.sheaf
        (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom p) (poleLine i))
        (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom q) (poleLine i))
        (generatorOpen f i p) (generatorOpen f i q)
        (formGeneratorSection f i p) (formGeneratorSection f i q) ≫
      wedgeFamily f i h_defined p q = wedgeFromGenerators f i p q :=
  SheafOfModules.Subobject.generatedBySections.tensorPresentation_tensorDesc X.sheaf
    (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom p) (poleLine i))
    (tensorObj (RingedSpace.DeRham.form f.toLRSHom.toShHom q) (poleLine i))
    (generatorOpen f i p) (generatorOpen f i q)
    (formGeneratorSection f i p) (formGeneratorSection f i q)
    (wedgeFromGenerators f i p q) (wedgeFromGenerators_relations f i h_defined p q)

/-- The canonical logarithmic wedge satisfies its extension and Leibniz specification. -/
theorem wedgeFamily_spec {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    IsWedgeFamily f i h_defined (wedgeFamily f i h_defined) := sorry

/-- Any logarithmic wedge family with the defining properties is the canonical family. -/
theorem wedgeFamily_unique {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (μ : WedgeFamily f i)
    (hμ : IsWedgeFamily f i h_defined μ) : μ = wedgeFamily f i h_defined := sorry

/-- There is a unique `𝒪_X`-bilinear logarithmic wedge family with the ordinary and `dlog`
generator formulas and satisfying the graded Leibniz rule. -/
theorem existsUnique_wedgeFamily {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    ∃! μ : WedgeFamily f i, IsWedgeFamily f i h_defined μ := by
  refine ⟨wedgeFamily f i h_defined, wedgeFamily_spec f i h_defined, ?_⟩
  intro μ hμ
  exact wedgeFamily_unique f i h_defined μ hμ

/-- The canonical homogeneous logarithmic wedge product. -/
noncomputable def wedgeComponent {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p q : ℕ) :
    tensorObj (term f i p : Modules f.toLRSHom.toShHom) (term f i q) ⟶
      (term f i (p + q) : Modules f.toLRSHom.toShHom) :=
  restrictedWedgeComponent f i (wedgeFamily f i h_defined) p q

/-- The canonical logarithmic wedge obeys the graded Leibniz equation. -/
theorem wedgeComponent_leibniz {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p q : ℕ) :
    wedgeComponent f i h_defined p q ≫ differential f i h_defined (p + q) =
      (differential f i h_defined p ▷ (term f i q : Modules f.toLRSHom.toShHom)) ≫
          wedgeComponent f i h_defined (p + 1) q ≫
          eqToHom (congrArg (fun n ↦ (term f i n : Modules f.toLRSHom.toShHom))
            (Nat.succ_add p q)) +
        ((-1 : ℤ) ^ p) •
          (((term f i p : Modules f.toLRSHom.toShHom) ◁
              differential f i h_defined q) ≫
            wedgeComponent f i h_defined p (q + 1) ≫
            eqToHom (congrArg (fun n ↦ (term f i n : Modules f.toLRSHom.toShHom))
              (Nat.add_succ p q))) := sorry

/-- The wedge morphism on the nonnegative logarithmic de Rham complex. -/
noncomputable def natWedge {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    HomologicalComplex.tensorObj (natComplex f i h_defined) (natComplex f i h_defined) ⟶
      natComplex f i h_defined where
  f n := HomologicalComplex.mapBifunctorDesc
    (K₁ := natComplex f i h_defined) (K₂ := natComplex f i h_defined)
    (F := curriedTensor (Modules f.toLRSHom.toShHom)) (c := up ℕ)
    fun p q h ↦ wedgeComponent f i h_defined p q ≫
      eqToHom (congrArg (natComplex f i h_defined).X h)
  comm' := sorry

/-- The logarithmic wedge on the integral complex, obtained by extension from nonnegative
degrees. -/
noncomputable def wedge {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    HomologicalComplex.tensorObj (complex f i h_defined) (complex f i h_defined) ⟶
      complex f i h_defined :=
  embeddingUpNat.extendTensorHom (natComplex f i h_defined) (natComplex f i h_defined) ≫
    (embeddingUpNat.extendFunctor _).map (natWedge f i h_defined)

/-- The homogeneous multiplication on the integral logarithmic complex. -/
noncomputable abbrev mul {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (n m : ℤ) :=
  HomologicalComplex.Monoidal.tensorHomComponent (wedge f i h_defined) n m

/-- The unit of the logarithmic algebra is the ordinary de Rham unit followed by the canonical
ordinary inclusion. -/
noncomputable def one {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    𝟙_ (Modules f.toLRSHom.toShHom) ⟶ (complex f i h_defined).X 0 :=
  (AlgebraicGeometry.Scheme.DeRham.gaussManinDeRhamDGA f).one ≫
    (ordinaryInclusion f i h_defined).f 0

/-- Associativity of the homogeneous logarithmic wedge. -/
theorem mul_assoc {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (n m k : ℤ) :
    (α_ ((complex f i h_defined).X n) ((complex f i h_defined).X m)
        ((complex f i h_defined).X k)).hom ≫
        ((complex f i h_defined).X n ◁ mul f i h_defined m k) ≫
        mul f i h_defined n (m + k) =
      (mul f i h_defined n m ▷ (complex f i h_defined).X k) ≫
        mul f i h_defined (n + m) k ≫
        eqToHom (congrArg (complex f i h_defined).X (Int.add_assoc n m k)) := sorry

/-- The logarithmic unit is a left identity. -/
theorem one_mul {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (n : ℤ) :
    (λ_ ((complex f i h_defined).X n)).hom =
      (one f i h_defined ▷ (complex f i h_defined).X n) ≫
        mul f i h_defined 0 n ≫
        eqToHom (congrArg (complex f i h_defined).X (zero_add n)) := sorry

/-- The logarithmic unit is a right identity. -/
theorem mul_one {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (n : ℤ) :
    (ρ_ ((complex f i h_defined).X n)).hom =
      ((complex f i h_defined).X n ◁ one f i h_defined) ≫
        mul f i h_defined n 0 ≫
        eqToHom (congrArg (complex f i h_defined).X (add_zero n)) := sorry

/-- The differential on logarithmic forms obeys the graded Leibniz rule. -/
theorem d_mul {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (n m : ℤ) :
    mul f i h_defined n m ≫
        (complex f i h_defined).d (n + m) (n + m + 1) =
      (((complex f i h_defined).d n (n + 1)) ▷ (complex f i h_defined).X m) ≫
          mul f i h_defined (n + 1) m ≫
          eqToHom (congrArg (complex f i h_defined).X
            ((Int.add_assoc n 1 m).trans
              ((congrArg (fun a : ℤ ↦ n + a) (Int.add_comm 1 m)).trans
                (Int.add_assoc n m 1).symm))) +
        n.negOnePow •
          (((complex f i h_defined).X n ◁
              (complex f i h_defined).d m (m + 1)) ≫
            mul f i h_defined n (m + 1) ≫
            eqToHom (congrArg (complex f i h_defined).X
              (Int.add_assoc n m 1).symm)) := sorry

/-- The canonical differential graded algebra of logarithmic relative forms. -/
noncomputable def dga {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    @SheafOfModules.RingedSite.DifferentialGradedAlgebra.{u, u, u}
      _ _ (_root_.Opens.grothendieckTopology X) _ _ _
      (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom) where
  toComplex := complex f i h_defined
  mul := mul f i h_defined
  one := one f i h_defined
  mul_assoc := mul_assoc f i h_defined
  one_mul := one_mul f i h_defined
  mul_one := mul_one f i h_defined
  d_mul := d_mul f i h_defined

/-- The logarithmic DGA has the canonical logarithmic complex as its underlying complex. -/
theorem dga_toComplex {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    (dga f i h_defined).toComplex = complex f i h_defined := sorry

/-- The multiplication of the logarithmic DGA is the homogeneous component of `wedge`. -/
theorem dga_mul {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (n m : ℤ) :
    (dga f i h_defined).mul n m = mul f i h_defined n m := sorry

/-- The ordinary de Rham inclusion preserves the unit of the logarithmic algebra. -/
theorem ordinaryHom_comm_one {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    (AlgebraicGeometry.Scheme.DeRham.gaussManinDeRhamDGA f).one ≫
        (ordinaryInclusion f i h_defined).f 0 = (dga f i h_defined).one := sorry

/-- The ordinary de Rham inclusion preserves homogeneous wedge products. -/
theorem ordinaryHom_comm_mul {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (n m : ℤ) :
    (AlgebraicGeometry.Scheme.DeRham.gaussManinDeRhamDGA f).mul n m ≫
        (ordinaryInclusion f i h_defined).f (n + m) =
      ((ordinaryInclusion f i h_defined).f n ▷
          (AlgebraicGeometry.Scheme.DeRham.gaussManinDeRhamDGA f).toComplex.X m) ≫
        ((dga f i h_defined).toComplex.X n ◁
          (ordinaryInclusion f i h_defined).f m) ≫
        (dga f i h_defined).mul n m := sorry

/-- The canonical inclusion from ordinary to logarithmic forms as a morphism of differential
graded algebras. -/
noncomputable def ordinaryHom {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    @SheafOfModules.RingedSite.DifferentialGradedAlgebra.Hom.{u, u, u}
      _ _ (_root_.Opens.grothendieckTopology X) _ _ _
      (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom)
      (AlgebraicGeometry.Scheme.DeRham.gaussManinDeRhamDGA f) (dga f i h_defined) where
  hom := ordinaryInclusion f i h_defined
  comm_one := ordinaryHom_comm_one f i h_defined
  comm_mul := ordinaryHom_comm_mul f i h_defined

/-- The underlying cochain map of the ordinary DGA homomorphism is the canonical ordinary
inclusion. -/
theorem ordinaryHom_hom {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    (ordinaryHom f i h_defined).hom = ordinaryInclusion f i h_defined := sorry

/-- A candidate pair of inverse maps between the exterior-power sheaf and logarithmic forms. -/
abbrev ExteriorPowerPair {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (p : ℕ) :=
  ((_root_.SheafOfModules.RingedSite.ExteriorPower.sheaf X.sheaf (form f i 1) p ⟶ form f i p) ×
    (form f i p ⟶ _root_.SheafOfModules.RingedSite.ExteriorPower.sheaf X.sheaf (form f i 1) p))

/-- Families of comparison pairs between exterior powers and logarithmic forms in every
degree. -/
abbrev ExteriorPowerFamily {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] :=
  ∀ p : ℕ, ExteriorPowerPair f i p

/-- An exterior-power comparison family is inverse in every degree, is the canonical map in
degree one, and transports exterior multiplication to logarithmic wedge. -/
def IsExteriorPowerFamily {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i)
    (e : ExteriorPowerFamily f i) : Prop :=
  (∀ p : ℕ, (e p).1 ≫ (e p).2 = 𝟙 _ ∧ (e p).2 ≫ (e p).1 = 𝟙 _) ∧
  (ExteriorPower.degreeOne X.sheaf (form f i 1) ≫ (e 1).1 = 𝟙 _) ∧
    ∀ p q : ℕ,
      tensorHom (e p).1 (e q).1 ≫ wedgeFamily f i h_defined p q =
        ExteriorPower.mul X.sheaf (form f i 1) p q ≫ (e (p + q)).1

/-- Iterate the fixed logarithmic wedge on local one-forms. The empty product is the
ordinary unit, and the successor step wedges the first input with the remaining inputs. -/
noncomputable def iteratedWedgeSection {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (U : X.Opensᵒᵖ) :
    ∀ p : ℕ, (Fin p → (form f i 1).val.obj U) → (form f i p).val.obj U
  | 0, _ =>
      (ordinaryFormInclusion f i 0).val.app U
        (SheafOfModules.RingedSite.DeRham.basicForm
          (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) 0 U 1 Fin.elim0)
  | p + 1, v =>
      (eqToHom (congrArg (form f i) (Nat.one_add p))).val.app U
        ((wedgeFamily f i h_defined 1 p).val.app U
          (SheafOfModules.RingedSite.tensorSection X.sheaf U (v 0)
            (iteratedWedgeSection f i h_defined U p (Fin.tail v))))

/-- Iterated wedge is additive in each input. -/
theorem iteratedWedgeSection_add {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (U : X.Opensᵒᵖ)
    (p : ℕ) (v : Fin p → (form f i 1).val.obj U) (j : Fin p)
    (x y : (form f i 1).val.obj U) :
    iteratedWedgeSection f i h_defined U p (Function.update v j (x + y)) =
      iteratedWedgeSection f i h_defined U p (Function.update v j x) +
        iteratedWedgeSection f i h_defined U p (Function.update v j y) := sorry

/-- Iterated wedge is linear over the full local structure ring in each input. -/
theorem iteratedWedgeSection_smul {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (U : X.Opensᵒᵖ)
    (p : ℕ) (v : Fin p → (form f i 1).val.obj U) (j : Fin p)
    (r : X.sheaf.obj.obj U) (x : (form f i 1).val.obj U) :
    iteratedWedgeSection f i h_defined U p (Function.update v j (r • x)) =
      r • iteratedWedgeSection f i h_defined U p (Function.update v j x) := sorry

/-- Repeated inputs vanish, including in characteristic two. This is the alternating
relation itself, rather than just skew commutativity. It follows locally from the ordinary
alternating wedge and the expression of every log one-form as an ordinary form plus a
multiple of a single dlog generator. -/
theorem iteratedWedgeSection_alternating {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (U : X.Opensᵒᵖ)
    (p : ℕ) (v : Fin p → (form f i 1).val.obj U) (j k : Fin p)
    (h : v j = v k) (hjk : j ≠ k) :
    iteratedWedgeSection f i h_defined U p v = 0 := sorry

/-- The alternating map with the specified iterated-wedge formula. All auxiliary fields
are propositions; the underlying function is fixed before invoking the exterior universal
property. -/
noncomputable def iteratedWedgeAlternating {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (U : X.Opensᵒᵖ) (p : ℕ) :
    ModuleCat.AlternatingMap (R := X.sheaf.obj.obj U)
      ((form f i 1).val.obj U) ((form f i p).val.obj U) p where
  toMultilinearMap := MultilinearMap.mk' (iteratedWedgeSection f i h_defined U p)
    (iteratedWedgeSection_add f i h_defined U p)
    (iteratedWedgeSection_smul f i h_defined U p)
  map_eq_zero_of_eq' := iteratedWedgeSection_alternating f i h_defined U p

/-- The maps induced from iterated wedge by the exterior-power universal property commute
with restriction. -/
theorem exteriorPowerHomApp_naturality {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p : ℕ)
    {U V : X.Opensᵒᵖ} (a : U ⟶ V) :
    (_root_.SheafOfModules.RingedSite.ExteriorPower.presheaf X.sheaf (form f i 1) p).map a ≫
        (ModuleCat.restrictScalars (X.sheaf.obj.map a).hom).map
          (ModuleCat.exteriorPower.desc (R := X.sheaf.obj.obj V)
            (iteratedWedgeAlternating f i h_defined V p)) =
      ModuleCat.exteriorPower.desc (R := X.sheaf.obj.obj U)
        (iteratedWedgeAlternating f i h_defined U p) ≫
        (form f i p).val.map a := sorry

/-- The fixed comparison on the sectionwise exterior-power presheaf. -/
noncomputable def exteriorPowerPresheafHom {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p : ℕ) :
    _root_.SheafOfModules.RingedSite.ExteriorPower.presheaf X.sheaf (form f i 1) p ⟶ (form f i p).val where
  app U := ModuleCat.exteriorPower.desc (R := X.sheaf.obj.obj U)
        (iteratedWedgeAlternating f i h_defined U p)
  naturality a := exteriorPowerHomApp_naturality f i h_defined p a

/-- On an exterior generator, the comparison is exactly the specified iterated wedge. -/
@[simp]
theorem exteriorPowerPresheafHom_mk {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p : ℕ) (U : X.Opensᵒᵖ)
    (v : Fin p → (form f i 1).val.obj U) :
    (exteriorPowerPresheafHom f i h_defined p).app U
        (ModuleCat.exteriorPower.mk (R := X.sheaf.obj.obj U) v) = iteratedWedgeSection f i h_defined U p v :=
  ModuleCat.exteriorPower.desc_mk (R := X.sheaf.obj.obj U) _ _

/-- The fixed forward comparison, obtained by sheafifying the map induced from iterated
wedge. No isomorphism or family is selected to define this morphism. -/
noncomputable def exteriorPowerHom {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p : ℕ) :
    _root_.SheafOfModules.RingedSite.ExteriorPower.sheaf X.sheaf (form f i 1) p ⟶ form f i p :=
  ExteriorPower.desc X.sheaf p (exteriorPowerPresheafHom f i h_defined p)

/-- The sheaf comparison has the fixed sectionwise iterated-wedge description. -/
@[simp]
theorem exteriorPowerHom_spec {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p : ℕ) :
    moduleSheafificationHomEquiv X.sheaf
        (_root_.SheafOfModules.RingedSite.ExteriorPower.presheaf X.sheaf (form f i 1) p) (form f i p)
        (exteriorPowerHom f i h_defined p) = exteriorPowerPresheafHom f i h_defined p :=
  ExteriorPower.desc_spec X.sheaf p (exteriorPowerPresheafHom f i h_defined p)

/-- D1 debt: the specified forward iterated-wedge comparison is an isomorphism. Its inverse
is uniquely determined. Locally this is the exterior algebra of the split ordinary
one-forms with the distinguished df generator replaced by dlog(f). -/
theorem exteriorPowerHom_isIso {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p : ℕ) :
    IsIso (exteriorPowerHom f i h_defined p) := sorry

/-- The forward map is fixed by iterated wedge. Only its unique inverse is obtained using
D1 and the separately named isomorphism obligation. -/
noncomputable def exteriorPowerFamily {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    ExteriorPowerFamily f i := fun p ↦ by
  letI := exteriorPowerHom_isIso f i h_defined p
  exact ⟨exteriorPowerHom f i h_defined p, inv (exteriorPowerHom f i h_defined p)⟩

/-- The canonical exterior-power family satisfies its inverse and multiplication laws. -/
theorem exteriorPowerFamily_spec {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    IsExteriorPowerFamily f i h_defined (exteriorPowerFamily f i h_defined) := sorry

/-- Any normalized multiplicative exterior-power comparison is the canonical family. -/
theorem exteriorPowerFamily_unique {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i)
    (e : ExteriorPowerFamily f i) (he : IsExteriorPowerFamily f i h_defined e) :
    e = exteriorPowerFamily f i h_defined := sorry

/-- There is a unique normalized multiplicative exterior-power comparison family. -/
theorem existsUnique_exteriorPowerFamily {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    ∃! e : ExteriorPowerFamily f i, IsExteriorPowerFamily f i h_defined e :=
  ⟨exteriorPowerFamily f i h_defined, exteriorPowerFamily_spec f i h_defined,
    fun e he ↦ exteriorPowerFamily_unique f i h_defined e he⟩

/-- The exterior-power comparison maps compose to the identity on the exterior power. -/
theorem exteriorPowerPair_hom_inv {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p : ℕ) :
    (exteriorPowerFamily f i h_defined p).1 ≫
      (exteriorPowerFamily f i h_defined p).2 = 𝟙 _ := by
  letI := exteriorPowerHom_isIso f i h_defined p
  exact IsIso.hom_inv_id (exteriorPowerHom f i h_defined p)

/-- The exterior-power comparison maps compose to the identity on logarithmic forms. -/
theorem exteriorPowerPair_inv_hom {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p : ℕ) :
    (exteriorPowerFamily f i h_defined p).2 ≫
      (exteriorPowerFamily f i h_defined p).1 = 𝟙 _ := by
  letI := exteriorPowerHom_isIso f i h_defined p
  exact IsIso.inv_hom_id (exteriorPowerHom f i h_defined p)

/-- The canonical identification `Λ^p Ω^1_[X/S](log Y) ≅ Ω^p_[X/S](log Y)`. -/
noncomputable def exteriorPowerIso {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p : ℕ) :
    _root_.SheafOfModules.RingedSite.ExteriorPower.sheaf X.sheaf (form f i 1) p ≅ form f i p where
  hom := (exteriorPowerFamily f i h_defined p).1
  inv := (exteriorPowerFamily f i h_defined p).2
  hom_inv_id := exteriorPowerPair_hom_inv f i h_defined p
  inv_hom_id := exteriorPowerPair_inv_hom f i h_defined p

/-- The isomorphism retains the fixed forward comparison as its hom. -/
@[simp]
theorem exteriorPowerIso_hom {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p : ℕ) :
    (exteriorPowerIso f i h_defined p).hom = exteriorPowerHom f i h_defined p := rfl

/-- The degree-one component of `exteriorPowerIso` is the canonical first-exterior-power
identification. -/
theorem exteriorPowerIso_hom_degreeOne {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) :
    ExteriorPower.degreeOne X.sheaf (form f i 1) ≫
      (exteriorPowerIso f i h_defined 1).hom = 𝟙 _ :=
  (exteriorPowerFamily_spec f i h_defined).2.1

/-- The homs of `exteriorPowerIso` transport exterior multiplication to logarithmic wedge. -/
theorem exteriorPowerIso_hom_mul {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p q : ℕ) :
    tensorHom (exteriorPowerIso f i h_defined p).hom
        (exteriorPowerIso f i h_defined q).hom ≫ wedgeFamily f i h_defined p q =
      ExteriorPower.mul X.sheaf (form f i 1) p q ≫
        (exteriorPowerIso f i h_defined (p + q)).hom :=
  (exteriorPowerFamily_spec f i h_defined).2.2 p q

/-- A divisor right action extends restriction of the ordinary wedge product. -/
def IsDivisorRightAction {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    (p q : ℕ)
    (a : tensorObj ((divisorComplex f i).X ((p + 1 : ℕ) : ℤ))
      (RingedSpace.DeRham.term f.toLRSHom.toShHom q) ⟶
        (divisorComplex f i).X ((p + q + 1 : ℕ) : ℤ)) : Prop :=
  tensorHom (divisorRestriction f i p) (𝟙 _) ≫ a =
    SheafOfModules.RingedSite.DeRham.wedgeComponent
        (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) p q ≫
      divisorRestriction f i (p + q) ≫
      eqToHom (congrArg (divisorComplex f i).X
        (congrArg Int.ofNat (Nat.add_assoc p q 1).symm))

/-- Undo the shift and extension in the positive degrees of the divisor complex. -/
noncomputable def divisorTermIso {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    (p : ℕ) :
    (divisorComplex f i).X ((p + 1 : ℕ) : ℤ) ≅
      (RingedSpace.DeRham.pushforward (divisorSquare f i)).obj
        (RingedSpace.DeRham.term (i ≫ f).toLRSHom.toShHom p) :=
  (divisorUnshiftedComplex f i).shiftFunctorObjXIso (-1 : ℤ)
      ((p + 1 : ℕ) : ℤ) (p : ℤ) (degree_shift p) ≪≫
    (((RingedSpace.DeRham.pushforwardComplex (divisorSquare f i)).obj
      (RingedSpace.DeRham.complex (i ≫ f).toLRSHom.toShHom)).extendXIso
        embeddingUpNat (embeddingUpNat_eq p))

/-- Right multiplication on the shifted divisor complex: restrict the right input to Y,
use the direct-image tensor comparison, then apply the ordinary wedge on Y. -/
noncomputable def divisorRightActionComponent {S X Y : Scheme.{u}} (f : X ⟶ S)
    (i : Y ⟶ X) (p q : ℕ) :
    tensorObj ((divisorComplex f i).X ((p + 1 : ℕ) : ℤ))
      (RingedSpace.DeRham.term f.toLRSHom.toShHom q) ⟶
        (divisorComplex f i).X ((p + q + 1 : ℕ) : ℤ) := by
  letI : (RingedSpace.DeRham.baseChangeHom (divisorSquare f i)).base.IsContinuous
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) := by
    change (TopologicalSpace.Opens.map i.toLRSHom.toShHom.hom.base).IsContinuous _ _
    infer_instance
  exact tensorHom (divisorTermIso f i p).hom
      ((RingedSpace.DeRham.map (divisorSquare f i)).f q) ≫
    ModuleSheafification.pushforwardTensorComparison
      (RingedSpace.DeRham.baseChangeHom (divisorSquare f i)).structureSheafMap
      (RingedSpace.DeRham.term (i ≫ f).toLRSHom.toShHom p)
      (RingedSpace.DeRham.term (i ≫ f).toLRSHom.toShHom q) ≫
    (RingedSpace.DeRham.pushforward (divisorSquare f i)).map
      (SheafOfModules.RingedSite.DeRham.wedgeComponent
        (RingedSpace.DeRham.structureMap (i ≫ f).toLRSHom.toShHom) p q) ≫
    (divisorTermIso f i (p + q)).inv

/-- The divisor right action satisfies its restriction-of-wedge characterization. -/
theorem divisorRightActionComponent_spec {S X Y : Scheme.{u}} (f : X ⟶ S)
    (i : Y ⟶ X) (p q : ℕ) :
    IsDivisorRightAction f i p q (divisorRightActionComponent f i p q) := sorry

/-- Restriction of ordinary wedge determines the divisor right action when the tensor of
restriction with the identity is epimorphic. The component itself needs no such hypothesis. -/
theorem existsUnique_divisorRightAction {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    (p q : ℕ)
    [Epi (tensorHom (divisorRestriction f i p)
      (𝟙 (RingedSpace.DeRham.term f.toLRSHom.toShHom q)))] :
    ∃! a : tensorObj ((divisorComplex f i).X ((p + 1 : ℕ) : ℤ))
        (RingedSpace.DeRham.term f.toLRSHom.toShHom q) ⟶
          (divisorComplex f i).X ((p + q + 1 : ℕ) : ℤ),
      IsDivisorRightAction f i p q a := by
  refine ⟨divisorRightActionComponent f i p q, divisorRightActionComponent_spec f i p q, ?_⟩
  intro a ha
  apply (cancel_epi (tensorHom (divisorRestriction f i p)
    (𝟙 (RingedSpace.DeRham.term f.toLRSHom.toShHom q)))).mp
  exact ha.trans (divisorRightActionComponent_spec f i p q).symm

/-- Degree arithmetic for multiplying a degree-`p + 1` logarithmic form by a degree-`q`
ordinary form before taking residue. -/
theorem wedgeResidueDegree (p q : ℕ) : (p + 1) + q = p + q + 1 :=
  Nat.succ_add p q

/-- Residue is compatible with right multiplication by restricted ordinary forms. -/
theorem residue_wedge {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsEffectiveCartierDivisor i] (h_defined : IsDefined f i) (p q : ℕ) :
    tensorHom (𝟙 (term f i (p + 1) : Modules f.toLRSHom.toShHom))
          (ordinaryInclusionComponent f i q) ≫
        wedgeComponent f i h_defined (p + 1) q ≫
        eqToHom (congrArg (fun n ↦ (term f i n : Modules f.toLRSHom.toShHom))
          (wedgeResidueDegree p q)) ≫
        residueComponent f i h_defined (p + q) =
      tensorHom (residueComponent f i h_defined p)
          (𝟙 (RingedSpace.DeRham.term f.toLRSHom.toShHom q)) ≫
        divisorRightActionComponent f i p q := sorry

end AlgebraicGeometry.RingedSpace.DeRham.LogPole.Canonical
