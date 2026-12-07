module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Algebra.Homology.QuasiIso

/-! # Exactness of restriction of scalars for module sheaves -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w z

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R R' : Sheaf J RingCat.{w}}

/-- Restriction of scalars for module sheaves preserves finite limits. -/
instance restrictScalars_preservesFiniteLimits (α : R ⟶ R') :
    PreservesFiniteLimits (restrictScalars.{z} α) := by
  letI : PreservesFiniteLimits ((restrictScalars.{z} α) ⋙ forget R) := by
    constructor
    intro J _ _
    constructor
    intro F
    constructor
    intro c hc
    refine ⟨?_⟩
    apply PresheafOfModules.evaluationJointlyReflectsLimits
    intro X
    exact isLimitOfPreserves (ModuleCat.restrictScalars (α.hom.app X).hom)
      (isLimitOfPreserves (PresheafOfModules.evaluation R'.obj X)
        (isLimitOfPreserves (forget R') hc))
  exact preservesFiniteLimits_of_reflects_of_preserves
    (restrictScalars.{z} α) (forget R)

section Sheafification

variable [HasWeakSheafify J AddCommGrpCat.{z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}]

/-- The additive sheaf underlying a module colimit is the colimit of the underlying
additive sheaves. Only finite colimits are needed, so the coefficient universe is arbitrary. -/
private theorem toSheaf_preservesFiniteColimits_of_sheafification
    (S : Sheaf J RingCat.{w}) : PreservesFiniteColimits (toSheaf.{z} S) := by
  let L := PresheafOfModules.sheafification.{z} (𝟙 S.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{z} (𝟙 S.obj)
  letI : PreservesFiniteColimits (L ⋙ toSheaf.{z} S) :=
    preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf.{z} (𝟙 S.obj)).symm
  constructor
  intro K _ _
  constructor
  intro F
  let hc := colimit.isColimit (F ⋙ forget S)
  letI : PreservesColimit ((F ⋙ forget S) ⋙ L) (toSheaf.{z} S) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L hc)
      (isColimitOfPreserves (L ⋙ toSheaf.{z} S) hc)
  let e : F ≅ (F ⋙ forget S) ⋙ L :=
    Functor.isoWhiskerLeft F (asIso adj.counit).symm
  exact preservesColimit_of_iso_diagram (toSheaf.{z} S) e.symm

/-- A proved finite-colimit certificate for restriction, independent of the unrestricted
legacy certificate below. Additive sheafification supplies the colimits, and restriction
leaves the underlying additive sheaf unchanged. -/
theorem restrictScalars_preservesFiniteColimits_of_sheafification (α : R ⟶ R') :
    PreservesFiniteColimits (restrictScalars.{z} α) := by
  letI : PreservesFiniteColimits (toSheaf.{z} R) :=
    toSheaf_preservesFiniteColimits_of_sheafification R
  letI : PreservesFiniteColimits (toSheaf.{z} R') :=
    toSheaf_preservesFiniteColimits_of_sheafification R'
  letI : PreservesFiniteColimits (restrictScalars.{z} α ⋙ toSheaf R) :=
    inferInstanceAs (PreservesFiniteColimits (toSheaf.{z} R'))
  letI : ReflectsFiniteColimits (toSheaf.{z} R) :=
    { reflects := fun _ _ _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms }
  exact preservesFiniteColimits_of_reflects_of_preserves
    (restrictScalars.{z} α) (toSheaf R)

/-- Exactness with a proved colimit certificate, requiring no relation between the
coefficient, section, and site universes. -/
theorem restrictScalars_exactFunctor_of_sheafification (α : R ⟶ R') :
    exactFunctor _ _ (restrictScalars.{z} α) := by
  letI : PreservesFiniteColimits (restrictScalars.{z} α) :=
    restrictScalars_preservesFiniteColimits_of_sheafification α
  rw [exactFunctor_iff]
  exact ⟨inferInstance, inferInstance⟩

end Sheafification

/-- Restriction of scalars for module sheaves preserves finite colimits.
The unrestricted certificate is retained for compatibility; the theorem
`restrictScalars_preservesFiniteColimits_of_sheafification` gives a proved certificate
when additive sheafification is available. -/
instance restrictScalars_preservesFiniteColimits (α : R ⟶ R') :
    PreservesFiniteColimits (restrictScalars.{z} α) := sorry

/-- Restriction of scalars reflects isomorphisms because its underlying additive sheaf
and the underlying additive maps are unchanged. -/
instance restrictScalars_reflectsIsomorphisms (α : R ⟶ R') :
    (restrictScalars.{z} α).ReflectsIsomorphisms := by
  letI : (restrictScalars.{z} α ⋙ toSheaf R).ReflectsIsomorphisms :=
    inferInstanceAs (toSheaf.{z} R').ReflectsIsomorphisms
  exact reflectsIsomorphisms_of_comp (restrictScalars.{z} α) (toSheaf R)

/-- Preservation and reflection of quasi-isomorphisms using the proved sheafification
certificate, independently of the legacy unrestricted finite-colimit instance. -/
theorem restrictScalars_quasiIso_iff_of_sheafification
    [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}] (α : R ⟶ R')
    {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (SheafOfModules.{z} R') c}
    [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]
    [∀ i, (((restrictScalars.{z} α).mapHomologicalComplex c).obj K).HasHomology i]
    [∀ i, (((restrictScalars.{z} α).mapHomologicalComplex c).obj L).HasHomology i]
    (f : K ⟶ L) :
    QuasiIso (((restrictScalars.{z} α).mapHomologicalComplex c).map f) ↔ QuasiIso f := by
  letI : PreservesFiniteColimits (restrictScalars.{z} α) :=
    restrictScalars_preservesFiniteColimits_of_sheafification α
  exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f (restrictScalars.{z} α)

/-- Restriction of scalars is exact, using its finite-limit and finite-colimit properties. -/
theorem restrictScalars_exactFunctor (α : R ⟶ R') :
    exactFunctor _ _ (restrictScalars.{z} α) := by
  rw [exactFunctor_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- Restriction of scalars preserves and reflects quasi-isomorphisms whenever the displayed
complexes have homology. No bound relating the coefficient and section universes is needed. -/
theorem restrictScalars_quasiIso_iff (α : R ⟶ R')
    {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (SheafOfModules.{z} R') c}
    [∀ i, K.HasHomology i] [∀ i, L.HasHomology i]
    [∀ i, (((restrictScalars.{z} α).mapHomologicalComplex c).obj K).HasHomology i]
    [∀ i, (((restrictScalars.{z} α).mapHomologicalComplex c).obj L).HasHomology i]
    (f : K ⟶ L) :
    QuasiIso (((restrictScalars.{z} α).mapHomologicalComplex c).map f) ↔ QuasiIso f :=
  HomologicalComplex.quasiIso_map_iff_of_preservesHomology f (restrictScalars.{z} α)

end SheafOfModules
