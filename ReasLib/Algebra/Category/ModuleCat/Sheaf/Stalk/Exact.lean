module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.Sheaves.Abelian
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Skyscraper

/-!
# Exactness detected on module stalks

The generic `SheafOfModules` results in this file isolate finite-(co)limit preservation and the
stalkwise criteria for zero objects, mono/epi/isomorphisms, and short exact sequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace SheafOfModules

section Forgetful

universe w r v

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Forgetting a sheaf of modules to its underlying sheaf of additive groups preserves finite
colimits. Together with mathlib's finite-limit preservation instance, this makes
`SheafOfModules.toSheaf` an exact functor at the canonical site-theoretic level. -/
noncomputable instance toSheaf_preservesFiniteColimits
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (𝒪 : Sheaf J RingCat.{r}) :
    PreservesFiniteColimits (toSheaf.{w} 𝒪) := sorry

end Forgetful

variable {Z : TopCat.{u}}

/-- Taking stalks of module sheaves over a ring sheaf preserves finite limits. -/
instance stalkFunctor_preservesFiniteLimits
    (𝒪 : Z.Sheaf RingCat.{u}) (x : Z) :
    PreservesFiniteLimits (stalkFunctor 𝒪 x) := by
  letI : PreservesFiniteLimits
      (stalkFunctor 𝒪 x ⋙ forget₂ (ModuleCat (𝒪.presheaf.stalk x)) AddCommGrpCat.{u}) := by
    change PreservesFiniteLimits (toSheaf.{u} 𝒪 ⋙
      (TopCat.Sheaf.forget AddCommGrpCat.{u} Z ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x))
    exact @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ inferInstance
      (TopCat.Sheaf.instPreservesFiniteLimitsCompPresheafForgetStalkFunctor
        (C := AddCommGrpCat.{u}) x)
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat (𝒪.presheaf.stalk x)) AddCommGrpCat.{u})

/-- Taking stalks of module sheaves over a ring sheaf preserves finite colimits. -/
instance stalkFunctor_preservesFiniteColimits
    (𝒪 : Z.Sheaf RingCat.{u}) (x : Z) :
    PreservesFiniteColimits (stalkFunctor 𝒪 x) := sorry

/-- A sheaf of modules over a ring sheaf is zero exactly when all of its stalk modules are zero. -/
theorem isZero_iff_stalkFunctor_obj_isZero
    (𝒪 : Z.Sheaf RingCat.{u}) (ℱ : SheafOfModules 𝒪) :
    IsZero ℱ ↔ ∀ x : Z, IsZero ((stalkFunctor 𝒪 x).obj ℱ) := sorry

/-- A morphism of module sheaves over a ring sheaf is monic exactly when all of its stalk-module
morphisms are monic. -/
theorem mono_iff_stalkFunctor_map_mono
    (𝒪 : Z.Sheaf RingCat.{u}) {ℱ 𝒢 : SheafOfModules 𝒪} (f : ℱ ⟶ 𝒢) :
    Mono f ↔ ∀ x : Z, Mono ((stalkFunctor 𝒪 x).map f) := sorry

/-- A morphism of module sheaves over a ring sheaf is epic exactly when all of its stalk-module
morphisms are epic. -/
theorem epi_iff_stalkFunctor_map_epi
    (𝒪 : Z.Sheaf RingCat.{u}) {ℱ 𝒢 : SheafOfModules 𝒪} (f : ℱ ⟶ 𝒢) :
    Epi f ↔ ∀ x : Z, Epi ((stalkFunctor 𝒪 x).map f) := sorry

/-- A morphism of module sheaves over a ring sheaf is an isomorphism exactly when all of its
stalk-module morphisms are isomorphisms. -/
theorem isIso_iff_stalkFunctor_map_iso
    (𝒪 : Z.Sheaf RingCat.{u}) {ℱ 𝒢 : SheafOfModules 𝒪} (f : ℱ ⟶ 𝒢) :
    IsIso f ↔ ∀ x : Z, IsIso ((stalkFunctor 𝒪 x).map f) := by
  constructor
  · intro h x
    letI := h
    infer_instance
  · intro h
    haveI : ∀ x : Z, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((toSheaf _).map f).hom) := fun x ↦ by
      letI := h x
      exact Functor.map_isIso (forget₂ (ModuleCat (𝒪.presheaf.stalk x)) AddCommGrpCat)
        ((stalkFunctor 𝒪 x).map f)
    haveI : IsIso ((toSheaf _).map f) :=
      TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ((toSheaf _).map f)
    exact isIso_of_reflects_iso f (toSheaf _)

/-- A morphism of module sheaves over a ring sheaf is monic exactly when all of its stalk-module
maps are injective. -/
theorem mono_iff_stalkFunctor_map_injective
    (𝒪 : Z.Sheaf RingCat.{u}) {ℱ 𝒢 : SheafOfModules 𝒪} (f : ℱ ⟶ 𝒢) :
    Mono f ↔ ∀ x : Z, Function.Injective (((stalkFunctor 𝒪 x).map f).hom) := sorry

/-- A morphism of module sheaves over a ring sheaf is epic exactly when all of its stalk-module
maps are surjective. -/
theorem epi_iff_stalkFunctor_map_surjective
    (𝒪 : Z.Sheaf RingCat.{u}) {ℱ 𝒢 : SheafOfModules 𝒪} (f : ℱ ⟶ 𝒢) :
    Epi f ↔ ∀ x : Z, Function.Surjective (((stalkFunctor 𝒪 x).map f).hom) := sorry

/-- A morphism of module sheaves over a ring sheaf is an isomorphism exactly when all of its
stalk-module maps are bijective. -/
theorem isIso_iff_stalkFunctor_map_bijective
    (𝒪 : Z.Sheaf RingCat.{u}) {ℱ 𝒢 : SheafOfModules 𝒪} (f : ℱ ⟶ 𝒢) :
    IsIso f ↔ ∀ x : Z, Function.Bijective (((stalkFunctor 𝒪 x).map f).hom) := sorry

/-- A morphism of module sheaves over a ring sheaf is epic exactly when every stalk-module map
has full range. -/
theorem epi_iff_stalkFunctor_map_range_eq_top
    (𝒪 : Z.Sheaf RingCat.{u}) {ℱ 𝒢 : SheafOfModules 𝒪} (f : ℱ ⟶ 𝒢) :
    Epi f ↔ ∀ x : Z, ((stalkFunctor 𝒪 x).map f).hom.range = ⊤ := sorry

/-- Taking stalks of module sheaves over the underlying ring sheaf of a commutative-ring sheaf
preserves finite limits. -/
instance stalkFunctorOfCommRing_preservesFiniteLimits
    (𝒪 : Z.Sheaf CommRingCat.{u}) (x : Z) :
    PreservesFiniteLimits (stalkFunctorOfCommRing 𝒪 x) := by
  letI : PreservesFiniteLimits
      (stalkFunctorOfCommRing 𝒪 x ⋙ forget₂ (ModuleCat (𝒪.presheaf.stalk x)) AddCommGrpCat.{u}) := by
    change PreservesFiniteLimits (toSheaf.{u} (TopCat.Sheaf.ringSheafOfComm 𝒪) ⋙
      (TopCat.Sheaf.forget AddCommGrpCat.{u} Z ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x))
    exact @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ inferInstance
      (TopCat.Sheaf.instPreservesFiniteLimitsCompPresheafForgetStalkFunctor
        (C := AddCommGrpCat.{u}) x)
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat (𝒪.presheaf.stalk x)) AddCommGrpCat.{u})

/-- Taking stalks of module sheaves over the underlying ring sheaf of a commutative-ring sheaf
preserves finite colimits. -/
instance stalkFunctorOfCommRing_preservesFiniteColimits
    (𝒪 : Z.Sheaf CommRingCat.{u}) (x : Z) :
    PreservesFiniteColimits (stalkFunctorOfCommRing 𝒪 x) := by
  letI : PreservesColimits (stalkFunctorOfCommRing 𝒪 x) :=
    (PresheafOfModules.Skyscraper.sheafAdjunctionOfCommRing 𝒪 x).leftAdjoint_preservesColimits
  exact PreservesColimits.preservesFiniteColimits _

/-- A sheaf of modules over the underlying ring sheaf of a commutative-ring sheaf is zero exactly
when all of its stalk modules are zero. -/
theorem isZero_iff_stalkFunctorOfCommRing_obj_isZero
    (𝒪 : Z.Sheaf CommRingCat.{u})
    (ℱ : SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪)) :
    IsZero ℱ ↔ ∀ x : Z, IsZero ((stalkFunctorOfCommRing 𝒪 x).obj ℱ) := sorry

/-- A morphism of module sheaves over the underlying ring sheaf of a commutative-ring sheaf is
monic exactly when all of its stalk-module morphisms are monic. -/
theorem mono_iff_stalkFunctorOfCommRing_map_mono
    (𝒪 : Z.Sheaf CommRingCat.{u})
    {ℱ 𝒢 : SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪)} (f : ℱ ⟶ 𝒢) :
    Mono f ↔ ∀ x : Z, Mono ((stalkFunctorOfCommRing 𝒪 x).map f) := sorry

/-- A morphism of module sheaves over the underlying ring sheaf of a commutative-ring sheaf is
epic exactly when all of its stalk-module morphisms are epic. -/
theorem epi_iff_stalkFunctorOfCommRing_map_epi
    (𝒪 : Z.Sheaf CommRingCat.{u})
    {ℱ 𝒢 : SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪)} (f : ℱ ⟶ 𝒢) :
    Epi f ↔ ∀ x : Z, Epi ((stalkFunctorOfCommRing 𝒪 x).map f) := sorry

/-- A morphism of module sheaves over the underlying ring sheaf of a commutative-ring sheaf is an
isomorphism exactly when all of its stalk-module morphisms are isomorphisms. -/
theorem isIso_iff_stalkFunctorOfCommRing_map_iso
    (𝒪 : Z.Sheaf CommRingCat.{u})
    {ℱ 𝒢 : SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪)} (f : ℱ ⟶ 𝒢) :
    IsIso f ↔ ∀ x : Z, IsIso ((stalkFunctorOfCommRing 𝒪 x).map f) := by
  constructor
  · intro h x
    letI := h
    infer_instance
  · intro h
    haveI : ∀ x : Z, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((toSheaf _).map f).hom) := fun x ↦ by
      letI := h x
      exact Functor.map_isIso (forget₂ (ModuleCat (𝒪.presheaf.stalk x)) AddCommGrpCat)
        ((stalkFunctorOfCommRing 𝒪 x).map f)
    haveI : IsIso ((toSheaf _).map f) :=
      TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ((toSheaf _).map f)
    exact isIso_of_reflects_iso f (toSheaf _)

/-- A morphism of module sheaves over the underlying ring sheaf of a commutative-ring sheaf is
monic exactly when all of its stalk-module maps are injective. -/
theorem mono_iff_stalkFunctorOfCommRing_map_injective
    (𝒪 : Z.Sheaf CommRingCat.{u})
    {ℱ 𝒢 : SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪)} (f : ℱ ⟶ 𝒢) :
    Mono f ↔ ∀ x : Z, Function.Injective (((stalkFunctorOfCommRing 𝒪 x).map f).hom) := by
  constructor
  · intro hf x
    letI : Mono f := hf
    have happ : ∀ U : TopologicalSpace.Opens Z,
        Function.Injective (f.val.app (Opposite.op U)) := fun U ↦ by
      exact (ModuleCat.mono_iff_injective _).mp
        (Functor.map_mono (SheafOfModules.evaluation
          (TopCat.Sheaf.ringSheafOfComm 𝒪) (Opposite.op U)) f)
    have hstalk : Function.Injective (((TopCat.Presheaf.stalkFunctor
        AddCommGrpCat.{u} x).map ((toSheaf _).map f).hom).hom) :=
      TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
        (f := ((toSheaf _).map f).hom) (fun U ↦ by
          change Function.Injective (f.val.app (Opposite.op U))
          exact happ U) x
    change Function.Injective (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((toSheaf _).map f).hom).hom)
    exact hstalk
  · intro h
    apply (toSheaf _).mono_of_mono_map
    letI : ∀ x : Z, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((toSheaf _).map f).hom) := fun x ↦ by
      apply ConcreteCategory.mono_of_injective
      change Function.Injective (((stalkFunctorOfCommRing 𝒪 x).map f).hom)
      exact h x
    exact TopCat.Presheaf.mono_of_stalk_mono ((toSheaf _).map f)

/-- A morphism of module sheaves over the underlying ring sheaf of a commutative-ring sheaf is
epic exactly when all of its stalk-module maps are surjective. -/
theorem epi_iff_stalkFunctorOfCommRing_map_surjective
    (𝒪 : Z.Sheaf CommRingCat.{u})
    {ℱ 𝒢 : SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪)} (f : ℱ ⟶ 𝒢) :
    Epi f ↔ ∀ x : Z, Function.Surjective (((stalkFunctorOfCommRing 𝒪 x).map f).hom) := sorry

/-- A morphism of module sheaves over the underlying ring sheaf of a commutative-ring sheaf is an
isomorphism exactly when all of its stalk-module maps are bijective. -/
theorem isIso_iff_stalkFunctorOfCommRing_map_bijective
    (𝒪 : Z.Sheaf CommRingCat.{u})
    {ℱ 𝒢 : SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪)} (f : ℱ ⟶ 𝒢) :
    IsIso f ↔ ∀ x : Z, Function.Bijective (((stalkFunctorOfCommRing 𝒪 x).map f).hom) := sorry

/-- A morphism of module sheaves over the underlying ring sheaf of a commutative-ring sheaf is
epic exactly when every stalk-module map has full range. -/
theorem epi_iff_stalkFunctorOfCommRing_map_range_eq_top
    (𝒪 : Z.Sheaf CommRingCat.{u})
    {ℱ 𝒢 : SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪)} (f : ℱ ⟶ 𝒢) :
    Epi f ↔ ∀ x : Z, ((stalkFunctorOfCommRing 𝒪 x).map f).hom.range = ⊤ := sorry

/-- An exact short complex of module sheaves over a ring sheaf remains exact after taking any
stalk. -/
theorem stalkShortComplex_exact
    (𝒪 : Z.Sheaf RingCat.{u}) (S : ShortComplex (SheafOfModules 𝒪)) (x : Z)
    (hS : S.Exact) :
    (stalkShortComplex 𝒪 S x).Exact := sorry

/-- A short exact complex of module sheaves over a ring sheaf remains short exact after taking
any stalk. -/
theorem stalkShortComplex_shortExact
    (𝒪 : Z.Sheaf RingCat.{u}) (S : ShortComplex (SheafOfModules 𝒪)) (x : Z)
    (hS : S.ShortExact) :
    (stalkShortComplex 𝒪 S x).ShortExact := sorry

/-- Exactness of a short complex of module sheaves over a ring sheaf is detected by its stalk
module short complexes. -/
theorem exact_iff_stalkShortComplex_exact
    (𝒪 : Z.Sheaf RingCat.{u}) (S : ShortComplex (SheafOfModules 𝒪)) :
    S.Exact ↔ ∀ x : Z, (stalkShortComplex 𝒪 S x).Exact := sorry

/-- Short exactness of a complex of module sheaves over a ring sheaf is detected by its stalk
module short complexes. -/
theorem shortExact_iff_stalkShortComplex_shortExact
    (𝒪 : Z.Sheaf RingCat.{u}) (S : ShortComplex (SheafOfModules 𝒪)) :
    S.ShortExact ↔ ∀ x : Z, (stalkShortComplex 𝒪 S x).ShortExact := sorry

/-- An exact short complex over the underlying ring sheaf of a commutative-ring sheaf remains
exact after taking any stalk. -/
theorem stalkShortComplexOfCommRing_exact
    (𝒪 : Z.Sheaf CommRingCat.{u})
    (S : ShortComplex (SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪))) (x : Z)
    (hS : S.Exact) :
    (stalkShortComplexOfCommRing 𝒪 S x).Exact := by
  exact hS.map (stalkFunctorOfCommRing 𝒪 x)

/-- A short exact complex over the underlying ring sheaf of a commutative-ring sheaf remains
short exact after taking any stalk. -/
theorem stalkShortComplexOfCommRing_shortExact
    (𝒪 : Z.Sheaf CommRingCat.{u})
    (S : ShortComplex (SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪))) (x : Z)
    (hS : S.ShortExact) :
    (stalkShortComplexOfCommRing 𝒪 S x).ShortExact := by
  letI := hS.mono_f
  letI := hS.epi_g
  exact hS.map (stalkFunctorOfCommRing 𝒪 x)

/-- Exactness of a short complex over the underlying ring sheaf of a commutative-ring sheaf is
detected by its stalk-module short complexes. -/
theorem exact_iff_stalkShortComplexOfCommRing_exact
    (𝒪 : Z.Sheaf CommRingCat.{u})
    (S : ShortComplex (SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪))) :
    S.Exact ↔ ∀ x : Z, (stalkShortComplexOfCommRing 𝒪 S x).Exact := sorry

/-- Short exactness of a complex over the underlying ring sheaf of a commutative-ring sheaf is
detected by its stalk-module short complexes. -/
theorem shortExact_iff_stalkShortComplexOfCommRing_shortExact
    (𝒪 : Z.Sheaf CommRingCat.{u})
    (S : ShortComplex (SheafOfModules (TopCat.Sheaf.ringSheafOfComm 𝒪))) :
    S.ShortExact ↔ ∀ x : Z, (stalkShortComplexOfCommRing 𝒪 S x).ShortExact := sorry

end SheafOfModules
