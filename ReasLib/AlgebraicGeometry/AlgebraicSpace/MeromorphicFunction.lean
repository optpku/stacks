module

public import ReasLib.Algebra.Category.Ring.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.AlgebraicGeometry.Scheme.Module.RegularSection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleFromScheme

/-!
# Meromorphic functions on algebraic spaces

The sheaf of meromorphic functions `𝒦_X` on the small étale site of an algebraic space `X` is
the sheafification of the objectwise localization of the universe-lifted commutative structure
sheaf at the multiplicative sets of regular sections. A meromorphic function on `X` is a global
section of `𝒦_X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A section of `𝒪_X` over a scheme `U` étale over `X` is regular when it is a regular global
function of the scheme `U`. -/
def IsRegularEtaleSection {S : Scheme.{u}} {X : AlgebraicSpace S} {U : smallEtaleSite X}
    (s : (commStructureSheafLift X).obj.obj (op U)) : Prop :=
  Scheme.IsRegularStructureSection s.down

/-- Regularity of an étale section of `𝒪_X` is scheme-theoretic regularity of the underlying
global function of `U`. -/
theorem isRegularEtaleSection_iff {S : Scheme.{u}} {X : AlgebraicSpace S} {U : smallEtaleSite X}
    (s : (commStructureSheafLift X).obj.obj (op U)) :
    IsRegularEtaleSection s ↔ Scheme.IsRegularStructureSection s.down :=
  Iff.rfl

/-- The unit section of the structure sheaf on an étale chart is regular. -/
theorem isRegularEtaleSection_one {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) :
    IsRegularEtaleSection (1 : (commStructureSheafLift X).obj.obj (op U)) :=
  by
    change Mono (SheafOfModules.regularSectionHom _ _)
    simp only [SheafOfModules.regularSectionHom, Equiv.symm_apply_apply]
    change Mono (RingedSpace.globalSectionMul (1 : Γ(U.left.left, ⊤))
      (SheafOfModules.unit U.left.left.toRingedSpace.ringCatSheaf))
    have h : RingedSpace.globalSectionMul (1 : Γ(U.left.left, ⊤))
        (SheafOfModules.unit U.left.left.toRingedSpace.ringCatSheaf) = 𝟙 _ := by
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro W
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ((U.left.left.presheaf.map (TopologicalSpace.Opens.leTop W.unop).op).hom 1) • x = x
      simp
    exact h.symm ▸ inferInstance

/-- The product of two regular structure sections on an étale chart is regular. -/
theorem isRegularEtaleSection_mul {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : smallEtaleSite X} {s t : (commStructureSheafLift X).obj.obj (op U)}
    (hs : IsRegularEtaleSection s) (ht : IsRegularEtaleSection t) :
    IsRegularEtaleSection (s * t) :=
  by
    simp only [IsRegularEtaleSection, Scheme.IsRegularStructureSection,
      RingedSpace.IsRegularSection, SheafOfModules.IsRegularSection,
      SheafOfModules.regularSectionHom, Equiv.symm_apply_apply] at hs ht ⊢
    change Mono (RingedSpace.globalSectionMul s.down
      (SheafOfModules.unit U.left.left.toRingedSpace.ringCatSheaf)) at hs
    change Mono (RingedSpace.globalSectionMul t.down
      (SheafOfModules.unit U.left.left.toRingedSpace.ringCatSheaf)) at ht
    change Mono (RingedSpace.globalSectionMul (s.down * t.down)
      (SheafOfModules.unit U.left.left.toRingedSpace.ringCatSheaf))
    have h : RingedSpace.globalSectionMul (s.down * t.down)
        (SheafOfModules.unit U.left.left.toRingedSpace.ringCatSheaf) =
        RingedSpace.globalSectionMul s.down
            (SheafOfModules.unit U.left.left.toRingedSpace.ringCatSheaf) ≫
          RingedSpace.globalSectionMul t.down
            (SheafOfModules.unit U.left.left.toRingedSpace.ringCatSheaf) := by
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro W
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change ((U.left.left.presheaf.map (TopologicalSpace.Opens.leTop W.unop).op).hom (s.down * t.down)) • x =
        ((U.left.left.presheaf.map (TopologicalSpace.Opens.leTop W.unop).op).hom t.down) •
          (((U.left.left.presheaf.map (TopologicalSpace.Opens.leTop W.unop).op).hom s.down) • x)
      exact (congrArg (fun r : Γ(U.left.left, W.unop) ↦ r • x)
        ((U.left.left.presheaf.map (TopologicalSpace.Opens.leTop W.unop).op).hom.map_mul
          s.down t.down)).trans ((mul_smul _ _ _).trans (smul_comm _ _ _))
    letI := hs
    letI := ht
    exact h.symm ▸ inferInstance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction along a morphism of étale charts preserves regular structure sections. -/
theorem isRegularEtaleSection_map {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U V : smallEtaleSite X} (f : U ⟶ V)
    {s : (commStructureSheafLift X).obj.obj (op V)} (hs : IsRegularEtaleSection s) :
    IsRegularEtaleSection (((commStructureSheafLift X).obj.map f.op).hom s) := by
  let Y := U.left.left
  let Z := V.left.left
  let g : Y ⟶ Z := f.left.left
  letI : AlgebraicGeometry.Etale g := by
    apply etale_of_comp U.hom V.hom f.left
    · simpa using U.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.left)
    · simpa using V.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.left)
    · exact (smallEtaleSite.w f).symm
  -- The restriction map is the universe lift of `g.appTop`, directed from `Z` to `Y`.
  change Scheme.IsRegularStructureSection (g.appTop s.down)
  change Scheme.IsRegularStructureSection s.down at hs
  apply (RingedSpace.isRegularStructureSection_iff_stalkwise _).mpr
  intro x
  letI := (g.stalkMap x).hom.toAlgebra
  letI : Module.Flat (Z.presheaf.stalk (g x)) (Y.presheaf.stalk x) :=
    AlgebraicGeometry.Flat.stalkMap g x
  have hr : IsSMulRegular (Z.presheaf.stalk (g x))
      (Z.presheaf.germ ⊤ (g x) trivial s.down) :=
    (RingedSpace.isRegularStructureSection_iff_stalkwise
      (X := Z.toRingedSpace) s.down).mp hs (g x)
  have h := hr.of_flat (S := Y.presheaf.stalk x)
  change IsSMulRegular (Y.presheaf.stalk x)
    (Y.presheaf.germ ⊤ x trivial (g.appTop s.down))
  simpa only [RingHom.algebraMap_toAlgebra, Scheme.Hom.germ_stalkMap_apply,
    Scheme.Hom.preimage_top] using h

/-- The compatible family `S_X` of multiplicative sets of regular sections of `𝒪_X` on the small
étale site. -/
def regularStructureSections {S : Scheme.{u}} (X : AlgebraicSpace S) :
    CategoryTheory.Presheaf.SubmonoidPresheaf (commStructureSheafLift X).obj :=
  CategoryTheory.Presheaf.SubmonoidPresheaf.mk
    (fun U ↦
      { carrier := {s | IsRegularEtaleSection s}
        one_mem' := isRegularEtaleSection_one U.unop
        mul_mem' := fun hs ht ↦ isRegularEtaleSection_mul hs ht })
    (fun {_ _} f _ hs ↦ isRegularEtaleSection_map f.unop hs)

/-- Membership in `S_X(U)` is regularity of the corresponding étale section of `𝒪_X`. -/
theorem mem_regularStructureSections_iff {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : smallEtaleSite X} (s : (commStructureSheafLift X).obj.obj (op U)) :
    s ∈ (regularStructureSections X).obj (op U) ↔ IsRegularEtaleSection s :=
  Iff.rfl

/-- The sheaf of meromorphic functions `𝒦_X` on `X_étale`, obtained by sheafifying the
objectwise localization `U ↦ S_X(U)⁻¹ 𝒪_X(U)`. -/
def meromorphicFunctionSheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Sheaf (smallEtaleTopology X) CommRingCat.{u + 1} :=
  (regularStructureSections X).localizationSheaf

/-- `𝒦_X` is the localization sheaf of `𝒪_X` at the family of regular sections. -/
theorem meromorphicFunctionSheaf_eq {S : Scheme.{u}} (X : AlgebraicSpace S) :
    meromorphicFunctionSheaf X = (regularStructureSections X).localizationSheaf :=
  rfl

/-- The canonical morphism of sheaves of rings `𝒪_X ⟶ 𝒦_X`. -/
def toMeromorphicFunctionSheafHom {S : Scheme.{u}} (X : AlgebraicSpace S) :
    commStructureSheafLift X ⟶ meromorphicFunctionSheaf X :=
  (regularStructureSections X).toLocalizationSheaf

/-- The canonical map `𝒪_X ⟶ 𝒦_X` is the localization-sheaf unit. -/
theorem toMeromorphicFunctionSheafHom_eq {S : Scheme.{u}} (X : AlgebraicSpace S) :
    toMeromorphicFunctionSheafHom X = (regularStructureSections X).toLocalizationSheaf :=
  rfl

/-- The ring of meromorphic functions on `X` is the ring of global sections of `𝒦_X`. -/
def meromorphicFunctions {S : Scheme.{u}} (X : AlgebraicSpace S) : CommRingCat.{u + 1} :=
  limit (meromorphicFunctionSheaf X).obj

/-- Meromorphic functions on `X` are the limit of the underlying presheaf of `𝒦_X`. -/
theorem meromorphicFunctions_eq {S : Scheme.{u}} (X : AlgebraicSpace S) :
    meromorphicFunctions X = limit (meromorphicFunctionSheaf X).obj :=
  rfl

/-- The canonical ring map from global regular functions to meromorphic functions. -/
def toMeromorphicFunctions {S : Scheme.{u}} (X : AlgebraicSpace S) :
    limit (commStructureSheafLift X).obj ⟶ meromorphicFunctions X :=
  limMap (toMeromorphicFunctionSheafHom X).hom

/-- The global regular-to-meromorphic map is induced by `𝒪_X ⟶ 𝒦_X`. -/
theorem toMeromorphicFunctions_eq {S : Scheme.{u}} (X : AlgebraicSpace S) :
    toMeromorphicFunctions X = limMap (toMeromorphicFunctionSheafHom X).hom :=
  rfl

/-- Local sections of `𝒦_X` are algebras over the corresponding sections of `𝒪_X`. -/
instance instAlgebraSectionsMeromorphicFunctionSheaf {S : Scheme.{u}} (X : AlgebraicSpace S)
    (U : (smallEtaleSite X)ᵒᵖ) :
    Algebra ((commStructureSheafLift X).obj.obj U)
      ((meromorphicFunctionSheaf X).obj.obj U) :=
  RingHom.toAlgebra (((toMeromorphicFunctionSheafHom X).hom.app U).hom)

end AlgebraicGeometry.AlgebraicSpace
