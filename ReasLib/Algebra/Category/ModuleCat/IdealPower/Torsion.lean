module

public import ReasLib.Algebra.Module.IdealPower.Predicate
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.ExactFunctor

import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Ideal-power-torsion modules

The modules whose elements are annihilated by powers of a fixed ideal form an abelian full
subcategory. The primary-component construction is a coreflector onto this subcategory, and its
inclusion into the ambient module category is exact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.ModuleCat

variable {A : Type u} [CommRing A]

/-- The zero module is ideal-power torsion. -/
instance isIdealPowerTorsion_containsZero (I : Ideal A) :
    ObjectProperty.ContainsZero
      ((fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M) :
        ObjectProperty (ModuleCat.{u} A)) := by
  refine ⟨⟨ModuleCat.of A PUnit, ModuleCat.isZero_of_subsingleton _, ?_⟩⟩
  apply top_unique
  intro x _
  rw [Ideal.primaryComponent_mem]
  refine ⟨0, ?_⟩
  rw [Submodule.mem_torsionBySet_iff]
  intro a
  exact Subsingleton.elim _ _

/-- Ideal-power-torsion modules are closed under kernels. -/
instance isIdealPowerTorsion_isClosedUnderKernels (I : Ideal A) :
    ObjectProperty.IsClosedUnderKernels
      ((fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M) :
        ObjectProperty (ModuleCat.{u} A)) := by
  constructor
  rintro M ⟨f, k, hk, hf⟩
  letI := Fork.IsLimit.mono hk
  have hinj := (ModuleCat.mono_iff_injective k.ι).mp inferInstance
  apply top_unique
  intro x _
  have hx : k.ι.hom x ∈ I.primaryComponent _ := by
    rw [hf.1]
    trivial
  rw [Ideal.primaryComponent_mem] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  rw [Submodule.mem_torsionBySet_iff] at hn ⊢
  intro a
  apply hinj
  change k.ι.hom (a.val • x) = k.ι.hom 0
  rw [map_smul, map_zero]
  exact hn a

/-- Ideal-power-torsion modules are closed under cokernels. -/
instance isIdealPowerTorsion_isClosedUnderCokernels (I : Ideal A) :
    ObjectProperty.IsClosedUnderCokernels
      ((fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M) :
        ObjectProperty (ModuleCat.{u} A)) := by
  constructor
  rintro M ⟨f, k, hk, hf⟩
  letI := Cofork.IsColimit.epi hk
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective k.π).mp inferInstance y
  exact Ideal.primaryComponent_map_mem I k.π.hom ⟨x, by rw [hf.2]; trivial⟩

/-- Ideal-power-torsion modules are closed under finite products. -/
instance isIdealPowerTorsion_isClosedUnderFiniteProducts (I : Ideal A) :
    ObjectProperty.IsClosedUnderFiniteProducts
      ((fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M) :
        ObjectProperty (ModuleCat.{u} A)) := by
  classical
  refine ⟨fun J _ ↦ ⟨?_⟩⟩
  rintro M ⟨p⟩
  letI := Fintype.ofFinite J
  apply top_unique
  intro x _
  have h (j : J) : ∃ n : ℕ,
      (p.π.app ⟨j⟩).hom x ∈ Submodule.torsionBySet A (p.diag.obj ⟨j⟩) ↑(I ^ n) := by
    rw [← Ideal.primaryComponent_mem, p.prop_diag_obj ⟨j⟩]
    trivial
  choose n hn using h
  rw [Ideal.primaryComponent_mem]
  refine ⟨Finset.univ.sup n, ?_⟩
  rw [Submodule.mem_torsionBySet_iff]
  intro a
  apply Concrete.isLimit_ext p.diag p.isLimit
  rintro ⟨j⟩
  change (p.π.app ⟨j⟩).hom (a.val • x) = (p.π.app ⟨j⟩).hom 0
  calc
    (p.π.app ⟨j⟩).hom (a.val • x) = a.val • (p.π.app ⟨j⟩).hom x :=
      (p.π.app ⟨j⟩).hom.map_smul a.val x
    _ = 0 := (Submodule.mem_torsionBySet_iff _ _).mp (hn j)
      ⟨a.val, Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ j)) a.property⟩
    _ = (p.π.app ⟨j⟩).hom 0 := (p.π.app ⟨j⟩).hom.map_zero.symm

namespace IdealPowerTorsion

/-- The full subcategory of `A`-modules that are power torsion for `I`. -/
abbrev category (I : Ideal A) :=
  ObjectProperty.FullSubcategory
    ((fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M) :
      ObjectProperty (ModuleCat.{u} A))

/-- Ideal-power-torsion modules form an abelian category. -/
noncomputable instance categoryAbelian (I : Ideal A) : Abelian (category I) :=
  CategoryTheory.ObjectProperty.instAbelianFullSubcategoryOfContainsZeroOfIsClosedUnderKernelsOfIsClosedUnderCokernelsOfIsClosedUnderFiniteProducts
    ((fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M) :
      ObjectProperty (ModuleCat.{u} A))

/-- The inclusion of ideal-power-torsion modules into all `A`-modules. -/
abbrev inclusion (I : Ideal A) : category I ⥤ ModuleCat.{u} A :=
  ObjectProperty.ι
    ((fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M) :
      ObjectProperty (ModuleCat.{u} A))

/-- The primary component of a module is itself ideal-power torsion. -/
theorem primaryComponent_isIdealPowerTorsion (I : Ideal A) (M : ModuleCat.{u} A) :
    Module.IsIdealPowerTorsion I (I.primaryComponent M) := by
  apply top_unique
  rintro ⟨x, hx⟩ _
  rw [Ideal.primaryComponent_mem] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  rw [Submodule.mem_torsionBySet_iff] at hn ⊢
  intro a
  exact Subtype.ext (hn a)

/-- The ideal-power-torsion object given by the primary component of a module. -/
def coreflectorObj (I : Ideal A) (M : ModuleCat.{u} A) : category I :=
  ⟨ModuleCat.of A (I.primaryComponent M), primaryComponent_isIdealPowerTorsion I M⟩

/-- Restriction of a module map to primary components. -/
def coreflectorMap (I : Ideal A) {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    coreflectorObj I M ⟶ coreflectorObj I N :=
  ObjectProperty.homMk (ModuleCat.ofHom (Ideal.primaryComponent.map I f.hom))

/-- Restriction to primary components preserves identity maps. -/
theorem coreflectorMap_id (I : Ideal A) (M : ModuleCat.{u} A) :
    coreflectorMap I (𝟙 M) = 𝟙 (coreflectorObj I M) := by
  apply ObjectProperty.hom_ext
  ext x
  rfl

/-- Restriction to primary components preserves composition. -/
theorem coreflectorMap_comp (I : Ideal A) {M N P : ModuleCat.{u} A}
    (f : M ⟶ N) (g : N ⟶ P) :
    coreflectorMap I (f ≫ g) = coreflectorMap I f ≫ coreflectorMap I g := by
  apply ObjectProperty.hom_ext
  ext x
  rfl

/-- The primary-component coreflector on module categories. -/
def coreflector (I : Ideal A) : ModuleCat.{u} A ⥤ category I where
  obj := coreflectorObj I
  map := coreflectorMap I
  map_id := coreflectorMap_id I
  map_comp := coreflectorMap_comp I

/-- The primary component includes canonically into its ambient module. -/
def subtypeHom (I : Ideal A) (M : ModuleCat.{u} A) :
    (coreflectorObj I M).obj ⟶ M :=
  ModuleCat.ofHom (I.primaryComponent M).subtype

/-- A map from an ideal-power-torsion module lands in the target primary component. -/
theorem factor_mem (I : Ideal A) {X : category I} {M : ModuleCat.{u} A}
    (f : (inclusion I).obj X ⟶ M) (x : X.obj) :
    f.hom x ∈ I.primaryComponent M := by
  have hx : x ∈ I.primaryComponent X.obj := by
    rw [X.property]
    trivial
  exact Ideal.primaryComponent_map_mem I f.hom ⟨x, hx⟩

/-- The underlying linear map of the factorization through a primary component. -/
def factorLinearMap (I : Ideal A) {X : category I} {M : ModuleCat.{u} A}
    (f : (inclusion I).obj X ⟶ M) :
    X.obj →ₗ[A] I.primaryComponent M :=
  LinearMap.codRestrict (I.primaryComponent M) f.hom (factor_mem I f)

/-- The canonical factorization of a map through the target primary component. -/
def factor (I : Ideal A) {X : category I} {M : ModuleCat.{u} A}
    (f : (inclusion I).obj X ⟶ M) : X ⟶ coreflectorObj I M :=
  ObjectProperty.homMk (ModuleCat.ofHom (factorLinearMap I f))

/-- Composing the canonical factor with the primary-component inclusion recovers the map. -/
theorem factor_comp_subtypeHom (I : Ideal A) {X : category I} {M : ModuleCat.{u} A}
    (f : (inclusion I).obj X ⟶ M) :
    (factor I f).hom ≫ subtypeHom I M = f := by
  ext x
  rfl

/-- Factoring a map already landing in the primary component recovers that map. -/
theorem factor_subtypeHom_comp (I : Ideal A) {X : category I} {M : ModuleCat.{u} A}
    (f : X ⟶ coreflectorObj I M) :
    factor I (f.hom ≫ subtypeHom I M) = f := by
  apply ObjectProperty.hom_ext
  ext x
  rfl

/-- The universal Hom equivalence for the primary-component coreflection. -/
def underivedHomEquiv (I : Ideal A) (X : category I) (M : ModuleCat.{u} A) :
    ((inclusion I).obj X ⟶ M) ≃ (X ⟶ (coreflector I).obj M) where
  toFun := factor I
  invFun := fun f ↦ f.hom ≫ subtypeHom I M
  left_inv := factor_comp_subtypeHom I
  right_inv := factor_subtypeHom_comp I

/-- The coreflection Hom equivalence is natural in the torsion source. -/
theorem underivedHomEquiv_naturality_left_symm
    (I : Ideal A) {X' X : category I} {M : ModuleCat.{u} A}
    (f : X' ⟶ X) (g : X ⟶ (coreflector I).obj M) :
    (underivedHomEquiv I X' M).symm (f ≫ g) =
      (inclusion I).map f ≫ (underivedHomEquiv I X M).symm g := by
  ext x
  rfl

/-- The coreflection Hom equivalence is natural in the ambient target. -/
theorem underivedHomEquiv_naturality_right
    (I : Ideal A) {X : category I} {M N : ModuleCat.{u} A}
    (f : (inclusion I).obj X ⟶ M) (g : M ⟶ N) :
    underivedHomEquiv I X N (f ≫ g) =
      underivedHomEquiv I X M f ≫ (coreflector I).map g := by
  apply ObjectProperty.hom_ext
  ext x
  rfl

/-- The inclusion of ideal-power-torsion modules is left adjoint to the primary-component
coreflector. -/
def adjunction (I : Ideal A) : inclusion I ⊣ coreflector I :=
  Adjunction.mkOfHomEquiv
    { homEquiv := underivedHomEquiv I
      homEquiv_naturality_left_symm := underivedHomEquiv_naturality_left_symm I
      homEquiv_naturality_right := underivedHomEquiv_naturality_right I }

/-- The inclusion of ideal-power-torsion modules preserves finite limits. -/
instance inclusionPreservesFiniteLimits (I : Ideal A) :
    PreservesFiniteLimits (inclusion I) := by
  letI := ObjectProperty.preservesKernels_ι
    (fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M)
  exact Functor.preservesFiniteLimits_of_preservesKernels (inclusion I)

/-- The inclusion of ideal-power-torsion modules preserves finite colimits. -/
instance inclusionPreservesFiniteColimits (I : Ideal A) :
    PreservesFiniteColimits (inclusion I) := by
  letI := ObjectProperty.preservesCokernels_ι
    (fun M : ModuleCat.{u} A ↦ Module.IsIdealPowerTorsion I M)
  exact Functor.preservesFiniteColimits_of_preservesCokernels (inclusion I)

/-- The inclusion of ideal-power-torsion modules, bundled as an exact functor. -/
def exactInclusion (I : Ideal A) : category I ⥤ₑ ModuleCat.{u} A :=
  ⟨inclusion I, inclusionPreservesFiniteLimits I, inclusionPreservesFiniteColimits I⟩

/-- The primary-component coreflector is additive. -/
instance coreflectorAdditive (I : Ideal A) : (coreflector I).Additive where
  map_add := by
    intro M N f g
    apply ObjectProperty.hom_ext
    ext x
    rfl

end IdealPowerTorsion

end CategoryTheory.ModuleCat

end
