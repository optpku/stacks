module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ToSpec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.SectionTensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSheafSpace

/-! # Graded algebras pulled back from affine tilde algebras -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SheafOfModules
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}

namespace PullbackTilde

/-- The étale chart selected by `toScheme` at the top open. -/
def toSchemeTopObject (U : Over S) : smallEtaleSite (ofOver U) :=
  (schemeEtaleRingedHom U).base.obj
    ((smallEtaleToOpensRingedHom U.left).base.obj (⊤ : U.left.Opens))
/-- The top-open chart is canonically isomorphic to the identity chart, using
`Scheme.topIso` in both directions. -/
def toSchemeTopObjectIso (U : Over S) : toSchemeTopObject U ≅ smallEtaleSite.id U :=
  MorphismProperty.CostructuredArrow.isoMk
    (Over.isoMk U.left.topIso (by
      change (⊤ : U.left.Opens).ι ≫ U.hom = (⊤ : U.left.Opens).ι ≫ U.hom
      rfl)) trivial trivial (by
      change (ofOverFunctor S).map _ ≫ 𝟙 _ = _
      rw [Category.comp_id]
      rfl)
/-- Restriction of an étale module along the canonical top-open chart isomorphism. -/
def toSchemeTopEtaleSectionsIso (U : Over S) (F : (ofOver U).Modules) :
    F.val.obj (op (toSchemeTopObject U)) ≃+
      F.val.obj (op (smallEtaleSite.id U)) :=
  (F.val.presheaf.mapIso (toSchemeTopObjectIso U).op).symm.addCommGroupIsoToAddEquiv

/-- Canonical identification of Zariski-top sections with identity-chart étale sections.
Both maps are restrictions along the explicit top-open chart isomorphism. -/
def toSchemeTopSectionsIso (U : Over S) (F : (ofOver U).Modules) :
    ((toScheme U).obj F).val.obj (op (⊤ : U.left.Opens)) ≃+
      F.val.obj (op (smallEtaleSite.id U)) :=
  (show ((toScheme U).obj F).val.obj (op (⊤ : U.left.Opens)) ≃+
      F.val.obj (op (toSchemeTopObject U)) from AddEquiv.refl _).trans
    (toSchemeTopEtaleSectionsIso U F)

/-- The top-section comparison is the specified restriction, with no automorphism choice. -/
theorem toSchemeTopSectionsIso_apply (U : Over S) (F : (ofOver U).Modules)
    (s : ((toScheme U).obj F).val.obj (op (⊤ : U.left.Opens))) :
    toSchemeTopSectionsIso U F s = F.val.map (toSchemeTopObjectIso U).inv.op s := rfl

/-- The canonical top-section comparison commutes with module morphisms. -/
theorem toSchemeTopSectionsIso_naturality (U : Over S) {F G : (ofOver U).Modules}
    (φ : F ⟶ G) (s : ((toScheme U).obj F).val.obj (op (⊤ : U.left.Opens))) :
    toSchemeTopSectionsIso U G (((toScheme U).map φ).val.app (op ⊤) s) =
      φ.val.app (op (smallEtaleSite.id U)) (toSchemeTopSectionsIso U F s) :=
  (PresheafOfModules.naturality_apply φ.val (toSchemeTopObjectIso U).inv.op s).symm

/-- Scalar compatibility uses the actual restriction of the structure sheaf along the
top-open chart isomorphism. -/
theorem toSchemeTopEtaleSectionsIso_map_smul (U : Over S) (F : (ofOver U).Modules)
    (r : (structureSheaf (ofOver U)).obj.obj (op (toSchemeTopObject U)))
    (s : F.val.obj (op (toSchemeTopObject U))) :
    toSchemeTopEtaleSectionsIso U F (r • s) =
      (structureSheaf (ofOver U)).obj.map (toSchemeTopObjectIso U).inv.op r •
        toSchemeTopEtaleSectionsIso U F s :=
  F.val.map_smul (toSchemeTopObjectIso U).inv.op r s

/-- The affine tilde global section of a homogeneous element of a graded algebra. -/
def affineTildeSection {A : Type u} [CommRing A] {B : Type u} [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) (n : ℕ) (b : 𝒜 n) :
    (modulesSpecToSheaf.obj (tilde (ModuleCat.of (CommRingCat.of A) (𝒜 n)))).presheaf.obj
      (Opposite.op ⊤) :=
  (tilde.isoTop (ModuleCat.of (CommRingCat.of A) (𝒜 n))).hom b

/-- `affineTildeSection` is the image of a homogeneous element under `tilde.isoTop`. -/
theorem affineTildeSection_eq {A : Type u} [CommRing A] {B : Type u} [CommRing B]
    [Algebra A B] (𝒜 : ℕ → Submodule A B) (n : ℕ) (b : 𝒜 n) :
    affineTildeSection 𝒜 n b = (tilde.isoTop (ModuleCat.of (CommRingCat.of A) (𝒜 n))).hom b :=
  rfl

/-- The compatible scheme-module section determined by a homogeneous affine tilde value. -/
def affineTildeCompatibleSection {A : Type u} [CommRing A] {B : Type u} [CommRing B]
    [Algebra A B] (𝒜 : ℕ → Submodule A B) (n : ℕ) (b : 𝒜 n) :
    ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 n))).sections :=
  RingedSpace.sectionFromTop
    ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 n)))
    (affineTildeSection 𝒜 n b)

/-- The affine étale model of a homogeneous module. Its chart values are ordinary
scheme pullbacks of the actual Mathlib tilde module; no model or Iso is an input. -/
def tildeB {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) (σA : Spec (CommRingCat.of A) ⟶ S) (n : ℕ) :
    (ofOver (Over.mk σA)).Modules :=
  representedModule (Over.mk σA)
    ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 n)))
    ((presentationTilde.{u} (ModuleCat.of (CommRingCat.of A) (𝒜 n))
      .univ (by simp) _ (Submodule.span_eq _)).isQuasicoherent)

/-- The actual affine model is quasi-coherent. -/
theorem tildeB_isQuasicoherent {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) (σA : Spec (CommRingCat.of A) ⟶ S) (n : ℕ) :
    (tildeB 𝒜 σA n).IsQuasicoherent :=
  representedModule_isQuasicoherent _ _ _

/-- Canonical comparison in the scheme-module category, with the prescribed forward map. -/
def tildeBSchemeIso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) (σA : Spec (CommRingCat.of A) ⟶ S) (n : ℕ) :
    (toScheme (Over.mk σA)).obj (tildeB 𝒜 σA n) ≅
      (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 n)) :=
  representedModuleToSchemeIso _ _ _

/-- The affine comparison is an isomorphism of A-modules, not merely of carriers. -/
def tildeBModuleIso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) (σA : Spec (CommRingCat.of A) ⟶ S) (n : ℕ) :
    (moduleSpecΓFunctor (R := CommRingCat.of A)).obj
        ((toScheme (Over.mk σA)).obj (tildeB 𝒜 σA n)) ≅
      ModuleCat.of (CommRingCat.of A) (𝒜 n) :=
  (moduleSpecΓFunctor (R := CommRingCat.of A)).mapIso (tildeBSchemeIso 𝒜 σA n) ≪≫
    ((tilde.toTildeΓNatIso (R := CommRingCat.of A)).app
      (ModuleCat.of (CommRingCat.of A) (𝒜 n))).symm

/-- The zero module with the explicit singleton section carrier on every chart.
This avoids selecting an object from `HasZeroObject.zero`. -/
def singletonZeroModule (X : AlgebraicSpace S) : X.Modules where
  val :=
    { obj := fun U ↦ ModuleCat.of ((structureSheaf X).obj.obj U) PUnit.{u + 1}
      map := fun _ ↦ ModuleCat.ofHom
        { toFun := id
          map_add' := by intros; rfl
          map_smul' := by intros; exact Subsingleton.elim _ _ }
      map_id := by intros; ext x
      map_comp := by intros; ext x }
  isSheaf := Presheaf.isSheaf_of_isTerminal (smallEtaleTopology X)
    (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit.{u + 1})).isTerminal

/-- The displayed singleton module is zero, independently of any chosen zero object. -/
theorem singletonZeroModule_isZero (X : AlgebraicSpace S) : IsZero (singletonZeroModule X) where
  unique_to M := ⟨{ default := 0
                    uniq := fun φ ↦ by
                      ext U x
                      letI : Subsingleton ((singletonZeroModule X).val.obj U) :=
                        inferInstanceAs (Subsingleton PUnit.{u + 1})
                      have hx : x = 0 := Subsingleton.elim _ _
                      subst x
                      exact map_zero (φ.val.app U).hom }⟩
  unique_from M := ⟨{ default := 0
                      uniq := fun φ ↦ by
                        ext U x
                        all_goals
                          letI : Subsingleton ((singletonZeroModule X).val.obj U) :=
                            inferInstanceAs (Subsingleton PUnit.{u + 1})
                          exact Subsingleton.elim _ _ }⟩

/-- The affine homogeneous modules, extended by zero to negative degrees. -/
def canonicalAffineFamily {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) (σA : Spec (CommRingCat.of A) ⟶ S) :
    ℤ → (ofOver (Over.mk σA)).Modules := fun n ↦
  match n with
  | Int.ofNat n => tildeB 𝒜 σA n
  | Int.negSucc _ => singletonZeroModule (ofOver (Over.mk σA))

/-- The canonical integer-graded family is the actual module pullback in every degree. -/
def canonicalPullbackFamily {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    (n : ℤ) : X.Modules :=
  (pullback f).obj (canonicalAffineFamily 𝒜 σA n)

/-- Nonnegative degrees compare by the defining actual pullback, with no retwist parameter. -/
def canonicalPullbackFamilyIso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA)) (n : ℕ) :
    (pullback f).obj (tildeB 𝒜 σA n) ≅ canonicalPullbackFamily 𝒜 σA f n :=
  Iso.refl _

/-- Negative-degree pieces of the specified family vanish under actual pullback. -/
theorem canonicalPullbackFamily_negative {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (𝒜 : ℕ → Submodule A B) {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    (n : ℤ) (hn : n < 0) : IsZero (canonicalPullbackFamily 𝒜 σA f n) := by
  cases n with
  | ofNat n => exact (not_lt_of_ge (Int.natCast_nonneg n) hn).elim
  | negSucc n => exact (pullback f).map_isZero (singletonZeroModule_isZero _)

/-- A commutative graded `𝒪_X`-algebra given degreewise as modules on an algebraic space. -/
structure OXGradedAlgebra {X : AlgebraicSpace S} (𝓑 : ℤ → X.Modules) where
  /-- The local unit section in degree zero. -/
  one : ∀ U : (smallEtaleSite X)ᵒᵖ, (𝓑 0).val.obj U
  /-- The local `𝒪_X`-bilinear multiplication. -/
  mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ),
    (𝓑 n).val.obj U → (𝓑 m).val.obj U → (𝓑 (n + m)).val.obj U
  /-- The unit section is compatible with restriction. -/
  map_one : ∀ {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V),
    ((𝓑 0).val.map i).hom (one U) = one V
  /-- Multiplication is compatible with restriction. -/
  map_mul : ∀ {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) (n m : ℤ)
    (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
    ((𝓑 (n + m)).val.map i).hom (mul U n m a b) =
      mul V n m (((𝓑 n).val.map i).hom a) (((𝓑 m).val.map i).hom b)
  /-- Multiplication is additive in the first argument. -/
  mul_add : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (a₁ a₂ : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
    mul U n m (a₁ + a₂) b = mul U n m a₁ b + mul U n m a₂ b
  /-- Multiplication is additive in the second argument. -/
  add_mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (a : (𝓑 n).val.obj U) (b₁ b₂ : (𝓑 m).val.obj U),
    mul U n m a (b₁ + b₂) = mul U n m a b₁ + mul U n m a b₂
  /-- Multiplication is `𝒪_X`-linear in the first argument. -/
  smul_mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (r : (structureSheaf X).obj.obj U) (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
    mul U n m (r • a) b = r • mul U n m a b
  /-- Multiplication is `𝒪_X`-linear in the second argument. -/
  mul_smul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (r : (structureSheaf X).obj.obj U) (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
    mul U n m a (r • b) = r • mul U n m a b
  /-- Multiplication is commutative, with the canonical change of degree. -/
  mul_comm : ∀ (U : (smallEtaleSite X)ᵒᵖ) (i j : ℤ)
    (a : (𝓑 i).val.obj U) (b : (𝓑 j).val.obj U),
    HEq (mul U i j a b) (mul U j i b a)
  /-- Multiplication is associative on local sections. -/
  mul_assoc : ∀ (U : (smallEtaleSite X)ᵒᵖ) (i j k : ℤ)
    (a : (𝓑 i).val.obj U) (b : (𝓑 j).val.obj U) (c : (𝓑 k).val.obj U),
    HEq (mul U (i + j) k (mul U i j a b) c) (mul U i (j + k) a (mul U j k b c))
  /-- The unit is a left identity. -/
  one_mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n : ℤ) (a : (𝓑 n).val.obj U),
    HEq (mul U 0 n (one U) a) a
  /-- The unit is a right identity. -/
  mul_one : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n : ℤ) (a : (𝓑 n).val.obj U),
    HEq (mul U n 0 a (one U)) a

namespace OXGradedAlgebra

/-- Proof-only laws for specified local operations. This carries no module, section,
multiplication function, or comparison data. -/
structure Laws {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules}
    (one : ∀ U : (smallEtaleSite X)ᵒᵖ, (𝓑 0).val.obj U)
    (mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ),
      (𝓑 n).val.obj U → (𝓑 m).val.obj U → (𝓑 (n + m)).val.obj U) : Prop where
  /-- The unit section is compatible with restriction. -/
  map_one : ∀ {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V),
    ((𝓑 0).val.map i).hom (one U) = one V
  /-- Multiplication is compatible with restriction. -/
  map_mul : ∀ {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) (n m : ℤ)
    (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
    ((𝓑 (n + m)).val.map i).hom (mul U n m a b) =
      mul V n m (((𝓑 n).val.map i).hom a) (((𝓑 m).val.map i).hom b)
  /-- Multiplication is additive in the first argument. -/
  mul_add : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (a₁ a₂ : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
    mul U n m (a₁ + a₂) b = mul U n m a₁ b + mul U n m a₂ b
  /-- Multiplication is additive in the second argument. -/
  add_mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (a : (𝓑 n).val.obj U) (b₁ b₂ : (𝓑 m).val.obj U),
    mul U n m a (b₁ + b₂) = mul U n m a b₁ + mul U n m a b₂
  /-- Multiplication is `𝒪_X`-linear in the first argument. -/
  smul_mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (r : (structureSheaf X).obj.obj U) (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
    mul U n m (r • a) b = r • mul U n m a b
  /-- Multiplication is `𝒪_X`-linear in the second argument. -/
  mul_smul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (r : (structureSheaf X).obj.obj U) (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
    mul U n m a (r • b) = r • mul U n m a b
  /-- Multiplication is commutative, with the canonical change of degree. -/
  mul_comm : ∀ (U : (smallEtaleSite X)ᵒᵖ) (i j : ℤ)
    (a : (𝓑 i).val.obj U) (b : (𝓑 j).val.obj U),
    HEq (mul U i j a b) (mul U j i b a)
  /-- Multiplication is associative on local sections. -/
  mul_assoc : ∀ (U : (smallEtaleSite X)ᵒᵖ) (i j k : ℤ)
    (a : (𝓑 i).val.obj U) (b : (𝓑 j).val.obj U) (c : (𝓑 k).val.obj U),
    HEq (mul U (i + j) k (mul U i j a b) c) (mul U i (j + k) a (mul U j k b c))
  /-- The unit is a left identity. -/
  one_mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n : ℤ) (a : (𝓑 n).val.obj U),
    HEq (mul U 0 n (one U) a) a
  /-- The unit is a right identity. -/
  mul_one : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n : ℤ) (a : (𝓑 n).val.obj U),
    HEq (mul U n 0 a (one U)) a

/-- Equip already computed operations with their proof-only laws. -/
def ofLaws {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules}
    (one : ∀ U : (smallEtaleSite X)ᵒᵖ, (𝓑 0).val.obj U)
    (mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ),
      (𝓑 n).val.obj U → (𝓑 m).val.obj U → (𝓑 (n + m)).val.obj U)
    (h : Laws one mul) : OXGradedAlgebra 𝓑 where
  one := one
  mul := mul
  map_one := h.map_one
  map_mul := h.map_mul
  mul_add := h.mul_add
  add_mul := h.add_mul
  smul_mul := h.smul_mul
  mul_smul := h.mul_smul
  mul_comm := h.mul_comm
  mul_assoc := h.mul_assoc
  one_mul := h.one_mul
  mul_one := h.mul_one

/-- Constructs a commutative graded algebra from local operations and their laws. -/
def ofComponents {X : AlgebraicSpace S} (𝓑 : ℤ → X.Modules)
    (one : ∀ U : (smallEtaleSite X)ᵒᵖ, (𝓑 0).val.obj U)
    (mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ),
      (𝓑 n).val.obj U → (𝓑 m).val.obj U → (𝓑 (n + m)).val.obj U)
    (map_one : ∀ {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V),
      ((𝓑 0).val.map i).hom (one U) = one V)
    (map_mul : ∀ {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) (n m : ℤ)
      (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
      ((𝓑 (n + m)).val.map i).hom (mul U n m a b) =
        mul V n m (((𝓑 n).val.map i).hom a) (((𝓑 m).val.map i).hom b))
    (mul_add : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
      (a₁ a₂ : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
      mul U n m (a₁ + a₂) b = mul U n m a₁ b + mul U n m a₂ b)
    (add_mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
      (a : (𝓑 n).val.obj U) (b₁ b₂ : (𝓑 m).val.obj U),
      mul U n m a (b₁ + b₂) = mul U n m a b₁ + mul U n m a b₂)
    (smul_mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
      (r : (structureSheaf X).obj.obj U) (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
      mul U n m (r • a) b = r • mul U n m a b)
    (mul_smul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
      (r : (structureSheaf X).obj.obj U) (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
      mul U n m a (r • b) = r • mul U n m a b)
    (mul_comm : ∀ (U : (smallEtaleSite X)ᵒᵖ) (i j : ℤ)
      (a : (𝓑 i).val.obj U) (b : (𝓑 j).val.obj U),
      HEq (mul U i j a b) (mul U j i b a))
    (mul_assoc : ∀ (U : (smallEtaleSite X)ᵒᵖ) (i j k : ℤ)
      (a : (𝓑 i).val.obj U) (b : (𝓑 j).val.obj U) (c : (𝓑 k).val.obj U),
      HEq (mul U (i + j) k (mul U i j a b) c) (mul U i (j + k) a (mul U j k b c)))
    (one_mul : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n : ℤ) (a : (𝓑 n).val.obj U),
      HEq (mul U 0 n (one U) a) a)
    (mul_one : ∀ (U : (smallEtaleSite X)ᵒᵖ) (n : ℤ) (a : (𝓑 n).val.obj U),
      HEq (mul U n 0 a (one U)) a) :
    OXGradedAlgebra 𝓑 :=
  { one := one
    mul := mul
    map_one := map_one
    map_mul := map_mul
    mul_add := mul_add
    add_mul := add_mul
    smul_mul := smul_mul
    mul_smul := mul_smul
    mul_comm := mul_comm
    mul_assoc := mul_assoc
    one_mul := one_mul
    mul_one := mul_one }

/-- The compatible global unit section of a graded algebra. -/
def oneSection {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} (alg : OXGradedAlgebra 𝓑) :
    (𝓑 0).sections :=
  (𝓑 0).val.sectionsMk alg.one fun _ _ i ↦ alg.map_one i

/-- The product of compatible sections, induced by the local sheaf multiplication. -/
def mulSection {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} (alg : OXGradedAlgebra 𝓑)
    (n m : ℤ) (a : (𝓑 n).sections) (b : (𝓑 m).sections) : (𝓑 (n + m)).sections :=
  (𝓑 (n + m)).val.sectionsMk (fun U ↦ alg.mul U n m (a.1 U) (b.1 U))
    (fun _ _ i ↦ (alg.map_mul i n m (a.1 _) (b.1 _)).trans
      (congrArg₂ (alg.mul _ n m)
        (PresheafOfModules.sections_property a i)
        (PresheafOfModules.sections_property b i)))

/-- Multiplication by a compatible section is a morphism of sheaves of modules. -/
def mulHom {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} (alg : OXGradedAlgebra 𝓑)
    (n m : ℤ) (b : (𝓑 m).sections) : 𝓑 n ⟶ 𝓑 (n + m) :=
  ⟨{ app := fun U ↦
      ModuleCat.ofHom
        { toFun := fun a ↦ alg.mul U n m a (b.1 U)
          map_add' := fun a₁ a₂ ↦ alg.mul_add U n m a₁ a₂ (b.1 U)
          map_smul' := fun r a ↦ alg.smul_mul U n m r a (b.1 U) }
     naturality := by
       intro U V i
       ext a
       exact (congrArg (alg.mul V n m (((𝓑 n).val.map i).hom a))
         (PresheafOfModules.sections_property b i).symm).trans
           (alg.map_mul i n m a (b.1 U)).symm }⟩

/-- The sheaf multiplication morphism evaluates to the specified local multiplication. -/
theorem mulHom_apply {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} (alg : OXGradedAlgebra 𝓑)
    (n m : ℤ) (b : (𝓑 m).sections) (U : (smallEtaleSite X)ᵒᵖ)
    (a : (𝓑 n).val.obj U) :
    (alg.mulHom n m b).val.app U a = alg.mul U n m a (b.1 U) := rfl

/-- The unit, multiplication, restriction, associativity, and unit laws of a graded algebra. -/
theorem spec {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} (alg : OXGradedAlgebra 𝓑) :
    (∀ {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V),
      ((𝓑 0).val.map i).hom (alg.one U) = alg.one V) ∧
    (∀ {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) (n m : ℤ)
      (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
      ((𝓑 (n + m)).val.map i).hom (alg.mul U n m a b) =
        alg.mul V n m (((𝓑 n).val.map i).hom a) (((𝓑 m).val.map i).hom b)) ∧
    (∀ (U : (smallEtaleSite X)ᵒᵖ) (i j k : ℤ)
      (a : (𝓑 i).val.obj U) (b : (𝓑 j).val.obj U) (c : (𝓑 k).val.obj U),
      HEq (alg.mul U (i + j) k (alg.mul U i j a b) c)
        (alg.mul U i (j + k) a (alg.mul U j k b c))) ∧
    (∀ (U : (smallEtaleSite X)ᵒᵖ) (n : ℤ) (a : (𝓑 n).val.obj U),
      HEq (alg.mul U 0 n (alg.one U) a) a) ∧
    (∀ (U : (smallEtaleSite X)ᵒᵖ) (n : ℤ) (a : (𝓑 n).val.obj U),
      HEq (alg.mul U n 0 a (alg.one U)) a) :=
  ⟨alg.map_one, alg.map_mul, alg.mul_assoc, alg.one_mul, alg.mul_one⟩

/-- The source multiplication descended to the actual sheaf tensor product. -/
def tensorHom {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules}
    (alg : OXGradedAlgebra 𝓑) (n m : ℤ) : 𝓑 n ⊗ 𝓑 m ⟶ 𝓑 (n + m) :=
  RelativeProj.modulesTensorHom (SheafOfModules.RingedSite.BilinearMap.hom
    (O := commStructureSheaf X)
    { app := fun U ↦
        { toFun := fun a ↦
            { toFun := fun b ↦ alg.mul U n m a b
              map_add' := alg.add_mul U n m a
              map_smul' := fun r b ↦ alg.mul_smul U n m r a b }
          map_add' := by intros; ext b; exact alg.mul_add U n m _ _ b
          map_smul' := by intros; ext b; exact alg.smul_mul U n m _ _ b }
      naturality := fun i a b ↦ alg.map_mul i n m a b })

/-- The local unit obtained by actual pullback of the source unit section. -/
def pullbackOne {X Y : AlgebraicSpace S} (f : X ⟶ Y) {𝓑 : ℤ → Y.Modules}
    (alg : OXGradedAlgebra 𝓑) (U : (smallEtaleSite X)ᵒᵖ) :
    ((pullback f).obj (𝓑 0)).val.obj U :=
  (sectionsPullback f (𝓑 0) alg.oneSection).1 U

/-- Multiplication on the actual pullback, using the canonical tensor comparison. -/
def pullbackMul {X Y : AlgebraicSpace S} (f : X ⟶ Y) {𝓑 : ℤ → Y.Modules}
    (alg : OXGradedAlgebra 𝓑) (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (a : ((pullback f).obj (𝓑 n)).val.obj U)
    (b : ((pullback f).obj (𝓑 m)).val.obj U) :
    ((pullback f).obj (𝓑 (n + m))).val.obj U :=
  (((PullbackTensor.tensorIso f (𝓑 n) (𝓑 m)).inv ≫
      (pullback f).map (alg.tensorHom n m)).val.app U).hom
    (RelativeProj.moduleTensorSection _ _ a b)

/-- Restriction, bilinearity, commutativity, associativity, and units for these specified
pullback operations. This obligation supplies proofs only, never operations or models. -/
theorem pullback_laws {X Y : AlgebraicSpace S} (f : X ⟶ Y) {𝓑 : ℤ → Y.Modules}
    (alg : OXGradedAlgebra 𝓑) : Laws (pullbackOne f alg) (pullbackMul f alg) := by
  sorry

/-- The graded algebra on the actual degreewise module pullback. -/
def pullback {X Y : AlgebraicSpace S} (f : X ⟶ Y) {𝓑 : ℤ → Y.Modules}
    (alg : OXGradedAlgebra 𝓑) : OXGradedAlgebra (fun n ↦ (Modules.pullback f).obj (𝓑 n)) :=
  ofLaws (pullbackOne f alg) (pullbackMul f alg) (pullback_laws f alg)

end OXGradedAlgebra

/-- The actual bilinear multiplication of homogeneous A-modules. -/
def affineDegreeMul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜] (n m : ℕ) :
    (ModuleCat.of (CommRingCat.of A) (𝒜 n) ⊗ ModuleCat.of (CommRingCat.of A) (𝒜 m)) ⟶
      ModuleCat.of (CommRingCat.of A) (𝒜 (n + m)) :=
  ModuleCat.MonoidalCategory.tensorLift
    (fun a b ↦ ⟨(a : B) * (b : B), SetLike.mul_mem_graded a.property b.property⟩)
    (by intros; apply Subtype.ext; exact add_mul _ _ _)
    (by intros; apply Subtype.ext; exact smul_mul_assoc _ _ _)
    (by intros; apply Subtype.ext; exact mul_add _ _ _)
    (by intros; apply Subtype.ext; exact mul_smul_comm _ _ _)

/-- The homogeneous multiplication map computes to the actual ring product. -/
@[simp] theorem affineDegreeMul_tmul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜] (n m : ℕ) (a : 𝒜 n) (b : 𝒜 m) :
    affineDegreeMul 𝒜 n m (TensorProduct.tmul (CommRingCat.of A) a b) =
      ⟨(a : B) * (b : B), SetLike.mul_mem_graded a.property b.property⟩ := rfl

/-- The affine multiplication is Mathlib tilde applied to homogeneous multiplication,
preceded by the unique inverse of its specified canonical tensor comparison (D1). -/
def affineTildeMulHom {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜] (n m : ℕ) :
    (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 n)) ⊗
        (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 m)) ⟶
      (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 (n + m))) :=
  tilde.Tensor.comparisonInv _ _ (tilde.Tensor.comparisonIsIso _ _) ≫
    (tilde.functor (CommRingCat.of A)).map (affineDegreeMul 𝒜 n m)

/-- Nonnegative-degree multiplication is ordinary scheme pullback of the specified affine
multiplication, evaluated on the canonical pure tensor at the top open of each chart. -/
def affineMulNat {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜]
    (σA : Spec (CommRingCat.of A) ⟶ S) (U : (smallEtaleSite (ofOver (Over.mk σA)))ᵒᵖ)
    (n m : ℕ) (a : (tildeB 𝒜 σA n).val.obj U) (b : (tildeB 𝒜 σA m).val.obj U) :
    (tildeB 𝒜 σA (n + m)).val.obj U :=
  ((Scheme.Modules.pullbackTensorMap (representedChartHom (Over.mk σA) U.unop)
      (affineTildeMulHom 𝒜 n m)).val.app (op ⊤)).hom
    (SheafOfModules.RingedSite.tensorSection U.unop.left.left.sheaf (op ⊤) a b)

/-- The canonical affine unit is the pullback of the homogeneous element 1. -/
def affineOne {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜]
    (σA : Spec (CommRingCat.of A) ⟶ S) (U : (smallEtaleSite (ofOver (Over.mk σA)))ᵒᵖ) :
    (canonicalAffineFamily 𝒜 σA 0).val.obj U :=
  (Scheme.Modules.globalSectionsPullback (representedChartHom (Over.mk σA) U.unop)
      ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 0)))).hom
    (affineTildeSection 𝒜 0 (@GradedMonoid.GOne.one ℕ (fun n ↦ 𝒜 n) _ _))

/-- Integer-graded multiplication uses the actual affine product in nonnegative degrees;
when a factor has negative degree its source module is zero, and the product is zero. -/
def affineMul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜]
    (σA : Spec (CommRingCat.of A) ⟶ S) (U : (smallEtaleSite (ofOver (Over.mk σA)))ᵒᵖ) :
    ∀ n m : ℤ, (canonicalAffineFamily 𝒜 σA n).val.obj U →
      (canonicalAffineFamily 𝒜 σA m).val.obj U → (canonicalAffineFamily 𝒜 σA (n + m)).val.obj U :=
  fun n m ↦ match n, m with
  | Int.ofNat n, Int.ofNat m => affineMulNat 𝒜 σA U n m
  | Int.negSucc _, _ => fun _ _ ↦ 0
  | Int.ofNat _, Int.negSucc _ => fun _ _ ↦ 0

/-- The computed affine operations satisfy all graded-algebra laws. -/
theorem canonicalAffineAlgebra_laws {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜]
    (σA : Spec (CommRingCat.of A) ⟶ S) :
    OXGradedAlgebra.Laws (affineOne 𝒜 σA) (affineMul 𝒜 σA) := by
  sorry

/-- The canonical affine graded algebra, built from its actual homogeneous multiplication. -/
def canonicalAffineAlgebra {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜]
    (σA : Spec (CommRingCat.of A) ⟶ S) : OXGradedAlgebra (canonicalAffineFamily 𝒜 σA) :=
  OXGradedAlgebra.ofLaws (affineOne 𝒜 σA) (affineMul 𝒜 σA)
    (canonicalAffineAlgebra_laws 𝒜 σA)

/-- The actual open chart used by the scheme comparison. -/
def affineOpenChart {A : Type u} [CommRing A]
    (σA : Spec (CommRingCat.of A) ⟶ S) (W : (Spec (CommRingCat.of A)).Opens) :
    smallEtaleSite (ofOver (Over.mk σA)) :=
  (schemeEtaleRingedHom (Over.mk σA)).base.obj
    ((smallEtaleToOpensRingedHom (Spec (CommRingCat.of A))).base.obj W)

/-- The specified affine comparison on a chart's section carrier. -/
def affineCompareLocal {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) (σA : Spec (CommRingCat.of A) ⟶ S) (n : ℕ)
    (W : (Spec (CommRingCat.of A)).Opensᵒᵖ)
    (a : (tildeB 𝒜 σA n).val.obj (op (affineOpenChart σA W.unop))) :
    ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 n))).val.obj W :=
  ((tildeBSchemeIso 𝒜 σA n).hom.val.app W).hom
    (toSchemeChartSection (Over.mk σA) (tildeB 𝒜 σA n) W a)

/-- The section function is exactly the forward scheme-module comparison. -/
theorem affineCompareLocal_eq {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) (σA : Spec (CommRingCat.of A) ⟶ S) (n : ℕ)
    (W : (Spec (CommRingCat.of A)).Opensᵒᵖ)
    (a : (tildeB 𝒜 σA n).val.obj (op (affineOpenChart σA W.unop))) :
    affineCompareLocal 𝒜 σA n W a = ((tildeBSchemeIso 𝒜 σA n).hom.val.app W).hom
      (toSchemeChartSection (Over.mk σA) (tildeB 𝒜 σA n) W a) := rfl

/-- The scheme-module comparisons respect the specified affine unit and multiplication
on every open. Thus the degreewise linear comparisons belong to one graded-algebra comparison. -/
theorem affineComparison_laws {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜]
    (σA : Spec (CommRingCat.of A) ⟶ S)
    (W : (Spec (CommRingCat.of A)).Opensᵒᵖ) :
    (affineCompareLocal 𝒜 σA 0 W (affineOne 𝒜 σA (op (affineOpenChart σA W.unop))) =
      (affineTildeCompatibleSection 𝒜 0
        (@GradedMonoid.GOne.one ℕ (fun n ↦ 𝒜 n) _ _)).1 W) ∧
    (∀ (n m : ℕ)
      (a : (tildeB 𝒜 σA n).val.obj (op (affineOpenChart σA W.unop)))
      (b : (tildeB 𝒜 σA m).val.obj (op (affineOpenChart σA W.unop))),
      affineCompareLocal 𝒜 σA (n + m) W
          (affineMulNat 𝒜 σA (op (affineOpenChart σA W.unop)) n m a b) =
        ((affineTildeMulHom 𝒜 n m).val.app W).hom
          (SheafOfModules.RingedSite.tensorSection (Spec (CommRingCat.of A)).sheaf W
            (affineCompareLocal 𝒜 σA n W a) (affineCompareLocal 𝒜 σA m W b))) := by
  sorry

/-- The canonical graded algebra on the actual pullback family. -/
def canonicalPullbackAlgebra {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA)) :
    OXGradedAlgebra (canonicalPullbackFamily 𝒜 σA f) :=
  (canonicalAffineAlgebra 𝒜 σA).pullback f

/-- Affine tilde sections transported along `tildeIso` to compatible sections of the affine
model on `ofOver (Over.mk σA)`, using the identification of Zariski-top sections of
`toScheme` with identity-object étale sections. -/
def tildeBSectionFromAffine {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) (σA : Spec (CommRingCat.of A) ⟶ S)
    (tildeB : ℕ → (ofOver (Over.mk σA)).Modules)
    (tildeIso : ∀ n : ℕ,
      (toScheme (Over.mk σA)).obj (tildeB n) ≅
        (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 n)))
    (n : ℕ) (b : 𝒜 n) : (tildeB n).sections :=
  (tildeB n).val.sectionsMk
    (fun V ↦
      ((tildeB n).val.map (smallEtaleSite.homToId (Over.mk σA) V.unop).op)
        ((toSchemeTopSectionsIso (Over.mk σA) (tildeB n))
          ((sectionsMap (tildeIso n).inv (affineTildeCompatibleSection 𝒜 n b)).1
            (Opposite.op (⊤ : Opens (Over.mk σA).left)))))
    (by
      intro U V i
      have unique {W : smallEtaleSite (ofOver (Over.mk σA))}
          (g h : W ⟶ smallEtaleSite.id (Over.mk σA)) : g = h := by
        apply MorphismProperty.CostructuredArrow.Hom.ext
        apply yoneda.map_injective
        have hg : (ofOverFunctor S).map g.left ≫ 𝟙 (ofOver (Over.mk σA)) =
            W.hom ≫ 𝟙 (ofOver (Over.mk σA)) := g.w
        have hh : (ofOverFunctor S).map h.left ≫ 𝟙 (ofOver (Over.mk σA)) =
            W.hom ≫ 𝟙 (ofOver (Over.mk σA)) := h.w
        have hgh : (ofOverFunctor S).map g.left = (ofOverFunctor S).map h.left := by
          exact (Category.comp_id (obj := AlgebraicSpace S) ((ofOverFunctor S).map g.left)).symm.trans
            ((hg.trans hh.symm).trans
              (Category.comp_id (obj := AlgebraicSpace S) ((ofOverFunctor S).map h.left)))
        exact hgh
      rw [← (tildeB n).val.map_comp_apply]
      apply (tildeB n).val.congr_map_apply
      exact congrArg Quiver.Hom.op (unique _ _))

/-- The section determined by the displayed affine model and comparison maps.
This is a transport through supplied data, not a construction of those comparison maps. -/
def transportedHomogeneousSection {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    (𝓑 : ℤ → X.Modules)
    (tildeB : ℕ → (ofOver (Over.mk σA)).Modules)
    (tildeIso : ∀ n : ℕ,
      (toScheme (Over.mk σA)).obj (tildeB n) ≅
        (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 n)))
    (pullbackIso : ∀ n : ℕ, (pullback f).obj (tildeB n) ≅ 𝓑 n)
    (n : ℕ) (b : 𝒜 n) : (𝓑 n).sections :=
  sectionsMap (pullbackIso n).hom
    (sectionsPullback f (tildeB n)
      (tildeBSectionFromAffine 𝒜 σA tildeB tildeIso n b))

/-- The homogeneous section of the actual pullback family. All comparisons in this
formula are constructed from the geometric inputs, rather than supplied degreewise. -/
def canonicalHomogeneousSection {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    (n : ℕ) (b : 𝒜 n) : (canonicalPullbackFamily 𝒜 σA f n).sections :=
  transportedHomogeneousSection 𝒜 σA f (canonicalPullbackFamily 𝒜 σA f)
    (tildeB 𝒜 σA) (tildeBSchemeIso 𝒜 σA) (canonicalPullbackFamilyIso 𝒜 σA f) n b

/-- The canonical section uses the specified affine section, then actual pullback. -/
theorem canonicalHomogeneousSection_eq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (𝒜 : ℕ → Submodule A B) {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    (n : ℕ) (b : 𝒜 n) :
    canonicalHomogeneousSection 𝒜 σA f n b =
      sectionsMap (canonicalPullbackFamilyIso 𝒜 σA f n).hom
        (sectionsPullback f (tildeB 𝒜 σA n)
          (tildeBSectionFromAffine 𝒜 σA (tildeB 𝒜 σA) (tildeBSchemeIso 𝒜 σA) n b)) :=
  rfl

/-- The canonical homogeneous section preserves addition, the unit, and multiplication.
All operations and comparisons in this statement have already been computed above. -/
theorem canonicalHomogeneousSection_laws {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA)) :
    (∀ (n : ℕ) (a b : 𝒜 n) (V : (smallEtaleSite X)ᵒᵖ),
      (canonicalHomogeneousSection 𝒜 σA f n (a + b)).1 V =
        (canonicalHomogeneousSection 𝒜 σA f n a).1 V +
          (canonicalHomogeneousSection 𝒜 σA f n b).1 V) ∧
    (canonicalHomogeneousSection 𝒜 σA f 0
        (@GradedMonoid.GOne.one ℕ (fun n ↦ 𝒜 n) _ _) =
      (canonicalPullbackAlgebra 𝒜 σA f).oneSection) ∧
    (∀ (m n : ℕ) (a : 𝒜 m) (b : 𝒜 n) (U : (smallEtaleSite X)ᵒᵖ),
      (canonicalHomogeneousSection 𝒜 σA f (m + n)
        (@GradedMonoid.GMul.mul ℕ (fun n ↦ 𝒜 n) _ _ m n a b)).1 U =
      (canonicalPullbackAlgebra 𝒜 σA f).mul U (m : ℤ) (n : ℤ)
        ((canonicalHomogeneousSection 𝒜 σA f m a).1 U)
        ((canonicalHomogeneousSection 𝒜 σA f n b).1 U)) := by
  sorry

/-- Identification with the specified canonical pullback family. Only equality of
objects is supplied; all algebra operations and comparison maps are computed below.
In particular this interface has no degreewise automorphism or algebra-data field. -/
structure Comparison {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    (𝓑 : ℤ → X.Modules) : Prop where
  family_eq : canonicalPullbackFamily 𝒜 σA f = 𝓑

/-- The comparison of the actual pullback family, with no data choices. -/
def canonicalComparison {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA)) :
    Comparison 𝒜 σA f (canonicalPullbackFamily 𝒜 σA f) := ⟨rfl⟩

namespace Comparison

/-- The affine model is the specified represented Mathlib tilde module. -/
def tildeB {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℕ) : (ofOver (Over.mk σA)).Modules :=
  PullbackTilde.tildeB 𝒜 σA n

/-- Quasi-coherence of the computed affine model. -/
theorem tildeBQuasicoherent {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℕ) : (c.tildeB n).IsQuasicoherent :=
  tildeB_isQuasicoherent 𝒜 σA n

/-- The affine comparison is the specified scheme-module comparison. -/
def tildeIso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℕ) :
    (toScheme (Over.mk σA)).obj (c.tildeB n) ≅
      (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of (CommRingCat.of A) (𝒜 n)) :=
  tildeBSchemeIso 𝒜 σA n

/-- The family comparison is equality transport, so it admits no retwist. -/
def familyIso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℤ) :
    canonicalPullbackFamily 𝒜 σA f n ≅ 𝓑 n :=
  eqToIso (congrFun c.family_eq n)

/-- Nonnegative comparison of the actual pullback, from the same family identification. -/
def pullbackIso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℕ) :
    (pullback f).obj (c.tildeB n) ≅ 𝓑 n :=
  c.familyIso n

/-- The algebra is the canonical pullback algebra transported along the family equality. -/
def toOXGradedAlgebra {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) : OXGradedAlgebra 𝓑 :=
  c.family_eq ▸ canonicalPullbackAlgebra 𝒜 σA f

/-- The local unit of the computed algebra. -/
abbrev one {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (U : (smallEtaleSite X)ᵒᵖ) : (𝓑 0).val.obj U :=
  c.toOXGradedAlgebra.one U

/-- The local multiplication of the computed algebra. -/
abbrev mul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U) : (𝓑 (n + m)).val.obj U :=
  c.toOXGradedAlgebra.mul U n m a b

/-- The family comparison commutes with the unit on every chart. -/
theorem familyIso_one {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (U : (smallEtaleSite X)ᵒᵖ) :
    ((c.familyIso 0).hom.val.app U).hom ((canonicalPullbackAlgebra 𝒜 σA f).one U) =
      c.one U := by
  rcases c with ⟨h⟩
  cases h
  rfl

/-- The family comparison commutes with multiplication on all local sections. -/
theorem familyIso_mul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (U : (smallEtaleSite X)ᵒᵖ) (n m : ℤ)
    (a : (canonicalPullbackFamily 𝒜 σA f n).val.obj U)
    (b : (canonicalPullbackFamily 𝒜 σA f m).val.obj U) :
    ((c.familyIso (n + m)).hom.val.app U).hom
        ((canonicalPullbackAlgebra 𝒜 σA f).mul U n m a b) =
      c.mul U n m (((c.familyIso n).hom.val.app U).hom a)
        (((c.familyIso m).hom.val.app U).hom b) := by
  rcases c with ⟨h⟩
  cases h
  rfl

/-- The same family comparison commutes with every restriction map. -/
theorem familyIso_restrict {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℤ)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (a : (canonicalPullbackFamily 𝒜 σA f n).val.obj U) :
    ((c.familyIso n).hom.val.app V).hom
        (((canonicalPullbackFamily 𝒜 σA f n).val.map i).hom a) =
      ((𝓑 n).val.map i).hom (((c.familyIso n).hom.val.app U).hom a) :=
  PresheafOfModules.naturality_apply (c.familyIso n).hom.val i a

/-- Unit restriction for the computed algebra. -/
theorem map_one {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :
    ((𝓑 0).val.map i).hom (c.one U) = c.one V :=
  c.toOXGradedAlgebra.map_one i

/-- Multiplication restriction for the computed algebra. -/
theorem map_mul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) (n m : ℤ)
    (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U) :
    ((𝓑 (n + m)).val.map i).hom (c.mul U n m a b) =
      c.mul V n m (((𝓑 n).val.map i).hom a) (((𝓑 m).val.map i).hom b) :=
  c.toOXGradedAlgebra.map_mul i n m a b

/-- Negative pieces vanish by actual pullback of the singleton zero module. -/
theorem negativeDegreeIsZero {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℤ) (hn : n < 0) : IsZero (𝓑 n) := by
  rw [← c.family_eq]
  exact canonicalPullbackFamily_negative 𝒜 σA f n hn

/-- The top-section identification is computed from the actual scheme/site comparison;
it is not an independent choice in an affine-tilde presentation. -/
def toSchemeTopIso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℕ) :
    ((toScheme (Over.mk σA)).obj (c.tildeB n)).val.obj
        (Opposite.op (⊤ : Opens (Over.mk σA).left)) ≃+
      (c.tildeB n).val.obj (Opposite.op (smallEtaleSite.id (Over.mk σA))) :=
  toSchemeTopSectionsIso (Over.mk σA) (c.tildeB n)

/-- The homogeneous section is determined by the canonical comparison maps. -/
def homogeneousSection {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℕ) (b : 𝒜 n) :
    (𝓑 n).sections :=
  transportedHomogeneousSection 𝒜 σA f 𝓑 c.tildeB c.tildeIso c.pullbackIso n b

/-- The section transport formula is a computation rule, not an assumption. -/
theorem homogeneousSection_eq {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℕ) (b : 𝒜 n) :
    c.homogeneousSection n b =
      sectionsMap (c.pullbackIso n).hom
        (sectionsPullback f (c.tildeB n)
          (tildeBSectionFromAffine 𝒜 σA c.tildeB c.tildeIso n b)) :=
  rfl

/-- Additivity is derived from the canonical comparison. -/
theorem homogeneousSection_add {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℕ) (a b : 𝒜 n)
    (V : (smallEtaleSite X)ᵒᵖ) :
    (c.homogeneousSection n (a + b)).1 V =
      (c.homogeneousSection n a).1 V + (c.homogeneousSection n b).1 V := by
  rcases c with ⟨h⟩
  cases h
  exact (canonicalHomogeneousSection_laws 𝒜 σA f).1 n a b V

/-- Unit coherence is a theorem about the computed comparison. -/
theorem homogeneousSection_one {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) :
    c.homogeneousSection 0 (@GradedMonoid.GOne.one ℕ (fun n ↦ 𝒜 n) _ _) =
      c.toOXGradedAlgebra.oneSection := by
  rcases c with ⟨h⟩
  cases h
  exact (canonicalHomogeneousSection_laws 𝒜 σA f).2.1

/-- Multiplication coherence is derived from the same canonical comparison. -/
theorem homogeneousSection_mul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (m n : ℕ) (a : 𝒜 m) (b : 𝒜 n)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (c.homogeneousSection (m + n)
      (@GradedMonoid.GMul.mul ℕ (fun n ↦ 𝒜 n) _ _ m n a b)).1 U =
      c.mul U (m : ℤ) (n : ℤ)
        ((c.homogeneousSection m a).1 U) ((c.homogeneousSection n b).1 U) := by
  rcases c with ⟨h⟩
  cases h
  exact (canonicalHomogeneousSection_laws 𝒜 σA f).2.2 m n a b U

/-- The transported homogeneous section is compatible with every restriction. -/
theorem homogeneousSection_map {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (c : Comparison 𝒜 σA f 𝓑) (n : ℕ) (b : 𝒜 n)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :
    ((𝓑 n).val.map i).hom ((c.homogeneousSection n b).1 U) =
      (c.homogeneousSection n b).1 V :=
  (c.homogeneousSection n b).property i

/-- The degreewise pullback identifications underlying an affine-tilde comparison. -/
def toPullbackIso {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (pullbackData : Comparison 𝒜 σA f 𝓑) :
    ∀ n : ℕ, (pullback f).obj (pullbackData.tildeB n) ≅ 𝓑 n :=
  pullbackData.pullbackIso

/-- The unit morphism `𝒪_X ⟶ 𝓑 0` classified by the homogeneous unit section. -/
def oneHom {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {𝒜 : ℕ → Submodule A B} [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    {σA : Spec (CommRingCat.of A) ⟶ S} {f : X ⟶ ofOver (Over.mk σA)}
    {𝓑 : ℤ → X.Modules} (pullbackData : Comparison 𝒜 σA f 𝓑) :
    unit (structureSheaf X) ⟶ 𝓑 0 :=
  (unitHomEquiv (𝓑 0)).symm
    (pullbackData.homogeneousSection 0 (@GradedMonoid.GOne.one ℕ (fun n ↦ 𝒜 n) _ _))

/-- The comparison laws all follow from the same canonical construction. -/
theorem spec {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA))
    {𝓑 : ℤ → X.Modules} (pullbackData : Comparison 𝒜 σA f 𝓑) :
    (∀ n : ℤ, n < 0 → IsZero (𝓑 n)) ∧
    (∀ n : ℕ, pullbackData.toPullbackIso n = pullbackData.pullbackIso n) ∧
    (∀ (n : ℕ) (b : 𝒜 n),
      pullbackData.homogeneousSection n b =
        sectionsMap (pullbackData.pullbackIso n).hom
          (sectionsPullback f (pullbackData.tildeB n)
            (tildeBSectionFromAffine 𝒜 σA pullbackData.tildeB pullbackData.tildeIso n b))) ∧
    (pullbackData.homogeneousSection 0
        (@GradedMonoid.GOne.one ℕ (fun n ↦ 𝒜 n) _ _) =
      OXGradedAlgebra.oneSection pullbackData.toOXGradedAlgebra) ∧
    (∀ (m n : ℕ) (a : 𝒜 m) (b : 𝒜 n) (U : (smallEtaleSite X)ᵒᵖ),
      (pullbackData.homogeneousSection (m + n)
          (@GradedMonoid.GMul.mul ℕ (fun n ↦ 𝒜 n) _ _ m n a b)).1 U =
        pullbackData.mul U (m : ℤ) (n : ℤ)
          ((pullbackData.homogeneousSection m a).1 U)
          ((pullbackData.homogeneousSection n b).1 U)) ∧
    (∀ {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V),
      ((𝓑 0).val.map i).hom (pullbackData.one U) = pullbackData.one V) ∧
    (∀ {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) (n m : ℤ)
      (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
      ((𝓑 (n + m)).val.map i).hom (pullbackData.mul U n m a b) =
        pullbackData.mul V n m (((𝓑 n).val.map i).hom a) (((𝓑 m).val.map i).hom b)) :=
  ⟨pullbackData.negativeDegreeIsZero, fun _ ↦ rfl,
    pullbackData.homogeneousSection_eq, pullbackData.homogeneousSection_one,
    pullbackData.homogeneousSection_mul, pullbackData.map_one, pullbackData.map_mul⟩

end Comparison

/-- The canonical producer returns precisely the computed pullback algebra. -/
@[simp] theorem canonicalComparison_algebra {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA)) :
    (canonicalComparison 𝒜 σA f).toOXGradedAlgebra = canonicalPullbackAlgebra 𝒜 σA f := rfl

/-- Every nonnegative-degree comparison of the canonical producer is the identity
on the actual pullback object. -/
@[simp] theorem canonicalComparison_pullbackIso {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜] {X : AlgebraicSpace S}
    (σA : Spec (CommRingCat.of A) ⟶ S) (f : X ⟶ ofOver (Over.mk σA)) (n : ℕ) :
    (canonicalComparison 𝒜 σA f).pullbackIso n = Iso.refl _ := rfl

end PullbackTilde

end AlgebraicGeometry.AlgebraicSpace.Modules
