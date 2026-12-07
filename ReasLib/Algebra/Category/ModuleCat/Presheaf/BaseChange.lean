module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change on sections of a module presheaf

For a commutative-ring presheaf `O`, an arrow `f : X ⟶ Y`, and an `O`-module presheaf
`M`, restriction is semilinear along `O.map f`.  Its adjoint transpose is the canonical map

`M(X) ⊗[O(X)] O(Y) ⟶ M(Y)`.

This construction is independent of a topology or sheaf condition.  The identity and
composition comparison isomorphisms below make its pseudofunctorial source explicit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf
open scoped ChangeOfRings

noncomputable section

universe u v w z

namespace PresheafOfModules.BaseChange

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

/-- Evaluation at `X`, retaining the commutative coefficient-ring view needed by extension of
scalars. -/
abbrev evaluation (X : Cᵒᵖ) :
    PresheafOfModules.{max w z} (ringPresheafOfComm O) ⥤
      ModuleCat.{max w z} (O.obj X) :=
  PresheafOfModules.evaluation (ringPresheafOfComm O) X

/-- Evaluate at `X` and extend scalars along `O.map f : O(X) ⟶ O(Y)`. -/
abbrev functor {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    PresheafOfModules.{max w z} (ringPresheafOfComm O) ⥤
      ModuleCat.{max w z} (O.obj Y) :=
  evaluation O X ⋙
    ModuleCat.extendScalars.{w, w, max w z} ((O.map f).hom)

/-- The adjoint transpose of restriction, `M(X) ⊗[O(X)] O(Y) ⟶ M(Y)`. -/
@[stacks 0GZN "presheaf base-change map"]
noncomputable def map
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (functor O f).obj M ⟶ (evaluation O Y).obj M :=
  ((ModuleCat.extendRestrictScalarsAdj.{max w z, w, w}
    ((O.map f).hom)).homEquiv _ _).symm (M.map f)

/-- The base-change map is the adjoint transpose of the restriction map. -/
theorem map_def
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    map O M f =
      ((ModuleCat.extendRestrictScalarsAdj.{max w z, w, w}
        ((O.map f).hom)).homEquiv _ _).symm (M.map f) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A restricted section is the image of the tensor with coefficient one. -/
@[simp]
theorem map_one_tmul
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : M.obj X) :
    map O M f ((1 : O.obj Y) ⊗ₜ[O.obj X,(O.map f).hom] m) = M.map f m := by
  exact CategoryTheory.congr_fun
    (((ModuleCat.extendRestrictScalarsAdj.{max w z, w, w}
      ((O.map f).hom)).homEquiv _ _).apply_symm_apply (M.map f)) m

set_option backward.isDefEq.respectTransparency false in
/-- On pure tensors, base change multiplies the restricted section by the coefficient.
The scalar is the left tensor factor in mathlib's extension-of-scalars convention. -/
@[simp]
theorem map_tmul
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (r : O.obj Y) (m : M.obj X) :
    map O M f (r ⊗ₜ[O.obj X,(O.map f).hom] m) = r • (M.map f m : M.obj Y) := by
  calc
    _ = map O M f
        (r • (((1 : O.obj Y) ⊗ₜ[O.obj X,(O.map f).hom] m) : (functor O f).obj M)) := by
      erw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
    _ = r • map O M f ((1 : O.obj Y) ⊗ₜ[O.obj X,(O.map f).hom] m) :=
      (map O M f).hom.map_smul r _
    _ = _ := by rw [map_one_tmul]

set_option backward.isDefEq.respectTransparency false in
/-- Base change is linear in the target coefficient ring. -/
theorem map_smul
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (r : O.obj Y) (t : (functor O f).obj M) :
    map O M f (r • t) = r • map O M f t :=
  (map O M f).hom.map_smul r t

set_option backward.isDefEq.respectTransparency false in
/-- Moving a source coefficient through the tensor applies the coefficient restriction. -/
theorem map_tmul_smul
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (r : O.obj Y) (a : O.obj X) (m : M.obj X) :
    map O M f (r ⊗ₜ[O.obj X,(O.map f).hom] (a • m)) =
      (r * O.map f a) • (M.map f m : M.obj Y) := by
  rw [map_tmul, M.map_smul, mul_smul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Base change on sections is natural in the module presheaf. -/
theorem map_naturality
    {M N : PresheafOfModules.{max w z} (ringPresheafOfComm O)} (a : M ⟶ N)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (functor O f).map a ≫ map O N f =
      map O M f ≫ (evaluation O Y).map a := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change map O N f ((ModuleCat.extendScalars ((O.map f).hom)).map (a.app X)
      ((1 : O.obj Y) ⊗ₜ[O.obj X,(O.map f).hom] m)) = a.app Y
        (map O M f ((1 : O.obj Y) ⊗ₜ[O.obj X,(O.map f).hom] m))
  rw [ModuleCat.ExtendScalars.map_tmul, map_one_tmul, map_one_tmul]
  exact (naturality_apply a f m).symm

set_option backward.isDefEq.respectTransparency false in
/-- Elementwise naturality, without unfolding either extension of scalars or evaluation. -/
theorem map_naturality_apply
    {M N : PresheafOfModules.{max w z} (ringPresheafOfComm O)} (a : M ⟶ N)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (t : (functor O f).obj M) :
    map O N f ((functor O f).map a t) = a.app Y (map O M f t) :=
  CategoryTheory.congr_fun (map_naturality O a f) t

/-- The natural base-change comparison associated to `f`. -/
@[stacks 0GZN "natural presheaf base-change comparison"]
noncomputable def natTrans {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    functor O f ⟶ evaluation O Y where
  app M := map O M f
  naturality _ _ a := map_naturality O a f

/-- The component of `natTrans O f` is the base-change map. -/
theorem natTrans_app
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (natTrans O f).app M = map O M f := rfl

private theorem extendScalars_eqToIso_hom_tmul
    {R S : Type w} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (h : φ = ψ) (M : ModuleCat.{max w z} R) (r : S) (m : M) :
    (eqToIso (congrArg (fun k : R →+* S ↦
      (ModuleCat.extendScalars.{w, w, max w z} k).obj M) h)).hom
        (r ⊗ₜ[R,φ] m) = r ⊗ₜ[R,ψ] m := by
  subst ψ
  rfl

/-- The canonical identification of base change along an identity with evaluation. -/
noncomputable def idSourceIso
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O)) (X : Cᵒᵖ) :
    (functor O (𝟙 X)).obj M ≅ (evaluation O X).obj M :=
  eqToIso (congrArg
      (fun h : (O.obj X : Type w) →+* (O.obj X : Type w) ↦
        (ModuleCat.extendScalars.{w, w, max w z} h).obj (M.obj X))
      (congrArg CommRingCat.Hom.hom (O.map_id X))) ≪≫
    (ModuleCat.extendScalarsId.{w, max w z} (O.obj X)).app (M.obj X)

set_option backward.isDefEq.respectTransparency false in
/-- The identity source comparison evaluates the tensor with coefficient one. -/
theorem idSourceIso_one_tmul
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    (X : Cᵒᵖ) (m : M.obj X) :
    (idSourceIso O M X).hom
      (@TensorProduct.tmul (O.obj X) _ (O.obj X) (M.obj X) _ _
        (Module.compHom (O.obj X) ((O.map (𝟙 X)).hom)) _ (1 : O.obj X) m) = m := by
  exact (congrArg
    (fun t : (ModuleCat.extendScalars.{w, w, max w z} (RingHom.id (O.obj X))).obj
        (M.obj X) ↦ (ModuleCat.extendScalarsId (O.obj X)).hom.app (M.obj X) t)
    (extendScalars_eqToIso_hom_tmul ((O.map (𝟙 X)).hom) (RingHom.id (O.obj X))
      (congrArg CommRingCat.Hom.hom (O.map_id X)) (M.obj X) (1 : O.obj X) m)).trans
    (ModuleCat.extendScalarsId_hom_app_one_tmul (R := O.obj X) (M.obj X) m)

set_option backward.isDefEq.respectTransparency false in
/-- Base change sends an identity restriction to the canonical identity comparison. -/
theorem map_id
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O)) (X : Cᵒᵖ) :
    map O M (𝟙 X) = (idSourceIso O M X).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  erw [map_one_tmul, idSourceIso_one_tmul, M.map_id]
  rfl

/-- The canonical identification of base change along a composite with iterated base change. -/
noncomputable def compSourceIso
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (functor O (f ≫ g)).obj M ≅
      (ModuleCat.extendScalars.{w, w, max w z} ((O.map g).hom)).obj
        ((functor O f).obj M) :=
  eqToIso (congrArg
      (fun h : (O.obj X : Type w) →+* (O.obj Z : Type w) ↦
        (ModuleCat.extendScalars.{w, w, max w z} h).obj (M.obj X))
      (congrArg CommRingCat.Hom.hom (O.map_comp f g))) ≪≫
    (ModuleCat.extendScalarsComp.{w, max w z}
      ((O.map f).hom) ((O.map g).hom)).app (M.obj X)

set_option backward.isDefEq.respectTransparency false in
/-- The composition source comparison inserts the intermediate tensor unit. -/
theorem compSourceIso_one_tmul
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (m : M.obj X) :
    (compSourceIso O M f g).hom
        ((1 : O.obj Z) ⊗ₜ[O.obj X,(O.map (f ≫ g)).hom] m) =
      (1 : O.obj Z) ⊗ₜ[O.obj Y,(O.map g).hom]
        (((1 : O.obj Y) ⊗ₜ[O.obj X,(O.map f).hom] m) : (functor O f).obj M) := by
  erw [compSourceIso, Iso.trans_hom]
  erw [ModuleCat.comp_apply,
    extendScalars_eqToIso_hom_tmul _ _
      (congrArg CommRingCat.Hom.hom (O.map_comp f g)) (M.obj X) (1 : O.obj Z) m]
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The composition source comparison preserves an arbitrary target coefficient. -/
theorem compSourceIso_tmul
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (r : O.obj Z) (m : M.obj X) :
    (compSourceIso O M f g).hom (r ⊗ₜ[O.obj X,(O.map (f ≫ g)).hom] m) =
      r ⊗ₜ[O.obj Y,(O.map g).hom]
        (((1 : O.obj Y) ⊗ₜ[O.obj X,(O.map f).hom] m) : (functor O f).obj M) := by
  calc
    _ = (compSourceIso O M f g).hom
        (r • (((1 : O.obj Z) ⊗ₜ[O.obj X,(O.map (f ≫ g)).hom] m) :
          (functor O (f ≫ g)).obj M)) := by
      rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
    _ = r • (compSourceIso O M f g).hom
        ((1 : O.obj Z) ⊗ₜ[O.obj X,(O.map (f ≫ g)).hom] m) :=
      (compSourceIso O M f g).hom.hom.map_smul r _
    _ = _ := by
      erw [compSourceIso_one_tmul, ModuleCat.ExtendScalars.smul_tmul, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- Base change along a composite is the composite of the two base-change maps after the
canonical source identification. -/
theorem map_comp
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map O M (f ≫ g) =
      (compSourceIso O M f g).hom ≫
        (ModuleCat.extendScalars.{w, w, max w z} ((O.map g).hom)).map (map O M f) ≫
          map O M g := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change map O M (f ≫ g) ((1 : O.obj Z) ⊗ₜ[O.obj X,(O.map (f ≫ g)).hom] m) =
    map O M g ((ModuleCat.extendScalars ((O.map g).hom)).map (map O M f)
      ((compSourceIso O M f g).hom
        ((1 : O.obj Z) ⊗ₜ[O.obj X,(O.map (f ≫ g)).hom] m)))
  rw [map_one_tmul, compSourceIso_one_tmul, ModuleCat.ExtendScalars.map_tmul,
    map_one_tmul, map_one_tmul]
  exact M.map_comp_apply f g m

set_option backward.isDefEq.respectTransparency false in
/-- Pure-tensor computation for a composite restriction. -/
theorem map_comp_tmul
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (r : O.obj Z) (m : M.obj X) :
    map O M (f ≫ g) (r ⊗ₜ[O.obj X,(O.map (f ≫ g)).hom] m) =
      r • (M.map g (M.map f m) : M.obj Z) := by
  rw [map_tmul, M.map_comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a base-changed pure tensor restricts both its coefficient and section. -/
theorem map_restrict_tmul
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O))
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (r : O.obj Y) (m : M.obj X) :
    M.map g (map O M f (r ⊗ₜ[O.obj X,(O.map f).hom] m)) =
      map O M (f ≫ g)
        ((O.map g r) ⊗ₜ[O.obj X,(O.map (f ≫ g)).hom] m) := by
  rw [map_tmul, M.map_smul, map_comp_tmul]
  rfl

/-- Compatibility with base change along one specified restriction map. -/
def compatibleAt {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ObjectProperty (PresheafOfModules.{max w z} (ringPresheafOfComm O)) :=
  fun M ↦ IsIso (map O M f)

/-- Module presheaves for which every canonical base-change map is an isomorphism. -/
@[stacks 0GZN "presheaf base-change compatibility"]
def compatible :
    ObjectProperty (PresheafOfModules.{max w z} (ringPresheafOfComm O)) :=
  fun M ↦ ∀ ⦃X Y : Cᵒᵖ⦄ (f : X ⟶ Y), compatibleAt O f M

/-- Base-change compatibility is the pointwise isomorphism condition on the canonical maps. -/
theorem compatible_iff
    (M : PresheafOfModules.{max w z} (ringPresheafOfComm O)) :
    compatible O M ↔
      ∀ ⦃X Y : Cᵒᵖ⦄ (f : X ⟶ Y), IsIso (map O M f) := Iff.rfl

end PresheafOfModules.BaseChange

namespace PresheafOfModules.BaseChange

variable {C : Type v} [Category.{w} C]

section PresheafPresentationBaseChange

open scoped ChangeOfRings

-- Keep the commutative and underlying-ring views transparent in these calculations.
set_option backward.isDefEq.respectTransparency false

private theorem presentationBaseChange_one_tmul
    (O : Cᵒᵖ ⥤ CommRingCat.{u})
    (M : PresheafOfModules.{u} (ringPresheafOfComm O))
    {U V : Cᵒᵖ} (f : U ⟶ V) (m : M.obj U) :
    PresheafOfModules.BaseChange.map O M f
      ((1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom] m) = M.map f m := by
  exact CategoryTheory.congr_fun
    (((ModuleCat.extendRestrictScalarsAdj
      ((O.map f).hom)).homEquiv _ _).apply_symm_apply (M.map f)) m

private theorem presentationBaseChange_naturality
    (O : Cᵒᵖ ⥤ CommRingCat.{u})
    {M N : PresheafOfModules.{u} (ringPresheafOfComm O)} (a : M ⟶ N)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (PresheafOfModules.BaseChange.functor O f).map a ≫
        PresheafOfModules.BaseChange.map O N f =
      PresheafOfModules.BaseChange.map O M f ≫ (PresheafOfModules.BaseChange.evaluation O V).map a := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change PresheafOfModules.BaseChange.map O N f
    ((ModuleCat.extendScalars ((O.map f).hom)).map (a.app U)
      ((1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom] m)) = a.app V
        (PresheafOfModules.BaseChange.map O M f
          ((1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom] m))
  rw [ModuleCat.ExtendScalars.map_tmul, presentationBaseChange_one_tmul,
    presentationBaseChange_one_tmul]
  exact (PresheafOfModules.naturality_apply a f m).symm


/-- The pointwise free module on a constant set of generators. -/
abbrev freeConst (O : Cᵒᵖ ⥤ CommRingCat.{u}) (I : Type u) :
    PresheafOfModules.{u} (ringPresheafOfComm O) :=
  PresheafOfModules.freeObj ((Functor.const Cᵒᵖ).obj I)

/-- The reverse base-change map on a free module sends each basis vector to
`1 ⊗ eᵢ`. It is defined by the free-module universal property, without choosing
an inverse to the comparison map. -/
def freeConstBaseChangeInv (O : Cᵒᵖ ⥤ CommRingCat.{u}) (I : Type u)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (PresheafOfModules.BaseChange.evaluation O V).obj (freeConst O I) ⟶
      (PresheafOfModules.BaseChange.functor O f).obj (freeConst O I) :=
  ModuleCat.freeDesc (↾fun i ↦
    (1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom]
      (ModuleCat.freeMk i : (freeConst O I).obj U))

set_option backward.isDefEq.respectTransparency false in
/-- The explicit free inverse has the specified value on every generator. -/
@[simp]
theorem freeConstBaseChangeInv_basis (O : Cᵒᵖ ⥤ CommRingCat.{u}) (I : Type u)
    {U V : Cᵒᵖ} (f : U ⟶ V) (i : I) :
    freeConstBaseChangeInv O I f (ModuleCat.freeMk i) =
      (1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom]
        (ModuleCat.freeMk i : (freeConst O I).obj U) :=
  ModuleCat.freeDesc_apply _ i

set_option backward.isDefEq.respectTransparency false in
/-- Restriction followed by the free inverse is the extension-of-scalars unit. -/
theorem freeConstBaseChangeInv_restriction
    (O : Cᵒᵖ ⥤ CommRingCat.{u}) (I : Type u)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (freeConst O I).map f ≫
        (ModuleCat.restrictScalars (O.map f).hom).map (freeConstBaseChangeInv O I f) =
      (ModuleCat.extendRestrictScalarsAdj (O.map f).hom).unit.app
        ((freeConst O I).obj U) := by
  apply ModuleCat.free_hom_ext
  intro i
  change freeConstBaseChangeInv O I f ((freeConst O I).map f (ModuleCat.freeMk i)) = _
  rw [show (freeConst O I).map f (ModuleCat.freeMk i) = ModuleCat.freeMk i from
    ModuleCat.freeDesc_apply _ i]
  exact freeConstBaseChangeInv_basis O I f i

set_option backward.isDefEq.respectTransparency false in
/-- The reverse free comparison undoes base change on its tensor generators. -/
@[reassoc (attr := simp)]
theorem freeConstBaseChange_hom_inv_id
    (O : Cᵒᵖ ⥤ CommRingCat.{u}) (I : Type u)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    PresheafOfModules.BaseChange.map O (freeConst O I) f ≫
      freeConstBaseChangeInv O I f = 𝟙 _ := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change freeConstBaseChangeInv O I f
    (PresheafOfModules.BaseChange.map O (freeConst O I) f
      ((1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom] m)) = _
  rw [presentationBaseChange_one_tmul]
  exact CategoryTheory.congr_fun (freeConstBaseChangeInv_restriction O I f) m

set_option backward.isDefEq.respectTransparency false in
/-- Base change undoes the reverse free comparison on every basis vector. -/
@[reassoc (attr := simp)]
theorem freeConstBaseChange_inv_hom_id
    (O : Cᵒᵖ ⥤ CommRingCat.{u}) (I : Type u)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    freeConstBaseChangeInv O I f ≫
      PresheafOfModules.BaseChange.map O (freeConst O I) f = 𝟙 _ := by
  apply ModuleCat.free_hom_ext
  intro i
  change PresheafOfModules.BaseChange.map O (freeConst O I) f
    (freeConstBaseChangeInv O I f (ModuleCat.freeMk i)) = ModuleCat.freeMk i
  rw [freeConstBaseChangeInv_basis, presentationBaseChange_one_tmul]
  exact ModuleCat.freeDesc_apply _ i

/-- The free base-change isomorphism uses the canonical forward comparison and
an explicit reverse map on generators. -/
def freeConstBaseChangeIso (O : Cᵒᵖ ⥤ CommRingCat.{u}) (I : Type u)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (PresheafOfModules.BaseChange.functor O f).obj (freeConst O I) ≅
      (PresheafOfModules.BaseChange.evaluation O V).obj (freeConst O I) where
  hom := PresheafOfModules.BaseChange.map O (freeConst O I) f
  inv := freeConstBaseChangeInv O I f
  hom_inv_id := freeConstBaseChange_hom_inv_id O I f
  inv_hom_id := freeConstBaseChange_inv_hom_id O I f

set_option backward.isDefEq.respectTransparency false in
/-- The inverse sends a scalar multiple of a restricted free section to its
pure tensor, with the target coefficient in the left tensor factor. -/
@[simp]
theorem freeConstBaseChangeInv_smul_restriction
    (O : Cᵒᵖ ⥤ CommRingCat.{u}) (I : Type u)
    {U V : Cᵒᵖ} (f : U ⟶ V) (r : O.obj V) (m : (freeConst O I).obj U) :
    freeConstBaseChangeInv O I f (r • ((freeConst O I).map f m : (freeConst O I).obj V)) =
      r ⊗ₜ[O.obj U,(O.map f).hom] m := by
  rw [_root_.map_smul]
  have h := CategoryTheory.congr_fun (freeConstBaseChangeInv_restriction O I f) m
  change freeConstBaseChangeInv O I f ((freeConst O I).map f m) =
    (1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom] m at h
  rw [h, ModuleCat.ExtendScalars.smul_tmul, mul_one]


/-- The explicit inverses respect arbitrary maps between free presheaves,
including relation matrices. -/
@[reassoc]
theorem freeConstBaseChangeInv_naturality
    (O : Cᵒᵖ ⥤ CommRingCat.{u}) {I J : Type u}
    (a : freeConst O I ⟶ freeConst O J) {U V : Cᵒᵖ} (f : U ⟶ V) :
    (PresheafOfModules.BaseChange.evaluation O V).map a ≫ freeConstBaseChangeInv O J f =
      freeConstBaseChangeInv O I f ≫ (PresheafOfModules.BaseChange.functor O f).map a := by
  calc
    _ = freeConstBaseChangeInv O I f ≫
        (PresheafOfModules.BaseChange.map O (freeConst O I) f ≫ (PresheafOfModules.BaseChange.evaluation O V).map a) ≫
          freeConstBaseChangeInv O J f := by
      symm
      erw [← Category.assoc, ← Category.assoc, freeConstBaseChange_inv_hom_id,
        Category.id_comp]
    _ = freeConstBaseChangeInv O I f ≫
        ((PresheafOfModules.BaseChange.functor O f).map a ≫
          PresheafOfModules.BaseChange.map O (freeConst O J) f) ≫
            freeConstBaseChangeInv O J f := by
      rw [presentationBaseChange_naturality]
    _ = _ := by simp only [Category.assoc, freeConstBaseChange_hom_inv_id,
      Category.comp_id]


open CategoryTheory.Limits

section PresentedPresheaf

variable (O : Cᵒᵖ ⥤ CommRingCat.{u}) {I J : Type u}
    {M : PresheafOfModules.{u} (ringPresheafOfComm O)}
    (ρ : freeConst O J ⟶ freeConst O I) (π : freeConst O I ⟶ M)
    (h : ρ ≫ π = 0) (P : IsColimit (CokernelCofork.ofπ π h))
    {U V : Cᵒᵖ} (f : U ⟶ V)

local instance presentationEvaluation_preservesZeroMorphisms (W : Cᵒᵖ) :
    (PresheafOfModules.BaseChange.evaluation O W :
      PresheafOfModules.{u} (ringPresheafOfComm O) ⥤ _).PreservesZeroMorphisms where
  map_zero _ _ := rfl

local instance presentationEvaluation_preservesParallelPairs (W : Cᵒᵖ) :
    PreservesColimitsOfShape WalkingParallelPair
      (PresheafOfModules.BaseChange.evaluation O W :
        PresheafOfModules.{u} (ringPresheafOfComm O) ⥤ _) := by
  change PreservesColimitsOfShape WalkingParallelPair
    (PresheafOfModules.evaluation (ringPresheafOfComm O) W)
  infer_instance

include h in
/-- The reverse map on free generators annihilates the specified relations.
This is a calculation in presheaves, not an assertion that taking sections of
an étale sheaf preserves its cokernel. -/
theorem presentedBaseChangeInv_relation :
    (PresheafOfModules.BaseChange.evaluation O V).map ρ ≫ freeConstBaseChangeInv O I f ≫
      (PresheafOfModules.BaseChange.functor O f).map π = 0 := by
  rw [← Category.assoc, freeConstBaseChangeInv_naturality, Category.assoc,
    ← Functor.map_comp, h, Functor.map_zero, comp_zero]

/-- For a supplied free presentation in the category of module presheaves,
descend `eᵢ ↦ 1 ⊗ eᵢ` through its actual relation cokernel. A local presentation
of an étale sheaf alone is not an input of this type. -/
def presentedBaseChangeInv :
    (PresheafOfModules.BaseChange.evaluation O V).obj M ⟶
      (PresheafOfModules.BaseChange.functor O f).obj M :=
  (CokernelCofork.mapIsColimit _ P (PresheafOfModules.BaseChange.evaluation O V)).desc
    (CokernelCofork.ofπ
      (freeConstBaseChangeInv O I f ≫ (PresheafOfModules.BaseChange.functor O f).map π)
      (presentedBaseChangeInv_relation O ρ π h f))

/-- The descended reverse map is specified on the given free generators. -/
@[reassoc (attr := simp)]
theorem presentedBaseChangeInv_fac :
    (PresheafOfModules.BaseChange.evaluation O V).map π ≫ presentedBaseChangeInv O ρ π h P f =
      freeConstBaseChangeInv O I f ≫ (PresheafOfModules.BaseChange.functor O f).map π :=
  (CokernelCofork.mapIsColimit _ P (PresheafOfModules.BaseChange.evaluation O V)).fac
    _ WalkingParallelPair.one

/-- The relation-cokernel construction is a right inverse to the specified
base-change map. -/
@[reassoc (attr := simp)]
theorem presentedBaseChange_inv_hom_id :
    presentedBaseChangeInv O ρ π h P f ≫
      PresheafOfModules.BaseChange.map O M f = 𝟙 _ := by
  apply Cofork.IsColimit.hom_ext
    (CokernelCofork.mapIsColimit _ P (PresheafOfModules.BaseChange.evaluation O V))
  change (PresheafOfModules.BaseChange.evaluation O V).map π ≫ (presentedBaseChangeInv O ρ π h P f ≫
    PresheafOfModules.BaseChange.map O M f) = (PresheafOfModules.BaseChange.evaluation O V).map π ≫ 𝟙 _
  rw [← Category.assoc, presentedBaseChangeInv_fac, Category.assoc,
    presentationBaseChange_naturality]
  simp

/-- Tensor extension preserves the supplied relation cokernel, so the same
construction is also a left inverse. -/
@[reassoc (attr := simp)]
theorem presentedBaseChange_hom_inv_id :
    PresheafOfModules.BaseChange.map O M f ≫
      presentedBaseChangeInv O ρ π h P f = 𝟙 _ := by
  apply Cofork.IsColimit.hom_ext
    (CokernelCofork.mapIsColimit _ P (PresheafOfModules.BaseChange.functor O f))
  change (PresheafOfModules.BaseChange.functor O f).map π ≫
    (PresheafOfModules.BaseChange.map O M f ≫
      presentedBaseChangeInv O ρ π h P f) =
        (PresheafOfModules.BaseChange.functor O f).map π ≫ 𝟙 _
  rw [← Category.assoc, presentationBaseChange_naturality, Category.assoc,
    presentedBaseChangeInv_fac]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The relation-cokernel inverse computes on each of the supplied generators. -/
@[simp]
theorem presentedBaseChangeInv_generator (i : I) :
    presentedBaseChangeInv O ρ π h P f (π.app V (ModuleCat.freeMk i)) =
      (1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom] (π.app U (ModuleCat.freeMk i)) := by
  have hgen := CategoryTheory.congr_fun (presentedBaseChangeInv_fac O ρ π h P f)
    (ModuleCat.freeMk i)
  change presentedBaseChangeInv O ρ π h P f (π.app V (ModuleCat.freeMk i)) =
    (PresheafOfModules.BaseChange.functor O f).map π
      (freeConstBaseChangeInv O I f (ModuleCat.freeMk i)) at hgen
  rw [freeConstBaseChangeInv_basis] at hgen
  exact hgen.trans (ModuleCat.ExtendScalars.map_tmul (O.map f).hom (π.app U) 1
    (ModuleCat.freeMk i))

set_option backward.isDefEq.respectTransparency false in
/-- On a scalar multiple of a restricted section the descended inverse returns
its pure tensor. -/
@[simp]
theorem presentedBaseChangeInv_smul_restriction (r : O.obj V) (m : M.obj U) :
    presentedBaseChangeInv O ρ π h P f (r • (M.map f m : M.obj V)) =
      r ⊗ₜ[O.obj U,(O.map f).hom] m := by
  rw [_root_.map_smul]
  have hunit := CategoryTheory.congr_fun (presentedBaseChange_hom_inv_id O ρ π h P f)
    ((1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom] m)
  change presentedBaseChangeInv O ρ π h P f
    (PresheafOfModules.BaseChange.map O M f
      ((1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom] m)) =
        (1 : O.obj V) ⊗ₜ[O.obj U,(O.map f).hom] m at hunit
  rw [presentationBaseChange_one_tmul] at hunit
  rw [hunit, ModuleCat.ExtendScalars.smul_tmul, mul_one]

/-- Base change for a module presheaf with a supplied free relation cokernel,
with both maps specified and both inverse laws proved. -/
def presentedBaseChangeIso :
    (PresheafOfModules.BaseChange.functor O f).obj M ≅
      (PresheafOfModules.BaseChange.evaluation O V).obj M where
  hom := PresheafOfModules.BaseChange.map O M f
  inv := presentedBaseChangeInv O ρ π h P f
  hom_inv_id := presentedBaseChange_hom_inv_id O ρ π h P f
  inv_hom_id := presentedBaseChange_inv_hom_id O ρ π h P f

end PresentedPresheaf

end PresheafPresentationBaseChange

end PresheafOfModules.BaseChange
