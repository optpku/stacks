module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Monoidal.Limits.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Pushforward

/-!
# The comma diagram for module-presheaf pullback

At a target object, extend each source module along its neighbourhood coefficient map.
The resulting diagram and its cocone induced by a pushforward morphism use the actual
scalar-extension adjunction. Cofree presheaves prove that the original adjunction-unit
cocone is a colimit for every module when the target is locally small in the section
universe. This gives an explicit inverse to the unit-induced comparison and its
restriction and generator formulas. Coefficients and sections have the same universe
in this construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings

noncomputable section

universe u uC vC uD vD

namespace PresheafOfModules.Pullback.Pointwise

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable (F : C ⥤ D)
variable {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
variable (b : O ⟶ F.op ⋙ O') (U : Dᵒᵖ)

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The coefficient map at a neighbourhood `U ⟶ F(V)`. -/
def coefficient (i : (StructuredArrow U.unop F)ᵒᵖ) :
    O.obj (op i.unop.right) ⟶ O'.obj U :=
  b.app (op i.unop.right) ≫ O'.map i.unop.hom.op

/-- Coefficients agree when a neighbourhood is refined. -/
theorem coefficient_naturality
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) :
    O.map f.unop.right.op ≫ coefficient F b U j = coefficient F b U i := by
  dsimp only [coefficient]
  rw [← Category.assoc, b.naturality]
  dsimp only [Functor.comp_map, Functor.op_map]
  rw [Category.assoc, ← O'.map_comp]
  congr 1
  congr 1
  exact congrArg Quiver.Hom.op (StructuredArrow.w f.unop)

/-- At a neighbourhood, first extend scalars all the way to the ring over `U`. -/
def stage (M : PresheafOfModules.{u} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) : ModuleCat.{u} (O'.obj U) :=
  (ModuleCat.extendScalars (coefficient F b U i).hom).obj (M.obj (op i.unop.right))

/-- Restriction followed by the scalar-extension unit, before taking its transpose.
The restriction-of-scalars composition isomorphism records coefficient compatibility. -/
def stageMapUnit (M : PresheafOfModules.{u} (ringPresheaf O))
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) :
    M.obj (op i.unop.right) ⟶
      (ModuleCat.restrictScalars (coefficient F b U i).hom).obj (stage F b U M j) :=
  M.map f.unop.right.op ≫
    (ModuleCat.restrictScalars (O.map f.unop.right.op).hom).map
      ((ModuleCat.extendRestrictScalarsAdj (coefficient F b U j).hom).unit.app _) ≫
    (ModuleCat.restrictScalarsComp' (O.map f.unop.right.op).hom
      (coefficient F b U j).hom (coefficient F b U i).hom
      (congrArg CommRingCat.Hom.hom (coefficient_naturality F b U f)).symm).inv.app _

/-- The neighbourhood transition sends `s ⊗ m` to `s ⊗ res(m)`. -/
def stageMap (M : PresheafOfModules.{u} (ringPresheaf O))
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) :
    stage F b U M i ⟶ stage F b U M j :=
  ((ModuleCat.extendRestrictScalarsAdj (coefficient F b U i).hom).homEquiv _ _).symm
    (stageMapUnit F b U M f)

/-- Computation on the scalar-extension generators. -/
@[simp]
theorem stageMap_one_tmul (M : PresheafOfModules.{u} (ringPresheaf O))
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) (m : M.obj (op i.unop.right)) :
    stageMap F b U M f
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m) =
      (1 : O'.obj U) ⊗ₜ[O.obj (op j.unop.right), (coefficient F b U j).hom]
        (M.map f.unop.right.op m : M.obj (op j.unop.right)) := by
  exact congrArg (fun k ↦ k.hom m)
    (((ModuleCat.extendRestrictScalarsAdj (coefficient F b U i).hom).homEquiv _ _).apply_symm_apply
      (stageMapUnit F b U M f))

/-- Scalar extensions over all neighbourhoods, indexed in the refinement direction. -/
def diagram (M : PresheafOfModules.{u} (ringPresheaf O)) :
    (StructuredArrow U.unop F)ᵒᵖ ⥤ ModuleCat.{u} (O'.obj U) where
  obj := stage F b U M
  map := stageMap F b U M
  map_id i := by
    refine ModuleCat.ExtendScalars.hom_ext
      (f := (coefficient F b U i).hom) (M := M.obj (op i.unop.right)) (fun m ↦ ?_)
    change stageMap F b U M (𝟙 i)
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m) =
      (1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m
    rw [stageMap_one_tmul]
    congr 1
    change M.map (𝟙 _) m = m
    rw [M.map_id]
    rfl
  map_comp {i j k} f g := by
    refine ModuleCat.ExtendScalars.hom_ext
      (f := (coefficient F b U i).hom) (M := M.obj (op i.unop.right)) (fun m ↦ ?_)
    change stageMap F b U M (f ≫ g)
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m) =
      stageMap F b U M g (stageMap F b U M f
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m))
    rw [stageMap_one_tmul, stageMap_one_tmul, stageMap_one_tmul]
    exact congrArg (fun x : M.obj (op k.unop.right) ↦
      (1 : O'.obj U) ⊗ₜ[O.obj (op k.unop.right), (coefficient F b U k).hom] x)
      (M.map_comp_apply f.unop.right.op g.unop.right.op m)


/-- A pushforward morphism transports a source section to a target neighbourhood.
This map sends `m` to `res(g(m))`, with the composite coefficient action. -/
def sectionMap {M : PresheafOfModules.{u} (ringPresheaf O)}
    {P : PresheafOfModules.{u} (ringPresheaf O')}
    (g : M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj P)
    (i : (StructuredArrow U.unop F)ᵒᵖ) :
    M.obj (op i.unop.right) ⟶
      (ModuleCat.restrictScalars (coefficient F b U i).hom).obj (P.obj U) :=
  ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (coefficient F b U i).hom).obj (P.obj U))
    { toFun := fun m ↦ P.map i.unop.hom.op (g.app (op i.unop.right) m)
      map_add' := by
        intro x y
        change (P.map i.unop.hom.op).hom ((g.app (op i.unop.right)).hom (x + y)) = _
        rw [map_add, map_add]
      map_smul' := by
        intro r m
        change P.map i.unop.hom.op
            (g.app (op i.unop.right) (r • m)) = _
        rw [map_smul]
        exact P.map_smul i.unop.hom.op ((b.app (op i.unop.right)).hom r) _ }

/-- The induced map from an extended neighbourhood module is the actual
extension/restriction transpose, not a selected inverse. -/
def stageDesc {M : PresheafOfModules.{u} (ringPresheaf O)}
    {P : PresheafOfModules.{u} (ringPresheaf O')}
    (g : M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj P)
    (i : (StructuredArrow U.unop F)ᵒᵖ) : stage F b U M i ⟶ P.obj U :=
  ((ModuleCat.extendRestrictScalarsAdj (coefficient F b U i).hom).homEquiv _ _).symm
    (sectionMap F b U g i)

/-- The neighbourhood map evaluates a scalar-extension generator as prescribed
by the pushforward morphism and target restriction. -/
@[simp]
theorem stageDesc_one_tmul {M : PresheafOfModules.{u} (ringPresheaf O)}
    {P : PresheafOfModules.{u} (ringPresheaf O')}
    (g : M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj P)
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    stageDesc F b U g i
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m) =
      P.map i.unop.hom.op (g.app (op i.unop.right) m) :=
  congrArg (fun k ↦ k.hom m)
    (((ModuleCat.extendRestrictScalarsAdj (coefficient F b U i).hom).homEquiv _ _).apply_symm_apply
      (sectionMap F b U g i))

/-- Refining a neighbourhood does not change the induced map. -/
theorem stageDesc_naturality {M : PresheafOfModules.{u} (ringPresheaf O)}
    {P : PresheafOfModules.{u} (ringPresheaf O')}
    (g : M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj P)
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) :
    stageMap F b U M f ≫ stageDesc F b U g j = stageDesc F b U g i := by
  refine ModuleCat.ExtendScalars.hom_ext
    (f := (coefficient F b U i).hom) (M := M.obj (op i.unop.right)) (fun m ↦ ?_)
  change stageDesc F b U g j
      (stageMap F b U M f
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m)) = _
  rw [stageMap_one_tmul]
  erw [stageDesc_one_tmul, stageDesc_one_tmul]
  rw [PresheafOfModules.naturality_apply g f.unop.right.op m]
  change P.map j.unop.hom.op (P.map (F.map f.unop.right).op
      (g.app (op i.unop.right) m)) = _
  rw [← P.map_comp_apply]
  exact P.congr_map_apply (congrArg Quiver.Hom.op (StructuredArrow.w f.unop)) _

/-- The canonical cocone induced by any map into pushforward. -/
def coconeOfHom {M : PresheafOfModules.{u} (ringPresheaf O)}
    {P : PresheafOfModules.{u} (ringPresheaf O')}
    (g : M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj P) :
    Cocone (diagram F b U M) where
  pt := P.obj U
  ι :=
    { app := stageDesc F b U g
      naturality := fun {i j} f ↦ by
        change stageMap F b U M f ≫ stageDesc F b U g j =
          stageDesc F b U g i ≫ 𝟙 _
        simpa only [Category.comp_id] using stageDesc_naturality F b U g f }

/-- Postcomposition of the target presheaf commutes with the prescribed
neighbourhood map. -/
theorem stageDesc_comp {M : PresheafOfModules.{u} (ringPresheaf O)}
    {P Q : PresheafOfModules.{u} (ringPresheaf O')}
    (g : M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj P)
    (h : P ⟶ Q) (i : (StructuredArrow U.unop F)ᵒᵖ) :
    stageDesc F b U g i ≫ h.app U =
      stageDesc F b U (g ≫ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).map h) i := by
  refine ModuleCat.ExtendScalars.hom_ext
    (f := (coefficient F b U i).hom) (M := M.obj (op i.unop.right)) (fun m ↦ ?_)
  change h.app U (stageDesc F b U g i
      ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m)) = _
  erw [stageDesc_one_tmul, stageDesc_one_tmul]
  exact PresheafOfModules.naturality_apply h i.unop.hom.op (g.app (op i.unop.right) m)

section Colimit


/-- Descend a pushforward morphism along the neighbourhood colimit. -/
def descOfHom {M : PresheafOfModules.{u} (ringPresheaf O)}
    {P : PresheafOfModules.{u} (ringPresheaf O')}
    (g : M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj P)
    [HasColimit (diagram F b U M)] :
    colimit (diagram F b U M) ⟶ P.obj U :=
  colimit.desc _ (coconeOfHom F b U g)

/-- The descended map has the specified formula on every neighbourhood. -/
@[reassoc (attr := simp)]
theorem ι_descOfHom {M : PresheafOfModules.{u} (ringPresheaf O)}
    {P : PresheafOfModules.{u} (ringPresheaf O')}
    (g : M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj P)
    (i : (StructuredArrow U.unop F)ᵒᵖ) [HasColimit (diagram F b U M)] :
    colimit.ι (diagram F b U M) i ≫ descOfHom F b U g = stageDesc F b U g i :=
  colimit.ι_desc _ i

/-- Descent is natural in the target module presheaf. -/
theorem descOfHom_comp {M : PresheafOfModules.{u} (ringPresheaf O)}
    {P Q : PresheafOfModules.{u} (ringPresheaf O')}
    (g : M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj P)
    (h : P ⟶ Q) [HasColimit (diagram F b U M)] :
    descOfHom F b U g ≫ h.app U =
      descOfHom F b U (g ≫ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).map h) := by
  apply colimit.hom_ext
  intro i
  rw [← Category.assoc, ι_descOfHom, ι_descOfHom]
  exact stageDesc_comp F b U g h i

variable [(pushforward.{u} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint]

/-- A section module of the public pullback, viewed over the specified commutative ring. -/
abbrev pullbackSection (M : PresheafOfModules.{u} (ringPresheaf O)) :
    ModuleCat.{u} (O'.obj U) :=
  ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U

/-- The canonical map from the comma-colimit model to the existing pullback.
Its defining cocone is obtained from the actual adjunction unit. In particular,
no assertion of invertibility is used to construct this map. -/
def comparison (M : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U M)] :
    colimit (diagram F b U M) ⟶ pullbackSection F b U M :=
  descOfHom F b U (M := M) ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M)

/-- Composing the comparison with a pullback morphism is precisely descent
of its adjunction transpose. This fixes the comparison relative to the
public pullback owner, rather than an arbitrary isomorphism. -/
theorem comparison_fac {M : PresheafOfModules.{u} (ringPresheaf O)}
    {P : PresheafOfModules.{u} (ringPresheaf O')}
    (f : (pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M ⟶ P)
    [HasColimit (diagram F b U M)] :
    comparison F b U M ≫ f.app U =
      descOfHom F b U (M := M)
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).homEquiv _ _ f) := by
  rw [Adjunction.homEquiv_unit]
  exact descOfHom_comp F b U (M := M) _ f

/-- The comparison is anchored to the original pullback adjunction unit. -/
@[simp]
theorem ι_comparison_one_tmul (M : PresheafOfModules.{u} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right))
    [HasColimit (diagram F b U M)] :
    comparison F b U M
        (colimit.ι (diagram F b U M) i
          ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m)) =
      ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map i.unop.hom.op
        (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app
          (op i.unop.right) m) := by
  change (colimit.ι (diagram F b U M) i ≫ comparison F b U M)
    ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m) = _
  rw [comparison, ι_descOfHom]
  exact stageDesc_one_tmul F b U _ i m

end Colimit

section Generators

variable [(pushforward.{u} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint]

/-- The sections of the original pullback obtained by restricting adjunction-unit
sections to a target neighbourhood. This is a subset of the original section
type, even when the neighbourhood category is in a larger universe. -/
def unitGenerators (M : PresheafOfModules.{u} (ringPresheaf O)) :
    Set (((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U) :=
  {x | ∃ (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)),
    sectionMap F b U
      ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i m = x}

/-- The spans of the restricted unit sections form a subpresheaf of the actual
pullback; this construction requires no additional colimit or universe bound. -/
def unitGeneratedSubmodule (M : PresheafOfModules.{u} (ringPresheaf O)) :
    ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).Submodule where
  obj V := _root_.Submodule.span (O'.obj V) (unitGenerators F b V M)
  map {V W} f := by
    intro x hx
    change ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f x ∈
      _root_.Submodule.span (O'.obj W) (unitGenerators F b W M)
    induction hx using _root_.Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, m, rfl⟩ := hx
      apply _root_.Submodule.subset_span
      refine ⟨op (StructuredArrow.mk (f.unop ≫ i.unop.hom)), m, ?_⟩
      exact ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map_comp_apply
        i.unop.hom.op f _
    | zero =>
      rw [map_zero]
      exact _root_.Submodule.zero_mem _
    | add x y hx hy h₁ h₂ =>
      rw [map_add]
      exact _root_.Submodule.add_mem _ h₁ h₂
    | smul r x hx h =>
      rw [PresheafOfModules.map_smul]
      exact _root_.Submodule.smul_mem _ _ h

/-- The adjunction unit factors through its explicitly generated subpresheaf. -/
def unitToGenerated (M : PresheafOfModules.{u} (ringPresheaf O)) :
    M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj
      (unitGeneratedSubmodule F b M).toPresheafOfModules where
  app X := ModuleCat.ofHom (X := M.obj X)
    (Y := ((pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj
      (unitGeneratedSubmodule F b M).toPresheafOfModules).obj X)
    { toFun := fun m ↦
        ⟨((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app X m, by
          apply _root_.Submodule.subset_span
          refine ⟨op (StructuredArrow.mk (𝟙 (F.obj X.unop))), m, ?_⟩
          change ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map (𝟙 _) _ = _
          rw [PresheafOfModules.map_id]
          rfl⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app X).hom.map_add x y
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app X).hom.map_smul r x }
  naturality := by
    intro X Y f
    ext m
    apply Subtype.ext
    exact PresheafOfModules.naturality_apply
      ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) f m

/-- The factorization retains the original unit as a morphism, not merely
on a generating family. -/
theorem unitToGenerated_ι (M : PresheafOfModules.{u} (ringPresheaf O)) :
    unitToGenerated F b M ≫
        (pushforward (PresheafOfModules.Pushforward.ringMap F b)).map
          (unitGeneratedSubmodule F b M).ι =
      (pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M := by
  ext X m
  rfl

/-- Adjunction supplies a specified retraction onto the generated subpresheaf. -/
def toGenerated (M : PresheafOfModules.{u} (ringPresheaf O)) :
    (pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M ⟶
      (unitGeneratedSubmodule F b M).toPresheafOfModules :=
  ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).homEquiv _ _).symm
    (unitToGenerated F b M)

/-- The retraction followed by inclusion is the identity by the unit formula. -/
theorem toGenerated_ι (M : PresheafOfModules.{u} (ringPresheaf O)) :
    toGenerated F b M ≫ (unitGeneratedSubmodule F b M).ι = 𝟙 _ := by
  apply ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  rw [toGenerated, Equiv.apply_symm_apply]
  change unitToGenerated F b M ≫
    (pushforward (PresheafOfModules.Pushforward.ringMap F b)).map
      (unitGeneratedSubmodule F b M).ι = _
  rw [unitToGenerated_ι, Adjunction.homEquiv_unit]
  simp

/-- Every section of the original pullback is generated by restricted unit
sections, without imposing a bound on the indexing universes. -/
theorem unitGenerators_span (M : PresheafOfModules.{u} (ringPresheaf O)) :
    _root_.Submodule.span (O'.obj U) (unitGenerators F b U M) = ⊤ := by
  apply top_unique
  intro x hx
  have h := congrArg (fun k ↦ k.app U x) (toGenerated_ι F b M)
  change ((toGenerated F b M).app U x).val = x at h
  rw [← h]
  exact ((toGenerated F b M).app U x).property

/-- Refining a neighbourhood does not change the restricted section of the
actual adjunction unit. This equality imposes no local-smallness bound. -/
theorem sectionMap_unit_refinement (M : PresheafOfModules.{u} (ringPresheaf O))
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (a : i ⟶ j)
    (m : M.obj (op i.unop.right)) :
    sectionMap F b U
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M)
        j (M.map a.unop.right.op m) =
      sectionMap F b U
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i m := by
  change ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map j.unop.hom.op
      (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app
        (op j.unop.right) (M.map a.unop.right.op m)) =
    ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map i.unop.hom.op
      (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app
        (op i.unop.right) m)
  erw [PresheafOfModules.naturality_apply
    ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M)
    a.unop.right.op m]
  change ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map j.unop.hom.op
      (((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map
        (F.map a.unop.right).op _) = _
  rw [← PresheafOfModules.map_comp_apply]
  exact PresheafOfModules.congr_map_apply _
    (congrArg Quiver.Hom.op (StructuredArrow.w a.unop)) _

end Generators

section ComparisonRange

variable [(pushforward.{u} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint]

/-- The canonical comma-colimit comparison covers every section of the actual
pullback. This uses generation by restricted units and imposes no flatness
condition. It does not assert independence of neighbourhood representatives. -/
theorem comparison_surjective (M : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U M)] :
    Function.Surjective (comparison F b U M) := by
  change Function.Surjective (comparison F b U M).hom
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← unitGenerators_span F b U M]
  apply _root_.Submodule.span_le.mpr
  rintro x ⟨i, m, rfl⟩
  refine ⟨colimit.ι (diagram F b U M) i
    ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m), ?_⟩
  exact ι_comparison_one_tmul F b U M i m

/-- A map out of the actual pullback section module is determined by its
prescribed maps on the extended neighbourhoods. -/
theorem comparison_hom_ext (M : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U M)]
    {P : ModuleCat.{u} (O'.obj U)}
    {f g : ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U ⟶ P}
    (h : comparison F b U M ≫ f = comparison F b U M ≫ g) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := comparison_surjective F b U M x
  exact congrArg (fun k ↦ k y) h

end ComparisonRange

end PresheafOfModules.Pullback.Pointwise

namespace PresheafOfModules.Pullback.Pointwise

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {D : Type uD} [Category.{vD} D] [LocallySmall.{u} D]
variable {O' : Dᵒᵖ ⥤ CommRingCat.{u}} (U : Dᵒᵖ)

def cofreeIndexMap {X Y : Dᵒᵖ} (f : X ⟶ Y)
    (a : Shrink.{u} (U.unop ⟶ Y.unop)) : Shrink.{u} (U.unop ⟶ X.unop) :=
  equivShrink _ ((equivShrink _).symm a ≫ f.unop)

@[simp]
theorem cofreeIndexMap_decode {X Y : Dᵒᵖ} (f : X ⟶ Y)
    (a : Shrink.{u} (U.unop ⟶ Y.unop)) :
    (equivShrink _).symm (cofreeIndexMap U f a) = (equivShrink _).symm a ≫ f.unop :=
  Equiv.symm_apply_apply _ _

@[simp]
theorem cofreeIndexMap_id (X : Dᵒᵖ) (a : Shrink.{u} (U.unop ⟶ X.unop)) :
    cofreeIndexMap U (𝟙 X) a = a := by
  apply (equivShrink _).symm.injective
  rw [cofreeIndexMap_decode]
  exact Category.comp_id _

@[simp]
theorem cofreeIndexMap_comp {X Y Z : Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Shrink.{u} (U.unop ⟶ Z.unop)) :
    cofreeIndexMap U (f ≫ g) a = cofreeIndexMap U f (cofreeIndexMap U g a) := by
  apply (equivShrink _).symm.injective
  rw [cofreeIndexMap_decode, cofreeIndexMap_decode, cofreeIndexMap_decode]
  exact (Category.assoc _ _ _).symm

/-- The cofree module presheaf uses a small copy of each arrow type. -/
def cofree (N : ModuleCat.{u} (O'.obj U)) : PresheafOfModules.{u} (ringPresheaf O') where
  obj X := ModuleCat.of (O'.obj X)
    (∀ a : Shrink.{u} (U.unop ⟶ X.unop),
      (ModuleCat.restrictScalars (O'.map ((equivShrink _).symm a).op).hom).obj N)
  map {X Y} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (O'.map f).hom).obj
      (ModuleCat.of (O'.obj Y) (∀ a : Shrink.{u} (U.unop ⟶ Y.unop),
        (ModuleCat.restrictScalars (O'.map ((equivShrink _).symm a).op).hom).obj N)))
    { toFun := fun x a ↦ x (cofreeIndexMap U f a)
      map_add' := by intros; rfl
      map_smul' := by
        intro r x
        funext a
        change (O'.map ((equivShrink _).symm (cofreeIndexMap U f a)).op).hom r •
            x (cofreeIndexMap U f a) =
          (O'.map ((equivShrink _).symm a).op).hom ((O'.map f).hom r) •
            x (cofreeIndexMap U f a)
        rw [cofreeIndexMap_decode]
        simp only [op_comp, O'.map_comp, CommRingCat.hom_comp, RingHom.comp_apply,
          Quiver.Hom.op_unop] }
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext a
    change x (cofreeIndexMap U (𝟙 X) a) = x a
    rw [cofreeIndexMap_id]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext a
    change x (cofreeIndexMap U (f ≫ g) a) = x (cofreeIndexMap U f (cofreeIndexMap U g a))
    rw [cofreeIndexMap_comp]

theorem cofree_map_apply (N : ModuleCat.{u} (O'.obj U))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : (cofree U N).obj X)
    (a : Shrink.{u} (U.unop ⟶ Y.unop)) :
    (cofree U N).map f x a = x (cofreeIndexMap U f a) := rfl

theorem toCofree_app {N : ModuleCat.{u} (O'.obj U)}
    {P : PresheafOfModules.{u} (ringPresheaf O')} (f : P ⟶ cofree U N)
    {X : Dᵒᵖ} (x : P.obj X) (a : U.unop ⟶ X.unop) :
    f.app U (P.map a.op x) (equivShrink _ (𝟙 U.unop)) = f.app X x (equivShrink _ a) := by
  have h := congrArg (fun z ↦ z (equivShrink _ (𝟙 U.unop)))
    (PresheafOfModules.naturality_apply f a.op x)
  change f.app U (P.map a.op x) (equivShrink _ (𝟙 U.unop)) =
    f.app X x (cofreeIndexMap U a.op (equivShrink _ (𝟙 U.unop))) at h
  apply h.trans
  apply congrArg (fun t ↦ (f.app X x t : N))
  apply (equivShrink _).symm.injective
  rw [cofreeIndexMap_decode, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Category.id_comp a

theorem cofree_smul_apply (N : ModuleCat.{u} (O'.obj U))
    {X : Dᵒᵖ} (r : O'.obj X) (x : (cofree U N).obj X)
    (a : Shrink.{u} (U.unop ⟶ X.unop)) :
    (r • x) a = (O'.map ((equivShrink _).symm a).op).hom r • x a := rfl

/-- Evaluation at the identity of the original, unshrunk arrow type. -/
def cofreeCounit (N : ModuleCat.{u} (O'.obj U)) : (cofree U N).obj U ⟶ N :=
  ModuleCat.ofHom (X := (cofree U N).obj U) (Y := N)
    { toFun := fun x ↦ x (equivShrink _ (𝟙 U.unop))
      map_add' := by intros; rfl
      map_smul' := by
        intro r x
        erw [cofree_smul_apply]
        rw [Equiv.symm_apply_apply, op_id, O'.map_id]
        rfl }

variable {C : Type uC} [Category.{vC} C] (F : C ⥤ D)
  {O : Cᵒᵖ ⥤ CommRingCat.{u}} (b : O ⟶ F.op ⋙ O')

/-- The coordinates of a cocone unit are all the actual neighbourhood generators. -/
def coconeUnit {M : PresheafOfModules.{u} (ringPresheaf O)}
    (s : Cocone (diagram F b U M)) :
    M ⟶ (pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj (cofree U s.pt) where
  app X := ModuleCat.ofHom (X := M.obj X)
    (Y := ((pushforward (PresheafOfModules.Pushforward.ringMap F b)).obj (cofree U s.pt)).obj X)
    { toFun := fun m (a : Shrink.{u} (U.unop ⟶ F.obj X.unop)) ↦
        s.ι.app (op (StructuredArrow.mk (Y := X.unop) ((equivShrink _).symm a)))
          (((ModuleCat.extendRestrictScalarsAdj
            (coefficient F b U (op (StructuredArrow.mk (Y := X.unop) ((equivShrink _).symm a)))).hom).unit.app
              (M.obj X)) m)
      map_add' := by
        intro x y
        funext a
        let i : (StructuredArrow U.unop F)ᵒᵖ :=
          op (StructuredArrow.mk (Y := X.unop) ((equivShrink _).symm a))
        let e := (ModuleCat.extendRestrictScalarsAdj (coefficient F b U i).hom).unit.app (M.obj X)
        change s.ι.app i (e (x + y)) = s.ι.app i (e x) + s.ι.app i (e y)
        exact (congrArg (s.ι.app i) (e.hom.map_add x y)).trans
          ((s.ι.app i).hom.map_add (e x) (e y))
      map_smul' := by
        intro r m
        funext a
        let i : (StructuredArrow U.unop F)ᵒᵖ :=
          op (StructuredArrow.mk (Y := X.unop) ((equivShrink _).symm a))
        let e := (ModuleCat.extendRestrictScalarsAdj (coefficient F b U i).hom).unit.app (M.obj X)
        change s.ι.app i (e (r • m)) = (coefficient F b U i).hom r • s.ι.app i (e m)
        exact (congrArg (s.ι.app i) (e.hom.map_smul r m)).trans
          ((s.ι.app i).hom.map_smul ((coefficient F b U i).hom r) (e m)) }
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    funext a
    let a₀ : U.unop ⟶ F.obj Y.unop := (equivShrink _).symm a
    let i : (StructuredArrow U.unop F)ᵒᵖ := op (StructuredArrow.mk (Y := X.unop) (a₀ ≫ F.map f.unop))
    let j : (StructuredArrow U.unop F)ᵒᵖ := op (StructuredArrow.mk (Y := Y.unop) a₀)
    let q : i ⟶ j := (StructuredArrow.homMk f.unop).op
    have hs := congrArg (fun k ↦ k
      ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m)) (s.w q)
    change s.ι.app j
        (stageMap F b U M q
          ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m)) = _ at hs
    erw [stageMap_one_tmul] at hs
    change s.ι.app j
        (((ModuleCat.extendRestrictScalarsAdj (coefficient F b U j).hom).unit.app (M.obj Y)) (M.map f m)) =
      s.ι.app (op (StructuredArrow.mk (Y := X.unop)
          ((equivShrink _).symm (cofreeIndexMap U (F.map f.unop).op a))))
        (((ModuleCat.extendRestrictScalarsAdj
          (coefficient F b U (op (StructuredArrow.mk (Y := X.unop)
            ((equivShrink _).symm (cofreeIndexMap U (F.map f.unop).op a))))).hom).unit.app (M.obj X)) m)
    rw [cofreeIndexMap_decode]
    exact hs

@[simp]
theorem coconeUnit_app {M : PresheafOfModules.{u} (ringPresheaf O)}
    (s : Cocone (diagram F b U M)) (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) :
    (coconeUnit U F b s).app (op i.unop.right) m (equivShrink _ i.unop.hom) =
      s.ι.app i
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m) := by
  rcases i with ⟨⟨⟨⟨⟩⟩, V, a⟩⟩
  let e : (U.unop ⟶ F.obj V) → s.pt := fun z ↦
    s.ι.app (op (StructuredArrow.mk (Y := V) z))
      (((ModuleCat.extendRestrictScalarsAdj
        (coefficient F b U (op (StructuredArrow.mk (Y := V) z))).hom).unit.app (M.obj (op V))) m)
  change e ((equivShrink _).symm (equivShrink _ a)) = e a
  exact congrArg e (Equiv.symm_apply_apply _ a)

variable [(pushforward.{u} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint]

/-- Descend a cocone using the original adjunction and the cofree evaluation map. -/
def coconeDesc {M : PresheafOfModules.{u} (ringPresheaf O)}
    (s : Cocone (diagram F b U M)) :
    ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U ⟶ s.pt :=
  (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).homEquiv _ _).symm
    (coconeUnit U F b s)).app U ≫ cofreeCounit U s.pt


/-- The descent sends each unit generator to the prescribed leg of the cocone. -/
theorem coconeDesc_unitGenerator {M : PresheafOfModules.{u} (ringPresheaf O)}
    (s : Cocone (diagram F b U M)) (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) :
    coconeDesc U F b s
      (sectionMap F b U
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i m) =
      s.ι.app i
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m) := by
  change (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).homEquiv _ _).symm
    (coconeUnit U F b s)).app U
      (((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map i.unop.hom.op
        (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app
          (op i.unop.right) m)) (equivShrink _ (𝟙 U.unop)) = _
  rw [toCofree_app]
  have h := ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).homEquiv _ _).apply_symm_apply
    (coconeUnit U F b s)
  rw [Adjunction.homEquiv_unit] at h
  have hh := congrArg (fun k ↦ ((k.app (op i.unop.right)).hom m (equivShrink _ i.unop.hom) : s.pt)) h
  change (((pushforward (PresheafOfModules.Pushforward.ringMap F b)).map
      (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).homEquiv _ _).symm
        (coconeUnit U F b s))).app (op i.unop.right)).hom
      (((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M).app
        (op i.unop.right) m) (equivShrink _ i.unop.hom) = _ at hh
  erw [pushforward_map_app_apply, coconeUnit_app] at hh
  exact hh

/-- Descent agrees with the cocone on each entire scalar-extension stage. -/
theorem coconeDesc_fac {M : PresheafOfModules.{u} (ringPresheaf O)}
    (s : Cocone (diagram F b U M)) (i : (StructuredArrow U.unop F)ᵒᵖ) :
    stageDesc F b U
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i ≫
      coconeDesc U F b s = s.ι.app i := by
  refine ModuleCat.ExtendScalars.hom_ext
    (f := (coefficient F b U i).hom) (M := M.obj (op i.unop.right)) (fun m ↦ ?_)
  change coconeDesc U F b s
    (stageDesc F b U
      ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i
      ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m)) = _
  rw [stageDesc_one_tmul]
  exact coconeDesc_unitGenerator U F b s i m

omit [LocallySmall.{u} D] in
/-- Unit generators determine any linear map from the actual pullback section module. -/
theorem unitGenerators_hom_ext (M : PresheafOfModules.{u} (ringPresheaf O))
    {N : ModuleCat.{u} (O'.obj U)}
    {f g : ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).obj U ⟶ N}
    (h : ∀ (i : (StructuredArrow U.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)),
      f (sectionMap F b U
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i m) =
      g (sectionMap F b U
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i m)) :
    f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x ∈ _root_.Submodule.span (O'.obj U) (unitGenerators F b U M) := by
    rw [unitGenerators_span]
    trivial
  induction hx using _root_.Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, m, rfl⟩ := hx
    exact h i m
  | zero => simp only [map_zero]
  | add x y hx hy h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul r x hx h₁ => simp only [map_smul, h₁]

/-- The unit cocone is an actual colimit for every module, with no source-size bound. -/
def pullbackCoconeIsColimit (M : PresheafOfModules.{u} (ringPresheaf O)) :
    IsColimit (coconeOfHom F b U
      ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M)) where
  desc := coconeDesc U F b
  fac := coconeDesc_fac U F b
  uniq s f hf := by
    apply unitGenerators_hom_ext U F b M
    intro i m
    have h := congrArg (fun k ↦ k
      ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m)) (hf i)
    change f (stageDesc F b U
      ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i
      ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m)) = _ at h
    rw [stageDesc_one_tmul] at h
    exact h.trans (coconeDesc_unitGenerator U F b s i m).symm


end PresheafOfModules.Pullback.Pointwise

namespace PresheafOfModules.Pullback.Pointwise

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D] [LocallySmall.{u} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
  (b : O ⟶ F.op ⋙ O') (U : Dᵒᵖ)
  [(pushforward.{u} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint]

/-- Only the concrete neighbourhood diagram needs a colimit.  The original
pullback unit and the explicit cocone descent supply its universal property. -/
theorem hasPointwiseColimit (M : PresheafOfModules.{u} (ringPresheaf O)) :
    HasColimit (diagram F b U M) :=
  ⟨⟨_, pullbackCoconeIsColimit U F b M⟩⟩

/-- The actual inverse of the unit-induced comparison, constructed by cocone descent. -/
def comparisonInv (M : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U M)] :
    pullbackSection F b U M ⟶ colimit (diagram F b U M) :=
  coconeDesc U F b (colimit.cocone (diagram F b U M))

/-- The inverse carries restricted unit sections to their actual neighbourhood generators. -/
@[simp]
theorem comparisonInv_unitGenerator (M : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U M)] (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) :
    comparisonInv F b U M
      (sectionMap F b U
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i m) =
      colimit.ι (diagram F b U M) i
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m) :=
  coconeDesc_unitGenerator U F b (colimit.cocone (diagram F b U M)) i m

/-- The unit-induced comparison is an isomorphism for every module presheaf.
Both maps are fixed: the forward map is `comparison` and the inverse is `coconeDesc`. -/
def comparisonIso (M : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U M)] :
    colimit (diagram F b U M) ≅ pullbackSection F b U M where
  hom := comparison F b U M
  inv := comparisonInv F b U M
  hom_inv_id := by
    apply colimit.hom_ext
    intro i
    rw [← Category.assoc, Category.comp_id]
    change (colimit.ι (diagram F b U M) i ≫ comparison F b U M) ≫
      coconeDesc U F b (colimit.cocone (diagram F b U M)) = _
    rw [comparison, ι_descOfHom]
    exact coconeDesc_fac U F b (colimit.cocone (diagram F b U M)) i
  inv_hom_id := by
    apply unitGenerators_hom_ext U F b M
    intro i m
    change comparison F b U M (comparisonInv F b U M
      (sectionMap F b U
        ((pullbackPushforwardAdjunction (PresheafOfModules.Pushforward.ringMap F b)).unit.app M) i m)) = _
    rw [comparisonInv_unitGenerator]
    exact ι_comparison_one_tmul F b U M i m

@[simp]
theorem comparisonIso_hom (M : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U M)] :
    (comparisonIso F b U M).hom = comparison F b U M := rfl

@[simp]
theorem comparisonIso_inv (M : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U M)] :
    (comparisonIso F b U M).inv = comparisonInv F b U M := rfl

end PresheafOfModules.Pullback.Pointwise

namespace PresheafOfModules.Pullback.Pointwise

/-!  The cofree proof above is written with an explicit `LocallySmall` witness.
For the universe-resized API, `UnivLE` is the canonical source of the same
small-index model; this wrapper keeps that source visible in the declaration
instead of making callers synthesize a global `LocallySmall` assumption. -/

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
  (b : O ⟶ F.op ⋙ O') (U : Dᵒᵖ)
  [UnivLE.{vD, u}]
  [(pushforward.{u} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint]

def pullbackCoconeIsColimit_of_univLE
    (M : PresheafOfModules.{u} (ringPresheaf O)) :
    IsColimit (coconeOfHom F b U
      ((pullbackPushforwardAdjunction
        (PresheafOfModules.Pushforward.ringMap F b)).unit.app M)) := by
  exact pullbackCoconeIsColimit U F b M

theorem hasPointwiseColimit_of_univLE
    (M : PresheafOfModules.{u} (ringPresheaf O)) :
    HasColimit (diagram F b U M) :=
  ⟨⟨_, pullbackCoconeIsColimit_of_univLE F b U M⟩⟩

end PresheafOfModules.Pullback.Pointwise

namespace PresheafOfModules.Pullback.Pointwise

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
  (b : O ⟶ F.op ⋙ O')

/-- A target restriction precomposes the arrow specifying a neighbourhood. -/
def restrictionIndex {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    (StructuredArrow X.unop F)ᵒᵖ ⥤ (StructuredArrow Y.unop F)ᵒᵖ :=
  (StructuredArrow.map (T := F) f.unop).op

/-- The two coefficient maps for restriction have the prescribed composite. -/
theorem coefficient_restriction {X Y : Dᵒᵖ} (f : X ⟶ Y)
    (i : (StructuredArrow X.unop F)ᵒᵖ) :
    coefficient F b X i ≫ O'.map f = coefficient F b Y ((restrictionIndex F f).obj i) := by
  change (b.app (op i.unop.right) ≫ O'.map i.unop.hom.op) ≫ O'.map f =
    b.app (op i.unop.right) ≫ O'.map (f.unop ≫ i.unop.hom).op
  rw [op_comp, O'.map_comp, Quiver.Hom.op_unop, Category.assoc]

/-- The unit defining target restriction of a scalar-extension stage. -/
def stageRestrictionUnit (M : PresheafOfModules.{u} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (i : (StructuredArrow X.unop F)ᵒᵖ) :
    M.obj (op i.unop.right) ⟶
      (ModuleCat.restrictScalars (coefficient F b X i).hom).obj
        ((ModuleCat.restrictScalars (O'.map f).hom).obj
          (stage F b Y M ((restrictionIndex F f).obj i))) :=
  (ModuleCat.extendRestrictScalarsAdj
      (coefficient F b Y ((restrictionIndex F f).obj i)).hom).unit.app _ ≫
    (ModuleCat.restrictScalarsComp' (coefficient F b X i).hom
      (O'.map f).hom (coefficient F b Y ((restrictionIndex F f).obj i)).hom
      (congrArg CommRingCat.Hom.hom (coefficient_restriction F b f i)).symm).hom.app _

/-- Restriction of a stage is the scalar-extension transpose of its explicit unit. -/
def stageRestriction (M : PresheafOfModules.{u} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (i : (StructuredArrow X.unop F)ᵒᵖ) :
    stage F b X M i ⟶ (ModuleCat.restrictScalars (O'.map f).hom).obj
      (stage F b Y M ((restrictionIndex F f).obj i)) :=
  ((ModuleCat.extendRestrictScalarsAdj (coefficient F b X i).hom).homEquiv _ _).symm
    (stageRestrictionUnit F b M f i)

/-- Restriction leaves the numerator fixed and restricts the target coefficient. -/
@[simp]
theorem stageRestriction_one_tmul (M : PresheafOfModules.{u} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y) (i : (StructuredArrow X.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) :
    stageRestriction F b M f i
        ((1 : O'.obj X) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b X i).hom] m) =
      (1 : O'.obj Y) ⊗ₜ[O.obj (op i.unop.right),
        (coefficient F b Y ((restrictionIndex F f).obj i)).hom] m :=
  congrArg (fun k ↦ k.hom m)
    (((ModuleCat.extendRestrictScalarsAdj (coefficient F b X i).hom).homEquiv _ _).apply_symm_apply
      (stageRestrictionUnit F b M f i))

/-- Scalar-extension stage maps are determined by the images of the unit tensors. -/
theorem stage_hom_ext (U : Dᵒᵖ) (M : PresheafOfModules.{u} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) {N : ModuleCat.{u} (O'.obj U)}
    {f g : stage F b U M i ⟶ N}
    (h : ∀ m : M.obj (op i.unop.right),
      f ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m) =
      g ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m)) :
    f = g := by
  apply ((ModuleCat.extendRestrictScalarsAdj (coefficient F b U i).hom).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  exact LinearMap.ext h

end PresheafOfModules.Pullback.Pointwise

namespace PresheafOfModules.Pullback.Pointwise

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D] [LocallySmall.{u} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
  (b : O ⟶ F.op ⋙ O')
  [(pushforward.{u} (PresheafOfModules.Pushforward.ringMap F b)).IsRightAdjoint]

@[reassoc (attr := simp)]
theorem comparisonInv_comparison (U : Dᵒᵖ) (M : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U M)] :
    comparisonInv F b U M ≫ comparison F b U M = 𝟙 _ :=
  (comparisonIso F b U M).inv_hom_id

@[reassoc (attr := simp)]
theorem comparison_comparisonInv (U : Dᵒᵖ) (M : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U M)] :
    comparison F b U M ≫ comparisonInv F b U M = 𝟙 _ :=
  (comparisonIso F b U M).hom_inv_id

/-- Restriction transported through the fully proved, unit-anchored comparison.
Its formula on neighbourhood generators is `restriction_one_tmul`. -/
def restriction (M : PresheafOfModules.{u} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    [HasColimit (diagram F b X M)] [HasColimit (diagram F b Y M)] :
    colimit (diagram F b X M) ⟶
      (ModuleCat.restrictScalars (O'.map f).hom).obj (colimit (diagram F b Y M)) :=
  comparison F b X M ≫ ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f ≫
    (ModuleCat.restrictScalars (O'.map f).hom).map (comparisonInv F b Y M)

/-- The concrete restriction precomposes the neighbourhood arrow and keeps its numerator. -/
@[simp]
theorem restriction_one_tmul (M : PresheafOfModules.{u} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    [HasColimit (diagram F b X M)] [HasColimit (diagram F b Y M)]
    (i : (StructuredArrow X.unop F)ᵒᵖ) (m : M.obj (op i.unop.right)) :
    restriction F b M f (colimit.ι (diagram F b X M) i
        ((1 : O'.obj X) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b X i).hom] m)) =
      colimit.ι (diagram F b Y M) ((restrictionIndex F f).obj i)
        ((1 : O'.obj Y) ⊗ₜ[O.obj (op ((restrictionIndex F f).obj i).unop.right),
          (coefficient F b Y ((restrictionIndex F f).obj i)).hom] m) := by
  change comparisonInv F b Y M
    (((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f
      (comparison F b X M (colimit.ι (diagram F b X M) i
        ((1 : O'.obj X) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b X i).hom] m)))) = _
  erw [ι_comparison_one_tmul]
  rw [← PresheafOfModules.map_comp_apply]
  exact comparisonInv_unitGenerator F b Y M ((restrictionIndex F f).obj i) m

/-- The original comparison commutes with the concrete target restrictions. -/
theorem comparison_restriction (M : PresheafOfModules.{u} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    [HasColimit (diagram F b X M)] [HasColimit (diagram F b Y M)] :
    restriction F b M f ≫ (ModuleCat.restrictScalars (O'.map f).hom).map (comparison F b Y M) =
      comparison F b X M ≫ ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f := by
  simp only [restriction, Category.assoc, ← CategoryTheory.Functor.map_comp, comparisonInv_comparison]
  erw [(ModuleCat.restrictScalars (O'.map f).hom).map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The explicitly constructed inverse comparison commutes with the same restrictions. -/
theorem comparisonInv_restriction (M : PresheafOfModules.{u} (ringPresheaf O))
    {X Y : Dᵒᵖ} (f : X ⟶ Y)
    [HasColimit (diagram F b X M)] [HasColimit (diagram F b Y M)] :
    comparisonInv F b X M ≫ restriction F b M f =
      ((pullback (PresheafOfModules.Pushforward.ringMap F b)).obj M).map f ≫
        (ModuleCat.restrictScalars (O'.map f).hom).map (comparisonInv F b Y M) := by
  simp only [restriction, ← Category.assoc, comparisonInv_comparison, Category.id_comp]

end PresheafOfModules.Pullback.Pointwise

namespace PresheafOfModules.Pullback.Pointwise

open CategoryTheory.MonoidalCategory
open scoped ChangeOfRings

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
  (b : O ⟶ F.op ⋙ O') (U : Dᵒᵖ)

/-- Tensor comparison at a single neighbourhood, using the explicit algebraic
base-change equivalence. It requires neither flatness nor a size bound. -/
def stageTensorIso (M N : PresheafOfModules.{u} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ) :
    stage F b U (M ⊗ N) i ≅ stage F b U M i ⊗ stage F b U N i :=
  letI := (coefficient F b U i).hom.toAlgebra
  (TensorProduct.AlgebraTensorModule.distribBaseChange (O.obj (op i.unop.right)) (O'.obj U)
    (M.obj (op i.unop.right)) (N.obj (op i.unop.right))).toModuleIso

/-- The forward map splits a unit tensor into the two unit tensors. -/
@[simp]
theorem stageTensorIso_hom_one_tmul (M N : PresheafOfModules.{u} (ringPresheaf O))
    (i : (StructuredArrow U.unop F)ᵒᵖ)
    (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)) :
    (stageTensorIso F b U M N i).hom
      ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom]
        (m ⊗ₜ[O.obj (op i.unop.right)] n)) =
      ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] m) ⊗ₜ[O'.obj U]
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] n) := rfl

/-- Neighbourhood refinement commutes with the explicit tensor comparison. -/
@[reassoc]
theorem stageTensorIso_naturality (M N : PresheafOfModules.{u} (ringPresheaf O))
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) :
    stageMap F b U (M ⊗ N) f ≫ (stageTensorIso F b U M N j).hom =
      (stageTensorIso F b U M N i).hom ≫
        (stageMap F b U M f ⊗ₘ stageMap F b U N f) := by
  apply ((ModuleCat.extendRestrictScalarsAdj (coefficient F b U i).hom).homEquiv _ _).injective
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  change (stageTensorIso F b U M N j).hom
      (stageMap F b U (M ⊗ N) f
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] (m ⊗ₜ n))) =
    (stageMap F b U M f ⊗ₘ stageMap F b U N f)
      ((stageTensorIso F b U M N i).hom
        ((1 : O'.obj U) ⊗ₜ[O.obj (op i.unop.right), (coefficient F b U i).hom] (m ⊗ₜ n)))
  rw [stageMap_one_tmul]
  erw [PresheafOfModules.Monoidal.tensorObj_map_tmul]
  erw [stageTensorIso_hom_one_tmul, stageTensorIso_hom_one_tmul,
    ModuleCat.MonoidalCategory.tensorHom_tmul, stageMap_one_tmul, stageMap_one_tmul]

end PresheafOfModules.Pullback.Pointwise

namespace PresheafOfModules.Pullback.Pointwise

open CategoryTheory.MonoidalCategory

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (F : C ⥤ D) {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
  (b : O ⟶ F.op ⋙ O') (U : Dᵒᵖ)

variable (M N : PresheafOfModules.{u} (ringPresheaf O))
  [HasColimit (diagram F b U M)] [HasColimit (diagram F b U N)]

def stageColimitι (P : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U P)] (i : (StructuredArrow U.unop F)ᵒᵖ) :
    stage F b U P i ⟶ colimit (diagram F b U P) := by
  exact colimit.ι (diagram F b U P) i

@[reassoc]
theorem stageColimitι_w (P : PresheafOfModules.{u} (ringPresheaf O))
    [HasColimit (diagram F b U P)] {i j : (StructuredArrow U.unop F)ᵒᵖ}
    (f : i ⟶ j) :
    stageMap F b U P f ≫ stageColimitι F b U P j = stageColimitι F b U P i := by
  change stageMap F b U P f ≫ colimit.ι (diagram F b U P) j =
    colimit.ι (diagram F b U P) i
  exact colimit.w (diagram F b U P) f

/- The only non-definitional part of the tensor-after-unit cocone is its
   naturality square.  Keeping that square named makes the remaining
   filteredness argument a visible, independently dischargeable proposition. -/
theorem tensorAfterUnitCocone_naturality
    {i j : (StructuredArrow U.unop F)ᵒᵖ} (f : i ⟶ j) :
    (diagram F b U (M ⊗ N)).map f ≫
        (stageTensorIso F b U M N j).hom ≫
          (stageColimitι F b U M j ⊗ₘ stageColimitι F b U N j) =
      (stageTensorIso F b U M N i).hom ≫
        (stageColimitι F b U M i ⊗ₘ stageColimitι F b U N i) := by
  change stageMap F b U (M ⊗ N) f ≫
      (stageTensorIso F b U M N j).hom ≫
        (stageColimitι F b U M j ⊗ₘ stageColimitι F b U N j) = _
  rw [← Category.assoc, stageTensorIso_naturality]
  rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  rw [stageColimitι_w F b U M f, stageColimitι_w F b U N f]

def tensorAfterUnitCocone : Cocone (diagram F b U (M ⊗ N)) where
  pt := colimit (diagram F b U M) ⊗ colimit (diagram F b U N)
  ι.app i := by
    change (stage F b U (M ⊗ N) i) ⟶ _
    exact (stageTensorIso F b U M N i).hom ≫
      (stageColimitι F b U M i ⊗ₘ stageColimitι F b U N i)
  ι.naturality := by
    intro i j f
    exact tensorAfterUnitCocone_naturality F b U M N f

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorAfterUnitCocone_isColimit
    [RepresentablyFlat F] :
    ∀ (s : Cocone (diagram F b U (M ⊗ N))),
      ∃! f : (tensorAfterUnitCocone F b U M N).pt ⟶ s.pt,
        ∀ i, (tensorAfterUnitCocone F b U M N).ι.app i ≫ f = s.ι.app i := by
  letI : IsSifted (StructuredArrow U.unop F)ᵒᵖ := IsFiltered.isSifted (C := _)
  let e : diagram F b U (M ⊗ N) ≅ diagram F b U M ⊗ diagram F b U N :=
    NatIso.ofComponents (stageTensorIso F b U M N) (fun f ↦
      stageTensorIso_naturality F b U M N f)
  let c := (colimit.cocone (diagram F b U M)).tensor
    (colimit.cocone (diagram F b U N))
  have hc : IsColimit c := (colimit.isColimit (diagram F b U M)).tensor
    (colimit.isColimit (diagram F b U N))
  have ht : IsColimit (tensorAfterUnitCocone F b U M N) :=
    (IsColimit.precomposeHomEquiv e c).symm hc
  exact ht.existsUnique

end PresheafOfModules.Pullback.Pointwise
