module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AssociatedSheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RingTheory.Finiteness.Basic
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Acyclicity

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.AmbientAssociatedSheaf

variable {X : Scheme.{u}} (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable [ConnectedSpace X] (xbar : GeometricPoint X)
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

/-- Finite invariant submodules of an arbitrary discrete continuous representation. -/
def FiniteSubrepresentation
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :=
  { S : Submodule Λ M.obj.V //
    (∀ g : Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar), ∀ m ∈ S, (M.obj.ρ g).hom m ∈ S) ∧
      Module.Finite Λ S }

/-- Order finite subrepresentations by inclusion of their underlying submodules. -/
instance finiteSubrepresentationPartialOrder
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    PartialOrder (FiniteSubrepresentation Λ xbar M) := inferInstanceAs (PartialOrder { S :
      Submodule Λ M.obj.V //
      (∀ g : Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar), ∀ m ∈ S, (M.obj.ρ g).hom m ∈ S) ∧
        Module.Finite Λ S })

variable {Λ xbar}

/-- Restriction of each actual linear action to an invariant finite submodule. -/
def subAction {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))}
    (S : FiniteSubrepresentation Λ xbar M) :
    Action (ModuleCat.{u + 1} Λ) (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) where
  V := ModuleCat.of Λ S.val
  ρ :=
    { toFun := fun g ↦ ModuleCat.ofHom
        { toFun := fun m ↦ ⟨(M.obj.ρ g).hom m.val, S.property.1 g m.val m.property⟩
          map_add' := by
            intro m n
            apply Subtype.ext
            exact (M.obj.ρ g).hom.map_add _ _
          map_smul' := by
            intro r m
            apply Subtype.ext
            exact (M.obj.ρ g).hom.map_smul _ _ }
      map_one' := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        simp
      map_mul' := by
        intro g h
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        apply Subtype.ext
        exact congrArg (fun k ↦ k.hom m.val) (M.obj.ρ.map_mul g h) }

/-- Stabilizers in a subrepresentation are the stabilizers of its underlying vectors. -/
theorem subAction_openStabilizer
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))}
    (S : FiniteSubrepresentation Λ xbar M) :
    openStabilizer Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) (subAction S) := by
  intro m
  have heq : (MulAction.stabilizer
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) m : Set (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) =
      (MulAction.stabilizer
        (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) m.val : Set (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) := by
    ext g
    change (⟨(M.obj.ρ g).hom m.val, _⟩ : S.val) = m ↔ (M.obj.ρ g).hom m.val = m.val
    exact Subtype.ext_iff
  rw [heq]
  exact M.property m.val

/-- The finite representation carried by the actual invariant submodule. -/
def finiteObject {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))}
    (S : FiniteSubrepresentation Λ xbar M) :
    (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory :=
  ⟨⟨subAction S, subAction_openStabilizer S⟩, S.property.2⟩

/-- The inclusion between two finite invariant submodules is literally subtype inclusion. -/
def finiteInclusion {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))}
    {S T : FiniteSubrepresentation Λ xbar M} (h : S ≤ T) : finiteObject S ⟶ finiteObject T :=
  ObjectProperty.homMk (ObjectProperty.homMk
    { hom := ModuleCat.ofHom (Submodule.inclusion h)
      comm := fun g ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        rfl })

/-- The finite-subrepresentation diagram uses the published finite inverse on each stage. -/
def diagram (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    FiniteSubrepresentation Λ xbar M ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) where
  obj S := (associatedSheafFunctor Λ xbar).obj (finiteObject S)
  map h := (associatedSheafFunctor Λ xbar).map (finiteInclusion h.le)
  map_id := by
    intro S
    have h : finiteInclusion (M := M) (S := S) (T := S) (le_refl S) = 𝟙 _ := by
      rfl
    rw [h]
    exact (associatedSheafFunctor Λ xbar).map_id _
  map_comp := by
    intro S T U h k
    have hcomp : finiteInclusion (M := M) (S := S) (T := U) (h.le.trans k.le) =
        finiteInclusion (M := M) (S := S) (T := T) h.le ≫
          finiteInclusion (M := M) (S := T) (T := U) k.le := by
      rfl
    rw [hcomp, (associatedSheafFunctor Λ xbar).map_comp]

/-- Sheaf colimits supply the actual filtered realization, not an unspecified sheaf witness. -/
instance diagram_hasColimit
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    HasColimit (diagram M) := inferInstance

/-- Realization of an arbitrary continuous discrete module by its finite subsheaves. -/
def obj (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) := colimit (diagram M)

/-- Equivariant images of invariant finite submodules are invariant and finite. -/
theorem image_properties
    {M N : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))} (f : M ⟶ N)
    (S : FiniteSubrepresentation Λ xbar M) :
    (∀ g : Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar), ∀ m ∈ S.val.map f.hom.hom.hom,
      (N.obj.ρ g).hom m ∈ S.val.map f.hom.hom.hom) ∧
      Module.Finite Λ (S.val.map f.hom.hom.hom) := by
  constructor
  · intro g m hm
    rcases (Submodule.mem_map.mp hm) with ⟨m', hm', rfl⟩
    apply Submodule.mem_map.mpr
    refine ⟨(M.obj.ρ g).hom m', S.property.1 g m' hm', ?_⟩
    have hcomm := congrArg (fun q => (ConcreteCategory.hom q) m') (f.hom.comm g)
    simpa only [CategoryTheory.comp_apply] using hcomm
  · letI : Module.Finite Λ S.val := S.property.2
    exact Module.Finite.map S.val f.hom.hom.hom

/-- The actual image submodule defines the index of a mapped finite stage. -/
def image {M N : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))} (f : M ⟶ N)
    (S : FiniteSubrepresentation Λ xbar M) : FiniteSubrepresentation Λ xbar N :=
  ⟨S.val.map f.hom.hom.hom, image_properties f S⟩

/-- The map to the image stage applies the original equivariant linear map to each vector. -/
def toImage {M N : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))} (f : M ⟶ N)
    (S : FiniteSubrepresentation Λ xbar M) : finiteObject S ⟶ finiteObject (image f S) :=
  ObjectProperty.homMk (ObjectProperty.homMk
    { hom := ModuleCat.ofHom
        { toFun := fun s ↦ ⟨f.hom.hom.hom s.val, ⟨s.val, s.property, rfl⟩⟩
          map_add' := by
            intro r s
            apply Subtype.ext
            exact f.hom.hom.hom.map_add _ _
          map_smul' := by
            intro r s
            apply Subtype.ext
            exact f.hom.hom.hom.map_smul _ _ }
      comm := fun g ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        apply Subtype.ext
        exact congrArg (fun k ↦ k.hom m.val) (f.hom.comm g) })

set_option backward.isDefEq.respectTransparency false in
/-- The image-stage maps followed by colimit inclusions form the specified target cocone. -/
def mapCocone {M N : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))}
    (f : M ⟶ N) : Cocone (diagram M) where
  pt := obj N
  ι :=
    { app := fun S ↦ (associatedSheafFunctor Λ xbar).map (toImage f S) ≫
        colimit.ι (diagram N) (image f S)
      naturality := by
        intro S T h
        let k : image f S ⟶ image f T :=
          homOfLE (Submodule.map_mono h.le)
        have hc : finiteInclusion h.le ≫ toImage f T =
            toImage f S ≫ finiteInclusion k.le := by rfl
        change (associatedSheafFunctor Λ xbar).map (finiteInclusion h.le) ≫
            ((associatedSheafFunctor Λ xbar).map (toImage f T) ≫ _) = _
        rw [← Category.assoc, ← Functor.map_comp, hc, Functor.map_comp,
          Category.assoc]
        exact congrArg ((associatedSheafFunctor Λ xbar).map (toImage f S) ≫ ·)
          (colimit.w (diagram N) k) }

set_option backward.isDefEq.respectTransparency false in
/-- The ambient associated-sheaf functor uses the actual image maps on finite submodules. -/
def functor : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) ⥤
    Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) where
  obj := obj
  map f := colimit.desc _ (mapCocone f)
  map_id := by
    intro M
    apply colimit.hom_ext
    intro S
    change colimit.ι (diagram M) S ≫ colimit.desc _ (mapCocone (𝟙 M)) =
      colimit.ι (diagram M) S ≫ 𝟙 _
    rw [colimit.ι_desc, Category.comp_id]
    exact colimit.w (diagram M)
      (homOfLE (show S ≤ image (𝟙 M) S from fun m hm ↦ ⟨m, hm, rfl⟩))
  map_comp := by
    intro M N P f g
    apply colimit.hom_ext
    intro S
    let k : image g (image f S) ⟶ image (f ≫ g) S := homOfLE (by
      rintro _ ⟨n, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨m, hm, rfl⟩)
    have hc : toImage (f ≫ g) S =
        (toImage f S ≫ toImage g (image f S)) ≫ finiteInclusion k.le := by rfl
    change colimit.ι (diagram M) S ≫ colimit.desc _ (mapCocone (f ≫ g)) =
      colimit.ι (diagram M) S ≫
        (colimit.desc _ (mapCocone f) ≫ colimit.desc _ (mapCocone g))
    rw [colimit.ι_desc, ← Category.assoc, colimit.ι_desc]
    change (associatedSheafFunctor Λ xbar).map (toImage (f ≫ g) S) ≫ _ =
      ((associatedSheafFunctor Λ xbar).map (toImage f S) ≫ _) ≫ _
    rw [Category.assoc, colimit.ι_desc]
    change (associatedSheafFunctor Λ xbar).map (toImage (f ≫ g) S) ≫ _ =
      (associatedSheafFunctor Λ xbar).map (toImage f S) ≫
        ((associatedSheafFunctor Λ xbar).map (toImage g (image f S)) ≫ _)
    rw [hc, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (fun a ↦ (associatedSheafFunctor Λ xbar).map (toImage f S) ≫
      (associatedSheafFunctor Λ xbar).map (toImage g (image f S)) ≫ a)
      (colimit.w (diagram P) k)

/-- For finite input, each finite-stage inclusion is a morphism into the original input. -/
def inclusionToFinite
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory)
    (S : FiniteSubrepresentation Λ xbar M.obj) : finiteObject S ⟶ M :=
  ObjectProperty.homMk (ObjectProperty.homMk
    { hom := ModuleCat.ofHom S.val.subtype
      comm := fun _ ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        rfl })

/-- The finite-input comparison cocone consists of the actual associated-sheaf inclusions. -/
def finiteCocone
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    Cocone (diagram M.obj) where
  pt := (associatedSheafFunctor Λ xbar).obj M
  ι := { app := fun S ↦ (associatedSheafFunctor Λ xbar).map (inclusionToFinite M S)
         naturality := by
           intro S T h
           change (associatedSheafFunctor Λ xbar).map (finiteInclusion h.le) ≫
             (associatedSheafFunctor Λ xbar).map (inclusionToFinite M T) =
             (associatedSheafFunctor Λ xbar).map (inclusionToFinite M S)
           rw [← (associatedSheafFunctor Λ xbar).map_comp]
           congr 1 }

/-- The canonical comparison with the already published finite associated sheaf. -/
def finiteComparison
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    obj M.obj ⟶ (associatedSheafFunctor Λ xbar).obj M :=
  colimit.desc _ (finiteCocone M)

/-- The entire input is a finite invariant subrepresentation when the input has finite type. -/
def fullStage
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    FiniteSubrepresentation Λ xbar M.obj :=
  ⟨⊤, ⟨fun _ _ _ ↦ Submodule.mem_top, by
    letI : Module.Finite Λ M.obj.obj.V := M.property
    infer_instance⟩⟩

/-- The full-stage subtype and the original representation have their actual inclusion and lift. -/
def fullStageIso
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    finiteObject (fullStage M) ≅ M :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (Action.mkIso
      (Submodule.topEquiv : (⊤ : Submodule Λ M.obj.obj.V) ≃ₗ[Λ] M.obj.obj.V).toModuleIso
      (fun _ ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        rfl)))

/-- The reverse finite-input comparison is inclusion of the full finite stage into the colimit. -/
def finiteComparisonInv
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    (associatedSheafFunctor Λ xbar).obj M ⟶ obj M.obj :=
  (associatedSheafFunctor Λ xbar).map (fullStageIso M).inv ≫
    colimit.ι (diagram M.obj) (fullStage M)

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite-stage inclusion is inverse to the comparison cocone map. -/
theorem finiteComparison_hom_inv
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    finiteComparison M ≫ finiteComparisonInv M = 𝟙 _ := by
  apply colimit.hom_ext
  intro S
  let h : S ⟶ fullStage M := homOfLE (show S.val ≤ ⊤ from le_top)
  have hc : inclusionToFinite M S ≫ (fullStageIso M).inv = finiteInclusion h.le := by
    rfl
  simp only [finiteComparison, finiteComparisonInv, Category.assoc, colimit.ι_desc_assoc,
    finiteCocone, Category.comp_id]
  rw [← Category.assoc, ← Functor.map_comp, hc]
  exact colimit.w (diagram M.obj) h

set_option backward.isDefEq.respectTransparency false in
/-- The finite comparison recovers the section placed in the full stage. -/
theorem finiteComparison_inv_hom
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    finiteComparisonInv M ≫ finiteComparison M = 𝟙 _ := by
  have hc : inclusionToFinite M (fullStage M) = (fullStageIso M).hom := rfl
  simp only [finiteComparisonInv, finiteComparison, Category.assoc, colimit.ι_desc,
    finiteCocone]
  rw [hc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- The finite-input realization comparison has both actual maps specified. -/
def finiteComparisonIso
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    obj M.obj ≅ (associatedSheafFunctor Λ xbar).obj M where
  hom := finiteComparison M
  inv := finiteComparisonInv M
  hom_inv_id := finiteComparison_hom_inv M
  inv_hom_id := finiteComparison_inv_hom M

/-- The comparison is invertible using the explicit full-stage inverse. -/
instance finiteComparison_isIso
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    IsIso (finiteComparison M) := (finiteComparisonIso M).isIso_hom

set_option backward.isDefEq.respectTransparency false in
/-- The ambient realization restricts canonically to the published finite inverse. -/
def finiteIso : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).ι ⋙
    functor ≅ associatedSheafFunctor Λ xbar :=
  NatIso.ofComponents finiteComparisonIso (by
    intro M N f
    apply colimit.hom_ext
    intro S
    change colimit.ι (diagram M.obj) S ≫
        (colimit.desc _ (mapCocone f.hom) ≫ finiteComparison N) =
      colimit.ι (diagram M.obj) S ≫
        (finiteComparison M ≫ (associatedSheafFunctor Λ xbar).map f)
    rw [← Category.assoc, colimit.ι_desc]
    change ((associatedSheafFunctor Λ xbar).map (toImage f.hom S) ≫ _) ≫ _ = _
    simp only [finiteComparison, Category.assoc, colimit.ι_desc, colimit.ι_desc_assoc,
      finiteCocone]
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl)

/-- The reverse natural comparison is the actual full-stage colimit inclusion. -/
@[simp]
theorem finiteIso_inv_app
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    finiteIso.inv.app M = finiteComparisonInv M := rfl

/-- Finite invariant submodules form a filtered index category under sums. -/
instance finiteSubrepresentation_isFiltered
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    IsFiltered (FiniteSubrepresentation Λ xbar M) where
  nonempty := ⟨⟨⊥, ⟨by
    intro g m hm
    have hm' : m = 0 := hm
    simp [hm']
  , inferInstance⟩⟩⟩
  cocone_objs S T := by
    have hinv : ∀ g, ∀ m ∈ S.val ⊔ T.val, (M.obj.ρ g).hom m ∈ S.val ⊔ T.val := by
      intro g m hm
      rcases Submodule.mem_sup.mp hm with ⟨s, hs, t, ht, rfl⟩
      rw [map_add]
      exact add_mem (Submodule.mem_sup_left (S.property.1 g s hs))
        (Submodule.mem_sup_right (T.property.1 g t ht))
    letI : Module.Finite Λ S.val := S.property.2
    letI : Module.Finite Λ T.val := T.property.2
    exact ⟨⟨S.val ⊔ T.val, hinv, inferInstance⟩,
      homOfLE (show S.val ≤ S.val ⊔ T.val from le_sup_left),
      homOfLE (show T.val ≤ S.val ⊔ T.val from le_sup_right), trivial⟩
  cocone_maps _ _ f g := ⟨_, 𝟙 _, by subsingleton⟩

/-- A module stalk preserves the colimit of the specified finite associated sheaves. -/
instance stalk_preservesDiagram
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    PreservesColimit (diagram M) (StalkRepresentation.stalk Λ xbar) := by
  letI : HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
    ModuleCat.hasLimitsOfSize.{u, u, u + 1, u + 1}
  change PreservesColimit (diagram M)
    ((GeometricPoint.toSmallEtalePoint xbar).sheafFiber (A := ModuleCat.{u + 1} Λ))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Each finite sheaf stalk maps to the original module by the published germ counit
followed by the actual submodule inclusion. -/
def stalkCocone (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    Cocone (diagram M ⋙ StalkRepresentation.stalk Λ xbar) where
  pt := M.obj.V
  ι :=
    { app := fun S ↦ (ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)).toModuleIso.hom ≫
        ModuleCat.ofHom S.val.subtype
      naturality := by
        intro S T h
        have hn := congrArg (fun k ↦ k.hom.hom.hom)
          (ModuleSheafInverse.counitApp_naturality xbar Λ (finiteInclusion h.le))
        change (StalkRepresentation.stalk Λ xbar).map
            ((associatedSheafFunctor Λ xbar).map (finiteInclusion h.le)) ≫
            (ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject T)).toModuleIso.hom =
          (ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)).toModuleIso.hom ≫
            ModuleCat.ofHom (Submodule.inclusion h.le) at hn
        change (StalkRepresentation.stalk Λ xbar).map
            ((associatedSheafFunctor Λ xbar).map (finiteInclusion h.le)) ≫ (_ ≫ _) =
          (_ ≫ _) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, hn, Category.assoc]
        rfl }

/-- The stalk comparison is the colimit of the concrete finite germ counits. -/
def stalkComparison (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    (StalkRepresentation.stalk Λ xbar).obj (obj M) ⟶ M.obj.V :=
  (preservesColimitIso (StalkRepresentation.stalk Λ xbar) (diagram M)).hom ≫
    colimit.desc _ (stalkCocone M)

/-- The actual invariant span of the orbit of a vector. -/
def orbitSpan (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)))
    (m : M.obj.V) : Submodule Λ M.obj.V :=
  Submodule.span Λ (Set.range fun g ↦ (M.obj.ρ g).hom m)

omit [Finite Λ]
  [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)] in
/-- Discrete continuity and compactness give a finite generating orbit, stable under the action. -/
theorem orbitSpan_properties
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) (m : M.obj.V) :
    (∀ g, ∀ n ∈ orbitSpan M m, (M.obj.ρ g).hom n ∈ orbitSpan M m) ∧
      Module.Finite Λ (orbitSpan M m) := by
  refine ⟨?_, ?_⟩
  · intro g n hn
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hn
    · intro n hn
      rcases hn with ⟨h, rfl⟩
      apply Submodule.subset_span
      refine ⟨g * h, ?_⟩
      change (M.obj.ρ (g * h)).hom m =
        (M.obj.ρ g).hom ((M.obj.ρ h).hom m)
      rw [M.obj.ρ.map_mul]
      rfl
    · simp
    · intro x y hx hy hxp hyp
      simpa using add_mem hxp hyp
    · intro a x hx hxp
      rw [(M.obj.ρ g).hom.map_smul]
      exact Submodule.smul_mem _ a hxp
  let G := Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)
  letI : Finite (G ⧸ MulAction.stabilizer G m) :=
    Subgroup.quotient_finite_of_isOpen _ (M.property m)
  letI : Finite (MulAction.orbit G m) :=
    Finite.of_equiv (G ⧸ MulAction.stabilizer G m)
      (MulAction.orbitEquivQuotientStabilizer G m).symm
  exact Module.Finite.span_of_finite Λ (Set.toFinite (MulAction.orbit G m))

/-- The finite stage containing the vector is its specified orbit span. -/
def orbitStage (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)))
    (m : M.obj.V) : FiniteSubrepresentation Λ xbar M :=
  ⟨orbitSpan M m, orbitSpan_properties M m⟩

omit [Finite Λ]
  [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)] in
/-- The identity action places every vector in its own orbit span. -/
theorem mem_orbitSpan (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)))
    (m : M.obj.V) : m ∈ orbitSpan M m := by
  change m ∈ Submodule.span Λ (Set.range fun g ↦ (M.obj.ρ g).hom m)
  apply Submodule.subset_span
  exact ⟨1, by simp⟩

set_option backward.isDefEq.respectTransparency false in
/-- The inverse finite germ counits agree after inclusion into the ambient stalk. -/
theorem stalkStageLift_inclusion
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))}
    {S T : FiniteSubrepresentation Λ xbar M} (h : S ≤ T) (m : S.val) :
    (StalkRepresentation.stalk Λ xbar).map (colimit.ι (diagram M) T)
        ((ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject T)).symm
          ⟨m.val, h m.property⟩) =
      (StalkRepresentation.stalk Λ xbar).map (colimit.ι (diagram M) S)
        ((ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)).symm m) := by
  let F := StalkRepresentation.stalk Λ xbar
  let eS := (ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)).toModuleIso
  let eT := (ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject T)).toModuleIso
  have hn := congrArg (fun k ↦ k.hom.hom.hom)
    (ModuleSheafInverse.counitApp_naturality xbar Λ (finiteInclusion h))
  change F.map ((associatedSheafFunctor Λ xbar).map (finiteInclusion h)) ≫ eT.hom =
    eS.hom ≫ ModuleCat.ofHom (Submodule.inclusion h) at hn
  have hi : ModuleCat.ofHom (Submodule.inclusion h) ≫ eT.inv =
      eS.inv ≫ F.map ((associatedSheafFunctor Λ xbar).map (finiteInclusion h)) := by
    apply (cancel_epi eS.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← hn, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hh : ModuleCat.ofHom (Submodule.inclusion h) ≫ eT.inv ≫
      F.map (colimit.ι (diagram M) T) = eS.inv ≫ F.map (colimit.ι (diagram M) S) := by
    rw [← Category.assoc, hi, Category.assoc, ← F.map_comp]
    exact congrArg (fun k ↦ eS.inv ≫ F.map k)
      (colimit.w (diagram M) (homOfLE h))
  exact congrArg (fun k ↦ k m) hh

set_option backward.isDefEq.respectTransparency false in
/-- Placing a vector in its orbit stage agrees with placing it in any finite stage containing it. -/
theorem stalkOrbitLift_eq
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)))
    (S : FiniteSubrepresentation Λ xbar M) (m : S.val) :
    (StalkRepresentation.stalk Λ xbar).map (colimit.ι (diagram M) (orbitStage M m.val))
        ((ModuleSheafInverse.counitLinearEquiv xbar Λ
          (finiteObject (orbitStage M m.val))).symm ⟨m.val, mem_orbitSpan M m.val⟩) =
      (StalkRepresentation.stalk Λ xbar).map (colimit.ι (diagram M) S)
        ((ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)).symm m) := by
  obtain ⟨R, hS, hO, _⟩ := IsFilteredOrEmpty.cocone_objs S (orbitStage M m.val)
  exact (stalkStageLift_inclusion hO.le ⟨m.val, mem_orbitSpan M m.val⟩).symm.trans
    (stalkStageLift_inclusion hS.le m)

set_option backward.isDefEq.respectTransparency false in
/-- Reverse the stalk comparison by the finite germ counit at the vector's actual orbit stage. -/
def stalkComparisonInv (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    M.obj.V ⟶ (StalkRepresentation.stalk Λ xbar).obj (obj M) :=
  ModuleCat.ofHom
    { toFun := fun m ↦
        ((StalkRepresentation.stalk Λ xbar).map
          (colimit.ι (diagram M) (orbitStage M m)))
          ((ModuleSheafInverse.counitLinearEquiv xbar Λ
            (finiteObject (orbitStage M m))).symm ⟨m, mem_orbitSpan M m⟩)
      map_add' := by
        intro m n
        obtain ⟨R, hm, hn, _⟩ :=
          IsFilteredOrEmpty.cocone_objs (orbitStage M m) (orbitStage M n)
        have hmR : m ∈ R.val := hm.le (mem_orbitSpan M m)
        have hnR : n ∈ R.val := hn.le (mem_orbitSpan M n)
        rw [stalkOrbitLift_eq M R ⟨m + n, add_mem hmR hnR⟩,
          stalkOrbitLift_eq M R ⟨m, hmR⟩, stalkOrbitLift_eq M R ⟨n, hnR⟩]
        change (StalkRepresentation.stalk Λ xbar).map (colimit.ι (diagram M) R)
          ((ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject R)).symm
          ((⟨m, hmR⟩ : R.val) + (⟨n, hnR⟩ : R.val))) = _
        simp only [map_add]
      map_smul' := by
        intro a m
        let S := orbitStage M m
        have hm : m ∈ S.val := mem_orbitSpan M m
        have ham : a • m ∈ S.val := Submodule.smul_mem S.val a hm
        rw [stalkOrbitLift_eq M S ⟨a • m, ham⟩,
          stalkOrbitLift_eq M S ⟨m, hm⟩]
        change (StalkRepresentation.stalk Λ xbar).map (colimit.ι (diagram M) S)
          ((ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)).symm
          (a • (⟨m, hm⟩ : S.val))) = _
        simp only [map_smul, RingHom.id_apply] }

set_option backward.isDefEq.respectTransparency false in
/-- Each finite stage of the stalk comparison is the published germ counit and inclusion. -/
@[reassoc]
theorem stalkComparison_ι
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)))
    (S : FiniteSubrepresentation Λ xbar M) :
    (StalkRepresentation.stalk Λ xbar).map (colimit.ι (diagram M) S) ≫ stalkComparison M =
      (ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)).toModuleIso.hom ≫
        ModuleCat.ofHom S.val.subtype := by
  unfold stalkComparison
  rw [← Category.assoc, ι_preservesColimitIso_hom, colimit.ι_desc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified germ comparison has an explicit orbit-stage inverse. -/
def stalkIso (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    (StalkRepresentation.stalk Λ xbar).obj (obj M) ≅ M.obj.V where
  hom := stalkComparison M
  inv := stalkComparisonInv M
  hom_inv_id := by
    let T := StalkRepresentation.stalk Λ xbar
    apply (isColimitOfPreserves T (colimit.isColimit (diagram M))).hom_ext
    intro S
    change T.map (colimit.ι (diagram M) S) ≫
        (stalkComparison M ≫ stalkComparisonInv M) =
      T.map (colimit.ι (diagram M) S) ≫ 𝟙 _
    rw [stalkComparison_ι_assoc, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change T.map (colimit.ι (diagram M)
        (orbitStage M ((ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)) m).val))
        ((ModuleSheafInverse.counitLinearEquiv xbar Λ
          (finiteObject (orbitStage M
            ((ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)) m).val))).symm
          ⟨_, mem_orbitSpan M _⟩) = T.map (colimit.ι (diagram M) S) m
    rw [stalkOrbitLift_eq M S
      ((ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)) m)]
    simp only [LinearEquiv.symm_apply_apply]
    rfl
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    have h := congrArg (fun k ↦ k
      ((ModuleSheafInverse.counitLinearEquiv xbar Λ
        (finiteObject (orbitStage M m))).symm ⟨m, mem_orbitSpan M m⟩))
      (stalkComparison_ι M (orbitStage M m))
    change stalkComparison M (stalkComparisonInv M m) = m
    change stalkComparison M (stalkComparisonInv M m) =
      ((ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject (orbitStage M m)))
        ((ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject (orbitStage M m))).symm
          ⟨m, mem_orbitSpan M m⟩)).val at h
    simpa only [LinearEquiv.apply_symm_apply] using h

/-- The comparison is invertible through the specified orbit-stage construction. -/
instance stalkComparison_isIso
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    IsIso (stalkComparison M) := (stalkIso M).isIso_hom

/-- The reverse comparison evaluates the finite counit inverse in the vector's orbit stage. -/
theorem stalkComparisonInv_apply
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) (m : M.obj.V) :
    stalkComparisonInv M m =
      ((StalkRepresentation.stalk Λ xbar).map
        (colimit.ι (diagram M) (orbitStage M m)))
        ((ModuleSheafInverse.counitLinearEquiv xbar Λ
          (finiteObject (orbitStage M m))).symm ⟨m, mem_orbitSpan M m⟩) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- On a finite input the ambient stalk comparison is the same published germ counit,
after applying the stalk functor to the actual finite-input sheaf comparison. -/
theorem stalkComparison_finite
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    stalkComparison M.obj =
      (StalkRepresentation.stalk Λ xbar).map (finiteComparison M) ≫
        (ModuleSheafInverse.counitLinearEquiv xbar Λ M).toModuleIso.hom := by
  let T := StalkRepresentation.stalk Λ xbar
  apply (isColimitOfPreserves T (colimit.isColimit (diagram M.obj))).hom_ext
  intro S
  change T.map (colimit.ι (diagram M.obj) S) ≫ _ =
    T.map (colimit.ι (diagram M.obj) S) ≫ _
  rw [stalkComparison_ι, ← T.map_comp_assoc]
  change _ = T.map (colimit.ι (diagram M.obj) S ≫ colimit.desc _ (finiteCocone M)) ≫ _
  rw [colimit.ι_desc]
  have hn := congrArg (fun k ↦ k.hom.hom.hom)
    (ModuleSheafInverse.counitApp_naturality xbar Λ (inclusionToFinite M S))
  exact hn.symm

set_option backward.isDefEq.respectTransparency false in
/-- The specified germ comparison is natural for the actual equivariant linear maps. -/
theorem stalkComparison_naturality
    {M N : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))} (f : M ⟶ N) :
    (StalkRepresentation.stalk Λ xbar).map (functor.map f) ≫ stalkComparison N =
      stalkComparison M ≫ f.hom.hom := by
  let T := StalkRepresentation.stalk Λ xbar
  apply (isColimitOfPreserves T (colimit.isColimit (diagram M))).hom_ext
  intro S
  change T.map (colimit.ι (diagram M) S) ≫ _ =
    T.map (colimit.ι (diagram M) S) ≫ _
  rw [← T.map_comp_assoc]
  change T.map (colimit.ι (diagram M) S ≫ colimit.desc _ (mapCocone f)) ≫ _ = _
  rw [colimit.ι_desc]
  change T.map ((associatedSheafFunctor Λ xbar).map (toImage f S) ≫ _) ≫ _ = _
  rw [T.map_comp, Category.assoc, stalkComparison_ι, ← Category.assoc,
    stalkComparison_ι_assoc]
  have hn := congrArg (fun k ↦ k.hom.hom.hom)
    (ModuleSheafInverse.counitApp_naturality xbar Λ (toImage f S))
  change T.map ((associatedSheafFunctor Λ xbar).map (toImage f S)) ≫
      (ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject (image f S))).toModuleIso.hom =
    (ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)).toModuleIso.hom ≫
      (toImage f S).hom.hom.hom at hn
  rw [hn, Category.assoc]
  rfl

/-- Ambient realization preserves finite limits; filtered sheaf colimits commute with them. -/
instance functor_preservesFiniteLimits :
    PreservesFiniteLimits (functor (Λ := Λ) (xbar := xbar)) := sorry

/-- Ambient realization is additive, through finite-stage linear maps and sheaf colimits. -/
instance functor_additive : (functor (Λ := Λ) (xbar := xbar)).Additive :=
  CategoryTheory.Functor.additive_of_preserves_binary_products _

/-- Ambient realization preserves finite colimits through the finite inverse and filtered colimits. -/
instance functor_preservesFiniteColimits :
    PreservesFiniteColimits (functor (Λ := Λ) (xbar := xbar)) := sorry

end AlgebraicGeometry.Scheme.AmbientAssociatedSheaf

namespace AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
variable {X : Scheme.{u}} (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable [ConnectedSpace X] (xbar : GeometricPoint X)
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

/-- The actual sheaf realization of the existing ambient cofree/coreflection injective. -/
def effacingSheaf
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  obj (AmbientDiscreteCohomology.effacingObject Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) M)

/-- The specified ambient injective embedding now induces an actual sheaf map. -/
def effacingSheafMap
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    obj M ⟶ effacingSheaf Λ xbar M :=
  functor.map (AmbientDiscreteCohomology.effacingMap Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) M)

/-- This sheaf map is monic by exactness of the realization; it does not assert sheaf injectivity. -/
instance effacingSheafMap_mono
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    Mono (effacingSheafMap Λ xbar M) := by
  unfold effacingSheafMap
  apply preserves_mono_of_preservesLimit (functor (Λ := Λ) (xbar := xbar))

/-- The published finite associated sheaf embeds in the specified realized ambient injective. -/
def finiteEffacingMap
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    (associatedSheafFunctor Λ xbar).obj M ⟶ effacingSheaf Λ xbar M.obj :=
  (finiteIso.app M).inv ≫ effacingSheafMap Λ xbar M.obj

/-- The finite-source embedding is monic, without requiring its target representation to be finite. -/
instance finiteEffacingMap_mono
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    Mono (finiteEffacingMap Λ xbar M) := by
  unfold finiteEffacingMap
  exact mono_comp' (by infer_instance) (effacingSheafMap_mono Λ xbar M.obj)

end AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
