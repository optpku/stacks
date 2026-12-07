module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.Transitivity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.EtalePullback

/-!
# Étale restriction of cotangent complexes of algebraic spaces

For a commutative square of algebraic spaces with étale vertical maps, this module
owns the identifications `g⁻¹ 𝒪_V ≅ p⁻¹(f⁻¹ 𝒪_Y)` and
`pullbackCotangent p f ≅ cotangent g` in `D(𝒪_U)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Sheaf.InternalCommRing
open CategoryTheory.Sheaf.InternalRing
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Cotangent
open AlgebraicGeometry.AlgebraicSpace.Modules
open HomologicalComplex
open ComplexShape
open Opposite
open AlgebraicTopology
open SheafOfModules.RingedSite
open scoped Simplicial

-- The public coefficient comparison uses a private inverse-image implementation.
set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent

variable {S : Scheme.{u}}

/-- The lifted structure map is an isomorphism if and only if the unlifted inverse-image
structure map of `ringedToposHom h` is an isomorphism. -/
theorem structureMapLift_isIso_iff {X Y : AlgebraicSpace S} (h : X ⟶ Y) :
    IsIso (structureMapLift h) ↔ IsIso (ringedToposHom h).structureMap :=
  sorry

/-- Lifting the forward and inverse maps of a sheaf isomorphism preserves their
forward-inverse identity. -/
theorem liftSheafIso_hom_inv_id (X : AlgebraicSpace S)
    {R R' : Sheaf (smallEtaleTopology X) CommRingCat.{u}} (e : R ≅ R') :
    liftSheafMap X e.hom ≫ liftSheafMap X e.inv = 𝟙 (liftSheafObj X R) := by
  rw [← liftSheafMap_comp, e.hom_inv_id, liftSheafMap_id]

/-- Lifting the inverse and forward maps of a sheaf isomorphism preserves their
inverse-forward identity. -/
theorem liftSheafIso_inv_hom_id (X : AlgebraicSpace S)
    {R R' : Sheaf (smallEtaleTopology X) CommRingCat.{u}} (e : R ≅ R') :
    liftSheafMap X e.inv ≫ liftSheafMap X e.hom = 𝟙 (liftSheafObj X R') := by
  rw [← liftSheafMap_comp, e.inv_hom_id, liftSheafMap_id]

/-- Universe lift of an isomorphism of commutative-ring sheaves on the small étale site. -/
def liftSheafIso (X : AlgebraicSpace S)
    {R R' : Sheaf (smallEtaleTopology X) CommRingCat.{u}} (e : R ≅ R') :
    liftSheafObj X R ≅ liftSheafObj X R' where
  hom := liftSheafMap X e.hom
  inv := liftSheafMap X e.inv
  hom_inv_id := liftSheafIso_hom_inv_id X e
  inv_hom_id := liftSheafIso_inv_hom_id X e

/-- The underlying maps of `liftSheafIso` are `liftSheafMap` of the unlifted iso. -/
theorem liftSheafIso_hom (X : AlgebraicSpace S)
    {R R' : Sheaf (smallEtaleTopology X) CommRingCat.{u}} (e : R ≅ R') :
    (liftSheafIso X e).hom = liftSheafMap X e.hom :=
  rfl

/-- Inverse image of an isomorphism of commutative-ring sheaves. -/
private def commSheafInverseImageMapIso {X Y : AlgebraicSpace S} (h : X ⟶ Y)
    {R R' : Sheaf (smallEtaleTopology Y) CommRingCat.{u}} (e : R ≅ R') :
    commSheafInverseImageObj h R ≅ commSheafInverseImageObj h R' :=
  (CategoryTheory.Sheaf.InternalCommRing.toInternal.{u + 1, u, u} ⋙
    internalCommRingInverseImage h ⋙
    CategoryTheory.Sheaf.InternalCommRing.fromInternal.{u + 1, u, u}).mapIso e

/-- A section of `𝒪_U` is a section on the same scheme viewed over the target.
Apply the inverse-image adjunction unit there, then evaluate on the graph
`U ⟶ X ×_Y U`. This specifies the inverse without selecting a preimage. -/
def commInverseImageStructureSheafInvFun {X Y : AlgebraicSpace S}
    (h : X ⟶ Y) [Etale h] (U : (smallEtaleSite X)ᵒᵖ) :
    (commStructureSheaf X).obj.obj U → (commInverseImageStructureSheaf h).obj.obj U :=
  fun x ↦
    EtaleTopos.extensionEvaluation X
      ((morphismOfTopoi h).inverseImage.obj (EtaleRingedTopos.structureTypes Y))
      (Modules.restrictGraphOver h U.unop)
      ((((morphismOfTopoi h).adjunction.unit.app
        (EtaleRingedTopos.structureTypes Y)).hom.app
          (op ((Modules.restrictPostcompose h).obj U.unop))) x)

/-- The unit and graph evaluation preserve the section-ring operations. -/
theorem commInverseImageStructureSheafInvFun_ringLaws {X Y : AlgebraicSpace S}
    (h : X ⟶ Y) [Etale h] (U : (smallEtaleSite X)ᵒᵖ) :
    commInverseImageStructureSheafInvFun h U 1 = 1 ∧
    (∀ x y, commInverseImageStructureSheafInvFun h U (x * y) =
      commInverseImageStructureSheafInvFun h U x *
        commInverseImageStructureSheafInvFun h U y) ∧
    commInverseImageStructureSheafInvFun h U 0 = 0 ∧
    (∀ x y, commInverseImageStructureSheafInvFun h U (x + y) =
      commInverseImageStructureSheafInvFun h U x +
        commInverseImageStructureSheafInvFun h U y) :=
  sorry

/-- Graph evaluation commutes with restriction to another étale chart. -/
theorem commInverseImageStructureSheafInvFun_naturality {X Y : AlgebraicSpace S}
    (h : X ⟶ Y) [Etale h] {U V : (smallEtaleSite X)ᵒᵖ} (a : U ⟶ V)
    (x : (commStructureSheaf X).obj.obj U) :
    commInverseImageStructureSheafInvFun h V ((commStructureSheaf X).obj.map a x) =
      (commInverseImageStructureSheaf h).obj.map a
        (commInverseImageStructureSheafInvFun h U x) :=
  sorry

/-- The inverse structure map of an étale morphism, given by unit and graph evaluation. -/
def commInverseImageStructureSheafInv {X Y : AlgebraicSpace S}
    (h : X ⟶ Y) [Etale h] :
    commStructureSheaf X ⟶ commInverseImageStructureSheaf h :=
  ⟨{ app := fun U ↦ @CommRingCat.ofHom
        ((commStructureSheaf X).obj.obj U) ((commInverseImageStructureSheaf h).obj.obj U)
        (inferInstanceAs (CommRing ((commStructureSheaf X).obj.obj U)))
        (inferInstanceAs (CommRing ((commInverseImageStructureSheaf h).obj.obj U)))
        { toFun := commInverseImageStructureSheafInvFun h U
          map_one' := (commInverseImageStructureSheafInvFun_ringLaws h U).1
          map_mul' := (commInverseImageStructureSheafInvFun_ringLaws h U).2.1
          map_zero' := (commInverseImageStructureSheafInvFun_ringLaws h U).2.2.1
          map_add' := (commInverseImageStructureSheafInvFun_ringLaws h U).2.2.2 }
     naturality := by
       intro U V a
       apply CommRingCat.hom_ext
       apply RingHom.ext
       exact commInverseImageStructureSheafInvFun_naturality h a }⟩

/-- The graph evaluation and the geometric structure map are mutually inverse. -/
theorem commInverseImageStructureSheafInv_laws {X Y : AlgebraicSpace S}
    (h : X ⟶ Y) [Etale h] :
    commInverseImageStructureSheafMap h ≫ commInverseImageStructureSheafInv h = 𝟙 _ ∧
    commInverseImageStructureSheafInv h ≫ commInverseImageStructureSheafMap h = 𝟙 _ :=
  sorry

/-- For an étale morphism, `h^♯ : h⁻¹ 𝒪_Y ⟶ 𝒪_X` is an isomorphism of commutative-ring
sheaves, with the specified graph-evaluation inverse. -/
instance commInverseImageStructureSheafMap_isIso {X Y : AlgebraicSpace S}
    (h : X ⟶ Y) [Etale h] : IsIso (commInverseImageStructureSheafMap h) := by
  exact ⟨⟨commInverseImageStructureSheafInv h,
    (commInverseImageStructureSheafInv_laws h).1,
    (commInverseImageStructureSheafInv_laws h).2⟩⟩

/-- For an étale morphism, the inverse-image form `h⁻¹ 𝒪_Y` identifies with `𝒪_X`. -/
def commInverseImageStructureSheafIso_of_etale {X Y : AlgebraicSpace S}
    (h : X ⟶ Y) [Etale h] :
    commInverseImageStructureSheaf h ≅ commStructureSheaf X where
  hom := commInverseImageStructureSheafMap h
  inv := commInverseImageStructureSheafInv h
  hom_inv_id := (commInverseImageStructureSheafInv_laws h).1
  inv_hom_id := (commInverseImageStructureSheafInv_laws h).2

/-- The inverse comparison evaluates the specified unit on the graph of the chart. -/
@[simp] theorem commInverseImageStructureSheafIso_of_etale_inv_apply
    {X Y : AlgebraicSpace S} (h : X ⟶ Y) [Etale h]
    (U : (smallEtaleSite X)ᵒᵖ) (x : (commStructureSheaf X).obj.obj U) :
    (commInverseImageStructureSheafIso_of_etale h).inv.hom.app U x =
      commInverseImageStructureSheafInvFun h U x :=
  rfl

/-- Unlifted identification `g⁻¹ 𝒪_V ≅ p⁻¹(f⁻¹ 𝒪_Y)` of an étale commutative square. -/
irreducible_def inverseImageCommSqUnliftedIso {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) :
    commInverseImageStructureSheaf g ≅
      commSheafInverseImageObj p (commInverseImageStructureSheaf f) :=
  commSheafInverseImageMapIso g
      (commInverseImageStructureSheafIso_of_etale q).symm ≪≫
    AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension.commSheafInverseImageCompIso
      g q (commStructureSheaf Y) ≪≫
    eqToIso (congrArg
      (fun h : U ⟶ Y ↦ commSheafInverseImageObj h (commStructureSheaf Y)) sq.w) ≪≫
    (AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension.commSheafInverseImageCompIso
      p f (commStructureSheaf Y)).symm

/-- The identification `g_small⁻¹ 𝒪_V ≅ p_small⁻¹ f_small⁻¹ 𝒪_Y` induced by an étale
commutative square. -/
irreducible_def inverseImageCommSqIso {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) :
    inverseImageLift g ≅ pulledInverseImage p f :=
  liftSheafIso U (inverseImageCommSqUnliftedIso p q g f sq)

/-- `inverseImageCommSqIso` is the universe lift of `inverseImageCommSqUnliftedIso`. -/
theorem inverseImageCommSqIso_eq {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) :
    inverseImageCommSqIso p q g f sq =
      liftSheafIso U (inverseImageCommSqUnliftedIso p q g f sq) := by
  rw [inverseImageCommSqIso_def]

/-- After the inverse-image identification of an étale square, `g^♯` is the composite
`p⁻¹(f^♯) ≫ p^♯`. -/
theorem compositeStructureMap_eq {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) :
    (inverseImageCommSqIso p q g f sq).hom ≫ compositeStructureMap p f =
      structureMapLift g :=
  sorry

/-- Inverse form of `compositeStructureMap_eq`. -/
theorem compositeStructureMap_eq_inv {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) :
    (inverseImageCommSqIso p q g f sq).inv ≫ structureMapLift g =
      compositeStructureMap p f :=
  sorry

/-- The lifted coefficient isomorphism retains the specified graph-evaluation inverse. -/
def etaleStructureMapIso {W X : AlgebraicSpace S} (p : W ⟶ X) [Etale p] :
    inverseImageLift p ≅ commStructureSheafLift W :=
  liftSheafIso W (commInverseImageStructureSheafIso_of_etale p)

/-- The lifted structure map of an étale morphism of algebraic spaces is an isomorphism,
so `h_small⁻¹ 𝒪_Y = 𝒪_X` after universe lift. -/
instance structureMapLift_isIso {X Y : AlgebraicSpace S} (h : X ⟶ Y) [Etale h] :
    IsIso (structureMapLift h) :=
  (etaleStructureMapIso h).isIso_hom

/-- Reverse algebra arrow over the pulled base. -/
def compositeToPulled {W X B : AlgebraicSpace S}
    (p : W ⟶ X) (f : X ⟶ B) [Etale p] :
    Under.mk (compositeStructureMap p f) ⟶ Under.mk (pulledMap p f) :=
  Under.homMk (etaleStructureMapIso p).inv (by
    change (pulledMap p f ≫ (etaleStructureMapIso p).hom) ≫
      (etaleStructureMapIso p).inv = pulledMap p f
    simp)

/-- Extend first along an isomorphism's inverse and then forwards. The comparison
uses composition of the specified adjunctions and extension along the identity. -/
def etaleExtendRoundTrip {W X : AlgebraicSpace S} (p : W ⟶ X) [Etale p]
    (M : CommModules W) :
    M ⟶ (extendAlong (structureMapLift p)).obj
      ((extendAlong (etaleStructureMapIso p).inv).obj M) :=
  (SheafOfModules.RingedSite.extendIdIso (commStructureSheafLift W)).inv.app M ≫
    eqToHom (congrArg (fun α : commStructureSheafLift W ⟶ commStructureSheafLift W ↦
      (extendAlong α).obj M) (etaleStructureMapIso p).inv_hom_id.symm) ≫
    (extendAlongCompIso (etaleStructureMapIso p).inv
      (etaleStructureMapIso p).hom).hom.app M

/-- The negative-degree reverse comparison is the standard-resolution map of the
reverse algebra arrow, followed by forward scalar extension. -/
def etaleTransitivityInvNeg {W X B : AlgebraicSpace S}
    (p : W ⟶ X) (f : X ⟶ B) [Etale p] (n : ℕ) :
    (cotangentCochainObj (compositeStructureMap p f)).X (-n) ⟶
      (pullbackCotangentCochain p f).X (-n) :=
  (cotangentXIso (compositeStructureMap p f) n).hom ≫
    etaleExtendRoundTrip p _ ≫
    (extendAlong (structureMapLift p)).map
      (tensorSimplicialMap (compositeToPulled p f) (op ⦋n⦌)) ≫
    (extendAlong (structureMapLift p)).map (cotangentXIso (pulledMap p f) n).inv

/-- Components of the reverse étale transitivity map, zero in positive degrees. -/
def etaleTransitivityInvComponent {W X B : AlgebraicSpace S}
    (p : W ⟶ X) (f : X ⟶ B) [Etale p] :
    ∀ i : ℤ, (cotangentCochainObj (compositeStructureMap p f)).X i ⟶
      (pullbackCotangentCochain p f).X i := fun i ↦ match i with
  | Int.ofNat 0 => etaleTransitivityInvNeg p f 0
  | Int.negSucc n => etaleTransitivityInvNeg p f (n + 1)
  | Int.ofNat (Nat.succ _n) => 0

/-- Reverse standard-resolution transport commutes with the differentials. -/
theorem etaleTransitivityInv_comm {W X B : AlgebraicSpace S}
    (p : W ⟶ X) (f : X ⟶ B) [Etale p] (i j : ℤ) :
    etaleTransitivityInvComponent p f i ≫ (pullbackCotangentCochain p f).d i j =
      (cotangentCochainObj (compositeStructureMap p f)).d i j ≫
        etaleTransitivityInvComponent p f j :=
  sorry

/-- The reverse cochain map is specified by reverse algebra transport. -/
def etaleTransitivityInv {W X B : AlgebraicSpace S}
    (p : W ⟶ X) (f : X ⟶ B) [Etale p] :
    cotangentCochainObj (compositeStructureMap p f) ⟶ pullbackCotangentCochain p f where
  f := etaleTransitivityInvComponent p f
  comm' := fun i j _ ↦ etaleTransitivityInv_comm p f i j

/-- Forward and reverse algebra transport give inverse cochain maps. -/
theorem etaleTransitivityInv_laws {W X B : AlgebraicSpace S}
    (p : W ⟶ X) (f : X ⟶ B) [Etale p] :
    transitivityMapCochain p f ≫ etaleTransitivityInv p f = 𝟙 _ ∧
    etaleTransitivityInv p f ≫ transitivityMapCochain p f = 𝟙 _ :=
  sorry

/-- Étale transitivity with the explicit reverse standard-resolution map. -/
def etaleTransitivityCochainIso {W X B : AlgebraicSpace S}
    (p : W ⟶ X) (f : X ⟶ B) [Etale p] :
    pullbackCotangentCochain p f ≅ cotangentCochainObj (compositeStructureMap p f) where
  hom := transitivityMapCochain p f
  inv := etaleTransitivityInv p f
  hom_inv_id := (etaleTransitivityInv_laws p f).1
  inv_hom_id := (etaleTransitivityInv_laws p f).2

/-- The reverse transitivity map retains the displayed components. -/
@[simp] theorem etaleTransitivityCochainIso_inv_f {W X B : AlgebraicSpace S}
    (p : W ⟶ X) (f : X ⟶ B) [Etale p] (i : ℤ) :
    (etaleTransitivityCochainIso p f).inv.f i = etaleTransitivityInvComponent p f i :=
  rfl

/-- Along an étale morphism, extension of scalars of the pulled cotangent complex is an
isomorphism onto the composite cotangent. -/
instance transitivityMapCochain_isIso {W X B : AlgebraicSpace S}
    (p : W ⟶ X) (f : X ⟶ B) [Etale p] :
    IsIso (transitivityMapCochain p f) :=
  (etaleTransitivityCochainIso p f).isIso_hom

/-- The map of simplicial cotangent modules induced by a change of base over a fixed
target ring sheaf. -/
def baseChangeSimplicialHom {X : AlgebraicSpace S}
    {A A' O : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}}
    (α : A ⟶ A') (φ : A ⟶ O) (φ' : A' ⟶ O)
    (hα : α ≫ φ' = φ ≫ 𝟙 O) (n : SimplexCategoryᵒᵖ) :
    (simplicialModule A (Under.mk φ)).obj n ⟶
      (simplicialModule A' (Under.mk φ')).obj n :=
  ((extendRestrictAdj (standardAugmentation A (Under.mk φ) n)).homEquiv _ _).symm
    (RelativeDifferentials.map.{u + 1, u, u + 1} (C := smallEtaleSite X) (J := smallEtaleTopology X)
        ⟨standardTermRightHom_square (B := Under.mk φ) (B' := Under.mk φ')
          α (𝟙 O) hα n⟩ ≫
      (restrictAlong (standardTermRightHom (B := Under.mk φ) (B' := Under.mk φ')
          α (𝟙 O) n)).map
        ((extendRestrictAdj (standardAugmentation A' (Under.mk φ') n)).unit.app _) ≫
      (SheafOfModules.Restriction.compIso'
          (ringOfMap (standardTermRightHom (B := Under.mk φ) (B' := Under.mk φ')
            α (𝟙 O) n))
          (ringOfMap (standardAugmentation A' (Under.mk φ') n))
          (ringOfMap (standardAugmentation A (Under.mk φ) n ≫ 𝟙 O))
          (standardTermRightHom_comp_augmentation (B := Under.mk φ) (B' := Under.mk φ')
            α (𝟙 O) hα n)).hom.app _)

/-- Degreewise map of simplicial cotangent modules induced by `inverseImageCommSqIso.inv`. -/
def etaleRestrictSimplicialHom {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) (n : SimplexCategoryᵒᵖ) :
    (simplicialModule (pulledInverseImage p f)
        (Under.mk (compositeStructureMap p f))).obj n ⟶
      (simplicialModule (inverseImageLift g) (Under.mk (structureMapLift g))).obj n :=
  baseChangeSimplicialHom (inverseImageCommSqIso p q g f sq).inv
    (compositeStructureMap p f) (structureMapLift g)
    (by simpa only [Category.comp_id] using compositeStructureMap_eq_inv p q g f sq) n

/-- Degreewise reverse map of simplicial cotangent modules induced by
`inverseImageCommSqIso.hom`. -/
def etaleRestrictSimplicialInv {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) (n : SimplexCategoryᵒᵖ) :
    (simplicialModule (inverseImageLift g) (Under.mk (structureMapLift g))).obj n ⟶
      (simplicialModule (pulledInverseImage p f)
        (Under.mk (compositeStructureMap p f))).obj n :=
  baseChangeSimplicialHom (inverseImageCommSqIso p q g f sq).hom
    (structureMapLift g) (compositeStructureMap p f)
    (by simpa only [Category.comp_id] using compositeStructureMap_eq p q g f sq) n

/-- The forward and reverse degreewise étale comparisons compose to the identity. -/
theorem etaleRestrictSimplicialAppIso_hom_inv_id {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) (n : SimplexCategoryᵒᵖ) :
    etaleRestrictSimplicialHom p q g f sq n ≫ etaleRestrictSimplicialInv p q g f sq n =
      𝟙 ((simplicialModule (pulledInverseImage p f)
        (Under.mk (compositeStructureMap p f))).obj n) :=
  sorry

/-- The reverse and forward degreewise étale comparisons compose to the identity. -/
theorem etaleRestrictSimplicialAppIso_inv_hom_id {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) (n : SimplexCategoryᵒᵖ) :
    etaleRestrictSimplicialInv p q g f sq n ≫ etaleRestrictSimplicialHom p q g f sq n =
      𝟙 ((simplicialModule (inverseImageLift g) (Under.mk (structureMapLift g))).obj n) :=
  sorry

/-- Degreewise identification of simplicial cotangent modules of the composite algebra map
with those of `g^♯`. -/
def etaleRestrictSimplicialAppIso {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) (n : SimplexCategoryᵒᵖ) :
    (simplicialModule (pulledInverseImage p f)
        (Under.mk (compositeStructureMap p f))).obj n ≅
      (simplicialModule (inverseImageLift g) (Under.mk (structureMapLift g))).obj n where
  hom := etaleRestrictSimplicialHom p q g f sq n
  inv := etaleRestrictSimplicialInv p q g f sq n
  hom_inv_id := etaleRestrictSimplicialAppIso_hom_inv_id p q g f sq n
  inv_hom_id := etaleRestrictSimplicialAppIso_inv_hom_id p q g f sq n

/-- The degreewise étale comparisons commute with all simplicial operators. -/
theorem etaleRestrictSimplicialIso_naturality {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f)
    {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) :
    (simplicialModule (pulledInverseImage p f) (Under.mk (compositeStructureMap p f))).map a ≫
        (etaleRestrictSimplicialAppIso p q g f sq n).hom =
      (etaleRestrictSimplicialAppIso p q g f sq m).hom ≫
        (simplicialModule (inverseImageLift g) (Under.mk (structureMapLift g))).map a :=
  sorry

/-- Simplicial identification of cotangent modules of the composite algebra map with those
of `g^♯`. -/
def etaleRestrictSimplicialIso {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) :
    simplicialModule (pulledInverseImage p f) (Under.mk (compositeStructureMap p f)) ≅
      simplicialModule (inverseImageLift g) (Under.mk (structureMapLift g)) :=
  NatIso.ofComponents (etaleRestrictSimplicialAppIso p q g f sq)
    (etaleRestrictSimplicialIso_naturality p q g f sq)

/-- Cochain-level identification `L(p⁻¹(f^♯) ≫ p^♯) ≅ L_{U/V}` induced by the étale
coefficient isomorphism. -/
def etaleRestrictCochainObjIso {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) :
    cotangentCochainObj (compositeStructureMap p f) ≅ cotangentCochain g :=
  (embeddingDownNat.extendFunctor
      (SheafOfModules.{u + 1} (ringOf (commStructureSheafLift U)))).mapIso
    ((alternatingFaceMapComplex
        (SheafOfModules.{u + 1} (ringOf (commStructureSheafLift U)))).mapIso
      (etaleRestrictSimplicialIso p q g f sq))

/-- `etaleRestrictCochainObjIso` is `extendFunctor.mapIso` of the alternating-face image of
`etaleRestrictSimplicialIso`. -/
theorem etaleRestrictCochainObjIso_eq {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale q] (sq : CommSq g p q f) :
    etaleRestrictCochainObjIso p q g f sq =
      (embeddingDownNat.extendFunctor
          (SheafOfModules.{u + 1} (ringOf (commStructureSheafLift U)))).mapIso
        ((alternatingFaceMapComplex
            (SheafOfModules.{u + 1} (ringOf (commStructureSheafLift U)))).mapIso
          (etaleRestrictSimplicialIso p q g f sq)) :=
  rfl

/-- Cochain-level identification `Lp^* L_{X/Y} ≅ L_{U/V}` of an étale commutative square. -/
def etaleRestrictCochainIso {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale p] [Etale q] (sq : CommSq g p q f) :
    pullbackCotangentCochain p f ≅ cotangentCochain g :=
  etaleTransitivityCochainIso p f ≪≫ etaleRestrictCochainObjIso p q g f sq

/-- `etaleRestrictCochainIso` is the étale transitivity isomorphism followed by the
composite-to-`L_{U/V}` identification. -/
theorem etaleRestrictCochainIso_eq {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale p] [Etale q] (sq : CommSq g p q f) :
    etaleRestrictCochainIso p q g f sq =
      asIso (transitivityMapCochain p f) ≪≫
        etaleRestrictCochainObjIso p q g f sq := by
  unfold etaleRestrictCochainIso
  congr 1
  apply Iso.ext
  rfl

/-- Derived identification `Lp^* L_{X/Y} ≅ L_{U/V}` in `D(𝒪_U)` of an étale commutative
square. -/
def etaleRestrictIso {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale p] [Etale q] (sq : CommSq g p q f) :
    pullbackCotangent p f ≅ cotangent g :=
  DerivedCategory.Q.mapIso (etaleRestrictCochainIso p q g f sq)

/-- `etaleRestrictIso` is `DerivedCategory.Q.mapIso` of `etaleRestrictCochainIso`. -/
theorem etaleRestrictIso_eq {U V X Y : AlgebraicSpace S}
    (p : U ⟶ X) (q : V ⟶ Y) (g : U ⟶ V) (f : X ⟶ Y)
    [Etale p] [Etale q] (sq : CommSq g p q f) :
    etaleRestrictIso p q g f sq =
      DerivedCategory.Q.mapIso (etaleRestrictCochainIso p q g f sq) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.Cotangent
