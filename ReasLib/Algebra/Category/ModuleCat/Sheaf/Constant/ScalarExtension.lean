module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import Mathlib.CategoryTheory.Sites.Adjunction

/-!
# Constant coefficients and sectionwise scalar extension

Scalar extension is sectionwise tensoring followed by module sheafification.
The comparisons below are induced by the specified coefficient map and the
units of tensoring and sheafification.
-/
@[expose] public section
open CategoryTheory
open scoped ChangeOfRings
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u v w z
namespace CategoryTheory.Sheaf.ConstantModule.ScalarExtension
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R S : Type w} [CommRing R] [CommRing S] (f : R →+* S)


/-! ## Actual change of rings for sheaves of modules

The coefficient and section universes are independent of the site universes.
The commutativity proofs only add laws to the existing ring operations.
-/
section ModuleSheaves
variable {A B : Sheaf J RingCat.{w}} (α : A ⟶ B)
variable (hA : ∀ U (x y : A.obj.obj U), x * y = y * x)
variable (hB : ∀ U (x y : B.obj.obj U), x * y = y * x)
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- Actual scalar extension on module sheaves: tensor on each object and sheafify. -/
def moduleExtension : SheafOfModules.{max w z} A ⥤ SheafOfModules.{max w z} B :=
  SheafOfModules.forget A ⋙
    PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.functor
      (SheafOfModules.TensorScalarExtension.commMap α.hom hA hB) ⋙
    PresheafOfModules.sheafification (R₀ := B.obj) (R := B) (𝟙 B.obj)

/-- The tensor and sheafification universal properties, with actual restriction
of scalars as their right-hand side. -/
def moduleHomEquiv (M : SheafOfModules.{max w z} A)
    (N : SheafOfModules.{max w z} B) :
    ((moduleExtension α hA hB).obj M ⟶ N) ≃
      (M ⟶ (SheafOfModules.restrictScalars α).obj N) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 B.obj)).homEquiv _ _).trans
    (((PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.adjunction
        (SheafOfModules.TensorScalarExtension.commMap α.hom hA hB)).homEquiv M.val N.val).trans
      ((SheafOfModules.fullyFaithfulForget A).homEquiv
        (X := M) (Y := (SheafOfModules.restrictScalars α).obj N)).symm)

/-- Naturality of the concrete Hom equivalence in the source. -/
theorem moduleHomEquiv_naturality_left
    {M' M : SheafOfModules.{max w z} A} {N : SheafOfModules.{max w z} B}
    (g : M' ⟶ M) (k : (moduleExtension α hA hB).obj M ⟶ N) :
    moduleHomEquiv α hA hB M' N ((moduleExtension α hA hB).map g ≫ k) =
      g ≫ moduleHomEquiv α hA hB M N k := by
  apply (SheafOfModules.fullyFaithfulForget A).homEquiv.injective
  change (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.adjunction
      (SheafOfModules.TensorScalarExtension.commMap α.hom hA hB)).homEquiv _ _
      ((PresheafOfModules.sheafificationAdjunction (𝟙 B.obj)).homEquiv _ _
        ((PresheafOfModules.sheafification (𝟙 B.obj)).map
          ((PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.functor
            (SheafOfModules.TensorScalarExtension.commMap α.hom hA hB)).map g.val) ≫ k)) = _
  erw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left]

/-- Naturality of the concrete Hom equivalence in the target. -/
theorem moduleHomEquiv_naturality_right
    {M : SheafOfModules.{max w z} A} {N N' : SheafOfModules.{max w z} B}
    (g : (moduleExtension α hA hB).obj M ⟶ N) (k : N ⟶ N') :
    moduleHomEquiv α hA hB M N' (g ≫ k) =
      moduleHomEquiv α hA hB M N g ≫ (SheafOfModules.restrictScalars α).map k := by
  apply (SheafOfModules.fullyFaithfulForget A).homEquiv.injective
  change (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.adjunction
      (SheafOfModules.TensorScalarExtension.commMap α.hom hA hB)).homEquiv _ _
      ((PresheafOfModules.sheafificationAdjunction (𝟙 B.obj)).homEquiv _ _ (g ≫ k)) = _
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  rfl

/-- The sheaf-level tensor/restriction adjunction, with both Hom maps constructed
from the pointwise tensors and sheafification, rather than selected. -/
def moduleAdjunction :
    moduleExtension α hA hB ⊣ SheafOfModules.restrictScalars α :=
  Adjunction.mkOfHomEquiv
    { homEquiv := moduleHomEquiv α hA hB
      homEquiv_naturality_left_symm := by
        intro M' M N g k
        apply (moduleHomEquiv α hA hB M' N).injective
        rw [Equiv.apply_symm_apply, moduleHomEquiv_naturality_left,
          Equiv.apply_symm_apply]
      homEquiv_naturality_right := moduleHomEquiv_naturality_right α hA hB }
end ModuleSheaves

/-- The actual map of constant coefficient presheaves. -/
def coefficientMap :
    (Functor.const Cᵒᵖ).obj (CommRingCat.of R) ⟶
      (Functor.const Cᵒᵖ).obj (CommRingCat.of S) :=
  (Functor.const Cᵒᵖ).map (CommRingCat.ofHom f)

/-- Objectwise scalar extension of the underlying module presheaf. -/
def tensorPresheaf (F : Sheaf J (ModuleCat.{max w z} R)) :
    PresheafOfModules.{max w z} ((Functor.const Cᵒᵖ).obj (RingCat.of S)) :=
  (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.functor
    (coefficientMap (C := C) f)).obj (ConstantModule.presheaf F)

/-- Restriction acts on tensor generators by the original restriction map. -/
theorem tensorPresheaf_restriction_one_tmul
    (F : Sheaf J (ModuleCat.{max w z} R)) {U V : Cᵒᵖ} (i : U ⟶ V)
    (m : F.obj.obj U) :
    (tensorPresheaf f F).map i ((1 : S) ⊗ₜ[R, f] m) =
      (1 : S) ⊗ₜ[R, f] (F.obj.map i m) :=
  PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.restriction_one_tmul
    (coefficientMap f) (ConstantModule.presheaf F) i m

/-- The tensor universal property constructs the map from a specified semilinear
map, without taking the tensor comparison itself as an input. -/
def tensorDesc
    (F : Sheaf J (ModuleCat.{max w z} R))
    (G : Sheaf J (ModuleCat.{max w z} S))
    (h : ConstantModule.presheaf F ⟶
      (PresheafOfModules.restrictScalars
        (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.ringMap
          (coefficientMap (C := C) f))).obj (ConstantModule.presheaf G)) :
    tensorPresheaf f F ⟶ ConstantModule.presheaf G :=
  (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.homEquiv
    (coefficientMap f) (ConstantModule.presheaf F) (ConstantModule.presheaf G)).symm h

theorem tensorDesc_one_tmul
    (F : Sheaf J (ModuleCat.{max w z} R))
    (G : Sheaf J (ModuleCat.{max w z} S))
    (h : ConstantModule.presheaf F ⟶
      (PresheafOfModules.restrictScalars
        (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.ringMap
          (coefficientMap (C := C) f))).obj (ConstantModule.presheaf G))
    (U : Cᵒᵖ) (m : F.obj.obj U) :
    (tensorDesc f F G h).app U ((1 : S) ⊗ₜ[R, f] m) = h.app U m := by
  have he := (PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse.homEquiv
    (coefficientMap f) (ConstantModule.presheaf F) (ConstantModule.presheaf G)).apply_symm_apply h
  exact congrArg (fun k ↦ k.app U m) he

variable [HasWeakSheafify J RingCat.{w}]
variable [J.WEqualsLocallyBijective RingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- The actual coefficient morphism between the constant ring sheaves. -/
def constantRingMap :
    (constantSheaf J RingCat.{w}).obj (RingCat.of R) ⟶
      (constantSheaf J RingCat.{w}).obj (RingCat.of S) :=
  (constantSheaf J RingCat.{w}).map (RingCat.ofHom f)

omit [J.WEqualsLocallyBijective RingCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{max w z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}] in
/-- The coefficient map commutes with the constant-ring sheafification units. -/
theorem constantRingMap_unit (U : Cᵒᵖ) (r : R) :
    ((constantRingMap (J := J) f).hom.app U).hom
        (((ConstantModule.ringMap (J := J) (R := R)).app U).hom r) =
      ((ConstantModule.ringMap (J := J) (R := S)).app U).hom (f r) := by
  exact (congrArg (fun k ↦ (k.app U).hom r)
    (toSheafify_naturality J ((Functor.const Cᵒᵖ).map (RingCat.ofHom f)))).symm

variable [J.HasSheafCompose (forget RingCat.{w})]

omit [HasWeakSheafify J AddCommGrpCat.{max w z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}] in
/-- Constant commutative coefficients give commutative operations on every
section of the constant ring sheaf, by local surjectivity of its unit. -/
theorem constantRing_mul_comm (T : Type w) [CommRing T]
    (U : Cᵒᵖ) (x y : ((constantSheaf J RingCat.{w}).obj (RingCat.of T)).obj.obj U) :
    x * y = y * x := by
  apply ((constantSheaf J RingCat.{w}).obj (RingCat.of T)).isSeparated _ _
    (J.intersection_covering
      (Presheaf.imageSieve_mem J (ConstantModule.ringMap (J := J) (R := T)) x)
      (Presheaf.imageSieve_mem J (ConstantModule.ringMap (J := J) (R := T)) y))
  rintro V i ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  dsimp at ha hb ⊢
  rw [map_mul, map_mul, ← ha, ← hb, ← map_mul, ← map_mul]
  exact congrArg _ (mul_comm (show T from a) (show T from b))

/-- Restriction of scalar coefficients on module-valued sheaves. -/
def restrictFunctor :
    Sheaf J (ModuleCat.{max w z} S) ⥤ Sheaf J (ModuleCat.{max w z} R) :=
  sheafCompose J (ModuleCat.restrictScalars f)

/-- Actual extension on constant-ring module sheaves. -/
def extendModuleFunctor :
    SheafOfModules.{max w z} ((constantSheaf J RingCat.{w}).obj (RingCat.of R)) ⥤
      SheafOfModules.{max w z} ((constantSheaf J RingCat.{w}).obj (RingCat.of S)) :=
  moduleExtension (constantRingMap (J := J) f)
    (constantRing_mul_comm R) (constantRing_mul_comm S)

/-- The canonical restriction comparison on the underlying module presheaves.
It is the sheafification unit of `G`, with linearity transported through the
commuting coefficient square, not an arbitrary supplied morphism. -/
def restrictionUnit (G : Sheaf J (ModuleCat.{max w z} S)) :
    ConstantModule.presheaf ((restrictFunctor f).obj G) ⟶
      (PresheafOfModules.restrictScalars (ConstantModule.ringMap (J := J) (R := R))).obj
        ((SheafOfModules.restrictScalars (constantRingMap (J := J) f)).obj
          ((ConstantModule.sheafFunctor (J := J)).obj G)).val :=
  let q := (PresheafOfModules.sheafificationAdjunction
    (ConstantModule.ringMap (J := J) (R := S))).unit.app (ConstantModule.presheaf G)
  PresheafOfModules.homMk
    ((PresheafOfModules.toPresheaf ((Functor.const Cᵒᵖ).obj (RingCat.of S))).map q)
    (fun U r m ↦ by
    change (q.app U).hom (f r • (show G.obj.obj U from m)) =
      ((constantRingMap (J := J) f).hom.app U).hom
        (((ConstantModule.ringMap (J := J) (R := R)).app U).hom r) •
          (show ((ConstantModule.sheafFunctor (J := J)).obj G).val.obj U from (q.app U).hom m)
    rw [constantRingMap_unit]
    exact (q.app U).hom.map_smul (f r) m)

/-- The canonical comparison for restriction, constructed by the universal
property of module sheafification. -/
def restrictionComparison (G : Sheaf J (ModuleCat.{max w z} S)) :
    (ConstantModule.sheafFunctor (J := J)).obj ((restrictFunctor f).obj G) ⟶
      (SheafOfModules.restrictScalars (constantRingMap (J := J) f)).obj
        ((ConstantModule.sheafFunctor (J := J)).obj G) :=
  ((PresheafOfModules.sheafificationAdjunction
    (ConstantModule.ringMap (J := J) (R := R))).homEquiv _ _).symm
      (restrictionUnit f G)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- Normalization of the restriction comparison on the module-sheafification
generators. -/
theorem restrictionComparison_generators (G : Sheaf J (ModuleCat.{max w z} S)) :
    (PresheafOfModules.sheafificationAdjunction
        (ConstantModule.ringMap (J := J) (R := R))).unit.app
          (ConstantModule.presheaf ((restrictFunctor f).obj G)) ≫
      (PresheafOfModules.restrictScalars
        (ConstantModule.ringMap (J := J) (R := R))).map (restrictionComparison f G).val =
      restrictionUnit f G :=
  ((PresheafOfModules.sheafificationAdjunction
    (ConstantModule.ringMap (J := J) (R := R))).homEquiv _ _).apply_symm_apply _

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- Naturality before applying the module-sheafification universal property. -/
theorem restrictionUnit_naturality
    {G H : Sheaf J (ModuleCat.{max w z} S)} (k : G ⟶ H) :
    ConstantModule.presheafMap ((restrictFunctor f).map k) ≫ restrictionUnit f H =
      restrictionUnit f G ≫
        (PresheafOfModules.restrictScalars (ConstantModule.ringMap (J := J) (R := R))).map
          (((SheafOfModules.restrictScalars (constantRingMap (J := J) f)).map
            ((ConstantModule.sheafFunctor (J := J)).map k)).val) := by
  apply (PresheafOfModules.toPresheaf _).map_injective
  exact ((PresheafOfModules.toPresheaf ((Functor.const Cᵒᵖ).obj (RingCat.of S))).congr_map
    ((PresheafOfModules.sheafificationAdjunction
      (ConstantModule.ringMap (J := J) (R := S))).unit.naturality
        (ConstantModule.presheafMap k)))

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The canonical restriction comparison is natural in the sheaf. -/
theorem restrictionComparison_naturality
    {G H : Sheaf J (ModuleCat.{max w z} S)} (k : G ⟶ H) :
    (ConstantModule.sheafFunctor (J := J)).map ((restrictFunctor f).map k) ≫
        restrictionComparison f H =
      restrictionComparison f G ≫
        (SheafOfModules.restrictScalars (constantRingMap (J := J) f)).map
          ((ConstantModule.sheafFunctor (J := J)).map k) := by
  apply ((PresheafOfModules.sheafificationAdjunction
    (ConstantModule.ringMap (J := J) (R := R))).homEquiv _ _).injective
  calc
    _ = ConstantModule.presheafMap ((restrictFunctor f).map k) ≫ restrictionUnit f H :=
      ((PresheafOfModules.sheafificationAdjunction
        (ConstantModule.ringMap (J := J) (R := R))).homEquiv_naturality_left
          (ConstantModule.presheafMap ((restrictFunctor f).map k))
          (restrictionComparison f H)).trans
        (congrArg (fun t ↦ ConstantModule.presheafMap ((restrictFunctor f).map k) ≫ t)
          (restrictionComparison_generators f H))
    _ = restrictionUnit f G ≫
        (PresheafOfModules.restrictScalars (ConstantModule.ringMap (J := J) (R := R))).map
          (((SheafOfModules.restrictScalars (constantRingMap (J := J) f)).map
            ((ConstantModule.sheafFunctor (J := J)).map k)).val) :=
      restrictionUnit_naturality f k
    _ = _ := ((PresheafOfModules.sheafificationAdjunction
        (ConstantModule.ringMap (J := J) (R := R))).homEquiv_naturality_right
          (restrictionComparison f G)
          ((SheafOfModules.restrictScalars (constantRingMap (J := J) f)).map
            ((ConstantModule.sheafFunctor (J := J)).map k))).trans
        (congrArg (fun t ↦ t ≫
          (PresheafOfModules.restrictScalars (ConstantModule.ringMap (J := J) (R := R))).map
            (((SheafOfModules.restrictScalars (constantRingMap (J := J) f)).map
              ((ConstantModule.sheafFunctor (J := J)).map k)).val))
          (restrictionComparison_generators f G)) |>.symm

/-- The natural comparison between the two actual restrictions of coefficients. -/
def restrictionComparisonNat :
    restrictFunctor (J := J) f ⋙ ConstantModule.sheafFunctor ⟶
      ConstantModule.sheafFunctor ⋙ SheafOfModules.restrictScalars (constantRingMap f) where
  app := restrictionComparison f
  naturality _ _ k := restrictionComparison_naturality f k

section CoefficientExtension
variable [HasWeakSheafify J (ModuleCat.{max w z} S)]

/-- Extension of scalar coefficients on module-valued sheaves is sectionwise
extension followed by sheafification. -/
def extendFunctor :
    Sheaf J (ModuleCat.{max w z} R) ⥤ Sheaf J (ModuleCat.{max w z} S) :=
  Sheaf.composeAndSheafify J (ModuleCat.extendScalars f)

/-- The actual coefficient extension/restriction adjunction on sheaves. -/
def coefficientAdjunction : extendFunctor (J := J) f ⊣ restrictFunctor f :=
  Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj f)

omit [HasWeakSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{max w z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
  [J.HasSheafCompose (forget RingCat.{w})] in
/-- On a section, the coefficient-extension unit sends `m` to the image of
`1 ⊗ m` under sheafification. -/
theorem coefficientAdjunction_unit_apply
    (F : Sheaf J (ModuleCat.{max w z} R)) (U : Cᵒᵖ) (m : F.obj.obj U) :
    (((coefficientAdjunction f).unit.app F).hom.app U).hom m =
      ((toSheafify J (F.obj ⋙ ModuleCat.extendScalars f)).app U).hom
        ((1 : S) ⊗ₜ[R, f] m) := by
  rw [coefficientAdjunction, Sheaf.adjunction_unit_app_hom]
  rfl

/-- The canonical scalar-extension comparison. Its adjunct is the image of
the coefficient-extension unit followed by the canonical restriction comparison. -/
def extensionComparison (F : Sheaf J (ModuleCat.{max w z} R)) :
    (extendModuleFunctor (J := J) f).obj ((ConstantModule.sheafFunctor (J := J)).obj F) ⟶
      (ConstantModule.sheafFunctor (J := J)).obj ((extendFunctor f).obj F) :=
  ((moduleAdjunction (constantRingMap (J := J) f)
    (constantRing_mul_comm R) (constantRing_mul_comm S)).homEquiv _ _).symm
      ((ConstantModule.sheafFunctor (J := J)).map ((coefficientAdjunction f).unit.app F) ≫
        restrictionComparison f ((extendFunctor f).obj F))

/-- The comparison is fixed by its value on the extension-unit generators. -/
theorem extensionComparison_unit (F : Sheaf J (ModuleCat.{max w z} R)) :
    (moduleAdjunction (constantRingMap (J := J) f)
        (constantRing_mul_comm R) (constantRing_mul_comm S)).unit.app
          ((ConstantModule.sheafFunctor (J := J)).obj F) ≫
      (SheafOfModules.restrictScalars (constantRingMap (J := J) f)).map
        (extensionComparison f F) =
      (ConstantModule.sheafFunctor (J := J)).map ((coefficientAdjunction f).unit.app F) ≫
        restrictionComparison f ((extendFunctor f).obj F) :=
  ((moduleAdjunction (constantRingMap (J := J) f)
    (constantRing_mul_comm R) (constantRing_mul_comm S)).homEquiv _ _).apply_symm_apply _

-- The two concrete adjunctions require more reduction than the default budget.
set_option maxHeartbeats 800000 in
/-- The extension comparison commutes with every module-valued sheaf map. -/
theorem extensionComparison_naturality
    {F H : Sheaf J (ModuleCat.{max w z} R)} (k : F ⟶ H) :
    (extendModuleFunctor (J := J) f).map ((ConstantModule.sheafFunctor (J := J)).map k) ≫
        extensionComparison f H =
      extensionComparison f F ≫
        (ConstantModule.sheafFunctor (J := J)).map ((extendFunctor f).map k) := by
  apply ((moduleAdjunction (constantRingMap (J := J) f)
    (constantRing_mul_comm R) (constantRing_mul_comm S)).homEquiv _ _).injective
  calc
    _ = (ConstantModule.sheafFunctor (J := J)).map k ≫
        ((ConstantModule.sheafFunctor (J := J)).map ((coefficientAdjunction f).unit.app H) ≫
          restrictionComparison f ((extendFunctor f).obj H)) :=
      ((moduleAdjunction (constantRingMap (J := J) f)
        (constantRing_mul_comm R) (constantRing_mul_comm S)).homEquiv_naturality_left
          ((ConstantModule.sheafFunctor (J := J)).map k) (extensionComparison f H)).trans
        (congrArg (fun t ↦ (ConstantModule.sheafFunctor (J := J)).map k ≫ t)
          (extensionComparison_unit f H))
    _ = ((ConstantModule.sheafFunctor (J := J)).map ((coefficientAdjunction f).unit.app F) ≫
          restrictionComparison f ((extendFunctor f).obj F)) ≫
        (SheafOfModules.restrictScalars (constantRingMap (J := J) f)).map
          ((ConstantModule.sheafFunctor (J := J)).map ((extendFunctor f).map k)) := by
      calc
        _ = (ConstantModule.sheafFunctor (J := J)).map
              (k ≫ (coefficientAdjunction f).unit.app H) ≫
            restrictionComparison f ((extendFunctor f).obj H) := by
          rw [Functor.map_comp, Category.assoc]
        _ = (ConstantModule.sheafFunctor (J := J)).map
              ((coefficientAdjunction f).unit.app F ≫
                (restrictFunctor f).map ((extendFunctor f).map k)) ≫
            restrictionComparison f ((extendFunctor f).obj H) :=
          congrArg (fun t ↦ (ConstantModule.sheafFunctor (J := J)).map t ≫
            restrictionComparison f ((extendFunctor f).obj H))
              ((coefficientAdjunction f).unit.naturality k)
        _ = (ConstantModule.sheafFunctor (J := J)).map
              ((coefficientAdjunction f).unit.app F) ≫
            ((ConstantModule.sheafFunctor (J := J)).map
                ((restrictFunctor f).map ((extendFunctor f).map k)) ≫
              restrictionComparison f ((extendFunctor f).obj H)) := by
          rw [Functor.map_comp, Category.assoc]
        _ = (ConstantModule.sheafFunctor (J := J)).map
              ((coefficientAdjunction f).unit.app F) ≫
            (restrictionComparison f ((extendFunctor f).obj F) ≫
              (SheafOfModules.restrictScalars (constantRingMap (J := J) f)).map
                ((ConstantModule.sheafFunctor (J := J)).map ((extendFunctor f).map k))) :=
          congrArg (fun t ↦ (ConstantModule.sheafFunctor (J := J)).map
            ((coefficientAdjunction f).unit.app F) ≫ t)
              (restrictionComparison_naturality f ((extendFunctor f).map k))
        _ = _ := (Category.assoc _ _ _).symm
    _ = _ := ((moduleAdjunction (constantRingMap (J := J) f)
        (constantRing_mul_comm R) (constantRing_mul_comm S)).homEquiv_naturality_right
          (extensionComparison f F)
          ((ConstantModule.sheafFunctor (J := J)).map ((extendFunctor f).map k))).trans
        (congrArg (fun t ↦ t ≫
          (SheafOfModules.restrictScalars (constantRingMap (J := J) f)).map
            ((ConstantModule.sheafFunctor (J := J)).map ((extendFunctor f).map k)))
          (extensionComparison_unit f F)) |>.symm

/-- The canonical natural comparison between actual coefficient extension and
the constant-module view. No comparison or isomorphism is supplied as an input. -/
def extensionComparisonNat :
    ConstantModule.sheafFunctor (J := J) ⋙ extendModuleFunctor f ⟶
      extendFunctor f ⋙ ConstantModule.sheafFunctor where
  app := extensionComparison f
  naturality _ _ k := extensionComparison_naturality f k
end CoefficientExtension

/-- The associated module sheaf of the actual sectionwise tensor presheaf. -/
def tensorSheaf (F : Sheaf J (ModuleCat.{max w z} R)) :
    SheafOfModules.{max w z} ((constantSheaf J RingCat.{w}).obj (RingCat.of S)) :=
  (PresheafOfModules.sheafification (ConstantModule.ringMap (J := J) (R := S))).obj
    (tensorPresheaf f F)

/-- The universal comparison induced by a specified map on the tensor presheaf.
Its target is the actual `ConstantModule.sheafFunctor` object. -/
def comparison
    (F : Sheaf J (ModuleCat.{max w z} R))
    (G : Sheaf J (ModuleCat.{max w z} S))
    (g : tensorPresheaf f F ⟶ ConstantModule.presheaf G) :
    tensorSheaf f F ⟶ (ConstantModule.sheafFunctor (J := J)).obj G :=
  (PresheafOfModules.sheafification (ConstantModule.ringMap (J := J) (R := S))).map g

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The comparison is normalized on the sheafification generators. -/
theorem comparison_generators
    (F : Sheaf J (ModuleCat.{max w z} R))
    (G : Sheaf J (ModuleCat.{max w z} S))
    (g : tensorPresheaf f F ⟶ ConstantModule.presheaf G) :
    (PresheafOfModules.sheafificationAdjunction
        (ConstantModule.ringMap (J := J) (R := S))).unit.app (tensorPresheaf f F) ≫
      (PresheafOfModules.restrictScalars (ConstantModule.ringMap (J := J) (R := S))).map
        ((comparison f F G g).val) =
    g ≫ (PresheafOfModules.sheafificationAdjunction
        (ConstantModule.ringMap (J := J) (R := S))).unit.app (ConstantModule.presheaf G) := by
  exact ((PresheafOfModules.sheafificationAdjunction
    (ConstantModule.ringMap (J := J) (R := S))).unit.naturality g).symm

end CategoryTheory.Sheaf.ConstantModule.ScalarExtension

namespace CategoryTheory.Sheaf.ConstantModule.ScalarExtension

section CoefficientSections

open CategoryTheory.Limits

universe q
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Type w} [CommRing R] {A : Sheaf J RingCat.{q}}

/-- Resize the concrete limit certificate to the site, retaining the independent
universe of module carriers. -/
theorem coefficientForget_hasSheafCompose [UnivLE.{max u v, z}] :
    J.HasSheafCompose (forget₂ (ModuleCat.{z} R) AddCommGrpCat.{z}) := by
  letI : PreservesLimitsOfSize.{v, max u v}
      (forget₂ (ModuleCat.{z} R) AddCommGrpCat.{z}) :=
    ModuleCat.forget₂AddCommGroup_preservesLimitsOfSize.{v, max u v, z, w}
  infer_instance

variable (ρ : ∀ U, R →+* A.obj.obj U)
variable (hρ : ∀ {U V} (f : U ⟶ V) (r : R),
  (A.obj.map f).hom (ρ U r) = ρ V r)

/-- Restrict a ring-sheaf module to the specified constant coefficients.
The coefficient, site, and module universes are independent. -/
def coefficientPresheaf (M : SheafOfModules.{z} A) :
    Cᵒᵖ ⥤ ModuleCat.{z} R where
  obj U := (ModuleCat.restrictScalars (ρ U)).obj (M.val.obj U)
  map {U V} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (ρ U)).obj (M.val.obj U))
    (Y := (ModuleCat.restrictScalars (ρ V)).obj (M.val.obj V))
    { toFun := M.val.map f
      map_add' := (M.val.map f).hom.map_add
      map_smul' := fun r m ↦ by
        change M.val.map f (ρ U r • m) = ρ V r • M.val.map f m
        rw [M.val.map_smul, hρ f r] }
  map_id U := by
    ext m
    exact ConcreteCategory.congr_hom (M.val.presheaf.map_id U) m
  map_comp f g := by
    ext m
    exact M.val.map_comp_apply f g m

/-- Return to module-valued sheaves by restricting the scalar action only.
No section carrier is lowered or selected. -/
def coefficientSheafFunctor :
    SheafOfModules.{z} A ⥤ Sheaf J (ModuleCat.{z} R) where
  obj M := ⟨coefficientPresheaf ρ hρ M,
    Presheaf.isSheaf_of_isSheaf_comp J _
      (forget₂ (ModuleCat.{z} R) AddCommGrpCat.{z}) M.isSheaf⟩
  map {M N} f :=
    { hom :=
        { app U := ModuleCat.ofHom
            (X := (ModuleCat.restrictScalars (ρ U)).obj (M.val.obj U))
            (Y := (ModuleCat.restrictScalars (ρ U)).obj (N.val.obj U))
            { toFun := f.val.app U
              map_add' := (f.val.app U).hom.map_add
              map_smul' := fun r m ↦ (f.val.app U).hom.map_smul (ρ U r) m }
          naturality := fun _ _ g ↦ by
            ext m
            exact PresheafOfModules.naturality_apply f.val g m } }
  map_id M := by ext U m; rfl
  map_comp f g := by ext U m; rfl

theorem coefficientSheafFunctor_map_apply {M N : SheafOfModules.{z} A}
    (f : M ⟶ N) (U : Cᵒᵖ) (m : M.val.obj U) :
    (((coefficientSheafFunctor ρ hρ).map f).hom.app U) m = f.val.app U m := rfl

end CoefficientSections

end CategoryTheory.Sheaf.ConstantModule.ScalarExtension
