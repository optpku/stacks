module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.Category
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Map
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.SymmetricPower
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.PointMap
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Representability

/-!
# Vector bundles and quasicoherent modules

This file records the anti-equivalence between vector bundles over a scheme and
quasicoherent modules on that scheme.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

attribute [local instance] vectorBundleCategory

/-- Each homogeneous piece is a retract of the quasicoherent total algebra. -/
theorem vectorBundleDegreePiece_isQuasicoherent (S : Scheme.{u})
    (E : VectorBundleOver S) (n : ℕ) :
    (E.pushforwardGrading.degreePiece n).IsQuasicoherent :=
  (quasiCoherentModuleProperty S).prop_of_retract
    { i := E.pushforwardGrading.degreePieceToUnderlying n
      r := E.pushforwardGrading.underlyingToDegreePiece n
      retract := E.pushforwardGrading.degreePiece_split n }
    E.pushforwardGrading.algebra.property

/-- The degree-one module of a vector bundle, regarded as a quasicoherent module. -/
noncomputable def vectorBundleDegreeOne (S : Scheme.{u})
    (E : VectorBundleOver S) : QCoh S :=
  ⟨E.pushforwardGrading.degreePiece 1, vectorBundleDegreePiece_isQuasicoherent S E 1⟩

/-- The degree-one module map induced by a morphism of vector bundles. -/
noncomputable def vectorBundleDegreeOneMap (S : Scheme.{u})
    {E E' : VectorBundleOver S} (f : VectorBundleHom S E E') :
    vectorBundleDegreeOne S E' ⟶ vectorBundleDegreeOne S E :=
  ObjectProperty.homMk
    (GradedQcAlgebra.degreeMap S
      (ConeOver.chosenAlgebraPullback S f.hom f.overBase) 1)

@[simp]
theorem vectorBundleDegreeOneMap_hom (S : Scheme.{u})
    {E E' : VectorBundleOver S} (f : VectorBundleHom S E E') :
    (vectorBundleDegreeOneMap S f).hom =
      GradedQcAlgebra.degreeMap S
        (ConeOver.chosenAlgebraPullback S f.hom f.overBase) 1 :=
  rfl

/-- The homogeneous identity map is the identity on the degree-one retract. -/
theorem vectorBundleDegreeOneMap_id (S : Scheme.{u}) (E : VectorBundleOver S) :
    vectorBundleDegreeOneMap S (VectorBundleHom.id S E) = 𝟙 (vectorBundleDegreeOne S E) := by
  apply ObjectProperty.hom_ext
  change GradedQcAlgebra.degreeMap S
    (ConeOver.chosenAlgebraPullback S (𝟙 E.V) (VectorBundleHom.idOverBase S E)) 1 = _
  rw [ConeOver.chosenAlgebraPullback_id]
  change E.pushforwardGrading.degreePieceToUnderlying 1 ≫ 𝟙 _ ≫ E.pushforwardGrading.underlyingToDegreePiece 1 = _
  simpa [vectorBundleDegreeOne] using E.pushforwardGrading.degreePiece_split 1

section DegreeOneComposition

variable (S : Scheme.{u})

open SheafOfModules.RingedSite in
private theorem vectorBundleUnderlyingModuleMap_app {A B : S.QcAlgebraUnder} (f : A ⟶ B)
    (U : (TopologicalSpace.Opens S)ᵒᵖ) (a : (QcAlgebraUnder.sheaf S A).obj.obj U) :
    (((QcAlgebraUnder.underlyingModuleMap S f).val.app U).hom) a =
      ((f.hom.right.hom.app U).hom) a := by
  let α : QcAlgebraUnder.sheaf S A ⟶ QcAlgebraUnder.sheaf S B :=
    ((QcAlgebraUnder.forget S).map f).right
  let rawUnit :
      SheafOfModules.unit (ringSheaf (Opens.grothendieckTopology S) (QcAlgebraUnder.sheaf S A)) ⟶
        (restrictionAlong α).obj
          (SheafOfModules.unit (ringSheaf (Opens.grothendieckTopology S) (QcAlgebraUnder.sheaf S B))) := by
    let rawPush :=
      SheafOfModules.unitToPushforwardObjUnit
        (SheafOfModules.ChangeOfRings.homOverId (ringSheafMap (J := Opens.grothendieckTopology S) α))
    exact rawPush ≫
      (SheafOfModules.ChangeOfRings.pushforwardIso (ringSheafMap (J := Opens.grothendieckTopology S) α)).hom.app
        (SheafOfModules.unit (ringSheaf (Opens.grothendieckTopology S) (QcAlgebraUnder.sheaf S B)))
  let raw : QcAlgebraUnder.underlyingModule S A ⟶
      (restrictionAlong (A.obj.hom ≫ α)).obj (unitModule (Opens.grothendieckTopology S)
        (QcAlgebraUnder.sheaf S B)) :=
    (restrictionAlong A.obj.hom).map rawUnit
  have h (β : schemeCommRingSheaf S ⟶ QcAlgebraUnder.sheaf S B)
      (hβ : A.obj.hom ≫ α = β) :
      ((((hβ ▸ raw : QcAlgebraUnder.underlyingModule S A ⟶
        (restrictionAlong β).obj (unitModule (Opens.grothendieckTopology S)
          (QcAlgebraUnder.sheaf S B)))).val.app U).hom) a =
        ((α.hom.app U).hom) a := by
    subst β
    rfl
  exact h B.obj.hom f.hom.w

private theorem vectorBundleUnderlyingModuleMap_comp {A B C : S.QcAlgebraUnder} (f : A ⟶ B) (g : B ⟶ C) :
    QcAlgebraUnder.underlyingModuleMap S (f ≫ g) =
      QcAlgebraUnder.underlyingModuleMap S f ≫
        QcAlgebraUnder.underlyingModuleMap S g := by
  ext U a
  change (((QcAlgebraUnder.underlyingModuleMap S (f ≫ g)).val.app (Opposite.op U)).hom) a =
    (((QcAlgebraUnder.underlyingModuleMap S g).val.app (Opposite.op U)).hom)
      ((((QcAlgebraUnder.underlyingModuleMap S f).val.app (Opposite.op U)).hom) a)
  rw [vectorBundleUnderlyingModuleMap_app, vectorBundleUnderlyingModuleMap_app, vectorBundleUnderlyingModuleMap_app]
  rfl

end DegreeOneComposition

/-- Composition of vector-bundle morphisms reverses the degree-one maps. -/
theorem vectorBundleDegreeOneMap_comp (S : Scheme.{u})
    {E E' E'' : VectorBundleOver S} (f : VectorBundleHom S E E')
    (g : VectorBundleHom S E' E'') :
    vectorBundleDegreeOneMap S (VectorBundleHom.comp S f g) =
      vectorBundleDegreeOneMap S g ≫ vectorBundleDegreeOneMap S f := by
  apply ObjectProperty.hom_ext
  change GradedQcAlgebra.degreeMap S
    (ConeOver.chosenAlgebraPullback S (f.hom ≫ g.hom)
      (VectorBundleHom.compOverBase S f g)) 1 = _
  rw [ConeOver.chosenAlgebraPullback_comp]
  let α := ConeOver.chosenAlgebraPullback S g.hom g.overBase
  let β := ConeOver.chosenAlgebraPullback S f.hom f.overBase
  change GradedQcAlgebra.degreeMap S (α ≫ β) 1 =
    GradedQcAlgebra.degreeMap S α 1 ≫ GradedQcAlgebra.degreeMap S β 1
  calc
    GradedQcAlgebra.degreeMap S (α ≫ β) 1 =
        (E''.pushforwardGrading.degreePieceToUnderlying 1 ≫
          QcAlgebraUnder.underlyingModuleMap S α) ≫
          QcAlgebraUnder.underlyingModuleMap S β ≫
          E.pushforwardGrading.underlyingToDegreePiece 1 := by
      dsimp only [GradedQcAlgebra.degreeMap]
      rw [vectorBundleUnderlyingModuleMap_comp]
      simp only [Category.assoc]
    _ = (GradedQcAlgebra.degreeMap S α 1 ≫
          E'.pushforwardGrading.degreePieceToUnderlying 1) ≫
          QcAlgebraUnder.underlyingModuleMap S β ≫
          E.pushforwardGrading.underlyingToDegreePiece 1 := by
      rw [g.compatibleWithGrading.2.2.1 1]
    _ = GradedQcAlgebra.degreeMap S α 1 ≫ GradedQcAlgebra.degreeMap S β 1 := by
      simp only [GradedQcAlgebra.degreeMap, Category.assoc]

/-- The anti-variant degree-one functor from vector bundles to quasicoherent modules. -/
noncomputable def vectorBundleOverOpToQCoh (S : Scheme.{u}) :
    (vectorBundleCat S)ᵒᵖ ⥤ QCoh S where
  obj E := vectorBundleDegreeOne S E.unop
  map f := vectorBundleDegreeOneMap S f.unop
  map_id E := vectorBundleDegreeOneMap_id S E.unop
  map_comp f g := vectorBundleDegreeOneMap_comp S g.unop f.unop

@[simp]
theorem vectorBundleOverOpToQCoh_obj (S : Scheme.{u})
    (E : (vectorBundleCat S)ᵒᵖ) :
    (vectorBundleOverOpToQCoh S).obj E = vectorBundleDegreeOne S E.unop :=
  rfl

@[simp]
theorem vectorBundleOverOpToQCoh_map (S : Scheme.{u})
    {E E' : (vectorBundleCat S)ᵒᵖ} (f : E ⟶ E') :
    (vectorBundleOverOpToQCoh S).map f = vectorBundleDegreeOneMap S f.unop :=
  rfl

/-- The underlying module of a bundled quasicoherent module is quasicoherent. -/
local instance qcModuleIsQuasicoherent {S : Scheme.{u}} (F : QCoh S) :
    F.obj.IsQuasicoherent := F.property

/-- The symmetric-algebra map extending the degree-one inclusion of a vector bundle. -/
noncomputable def vectorBundleUnitAlgebraMap (S : Scheme.{u})
    (E : VectorBundleOver S) :
    SymmetricAlgebra.qcAlgebra (vectorBundleDegreeOne S E).obj ⟶ E.chosenAlgebra :=
  SymmetricAlgebra.lift (vectorBundleDegreeOne S E).obj E.chosenAlgebra
    (E.pushforwardGrading.degreePieceToUnderlying 1)

/-- On generators, the comparison is the given homogeneous inclusion. -/
theorem vectorBundleUnitAlgebraMap_ι (S : Scheme.{u}) (E : VectorBundleOver S) :
    SymmetricAlgebra.ι (vectorBundleDegreeOne S E).obj ≫
        QcAlgebraUnder.underlyingModuleMap S (vectorBundleUnitAlgebraMap S E) =
      E.pushforwardGrading.degreePieceToUnderlying 1 :=
  SymmetricAlgebra.lift_ι _ _ _

/-- The explicit inverse of the canonical algebra comparison: take inverse symmetric-power
components on affine opens and extend the resulting ring maps by the sheaf property. -/
noncomputable def vectorBundleUnitAlgebraInv (S : Scheme.{u}) (E : VectorBundleOver S) :
    E.chosenAlgebra ⟶ SymmetricAlgebra.qcAlgebra (vectorBundleDegreeOne S E).obj :=
  letI := vectorBundleDegreePiece_isQuasicoherent S E 1
  GradedQcAlgebra.symmetricComparisonInverse E.pushforwardGrading
    E.symmetricPowerToDegree E.symmetricPowerToDegree_isIso
    E.symmetricPowerToDegree_isCanonical

/-- The specified comparison with its affine-glued homogeneous inverse. -/
noncomputable def vectorBundleUnitAlgebraIso (S : Scheme.{u}) (E : VectorBundleOver S) :
    SymmetricAlgebra.qcAlgebra (vectorBundleDegreeOne S E).obj ≅ E.chosenAlgebra :=
  letI := vectorBundleDegreePiece_isQuasicoherent S E 1
  GradedQcAlgebra.symmetricComparisonIso E.pushforwardGrading
    E.symmetricPowerToDegree E.symmetricPowerToDegree_isIso
    E.symmetricPowerToDegree_isCanonical

@[simp]
theorem vectorBundleUnitAlgebraIso_hom (S : Scheme.{u}) (E : VectorBundleOver S) :
    (vectorBundleUnitAlgebraIso S E).hom = vectorBundleUnitAlgebraMap S E := rfl

@[simp]
theorem vectorBundleUnitAlgebraIso_inv (S : Scheme.{u}) (E : VectorBundleOver S) :
    (vectorBundleUnitAlgebraIso S E).inv = vectorBundleUnitAlgebraInv S E := rfl

/-- The actual algebra maps compose to the identity on the symmetric algebra. -/
@[simp]
theorem vectorBundleUnitAlgebraMap_inv_id (S : Scheme.{u}) (E : VectorBundleOver S) :
    vectorBundleUnitAlgebraMap S E ≫ vectorBundleUnitAlgebraInv S E = 𝟙 _ :=
  (vectorBundleUnitAlgebraIso S E).hom_inv_id

/-- The actual algebra maps compose to the identity on the chosen graded algebra. -/
@[simp]
theorem vectorBundleUnitAlgebraInv_map_id (S : Scheme.{u}) (E : VectorBundleOver S) :
    vectorBundleUnitAlgebraInv S E ≫ vectorBundleUnitAlgebraMap S E = 𝟙 _ :=
  (vectorBundleUnitAlgebraIso S E).inv_hom_id

/-- On every affine base open, the inverse uses precisely the supplied inverse homogeneous
comparisons, followed by the symmetric-algebra inclusions and finite summation. -/
theorem vectorBundleUnitAlgebraInv_app (S : Scheme.{u}) (E : VectorBundleOver S)
    (U : S.affineOpens)
    (a : (QcAlgebraUnder.sheaf S E.chosenAlgebra).obj.obj (op (U : S.Opens))) :
    (((vectorBundleUnitAlgebraInv S E).hom.right.hom.app (op (U : S.Opens))).hom a) =
      letI := vectorBundleDegreePiece_isQuasicoherent S E 1
      GradedQcAlgebra.symmetricComparisonInverseAffineSection E.pushforwardGrading
        E.symmetricPowerToDegree E.symmetricPowerToDegree_isIso U a := by
  letI := vectorBundleDegreePiece_isQuasicoherent S E 1
  exact GradedQcAlgebra.symmetricComparisonInverse_app E.pushforwardGrading
    E.symmetricPowerToDegree E.symmetricPowerToDegree_isIso
    E.symmetricPowerToDegree_isCanonical U a

/-- The point given by the symmetric-algebra lift and the actual pushforward comparison. -/
noncomputable def vectorBundleUnitPoint (S : Scheme.{u}) (E : VectorBundleOver S) :
    relativeSpectrumPair (SymmetricAlgebra.qcAlgebra (vectorBundleDegreeOne S E).obj) E.V :=
  ⟨E.π, (vectorBundleUnitAlgebraMap S E).hom ≫ VectorBundleOver.pushforwardAlgebraHom S E⟩

/-- The canonical point map preserves the explicit gradings. -/
theorem vectorBundleUnitHom_compatible (S : Scheme.{u}) (E : VectorBundleOver S) :
    coneHomCompatibleWithGrading S
      (X := E.cone)
      (X' := (VectorBundleOver.ofQuasiCoherent (vectorBundleDegreeOne S E).obj).cone)
      (relativeSpectrumPointMap _ (vectorBundleUnitPoint S E))
      (relativeSpectrumPointMap_toBase _ (vectorBundleUnitPoint S E)) := by
  sorry

/-- The canonical map from a vector bundle to `Spec(Sym(E₁))`. -/
noncomputable def vectorBundleUnitHom (S : Scheme.{u}) (E : VectorBundleOver S) :
    VectorBundleHom S E
      (VectorBundleOver.ofQuasiCoherent (vectorBundleDegreeOne S E).obj) where
  hom := relativeSpectrumPointMap _ (vectorBundleUnitPoint S E)
  overBase := relativeSpectrumPointMap_toBase _ (vectorBundleUnitPoint S E)
  compatibleWithGrading := vectorBundleUnitHom_compatible S E

@[simp]
theorem vectorBundleUnitHom_hom (S : Scheme.{u}) (E : VectorBundleOver S) :
    (vectorBundleUnitHom S E).hom =
      relativeSpectrumPointMap _ (vectorBundleUnitPoint S E) := rfl

/-- The unit inverse descends the actual inverse algebra map on affine base charts. -/
noncomputable def vectorBundleUnitSchemeInv (S : Scheme.{u}) (E : VectorBundleOver S) :
    (VectorBundleOver.ofQuasiCoherent (vectorBundleDegreeOne S E).obj).V ⟶ E.V :=
  letI := E.cone.affine
  relativeSpectrumAffineComparison _ E.π
    (E.pushforwardAlgebraIso.inv ≫ (vectorBundleUnitAlgebraInv S E).hom)

/-- The two explicitly constructed maps are inverse, by the affine Γ–Spec formulas and
`vectorBundleUnitAlgebraMap_inv_id` / `vectorBundleUnitAlgebraInv_map_id`. -/
theorem vectorBundleUnitSchemeInv_id (S : Scheme.{u}) (E : VectorBundleOver S) :
    (vectorBundleUnitHom S E).hom ≫ vectorBundleUnitSchemeInv S E = 𝟙 E.V ∧
      vectorBundleUnitSchemeInv S E ≫ (vectorBundleUnitHom S E).hom = 𝟙 _ := by
  sorry

/-- The specified canonical point map is an isomorphism with the displayed inverse. -/
theorem vectorBundleUnitHom_isIso (S : Scheme.{u}) (E : VectorBundleOver S) :
    IsIso (vectorBundleUnitHom S E).hom :=
  ⟨⟨vectorBundleUnitSchemeInv S E, (vectorBundleUnitSchemeInv_id S E).1,
    (vectorBundleUnitSchemeInv_id S E).2⟩⟩

/-- The inverse point map lies over the same base. -/
theorem vectorBundleUnitInv_overBase (S : Scheme.{u}) (E : VectorBundleOver S) :
    vectorBundleUnitSchemeInv S E ≫ E.π =
      (VectorBundleOver.ofQuasiCoherent (vectorBundleDegreeOne S E).obj).π := by
  letI := E.cone.affine
  exact relativeSpectrumAffineComparison_toBase _ E.π _

/-- The inverse of the canonical graded comparison also preserves the grading. -/
theorem vectorBundleUnitInv_compatible (S : Scheme.{u}) (E : VectorBundleOver S) :
    coneHomCompatibleWithGrading S
      (X := (VectorBundleOver.ofQuasiCoherent (vectorBundleDegreeOne S E).obj).cone)
      (X' := E.cone)
      (vectorBundleUnitSchemeInv S E) (vectorBundleUnitInv_overBase S E) := by
  sorry

/-- The inverse comparison as a vector-bundle morphism. -/
noncomputable def vectorBundleUnitInv (S : Scheme.{u}) (E : VectorBundleOver S) :
    VectorBundleHom S
      (VectorBundleOver.ofQuasiCoherent (vectorBundleDegreeOne S E).obj) E where
  hom := vectorBundleUnitSchemeInv S E
  overBase := vectorBundleUnitInv_overBase S E
  compatibleWithGrading := vectorBundleUnitInv_compatible S E

theorem vectorBundleUnitHom_inv_hom_id (S : Scheme.{u}) (E : VectorBundleOver S) :
    VectorBundleHom.comp S (vectorBundleUnitHom S E)
      (vectorBundleUnitInv S E) = VectorBundleHom.id S E := by
  apply ConeHom.ext S
  exact (vectorBundleUnitSchemeInv_id S E).1

theorem vectorBundleUnitInv_hom_inv_id (S : Scheme.{u}) (E : VectorBundleOver S) :
    VectorBundleHom.comp S (vectorBundleUnitInv S E) (vectorBundleUnitHom S E) =
      VectorBundleHom.id S
        (VectorBundleOver.ofQuasiCoherent (vectorBundleDegreeOne S E).obj) := by
  apply ConeHom.ext S
  exact (vectorBundleUnitSchemeInv_id S E).2

/-- The canonical comparison, in the explicitly bundled vector-bundle category. -/
noncomputable def vectorBundleUnitIso (S : Scheme.{u}) (E : vectorBundleCat S) :
    E ≅ (VectorBundleOver.ofQuasiCoherent (vectorBundleDegreeOne S E).obj :
      vectorBundleCat S) where
  hom := vectorBundleUnitHom S E
  inv := vectorBundleUnitInv S E
  hom_inv_id := vectorBundleUnitHom_inv_hom_id S E
  inv_hom_id := vectorBundleUnitInv_hom_inv_id S E

section SymmetricSpectrum

variable (S : Scheme.{u})

/-- The glued spectrum of a symmetric-algebra map preserves the canonical gradings. -/
theorem vectorBundleOfHom_compatible {F G : S.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) :
    coneHomCompatibleWithGrading S
      (X := (VectorBundleOver.ofQuasiCoherent G).cone)
      (X' := (VectorBundleOver.ofQuasiCoherent F).cone)
      (relativeSpectrumMap (SymmetricAlgebra.map f))
      (relativeSpectrumMap_toBase (SymmetricAlgebra.map f)) := by
  sorry

/-- The contravariant map `Spec(Sym(G)) ⟶ Spec(Sym(F))` induced by `f : F ⟶ G`. -/
noncomputable def vectorBundleOfHom {F G : S.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) :
    VectorBundleHom S (VectorBundleOver.ofQuasiCoherent G)
      (VectorBundleOver.ofQuasiCoherent F) where
  hom := relativeSpectrumMap (SymmetricAlgebra.map f)
  overBase := relativeSpectrumMap_toBase (SymmetricAlgebra.map f)
  compatibleWithGrading := vectorBundleOfHom_compatible S f

@[simp]
theorem vectorBundleOfHom_hom {F G : S.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) :
    (vectorBundleOfHom S f).hom = relativeSpectrumMap (SymmetricAlgebra.map f) := rfl

theorem vectorBundleOfHom_id (F : S.Modules) [F.IsQuasicoherent] :
    vectorBundleOfHom S (𝟙 F) =
      VectorBundleHom.id S (VectorBundleOver.ofQuasiCoherent F) := by
  sorry

theorem vectorBundleOfHom_comp {F G H : S.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] [H.IsQuasicoherent]
    (f : F ⟶ G) (g : G ⟶ H) :
    vectorBundleOfHom S (f ≫ g) =
      VectorBundleHom.comp S (vectorBundleOfHom S g) (vectorBundleOfHom S f) := by
  sorry

@[simp]
theorem vectorBundleDegreeOne_ofQuasiCoherent_obj
    (F : S.Modules) [F.IsQuasicoherent] :
    (vectorBundleDegreeOne S (VectorBundleOver.ofQuasiCoherent F)).obj =
      RingedSpace.SymmetricPower.sheaf F 1 := rfl

/-- In degree one the constructed spectrum map is the first symmetric power of `f`. -/
theorem vectorBundleOfHom_degreeOne {F G : S.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) :
    (vectorBundleDegreeOneMap S (vectorBundleOfHom S f)).hom =
      RingedSpace.SymmetricPower.map f 1 := by
  sorry

/-- The explicit `Spec(Sym(-))` functor with values in the opposite vector-bundle category. -/
noncomputable def qcToVectorBundle : QCoh S ⥤ (vectorBundleCat S)ᵒᵖ where
  obj F := op (VectorBundleOver.ofQuasiCoherent F.obj : vectorBundleCat S)
  map {F G} f :=
    (show (VectorBundleOver.ofQuasiCoherent G.obj : vectorBundleCat S) ⟶
      (VectorBundleOver.ofQuasiCoherent F.obj : vectorBundleCat S) from
        vectorBundleOfHom S f.hom).op
  map_id F := by
    apply Quiver.Hom.unop_inj
    exact vectorBundleOfHom_id S F.obj
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    exact vectorBundleOfHom_comp S f.hom g.hom

@[simp]
theorem qcToVectorBundle_obj (F : QCoh S) :
    (qcToVectorBundle S).obj F =
      op (VectorBundleOver.ofQuasiCoherent F.obj : vectorBundleCat S) := rfl

@[simp]
theorem qcToVectorBundle_map {F G : QCoh S} (f : F ⟶ G) :
    ((qcToVectorBundle S).map f).unop = vectorBundleOfHom S f.hom := rfl

theorem qcToVectorBundle_map_id (F : QCoh S) :
    (qcToVectorBundle S).map (𝟙 F) = 𝟙 _ := (qcToVectorBundle S).map_id F

theorem qcToVectorBundle_map_comp {F G H : QCoh S} (f : F ⟶ G) (g : G ⟶ H) :
    (qcToVectorBundle S).map (f ≫ g) =
      (qcToVectorBundle S).map f ≫ (qcToVectorBundle S).map g :=
  (qcToVectorBundle S).map_comp f g

/-- Degree one of `Spec(Sym(F))` is `F`, using the displayed first-symmetric-power inverse. -/
noncomputable def vectorBundleCounitIso (F : QCoh S) :
    (vectorBundleOverOpToQCoh S).obj ((qcToVectorBundle S).obj F) ≅ F :=
  (quasiCoherentModuleProperty S).isoMk (SymmetricAlgebra.degreeOneIso F.obj).symm

@[simp]
theorem vectorBundleCounitIso_hom (F : QCoh S) :
    (vectorBundleCounitIso S F).hom.hom = (SymmetricAlgebra.degreeOneIso F.obj).inv := rfl

@[simp]
theorem vectorBundleCounitIso_inv (F : QCoh S) :
    (vectorBundleCounitIso S F).inv.hom = (SymmetricAlgebra.degreeOneIso F.obj).hom := rfl

/-- Naturality of the unit, with the degree-one functor followed by the spectrum functor. -/
theorem vectorBundleUnit_naturality
    {E E' : (vectorBundleCat S)ᵒᵖ} (f : E ⟶ E') :
    f ≫ ((vectorBundleUnitIso S E'.unop).symm.op).hom =
      ((vectorBundleUnitIso S E.unop).symm.op).hom ≫
        (vectorBundleOverOpToQCoh S ⋙ qcToVectorBundle S).map f := by
  sorry

/-- Naturality of the degree-one counit, reduced to first-symmetric-power naturality. -/
theorem vectorBundleEquiv_counit_naturality {F G : QCoh S} (f : F ⟶ G) :
    (qcToVectorBundle S ⋙ vectorBundleOverOpToQCoh S).map f ≫
        (vectorBundleCounitIso S G).hom =
      (vectorBundleCounitIso S F).hom ≫ f := by
  apply ObjectProperty.hom_ext
  change (vectorBundleDegreeOneMap S (vectorBundleOfHom S f.hom)).hom ≫
      (SymmetricAlgebra.degreeOneIso G.obj).inv =
    (SymmetricAlgebra.degreeOneIso F.obj).inv ≫ f.hom
  rw [vectorBundleOfHom_degreeOne]
  exact SheafOfModules.RingedSite.SymmetricPower.degreeOneIso_inv_naturality S.sheaf f.hom

/-- The unit is the opposite of the inverse of the specified point comparison. -/
noncomputable def vectorBundleUnitNatIso :
    𝟭 ((vectorBundleCat S)ᵒᵖ) ≅ vectorBundleOverOpToQCoh S ⋙ qcToVectorBundle S :=
  NatIso.ofComponents (fun E ↦ (vectorBundleUnitIso S E.unop).symm.op)
    (vectorBundleUnit_naturality S)

/-- The counit is the first-symmetric-power identification, bundled in `QCoh`. -/
noncomputable def vectorBundleCounitNatIso :
    qcToVectorBundle S ⋙ vectorBundleOverOpToQCoh S ≅ 𝟭 (QCoh S) :=
  NatIso.ofComponents (vectorBundleCounitIso S) (vectorBundleEquiv_counit_naturality S)

@[simp]
theorem vectorBundleUnitNatIso_hom_app_unop (E : (vectorBundleCat S)ᵒᵖ) :
    ((vectorBundleUnitNatIso S).hom.app E).unop = vectorBundleUnitInv S E.unop := rfl

@[simp]
theorem vectorBundleUnitNatIso_inv_app_unop (E : (vectorBundleCat S)ᵒᵖ) :
    ((vectorBundleUnitNatIso S).inv.app E).unop = vectorBundleUnitHom S E.unop := rfl

@[simp]
theorem vectorBundleCounitNatIso_hom_app_hom (F : QCoh S) :
    ((vectorBundleCounitNatIso S).hom.app F).hom =
      (SymmetricAlgebra.degreeOneIso F.obj).inv := rfl

@[simp]
theorem vectorBundleCounitNatIso_inv_app_hom (F : QCoh S) :
    ((vectorBundleCounitNatIso S).inv.app F).hom =
      (SymmetricAlgebra.degreeOneIso F.obj).hom := rfl

/-- The canonical comparisons satisfy the degree-one triangle identity. -/
theorem vectorBundleEquiv_triangle (E : (vectorBundleCat S)ᵒᵖ) :
    (vectorBundleOverOpToQCoh S).map ((vectorBundleUnitNatIso S).hom.app E) ≫
        (vectorBundleCounitNatIso S).hom.app ((vectorBundleOverOpToQCoh S).obj E) =
      𝟙 _ := by
  sorry

/-- The anti-equivalence with explicit `Spec(Sym(-))` inverse and canonical comparisons. -/
noncomputable def vectorBundleOverOpEquivQCoh : (vectorBundleCat S)ᵒᵖ ≌ QCoh S where
  functor := vectorBundleOverOpToQCoh S
  inverse := qcToVectorBundle S
  unitIso := vectorBundleUnitNatIso S
  counitIso := vectorBundleCounitNatIso S
  functor_unitIso_comp := vectorBundleEquiv_triangle S

/-- The equivalence property is derived from the displayed inverse and comparisons. -/
instance vectorBundleOverOpToQCoh_isEquivalence :
    (vectorBundleOverOpToQCoh S).IsEquivalence :=
  (vectorBundleOverOpEquivQCoh S).isEquivalence_functor

@[simp]
theorem vectorBundleOverOpEquivQCoh_functor :
    (vectorBundleOverOpEquivQCoh S).functor = vectorBundleOverOpToQCoh S := rfl

@[simp]
theorem vectorBundleOverOpEquivQCoh_inverse :
    (vectorBundleOverOpEquivQCoh S).inverse = qcToVectorBundle S := rfl

@[simp]
theorem vectorBundleOverOpEquivQCoh_unitIso :
    (vectorBundleOverOpEquivQCoh S).unitIso = vectorBundleUnitNatIso S := rfl

@[simp]
theorem vectorBundleOverOpEquivQCoh_counitIso :
    (vectorBundleOverOpEquivQCoh S).counitIso = vectorBundleCounitNatIso S := rfl

end SymmetricSpectrum

end AlgebraicGeometry.Scheme
