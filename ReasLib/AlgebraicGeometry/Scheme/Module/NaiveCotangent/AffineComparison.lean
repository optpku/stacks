module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Canonical
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Reindex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicGeometry.Modules.Tilde

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf ComplexShape HomologicalComplex
open SheafOfModules.RingedSite CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NaiveCotangent

/-- The evaluation of the canonical polynomial self-presentation of the section-ring map. -/
@[no_expose]
noncomputable def affineEvaluation
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ f ⁻¹ᵁ V) : MvPolynomial Γ(X, U) Γ(Y, V) →+* Γ(X, U) :=
  MvPolynomial.eval₂Hom (f.sectionsMapAlong V U e) id

/-- The canonical polynomial map from the self-presentation of the affine section-ring map to
the sections on `U` of the canonical sheaf polynomial presentation of `f`. -/
@[no_expose]
noncomputable def affinePolynomialMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ f ⁻¹ᵁ V) :
    MvPolynomial Γ(X, U) Γ(Y, V) →+*
      (CategoryTheory.Sheaf.FreeAlgebra.Presentation.underlying
        ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
        (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).obj.obj (Opposite.op U) :=
  MvPolynomial.eval₂Hom
    ((((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        f.toShHom.hom.base).unit.app Y.sheaf).hom.app (Opposite.op V) ≫
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf).obj.map
        (homOfLE e).op ≫
      (CategoryTheory.Sheaf.FreeAlgebra.Presentation.base
        ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
        (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).hom.app
          (Opposite.op U)).hom)
    ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.generator
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
      (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).hom.app (Opposite.op U))

/-- The affine polynomial map respects the coefficient-ring map on sections. -/
theorem affinePolynomialMap_C
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ f ⁻¹ᵁ V) (r : Γ(Y, V)) :
    affinePolynomialMap f e (MvPolynomial.C r) =
      ((((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
          f.toShHom.hom.base).unit.app Y.sheaf).hom.app (Opposite.op V) ≫
        ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf).obj.map
          (homOfLE e).op ≫
        (CategoryTheory.Sheaf.FreeAlgebra.Presentation.base
          ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
          (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).hom.app
            (Opposite.op U)).hom r) := by
  exact MvPolynomial.eval₂Hom_C _ _ r

/-- The affine polynomial map respects the canonical integer-algebra structures. -/
theorem affinePolynomialMap_intCast
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ f ⁻¹ᵁ V) (r : ℤ) :
    affinePolynomialMap f e (algebraMap ℤ (MvPolynomial Γ(X, U) Γ(Y, V)) r) =
      algebraMap ℤ
        ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.underlying
          ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
          (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).obj.obj
            (Opposite.op U)) r := by
  simp

/-- The canonical affine polynomial map as a morphism of algebras over `Γ(Y, V)`. -/
@[no_expose]
noncomputable def affinePolynomialAlgHom
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ f ⁻¹ᵁ V) :
    MvPolynomial Γ(X, U) Γ(Y, V) →ₐ[ℤ]
      (CategoryTheory.Sheaf.FreeAlgebra.Presentation.underlying
        ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
        (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).obj.obj (Opposite.op U) :=
  { toRingHom := affinePolynomialMap f e
    commutes' := affinePolynomialMap_intCast f e }

set_option backward.isDefEq.respectTransparency false in
/-- The affine polynomial comparison commutes with the two canonical evaluations. -/
theorem affinePolynomialMap_evaluation {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ f ⁻¹ᵁ V) :
    ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.map
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
      (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).hom.app
        (Opposite.op U)).hom.comp (affinePolynomialMap f e) = affineEvaluation f e := by
  let A := (TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf
  let B := RingedSpace.inverseImageStructureSheafUnder f.toShHom
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.toShHom.hom.base
  have hu := (adj.homEquiv Y.sheaf X.sheaf).apply_symm_apply
    (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom)
  rw [Adjunction.homEquiv_unit] at hu
  have hc : (adj.unit.app Y.sheaf).hom.app (Opposite.op V) ≫
      A.obj.map (homOfLE e).op ≫ B.hom.hom.app (Opposite.op U) = f.appLE V U e := by
    calc
      _ = (adj.unit.app Y.sheaf).hom.app (Opposite.op V) ≫
          (B.hom.hom.app (Opposite.op (f ⁻¹ᵁ V)) ≫ X.presheaf.map (homOfLE e).op) :=
        congrArg (fun k ↦ (adj.unit.app Y.sheaf).hom.app (Opposite.op V) ≫ k)
          (B.hom.hom.naturality (homOfLE e).op)
      _ = ((adj.unit.app Y.sheaf).hom.app (Opposite.op V) ≫
          B.hom.hom.app (Opposite.op (f ⁻¹ᵁ V))) ≫ X.presheaf.map (homOfLE e).op :=
        (Category.assoc _ _ _).symm
      _ = f.app V ≫ X.presheaf.map (homOfLE e).op :=
        congrArg (fun k ↦ k.hom.app (Opposite.op V) ≫
          X.presheaf.map (homOfLE e).op) hu
      _ = f.appLE V U e := rfl
  have hb (t : A.obj.obj (Opposite.op U)) :
      (CategoryTheory.Sheaf.FreeAlgebra.Presentation.map A B).hom.app (Opposite.op U)
          ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.base A B).hom.app
            (Opposite.op U) t) = B.hom.hom.app (Opposite.op U) t :=
    congrArg (fun k ↦ k.hom.app (Opposite.op U) t)
      (CategoryTheory.Sheaf.FreeAlgebra.Presentation.base_map A B)
  apply MvPolynomial.ringHom_ext
  · intro r
    change (CategoryTheory.Sheaf.FreeAlgebra.Presentation.map A B).hom.app (Opposite.op U)
      (affinePolynomialMap f e (MvPolynomial.C r)) = affineEvaluation f e (MvPolynomial.C r)
    calc
      _ = (CategoryTheory.Sheaf.FreeAlgebra.Presentation.map A B).hom.app (Opposite.op U)
          ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.base A B).hom.app (Opposite.op U)
            ((A.obj.map (homOfLE e).op).hom
              (((adj.unit.app Y.sheaf).hom.app (Opposite.op V)).hom r))) :=
        congrArg ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.map A B).hom.app
          (Opposite.op U)) (affinePolynomialMap_C f e r)
      _ = B.hom.hom.app (Opposite.op U)
          ((A.obj.map (homOfLE e).op).hom
            (((adj.unit.app Y.sheaf).hom.app (Opposite.op V)).hom r)) := hb _
      _ = (f.sectionsMapAlong V U e) r := congrArg (fun k ↦ k.hom r) hc
      _ = affineEvaluation f e (MvPolynomial.C r) :=
        (MvPolynomial.eval₂Hom_C _ _ r).symm
  · intro a
    change (CategoryTheory.Sheaf.FreeAlgebra.Presentation.map A B).hom.app (Opposite.op U)
      (affinePolynomialMap f e (MvPolynomial.X a)) = affineEvaluation f e (MvPolynomial.X a)
    calc
      _ = (CategoryTheory.Sheaf.FreeAlgebra.Presentation.map A B).hom.app (Opposite.op U)
          ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.generator A B).hom.app
            (Opposite.op U) a) :=
        congrArg ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.map A B).hom.app
          (Opposite.op U)) (MvPolynomial.eval₂Hom_X' _ _ a)
      _ = a := congrArg (fun k ↦ k.hom.app (Opposite.op U) a)
        (CategoryTheory.Sheaf.FreeAlgebra.Presentation.generator_map A B)
      _ = affineEvaluation f e (MvPolynomial.X a) :=
        (MvPolynomial.eval₂Hom_X' (f.sectionsMapAlong V U e) id a).symm

/-- Relations in the affine self-presentation map to relations in the canonical sheaf
presentation on `U`. -/
theorem affinePolynomialMap_mem_conormalIdeal
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (e : U ≤ f ⁻¹ᵁ V) :
    RingHom.ker (affineEvaluation f e) ≤
      (conormalIdeal
        (CategoryTheory.Sheaf.FreeAlgebra.Presentation.map
          ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
          (RingedSpace.inverseImageStructureSheafUnder f.toShHom))
        (Opposite.op U)).comap (affinePolynomialAlgHom f e) := by
  intro p hp
  change ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.map
    ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
    (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).hom.app
      (Opposite.op U)).hom (affinePolynomialMap f e p) = 0
  exact (DFunLike.congr_fun (affinePolynomialMap_evaluation f e) p).trans hp

/-- The image of the top open under the canonical affine presentation of `U` is `U`. -/
theorem affineImageTop
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ''ᵁ (⊤ : (Spec (CommRingCat.of Γ(X, U))).Opens) = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]

/-- Transport a section on `U` to a global section of its restriction along `hU.fromSpec`. -/
@[no_expose]
noncomputable def affineSectionAtTop
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (M : X.Modules) (x : Γ(M, U)) : Γ(M.restrict hU.fromSpec, ⊤) :=
  (M.restrictAppIso hU.fromSpec ⊤).inv
    (M.presheaf.map (eqToHom (affineImageTop hU)).op x)

set_option backward.isDefEq.respectTransparency false in
/-- Transport to the affine spectrum preserves the canonical section-ring scalar action. -/
theorem affineSectionAtTop_smul {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (M : X.Modules) (r : Γ(X, U)) (x : Γ(M, U)) :
    affineSectionAtTop hU M (r • x) = r • affineSectionAtTop hU M x := by
  have hc : X.presheaf.map (eqToHom (affineImageTop hU)).op ≫
      (hU.fromSpec.appIso ⊤).hom = (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE,
      hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    simp
  unfold affineSectionAtTop
  rw [Scheme.Modules.map_smul]
  rw [Scheme.Modules.smul_restrictAppIso_inv_apply, Scheme.Modules.smul_Spec_def]
  congr 1
  have hid : (TopologicalSpace.Opens.leTop (⊤ : (Spec (CommRingCat.of Γ(X, U))).Opens)).op =
      𝟙 (Opposite.op (⊤ : (Spec (CommRingCat.of Γ(X, U))).Opens)) := Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id]
  exact congrArg (fun k ↦ k.hom r) hc

/-- Transporting sections to the affine spectrum commutes with module morphisms. -/
theorem affineSectionAtTop_naturality {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {M N : X.Modules} (g : M ⟶ N) (x : Γ(M, U)) :
    ((Scheme.Modules.restrictFunctor hU.fromSpec).map g).val.app (Opposite.op ⊤)
      (affineSectionAtTop hU M x) =
    affineSectionAtTop hU N (g.val.app (Opposite.op U) x) := by
  unfold affineSectionAtTop
  exact PresheafOfModules.naturality_apply g.val (eqToHom (affineImageTop hU)).op x

/-- The canonical conormal section attached to an element of the lifted affine conormal
module. -/
@[no_expose]
noncomputable def affineConormalSection
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V)
    (x : ((CommRingCat.Hom.naiveCotangent
      (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat).X (-1)) :
    Γ((Scheme.Modules.restrictFunctor hU.fromSpec).obj
      ((RingedSpace.naiveCotangent f.toShHom).X (-1)), ⊤) :=
  -- Local instance justification (defeq pin): the algebraic naive-cotangent component uses exactly the algebra structure induced by `sectionsMapAlong`.
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.sectionsMapAlong V U e).toAlgebra
  let K := CommRingCat.Hom.naiveCotangent
    (CommRingCat.ofHom (f.sectionsMapAlong V U e))
  let P := (Algebra.Generators.self Γ(Y, V) Γ(X, U)).toExtension
  affineSectionAtTop hU ((RingedSpace.naiveCotangent f.toShHom).X (-1))
    ((conormalSourcePresheafUnit
        (CategoryTheory.Sheaf.FreeAlgebra.Presentation.map
          ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
          (RingedSpace.inverseImageStructureSheafUnder f.toShHom))).app (Opposite.op U)
      (Ideal.mapCotangent (RingHom.ker (affineEvaluation f e))
        (conormalIdeal
          (CategoryTheory.Sheaf.FreeAlgebra.Presentation.map
            ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
            (RingedSpace.inverseImageStructureSheafUnder f.toShHom))
          (Opposite.op U))
        (affinePolynomialAlgHom f e) (affinePolynomialMap_mem_conormalIdeal f e)
        ((Algebra.Extension.NaiveCotangent.liftEquiv P
          (((K.extendXIso embeddingDownNat rfl).hom ≫
            (Algebra.Extension.NaiveCotangent.componentOneIso P).hom) x)).val)))

/-- The affine conormal-section construction preserves zero. -/
theorem affineConormalSection_zero
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    affineConormalSection f hU e 0 = 0 := by
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.sectionsMapAlong V U e).toAlgebra
  let K := CommRingCat.Hom.naiveCotangent
    (CommRingCat.ofHom (f.sectionsMapAlong V U e))
  let P := (Algebra.Generators.self Γ(Y, V) Γ(X, U)).toExtension
  let α := CategoryTheory.Sheaf.FreeAlgebra.Presentation.map
    ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
    (RingedSpace.inverseImageStructureSheafUnder f.toShHom)
  let M : X.Modules := (RingedSpace.naiveCotangent f.toShHom).X (-1)
  let t := (K.extendXIso embeddingDownNat (show embeddingDownNat.f 1 = (-1 : ℤ) from rfl)).hom ≫
    (Algebra.Extension.NaiveCotangent.componentOneIso P).hom
  let q := Ideal.mapCotangent (RingHom.ker (affineEvaluation f e))
    (conormalIdeal α (Opposite.op U)) (affinePolynomialAlgHom f e)
    (affinePolynomialMap_mem_conormalIdeal f e)
  let g : (K.extend embeddingDownNat).X (-1) →+
      Γ(M.restrict hU.fromSpec, ⊤) :=
    (M.restrictAppIso hU.fromSpec ⊤).inv.hom.comp
      ((M.presheaf.map (eqToHom (affineImageTop hU)).op).hom.comp
        (((conormalSourcePresheafUnit α).app (Opposite.op U)).hom.toAddMonoidHom.comp
          (q.toAddMonoidHom.comp
            ((Algebra.Extension.cotangentEquivCotangentKer (P := P)).toAddEquiv.toAddMonoidHom.comp
              ((Algebra.Extension.NaiveCotangent.liftEquiv P).toAddEquiv.toAddMonoidHom.comp
                t.hom.toAddMonoidHom)))))
  exact g.map_zero

/-- The affine conormal-section construction preserves addition. -/
theorem affineConormalSection_add
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V)
    (x y : ((CommRingCat.Hom.naiveCotangent
      (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat).X (-1)) :
    affineConormalSection f hU e (x + y) =
      affineConormalSection f hU e x + affineConormalSection f hU e y := by
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.sectionsMapAlong V U e).toAlgebra
  let K := CommRingCat.Hom.naiveCotangent
    (CommRingCat.ofHom (f.sectionsMapAlong V U e))
  let P := (Algebra.Generators.self Γ(Y, V) Γ(X, U)).toExtension
  let α := CategoryTheory.Sheaf.FreeAlgebra.Presentation.map
    ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
    (RingedSpace.inverseImageStructureSheafUnder f.toShHom)
  let M : X.Modules := (RingedSpace.naiveCotangent f.toShHom).X (-1)
  let t := (K.extendXIso embeddingDownNat (show embeddingDownNat.f 1 = (-1 : ℤ) from rfl)).hom ≫
    (Algebra.Extension.NaiveCotangent.componentOneIso P).hom
  let q := Ideal.mapCotangent (RingHom.ker (affineEvaluation f e))
    (conormalIdeal α (Opposite.op U)) (affinePolynomialAlgHom f e)
    (affinePolynomialMap_mem_conormalIdeal f e)
  let g : (K.extend embeddingDownNat).X (-1) →+
      Γ(M.restrict hU.fromSpec, ⊤) :=
    (M.restrictAppIso hU.fromSpec ⊤).inv.hom.comp
      ((M.presheaf.map (eqToHom (affineImageTop hU)).op).hom.comp
        (((conormalSourcePresheafUnit α).app (Opposite.op U)).hom.toAddMonoidHom.comp
          (q.toAddMonoidHom.comp
            ((Algebra.Extension.cotangentEquivCotangentKer (P := P)).toAddEquiv.toAddMonoidHom.comp
              ((Algebra.Extension.NaiveCotangent.liftEquiv P).toAddEquiv.toAddMonoidHom.comp
                t.hom.toAddMonoidHom)))))
  exact g.map_add x y

private theorem affineMapCotangent_smul {R : Type*} {A : Type*} {B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (I : Ideal A) (J : Ideal B)
    (g : A →ₐ[R] B) (h : I ≤ J.comap g) (a : A) (x : I.Cotangent) :
    Ideal.mapCotangent I J g h (a • x) = g a • Ideal.mapCotangent I J g h x := by
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
  rw [← I.toCotangent.map_smul, Ideal.mapCotangent_toCotangent,
    Ideal.mapCotangent_toCotangent, ← J.toCotangent.map_smul]
  congr 1
  ext
  exact map_mul g a x

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine conormal-section construction is linear over `Γ(X, U)`. -/
theorem affineConormalSection_smul
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) (r : Γ(X, U))
    (x : ((CommRingCat.Hom.naiveCotangent
      (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat).X (-1)) :
    affineConormalSection f hU e (r • x) =
      r • affineConormalSection f hU e x := by
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.sectionsMapAlong V U e).toAlgebra
  let K := CommRingCat.Hom.naiveCotangent
    (CommRingCat.ofHom (f.sectionsMapAlong V U e))
  let P := (Algebra.Generators.self Γ(Y, V) Γ(X, U)).toExtension
  let A := (TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf
  let B := RingedSpace.inverseImageStructureSheafUnder f.toShHom
  let α := CategoryTheory.Sheaf.FreeAlgebra.Presentation.map A B
  let M : X.Modules := (RingedSpace.naiveCotangent f.toShHom).X (-1)
  let Q : CommRingCat.{u} :=
    (CategoryTheory.Sheaf.FreeAlgebra.Presentation.underlying A B).obj.obj (Opposite.op U)
  let I : Ideal (MvPolynomial Γ(X, U) Γ(Y, V)) := RingHom.ker (affineEvaluation f e)
  let J : Ideal Q := conormalIdeal α (Opposite.op U)
  let g : MvPolynomial Γ(X, U) Γ(Y, V) →ₐ[ℤ] Q := affinePolynomialAlgHom f e
  have hIJ : I ≤ J.comap g := affinePolynomialMap_mem_conormalIdeal f e
  let q : I.Cotangent →ₗ[ℤ] J.Cotangent := Ideal.mapCotangent I J g hIJ
  let ev : Q →+* Γ(X, U) := (α.hom.app (Opposite.op U)).hom
  let t := (K.extendXIso embeddingDownNat (show embeddingDownNat.f 1 = (-1 : ℤ) from rfl)).hom ≫
    (Algebra.Extension.NaiveCotangent.componentOneIso P).hom
  let z (x : (K.extend embeddingDownNat).X (-1)) : P.Cotangent :=
    (Algebra.Extension.NaiveCotangent.liftEquiv P) (t.hom x)
  let w (x : (K.extend embeddingDownNat).X (-1)) : I.Cotangent := (z x).val
  have hz : z (r • x) = r • z x := by
    dsimp only [z]
    rw [map_smul, map_smul]
  have hw : w (r • x) = (MvPolynomial.X r : MvPolynomial Γ(X, U) Γ(Y, V)) • w x := by
    have h₁ := congrArg (fun y : P.Cotangent ↦ y.val) hz
    have h₂ := Algebra.Extension.Cotangent.val_smul (P := P) r (z x)
    exact h₁.trans h₂
  have hgen : ev (g (MvPolynomial.X r)) = r :=
    (DFunLike.congr_fun (affinePolynomialMap_evaluation f e) (MvPolynomial.X r)).trans
      (MvPolynomial.eval₂Hom_X' (f.sectionsMapAlong V U e) id r)
  let η : J.Cotangent → Γ(M, U) :=
    fun y ↦ ((conormalSourcePresheafUnit α).app (Opposite.op U)).hom y
  let scale : Γ(X, U) → Γ(M, U) → Γ(M, U) := fun a y ↦ (M.smul a).hom y
  have hη (a : Q) (y : J.Cotangent) : η (a • y) = scale (ev a) (η y) := by
    have h := ((conormalSourcePresheafUnit α).app (Opposite.op U)).hom.map_smul a y
    exact h.trans (ModuleCat.restrictScalars.smul_def ev
      (M := M.val.obj (Opposite.op U)) a (η y))
  have hh : η (q (w (r • x))) = scale r (η (q (w x))) := by
    calc
      _ = η (q ((MvPolynomial.X r : MvPolynomial Γ(X, U) Γ(Y, V)) • w x)) :=
        congrArg (fun y : I.Cotangent ↦ η (q y)) hw
      _ = η (g (MvPolynomial.X r) • q (w x)) :=
        congrArg η (affineMapCotangent_smul (R := ℤ) I J g hIJ (MvPolynomial.X r) (w x))
      _ = scale (ev (g (MvPolynomial.X r))) (η (q (w x))) := hη _ _
      _ = scale r (η (q (w x))) := congrArg (fun a : Γ(X, U) ↦ scale a (η (q (w x)))) hgen
  change affineSectionAtTop hU M (η (q (w (r • x)))) =
    r • affineSectionAtTop hU M (η (q (w x)))
  have hs := Scheme.Modules.smul_apply (M := M) (U := U) r (η (q (w x)))
  exact (congrArg (affineSectionAtTop hU M) hh).trans
    ((congrArg (affineSectionAtTop hU M) hs).trans
      (affineSectionAtTop_smul hU M r (η (q (w x)))))

/-- The map on affine sections defining the conormal component. -/
@[no_expose]
noncomputable def affineConormalAddHom
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).obj
        (((CommRingCat.Hom.naiveCotangent
          (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat).X (-1)) ⟶
      (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).obj
        ((moduleSpecΓFunctor (R := Γ(X, U))).obj
          ((((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
            (RingedSpace.naiveCotangent f.toShHom)).X (-1))) :=
  AddCommGrpCat.ofHom
    { toFun := affineConormalSection f hU e
      map_zero' := affineConormalSection_zero f hU e
      map_add' := affineConormalSection_add f hU e
    }

/-- The additive conormal-section map respects the transported affine scalar actions. -/
theorem affineConormalAddHom_smul
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) (r : Γ(X, U)) :
    affineConormalAddHom f hU e ≫
        ((moduleSpecΓFunctor (R := Γ(X, U))).obj
          ((((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
            (RingedSpace.naiveCotangent f.toShHom)).X (-1))).smul r =
      (((CommRingCat.Hom.naiveCotangent
        (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat).X (-1)).smul r ≫
        affineConormalAddHom f hU e := by
  apply AddCommGrpCat.ext
  intro x
  exact (affineConormalSection_smul f hU e r x).symm

/-- The conormal-section map as a morphism of modules over `Γ(X, U)`. -/
@[no_expose]
noncomputable def affineConormalSectionsMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    ((CommRingCat.Hom.naiveCotangent
      (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat).X (-1) ⟶
      (moduleSpecΓFunctor (R := Γ(X, U))).obj
        ((((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
          (RingedSpace.naiveCotangent f.toShHom)).X (-1)) :=
  ModuleCat.homMk (affineConormalAddHom f hU e)
    (affineConormalAddHom_smul f hU e)

/-- The canonical conormal component of the affine comparison. -/
noncomputable def affineConormalMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    (((tilde.functor (CommRingCat.of Γ(X, U))).mapHomologicalComplex (up ℤ)).obj
      ((CommRingCat.Hom.naiveCotangent
        (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat)).X (-1) ⟶
      (((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
        (RingedSpace.naiveCotangent f.toShHom)).X (-1) :=
  (tilde.adjunction.homEquiv _ _).symm
    (affineConormalSectionsMap f hU e)

/-- The canonical degree-zero section associated to an affine coordinate. -/
@[no_expose]
noncomputable def affineDifferentialsSection
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens}
    (hU : IsAffineOpen U) (a : Γ(X, U)) :
    Γ((Scheme.Modules.restrictFunctor hU.fromSpec).obj
      ((RingedSpace.naiveCotangent f.toShHom).X 0), ⊤) :=
  affineSectionAtTop hU ((RingedSpace.naiveCotangent f.toShHom).X 0)
    (((extendRestrictAdj
      (CategoryTheory.Sheaf.FreeAlgebra.Presentation.map
        ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
        (RingedSpace.inverseImageStructureSheafUnder f.toShHom))).unit.app
          Ω(CategoryTheory.Sheaf.FreeAlgebra.Presentation.base
            ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
            (RingedSpace.inverseImageStructureSheafUnder f.toShHom))).val.app
              (Opposite.op U)
      (((relativeDifferential
        (CategoryTheory.Sheaf.FreeAlgebra.Presentation.base
          ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
          (RingedSpace.inverseImageStructureSheafUnder f.toShHom))).app
            (Opposite.op U)).d
        ((CategoryTheory.Sheaf.FreeAlgebra.Presentation.generator
          ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
          (RingedSpace.inverseImageStructureSheafUnder f.toShHom)).hom.app
            (Opposite.op U) a)))

/-- The additive map on affine sections defining the differential component. -/
@[no_expose]
noncomputable def affineDifferentialsAddHom
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).obj
        ((CommRingCat.Hom.naiveCotangent
          (CommRingCat.ofHom (f.sectionsMapAlong V U e))).X 0) ⟶
      (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).obj
        ((moduleSpecΓFunctor (R := Γ(X, U))).obj
          ((((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
            (RingedSpace.naiveCotangent f.toShHom)).X 0)) :=
  -- Local instance justification (defeq pin): the canonical coordinate basis is defined using the same algebra structure that `CommRingCat.Hom.naiveCotangent` installs internally.
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.sectionsMapAlong V U e).toAlgebra
  let G := Algebra.Generators.self Γ(Y, V) Γ(X, U)
  let N := (moduleSpecΓFunctor (R := Γ(X, U))).obj
    ((((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
      (RingedSpace.naiveCotangent f.toShHom)).X 0)
  -- Local instance justification (defeq pin): use the module structure carried by the global-sections functor as the codomain structure for the basis-defined linear map.
  letI : Module Γ(X, U) N := N.isModule
  let φ : G.toExtension.CotangentSpace →ₗ[Γ(X, U)] N :=
    G.cotangentSpaceBasis.constr Γ(X, U)
      (fun a ↦ (affineDifferentialsSection f hU a : N))
  (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).map
      (Algebra.Extension.NaiveCotangent.componentZeroIso G.toExtension).hom ≫
    AddCommGrpCat.ofHom φ.toAddHom

/-- The additive differential-section map respects the transported affine scalar actions. -/
theorem affineDifferentialsAddHom_smul
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) (r : Γ(X, U)) :
    affineDifferentialsAddHom f hU e ≫
        ((moduleSpecΓFunctor (R := Γ(X, U))).obj
          ((((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
            (RingedSpace.naiveCotangent f.toShHom)).X 0)).smul r =
      ((CommRingCat.Hom.naiveCotangent
        (CommRingCat.ofHom (f.sectionsMapAlong V U e))).X 0).smul r ≫
        affineDifferentialsAddHom f hU e := by
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.sectionsMapAlong V U e).toAlgebra
  let G := Algebra.Generators.self Γ(Y, V) Γ(X, U)
  let N := (moduleSpecΓFunctor (R := Γ(X, U))).obj
    ((((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
      (RingedSpace.naiveCotangent f.toShHom)).X 0)
  letI : Module Γ(X, U) N := N.isModule
  let φ : G.toExtension.CotangentSpace →ₗ[Γ(X, U)] N :=
    G.cotangentSpaceBasis.constr Γ(X, U)
      (fun a ↦ (affineDifferentialsSection f hU a : N))
  apply AddCommGrpCat.ext
  intro x
  let x' : G.toExtension.CotangentSpace := x
  change r • φ x' = φ (r • x')
  exact (φ.map_smul r x').symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine differential comparison carries the differential of a polynomial to the
differential of its image in the canonical sheaf presentation. -/
theorem affineDifferentialsAddHom_one_tmul {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    letI : Algebra Γ(Y, V) Γ(X, U) := (f.sectionsMapAlong V U e).toAlgebra
    ∀ p : MvPolynomial Γ(X, U) Γ(Y, V),
      affineDifferentialsAddHom f hU e
        (1 ⊗ₜ KaehlerDifferential.D Γ(Y, V) (MvPolynomial Γ(X, U) Γ(Y, V)) p) =
      affineSectionAtTop hU ((RingedSpace.naiveCotangent f.toShHom).X 0)
        (((extendRestrictAdj
          (FreeAlgebra.Presentation.map
            ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
            (RingedSpace.inverseImageStructureSheafUnder f.toShHom))).unit.app
          Ω(FreeAlgebra.Presentation.base
            ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
            (RingedSpace.inverseImageStructureSheafUnder f.toShHom))).val.app (Opposite.op U)
          (((relativeDifferential (FreeAlgebra.Presentation.base
            ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
            (RingedSpace.inverseImageStructureSheafUnder f.toShHom))).app (Opposite.op U)).d
              (affinePolynomialMap f e p))) := by
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.sectionsMapAlong V U e).toAlgebra
  let A := (TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf
  let B := RingedSpace.inverseImageStructureSheafUnder f.toShHom
  let α := FreeAlgebra.Presentation.map A B
  let β := FreeAlgebra.Presentation.base A B
  let G := Algebra.Generators.self Γ(Y, V) Γ(X, U)
  let P := G.toExtension
  let M : X.Modules := (RingedSpace.naiveCotangent f.toShHom).X 0
  let N := (moduleSpecΓFunctor (R := Γ(X, U))).obj (M.restrict hU.fromSpec)
  letI : Module Γ(X, U) N := N.isModule
  letI : Module P.Ring N := Module.compHom N (algebraMap P.Ring Γ(X, U))
  letI : IsScalarTower P.Ring Γ(X, U) N := IsScalarTower.of_compHom P.Ring Γ(X, U) N
  letI : Module Γ(Y, V) N := Module.compHom N (algebraMap Γ(Y, V) P.Ring)
  letI : IsScalarTower Γ(Y, V) P.Ring N := IsScalarTower.of_compHom Γ(Y, V) P.Ring N
  let q₀ := ((extendRestrictAdj α).unit.app Ω(β)).val.app (Opposite.op U)
  let q : (relativeDifferentials β).val.obj (Opposite.op U) → N :=
    fun z ↦ affineSectionAtTop hU M (q₀ z)
  let δ := (relativeDifferential β).app (Opposite.op U)
  have hqa (z z' : (relativeDifferentials β).val.obj (Opposite.op U)) :
      q (z + z') = q z + q z' := by
    dsimp [q, affineSectionAtTop]
    simp only [map_add]
  have hqz : q 0 = 0 := by
    dsimp [q, affineSectionAtTop]
    simp only [map_zero]
  have hs (p : P.Ring) (z : (relativeDifferentials β).val.obj (Opposite.op U)) :
      q (affinePolynomialMap f e p • z) = p • q z := by
    have h := q₀.hom.map_smul (affinePolynomialMap f e p) z
    have hev : α.hom.app (Opposite.op U) (affinePolynomialMap f e p) =
        algebraMap P.Ring Γ(X, U) p :=
      DFunLike.congr_fun (affinePolynomialMap_evaluation f e) p
    have h' : (q₀ (affinePolynomialMap f e p • z) : Γ(M, U)) =
        (M.smul (algebraMap P.Ring Γ(X, U) p)).hom (q₀ z) := by
      exact h.trans ((ModuleCat.restrictScalars.smul_def
        (α.hom.app (Opposite.op U)).hom
        (M := M.val.obj (Opposite.op U)) _ _).trans
          (congrArg (fun r ↦ (M.smul r).hom (q₀ z)) hev))
    exact (congrArg (affineSectionAtTop hU M) h').trans
      ((congrArg (affineSectionAtTop hU M) (Scheme.Modules.smul_apply (M := M) _ _)).trans
        (affineSectionAtTop_smul hU M _ _))
  have hc (a : Γ(Y, V)) : δ.d (affinePolynomialMap f e (MvPolynomial.C a)) = 0 := by
    rw [affinePolynomialMap_C]
    exact δ.d_map _
  let D₂ : Derivation Γ(Y, V) P.Ring N :=
    { toFun := fun p ↦ q (δ.d (affinePolynomialMap f e p))
      map_add' := by
        intro p r
        simp only [map_add, ModuleCat.Derivation.d_add, hqa]
      map_smul' := by
        intro a p
        rw [Algebra.smul_def, map_mul, ModuleCat.Derivation.d_mul, hqa]
        change q (affinePolynomialMap f e (MvPolynomial.C a) •
          δ.d (affinePolynomialMap f e p)) +
            q (affinePolynomialMap f e p • δ.d (affinePolynomialMap f e (MvPolynomial.C a))) = _
        rw [hc, smul_zero, hqz, add_zero]
        exact hs (algebraMap Γ(Y, V) P.Ring a) (δ.d (affinePolynomialMap f e p))
      map_one_eq_zero' := by
        change q (δ.d (affinePolynomialMap f e 1)) = 0
        simpa only [map_one] using (congrArg q (hc 1)).trans hqz
      leibniz' := by
        intro p r
        change q (δ.d (affinePolynomialMap f e (p * r))) =
          p • q (δ.d (affinePolynomialMap f e r)) + r • q (δ.d (affinePolynomialMap f e p))
        simp only [map_mul, ModuleCat.Derivation.d_mul, hqa, hs] }
  letI : Module (MvPolynomial Γ(X, U) Γ(Y, V)) N := (inferInstance : Module P.Ring N)
  letI : IsScalarTower Γ(Y, V) (MvPolynomial Γ(X, U) Γ(Y, V)) N :=
    (inferInstance : IsScalarTower Γ(Y, V) P.Ring N)
  let L : P.CotangentSpace →ₗ[Γ(X, U)] N :=
    G.cotangentSpaceBasis.constr Γ(X, U) (fun a ↦ (affineDifferentialsSection f hU a : N))
  have hD : (L.restrictScalars P.Ring).compDer
      ((TensorProduct.mk P.Ring Γ(X, U) _ 1).compDer (KaehlerDifferential.D Γ(Y, V) P.Ring)) = D₂ := by
    apply MvPolynomial.derivation_ext
    intro x
    change L (1 ⊗ₜ KaehlerDifferential.D Γ(Y, V) P.Ring (MvPolynomial.X x)) =
      q (δ.d (affinePolynomialMap f e (MvPolynomial.X x)))
    calc
      _ = L (G.cotangentSpaceBasis x) :=
        congrArg L (G.cotangentSpaceBasis_apply x).symm
      _ = affineDifferentialsSection f hU x := G.cotangentSpaceBasis.constr_basis _ _ x
      _ = _ := congrArg (fun z ↦ q (δ.d z)) (MvPolynomial.eval₂Hom_X' _ _ x).symm
  intro p
  exact Derivation.congr_fun hD p

/-- The map on affine sections defining the differential component. -/
@[no_expose]
noncomputable def affineDifferentialsSectionsMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    ((CommRingCat.Hom.naiveCotangent
      (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat).X 0 ⟶
      (moduleSpecΓFunctor (R := Γ(X, U))).obj
        ((((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
          (RingedSpace.naiveCotangent f.toShHom)).X 0) :=
  let K := CommRingCat.Hom.naiveCotangent
    (CommRingCat.ofHom (f.sectionsMapAlong V U e))
  (K.extendXIso embeddingDownNat
      (show embeddingDownNat.f 0 = (0 : ℤ) from rfl)).hom ≫
    ModuleCat.homMk (affineDifferentialsAddHom f hU e)
      (affineDifferentialsAddHom_smul f hU e)

/-- The canonical differential component of the affine comparison. -/
noncomputable def affineDifferentialsMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    (((tilde.functor (CommRingCat.of Γ(X, U))).mapHomologicalComplex (up ℤ)).obj
      ((CommRingCat.Hom.naiveCotangent
        (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat)).X 0 ⟶
      (((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
        (RingedSpace.naiveCotangent f.toShHom)).X 0 :=
  (tilde.adjunction.homEquiv _ _).symm
    (affineDifferentialsSectionsMap f hU e)

private theorem affineExtendDifferential
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (P : Algebra.Extension.{u} R S) :
    ((Algebra.Extension.NaiveCotangent.complex P).extend embeddingDownNat).d (-1) 0 ≫
      ((Algebra.Extension.NaiveCotangent.complex P).extendXIso embeddingDownNat
        (show embeddingDownNat.f 0 = (0 : ℤ) from rfl)).hom =
    ((Algebra.Extension.NaiveCotangent.complex P).extendXIso embeddingDownNat
      (show embeddingDownNat.f 1 = (-1 : ℤ) from rfl)).hom ≫
        ModuleCat.ofHom (P.cotangentComplex ∘ₗ
          (Algebra.Extension.NaiveCotangent.liftEquiv P).toLinearMap) := by
  rw [HomologicalComplex.extend_d_eq _ embeddingDownNat
    (show embeddingDownNat.f 1 = (-1 : ℤ) from rfl)
    (show embeddingDownNat.f 0 = (0 : ℤ) from rfl)]
  have hd : (Algebra.Extension.NaiveCotangent.complex P).d 1 0 =
      ModuleCat.ofHom (P.cotangentComplex ∘ₗ
        (Algebra.Extension.NaiveCotangent.liftEquiv P).toLinearMap) :=
    ChainComplex.mk'_d_1_0 _ _ _ _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hd]
  rfl

private theorem affineAlgebraicDifferential_two_one
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (P : Algebra.Extension.{u} R S) :
    ((Algebra.Extension.NaiveCotangent.complex P).extend embeddingDownNat).d (-2) (-1) = 0 := by
  rw [HomologicalComplex.extend_d_eq _ embeddingDownNat
    (show embeddingDownNat.f 2 = (-2 : ℤ) from rfl)
    (show embeddingDownNat.f 1 = (-1 : ℤ) from rfl)]
  have hd : (Algebra.Extension.NaiveCotangent.complex P).d 2 1 = 0 := by
    change (Algebra.Extension.NaiveCotangent.complex P).d (0 + 2) (0 + 1) = 0
    rw [Algebra.Extension.NaiveCotangent.complex, ChainComplex.mk'_d]
    exact comp_zero
  rw [hd, zero_comp, comp_zero]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two affine section maps commute with the conormal differential. -/
theorem affineConormalSectionsMap_comm {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    affineConormalSectionsMap f hU e ≫
      (moduleSpecΓFunctor (R := Γ(X, U))).map
        ((Scheme.Modules.restrictFunctor hU.fromSpec).map
          ((RingedSpace.naiveCotangent f.toShHom).d (-1) 0)) =
    ((CommRingCat.Hom.naiveCotangent
      (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat).d (-1) 0 ≫
      affineDifferentialsSectionsMap f hU e := by
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.sectionsMapAlong V U e).toAlgebra
  let K := CommRingCat.Hom.naiveCotangent (CommRingCat.ofHom (f.sectionsMapAlong V U e))
  let P := (Algebra.Generators.self Γ(Y, V) Γ(X, U)).toExtension
  let A := (TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf
  let B := RingedSpace.inverseImageStructureSheafUnder f.toShHom
  let α := FreeAlgebra.Presentation.map A B
  let β := FreeAlgebra.Presentation.base A B
  let M₁ : X.Modules := (RingedSpace.naiveCotangent f.toShHom).X (-1)
  let M₀ : X.Modules := (RingedSpace.naiveCotangent f.toShHom).X 0
  let η := (conormalSourcePresheafUnit α).app (Opposite.op U)
  let q := Ideal.mapCotangent (RingHom.ker (affineEvaluation f e))
    (conormalIdeal α (Opposite.op U)) (affinePolynomialAlgHom f e)
    (affinePolynomialMap_mem_conormalIdeal f e)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let z : P.Cotangent := (Algebra.Extension.NaiveCotangent.liftEquiv P)
    (((K.extendXIso embeddingDownNat (show embeddingDownNat.f 1 = (-1 : ℤ) from rfl)).hom ≫
      (Algebra.Extension.NaiveCotangent.componentOneIso P).hom) x)
  obtain ⟨p, hp⟩ := Algebra.Extension.Cotangent.mk_surjective (P := P) z
  have hz : q z.val = (conormalIdeal α (Opposite.op U)).toCotangent
      ⟨affinePolynomialMap f e p.1, affinePolynomialMap_mem_conormalIdeal f e p.2⟩ := by
    rw [← hp]
    change Ideal.mapCotangent (RingHom.ker (affineEvaluation f e))
      (conormalIdeal α (Opposite.op U)) (affinePolynomialAlgHom f e)
      (affinePolynomialMap_mem_conormalIdeal f e)
      ((RingHom.ker (affineEvaluation f e)).toCotangent ⟨p.1, p.2⟩) = _
    exact Ideal.mapCotangent_toCotangent _ _ _ _ _
  have hd : (RingedSpace.naiveCotangent f.toShHom).d (-1) 0 = conormalMap β α :=
    SheafOfModules.RingedSite.NaiveCotangent.d_negOne_zero A B
  have hl :
      ((moduleSpecΓFunctor (R := Γ(X, U))).map
        ((Scheme.Modules.restrictFunctor hU.fromSpec).map
          ((RingedSpace.naiveCotangent f.toShHom).d (-1) 0)))
        (affineConormalSectionsMap f hU e x) =
      affineSectionAtTop hU M₀
        (((extendRestrictAdj α).unit.app Ω(β)).val.app (Opposite.op U)
          (((relativeDifferential β).app (Opposite.op U)).d (affinePolynomialMap f e p.1))) := by
    change ((Scheme.Modules.restrictFunctor hU.fromSpec).map
      ((RingedSpace.naiveCotangent f.toShHom).d (-1) 0)).val.app (Opposite.op ⊤)
      (affineSectionAtTop hU M₁ (η (q z.val))) = _
    rw [affineSectionAtTop_naturality]
    change affineSectionAtTop hU M₀
      (((RingedSpace.naiveCotangent f.toShHom).d (-1) 0).val.app (Opposite.op U)
        (η (q z.val))) = _
    rw [hd, hz]
    exact congrArg (affineSectionAtTop hU M₀)
      (conormalMap_presheafUnit_toCotangent β α (Opposite.op U)
        ⟨affinePolynomialMap f e p.1, affinePolynomialMap_mem_conormalIdeal f e p.2⟩)
  have hr :
      affineDifferentialsSectionsMap f hU e ((K.extend embeddingDownNat).d (-1) 0 x) =
        affineDifferentialsAddHom f hU e (P.cotangentComplex z) := by
    change (((K.extend embeddingDownNat).d (-1) 0 ≫
      (K.extendXIso embeddingDownNat (show embeddingDownNat.f 0 = (0 : ℤ) from rfl)).hom) ≫
      ModuleCat.homMk (affineDifferentialsAddHom f hU e)
        (affineDifferentialsAddHom_smul f hU e)) x = _
    rw [affineExtendDifferential P]
    rfl
  exact hl.trans ((affineDifferentialsAddHom_one_tmul f hU e p.1).symm.trans
    ((congrArg (fun w ↦ affineDifferentialsAddHom f hU e w)
      ((Algebra.Extension.cotangentComplex_mk (P := P) p).symm.trans
        (congrArg P.cotangentComplex hp))).trans hr.symm))

set_option backward.isDefEq.respectTransparency false in
/-- The affine conormal square obtained from its sectionwise square by tilde adjunction. -/
theorem affineConormalMap_comm {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    affineConormalMap f hU e ≫
      (Scheme.Modules.restrictFunctor hU.fromSpec).map
        ((RingedSpace.naiveCotangent f.toShHom).d (-1) 0) =
    (tilde.functor (CommRingCat.of Γ(X, U))).map
      (((CommRingCat.Hom.naiveCotangent
        (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat).d (-1) 0) ≫
      affineDifferentialsMap f hU e := by
  exact (tilde.adjunction.homEquiv_naturality_right_square
    (((CommRingCat.Hom.naiveCotangent
      (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat).d (-1) 0)
    (affineDifferentialsSectionsMap f hU e) (affineConormalSectionsMap f hU e)
    ((Scheme.Modules.restrictFunctor hU.fromSpec).map
      ((RingedSpace.naiveCotangent f.toShHom).d (-1) 0))
    (affineConormalSectionsMap_comm f hU e).symm).symm

/-- The explicit components of the affine comparison, supported in degrees `-1` and `0`. -/
@[no_expose]
noncomputable def affineComparisonComponent
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    ∀ n,
      (((tilde.functor (CommRingCat.of Γ(X, U))).mapHomologicalComplex (up ℤ)).obj
        ((CommRingCat.Hom.naiveCotangent
          (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat)).X n ⟶
      (((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
        (RingedSpace.naiveCotangent f.toShHom)).X n
  | Int.negSucc 0 => affineConormalMap f hU e
  | Int.ofNat 0 => affineDifferentialsMap f hU e
  | _ => 0

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two canonical affine components commute with the naive-cotangent differentials. -/
theorem affineComparisonComponent_comm
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V)
    (i j : ℤ) (_ : (up ℤ).Rel i j) :
    affineComparisonComponent f hU e i ≫
        (((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
          (RingedSpace.naiveCotangent f.toShHom)).d i j =
      (((tilde.functor (CommRingCat.of Γ(X, U))).mapHomologicalComplex (up ℤ)).obj
        ((CommRingCat.Hom.naiveCotangent
          (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat)).d i j ≫
        affineComparisonComponent f hU e j := by
  rename_i hij
  have hj : i + 1 = j := hij
  subst j
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.sectionsMapAlong V U e).toAlgebra
  let P := (Algebra.Generators.self Γ(Y, V) Γ(X, U)).toExtension
  let K := Algebra.Extension.NaiveCotangent.complex P
  rcases i with n | n
  · cases n with
    | zero =>
      change affineDifferentialsMap f hU e ≫
        (Scheme.Modules.restrictFunctor hU.fromSpec).map
          ((RingedSpace.naiveCotangent f.toShHom).d 0 1) = _ ≫ 0
      have hd : (RingedSpace.naiveCotangent f.toShHom).d 0 1 = 0 :=
        SheafOfModules.RingedSite.NaiveCotangent.Presentation.degreeZeroSc_g
          (FreeAlgebra.Presentation.base
            ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
            (RingedSpace.inverseImageStructureSheafUnder f.toShHom))
          (FreeAlgebra.Presentation.map
            ((TopCat.Sheaf.pullback CommRingCat.{u} f.toShHom.hom.base).obj Y.sheaf)
            (RingedSpace.inverseImageStructureSheafUnder f.toShHom))
      rw [hd, Functor.map_zero, comp_zero, comp_zero]
    | succ n =>
      have hj : (Int.ofNat (n + 1) : ℤ) + 1 = Int.ofNat (n + 2) := rfl
      rw [hj]
      change 0 ≫ _ = _ ≫ 0
      simp
  · cases n with
    | zero => exact affineConormalMap_comm f hU e
    | succ n =>
      cases n with
      | zero =>
        change 0 ≫ _ = (tilde.functor (CommRingCat.of Γ(X, U))).map
          ((K.extend embeddingDownNat).d (-2) (-1)) ≫ affineConormalMap f hU e
        have hd : (K.extend embeddingDownNat).d (-2) (-1) = 0 :=
          affineAlgebraicDifferential_two_one P
        rw [hd, Functor.map_zero, zero_comp, zero_comp]
      | succ n =>
        have hj : (Int.negSucc (n + 2) : ℤ) + 1 = Int.negSucc (n + 1) := by omega
        rw [hj]
        change 0 ≫ _ = _ ≫ 0
        simp

/-- The affine comparison from the tilde of the algebraic naive cotangent complex to the
restriction of the sheaf-level naive cotangent complex. -/
noncomputable def affineComparison
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
      ((tilde.functor (CommRingCat.of Γ(X, U))).mapHomologicalComplex (up ℤ)).obj
          ((CommRingCat.Hom.naiveCotangent
            (CommRingCat.ofHom (f.sectionsMapAlong V U e))).extend embeddingDownNat) ⟶
        ((Scheme.Modules.restrictFunctor hU.fromSpec).mapHomologicalComplex (up ℤ)).obj
          (RingedSpace.naiveCotangent f.toShHom) where
  f := affineComparisonComponent f hU e
  comm' := affineComparisonComponent_comm f hU e

/-- The degree `-1` component of the affine comparison. -/
lemma affineComparison_f_negOne
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    (affineComparison f hU e).f (-1) = affineConormalMap f hU e := by
  rfl

/-- The degree `0` component of the affine comparison. -/
lemma affineComparison_f_zero
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    (affineComparison f hU e).f 0 = affineDifferentialsMap f hU e := by
  rfl


end AlgebraicGeometry.Scheme.Hom.NaiveCotangent
