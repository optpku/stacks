module

public import Mathlib.Algebra.Homology.Double
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Transitivity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallySmooth.NaiveCotangent

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NaiveCotangent

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The augmentation of the conormal–differentials complex is induced in degree zero by
the canonical right arrow of the conormal sequence. No smoothness assumption is needed. -/
noncomputable def conormalDifferentialsAugmentation {X P Y : Scheme.{u}}
    (i : X ⟶ P) (g : P ⟶ Y) :
    HomologicalComplex.double (Conormal.Differentials.map i g)
        (ComplexShape.up_mk (-1) 0 (neg_add_cancel 1)) ⟶
      RingedSpace.NaiveCotangent.differentialsComplex (i ≫ g).toShHom :=
  HomologicalComplex.mkHomToSingle
    ((HomologicalComplex.doubleXIso₁ (Conormal.Differentials.map i g)
      (ComplexShape.up_mk (-1) 0 (neg_add_cancel 1)) (by omega)).hom ≫
        Conormal.Differentials.comparison i g)
    (by
      intro n hn
      have hn' : n = -1 := by
        change n + 1 = 0 at hn
        omega
      subst n
      rw [HomologicalComplex.double_d _ _ (by omega)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      change (HomologicalComplex.doubleXIso₀ (Conormal.Differentials.map i g)
          (ComplexShape.up_mk (-1) 0 (neg_add_cancel 1))).hom ≫
        (Conormal.Differentials.map i g ≫ Conormal.Differentials.comparison i g) = 0
      rw [Conormal.Differentials.map_comp_comparison, comp_zero])

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The degree-zero augmentation is precisely the canonical differential comparison,
after identifying the degree-zero term of the double complex. -/
theorem conormalDifferentialsAugmentation_f_zero {X P Y : Scheme.{u}}
    (i : X ⟶ P) (g : P ⟶ Y) :
    (conormalDifferentialsAugmentation i g).f 0 =
      (HomologicalComplex.doubleXIso₁ (Conormal.Differentials.map i g)
        (ComplexShape.up_mk (-1) 0 (neg_add_cancel 1)) (by omega)).hom ≫
      Conormal.Differentials.comparison i g ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (RingedSpace.Hom.differentials (i ≫ g).toShHom)).inv := by
  simp only [conormalDifferentialsAugmentation, HomologicalComplex.mkHomToSingle_f,
    Category.assoc]
  rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The canonical isomorphism for a formally smooth immersion presentation is characterized
by the polynomial refinement on all sections of `i⁻¹𝒪_P`. The map from that refinement to
`NL(X/Y)` is the existing polynomial-presentation comparison followed by coefficient-source
transport. Its map to the conormal complex is induced by evaluation into `i⁻¹𝒪_P`.
The degree `-1` identification is the identity on the conormal sheaf, and the degree `0`
identification is the canonical pullback comparison. Thus the comparison is fixed by the
factorization, rather than merely by its effect on `H⁰`. The augmentation equation also
records compatibility with the canonical identification `H⁰(NL(X/Y)) = Ω(X/Y)`.

All isomorphisms here remain in a named proposition; no data are selected from this theorem. -/
theorem existsUnique_conormalDifferentialsIso_refinement {X P Y : Scheme.{u}}
    (i : X ⟶ P) (g : P ⟶ Y) [IsImmersion i] [FormallySmooth g] :
    let A := RingedSpace.NaiveCotangent.Tower.source i.toShHom g.toShHom
    let phi := RingedSpace.NaiveCotangent.Tower.first i.toShHom g.toShHom
    let psi := RingedSpace.NaiveCotangent.Tower.second i.toShHom
    let E := CategoryTheory.Sheaf.FreeAlgebra.Presentation.generators (Under.mk phi)
    let B := Under.mk (phi ≫ psi)
    let alpha := (CategoryTheory.sheafForget _).map psi
    let epsilon := CategoryTheory.Sheaf.FreeAlgebra.Presentation.map A (Under.mk phi)
    let pi := CategoryTheory.Sheaf.FreeAlgebra.evaluation B E alpha
    let K : CochainComplex X.Modules ℤ :=
      SheafOfModules.RingedSite.NaiveCotangent.Presentation.ofGenerators (A := A) (B := B) E alpha
    let S : CochainComplex X.Modules ℤ :=
      SheafOfModules.RingedSite.NaiveCotangent.Presentation.complex
        (C := TopologicalSpace.Opens X) (J := Opens.grothendieckTopology X) phi psi
    let Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules := DerivedCategory.Q
    let C : CochainComplex X.Modules ℤ := HomologicalComplex.double (Conormal.Differentials.map i g)
      (ComplexShape.up_mk (-1) 0 (neg_add_cancel 1))
    ∃! e : Q.obj (RingedSpace.naiveCotangent (i ≫ g).toShHom) ≅
        Q.obj C,
      e.hom ≫ Q.map (conormalDifferentialsAugmentation i g) =
          Q.map (RingedSpace.NaiveCotangent.augmentation (i ≫ g).toShHom) ∧
      ∃ (hb : CommSq (𝟙 A) (CategoryTheory.Sheaf.FreeAlgebra.base A E) phi epsilon)
        (ht : CommSq epsilon pi.right psi (𝟙 X.sheaf))
        (s : S ≅ C),
        s.hom.f (-1) =
            (HomologicalComplex.doubleXIso₀ (Conormal.Differentials.map i g)
              (ComplexShape.up_mk (-1) 0 (neg_add_cancel 1))).inv ∧
        s.hom.f 0 = (Conormal.Differentials.pullbackIso i g).inv ≫
            (HomologicalComplex.doubleXIso₁ (Conormal.Differentials.map i g)
              (ComplexShape.up_mk (-1) 0 (neg_add_cancel 1)) (by omega)).inv ∧
        Q.map
            (SheafOfModules.RingedSite.NaiveCotangent.Presentation.toCanonicalMap (A := A) (B := B) E alpha) ≫
          Q.map
            (RingedSpace.NaiveCotangent.compositionIso i.toShHom g.toShHom).hom ≫ e.hom =
          Q.map
            ((SheafOfModules.RingedSite.extendComplexIdIso X.sheaf).inv.app K ≫
              SheafOfModules.RingedSite.NaiveCotangent.Presentation.Hom.map
                { base := 𝟙 A
                  middle := epsilon
                  target := 𝟙 X.sheaf
                  baseSq := hb
                  targetSq := ht } ≫ s.hom) :=
  sorry

/-- The canonical presentation comparison commutes with the augmentation to relative
differentials, and hence with the canonical degree-zero homology identification. -/
theorem exists_conormalDifferentialsIso_augmentation {X P Y : Scheme.{u}}
    (i : X ⟶ P) (g : P ⟶ Y) [IsImmersion i] [FormallySmooth g] :
    ∃ e : (DerivedCategory.Q (C := X.Modules)).obj
          (RingedSpace.naiveCotangent (i ≫ g).toShHom) ≅
        (DerivedCategory.Q (C := X.Modules)).obj
          (HomologicalComplex.double (Conormal.Differentials.map i g)
            (ComplexShape.up_mk (-1) 0 (neg_add_cancel 1))),
      e.hom ≫ (DerivedCategory.Q (C := X.Modules)).map
          (conormalDifferentialsAugmentation i g) =
        (DerivedCategory.Q (C := X.Modules)).map
          (RingedSpace.NaiveCotangent.augmentation (i ≫ g).toShHom) := by
  obtain ⟨e, he, _⟩ := existsUnique_conormalDifferentialsIso_refinement i g
  exact ⟨e, he.1⟩

/-- If a scheme morphism factors as an immersion followed by a formally smooth morphism,
its naive cotangent complex is isomorphic in the derived category to the two-term
conormal–differentials complex, with the conormal sheaf in degree `-1`. -/
theorem isomorphicConormalDifferentials {X P Y : Scheme.{u}} (f : X ⟶ Y)
    (i : X ⟶ P) (g : P ⟶ Y) (hfactor : i ≫ g = f) [IsImmersion i]
    [FormallySmooth g] :
    IsIsomorphic
      ((DerivedCategory.Q : CochainComplex X.toRingedSpace.Modules ℤ ⥤
        RingedSpace.ModuleDerived X.toRingedSpace).obj
          (RingedSpace.naiveCotangent f.toShHom))
      ((DerivedCategory.Q : CochainComplex X.toRingedSpace.Modules ℤ ⥤
        RingedSpace.ModuleDerived X.toRingedSpace).obj
          (HomologicalComplex.double (Conormal.Differentials.map i g)
            (ComplexShape.up_mk (-1) 0 (neg_add_cancel 1)))) := by
  subst f
  obtain ⟨e, _⟩ := exists_conormalDifferentialsIso_augmentation i g
  exact ⟨e⟩

end AlgebraicGeometry.Scheme.Hom.NaiveCotangent
