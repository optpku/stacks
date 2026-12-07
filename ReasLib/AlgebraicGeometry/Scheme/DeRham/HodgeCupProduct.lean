module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections

/-!
# Cup products on Hodge cohomology

The wedge product on relative differential forms induces products on the bigraded Hodge
cohomology objects. Both an explicit tensor comparison API and the canonical sections
construction are available.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open DerivedCategory.DerivedTensor.Right.Monoidal Functor.RightDerived.Homotopy
open scoped DerivedTensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

/-- The relative `a`-forms, regarded as a cochain complex concentrated in degree zero. -/
noncomputable abbrev hodgeComplex (f : X ⟶ S) (a : ℕ) :=
  (CochainComplex.singleFunctor _ (0 : ℤ)).obj ((deRhamComplex f).X a)

/-- The derived global-sections object of the sheaf of relative `a`-forms. -/
noncomputable abbrev hodgeDerivedObject (f : X ⟶ S) (a : ℕ) :=
  (globalDerivedFunctor f).obj (hodgeComplex f a)

/-- The coefficient module `H^i(X, Ω^a_{X/S})`. -/
noncomputable abbrev hodgeCohomologyObject (f : X ⟶ S) (a : ℕ) (i : ℤ) :=
  (DerivedCategory.homologyFunctor (coefficientModules f) i).obj
    (hodgeDerivedObject f a)

/-- The degreewise map from the tensor of two single complexes of relative forms to the
single complex on their wedge product. -/
noncomputable def hodgeWedgeComponent (f : X ⟶ S) (a b : ℕ) (n : ℤ) :
    (HomologicalComplex.tensorObj (hodgeComplex f a) (hodgeComplex f b)).X n ⟶
      (hodgeComplex f (a + b)).X n :=
  HomologicalComplex.mapBifunctorDesc fun i j h ↦
    if hi : i = 0 then
      if hj : j = 0 then
        let hn : n = 0 :=
          h.symm.trans ((congrArg₂ (· + ·) hi hj).trans (zero_add 0))
        ((HomologicalComplex.singleObjXIsoOfEq
              (up ℤ) 0 ((deRhamComplex f).X a) i hi).hom ⊗ₘ
            (HomologicalComplex.singleObjXIsoOfEq
              (up ℤ) 0 ((deRhamComplex f).X b) j hj).hom) ≫
          SheafOfModules.RingedSite.DeRham.wedgeComponent
            (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom) a b ≫
          (HomologicalComplex.singleObjXIsoOfEq
            (up ℤ) 0 ((deRhamComplex f).X (a + b)) n hn).inv
      else 0
    else 0

/-- The degreewise Hodge wedge components commute with the differentials of the single
complexes. -/
theorem hodgeWedgeComponent_comm (f : X ⟶ S) (a b : ℕ) (i j : ℤ)
    (h : (up ℤ).Rel i j) :
    hodgeWedgeComponent f a b i ≫ (hodgeComplex f (a + b)).d i j =
      (HomologicalComplex.tensorObj (hodgeComplex f a) (hodgeComplex f b)).d i j ≫
        hodgeWedgeComponent f a b j := sorry

/-- The wedge product of relative forms as a morphism between degree-zero single complexes. -/
noncomputable def hodgeWedge (f : X ⟶ S) (a b : ℕ) :
    HomologicalComplex.tensorObj (hodgeComplex f a) (hodgeComplex f b) ⟶
      hodgeComplex f (a + b) :=
  HomologicalComplex.Hom.mk (hodgeWedgeComponent f a b)
    (hodgeWedgeComponent_comm f a b)

/-- The wedge-induced multiplication between the derived global-sections objects of relative
forms. -/
noncomputable def hodgeDerivedMultiplication (f : X ⟶ S)
    [MonoidalCategory (coefficientDerived f)]
    [(globalDerivedFunctor f).LaxMonoidal]
    (a b : ℕ) :
    hodgeDerivedObject f a ⊗ hodgeDerivedObject f b ⟶
      hodgeDerivedObject f (a + b) :=
  Functor.LaxMonoidal.μ (globalDerivedFunctor f)
      (hodgeComplex f a) (hodgeComplex f b) ≫
    (globalDerivedFunctor f).map (hodgeWedge f a b)

/-- The component cup product
`H^i(X, Ω^a_{X/S}) ⊗ H^j(X, Ω^b_{X/S}) ⟶ H^(i+j)(X, Ω^(a+b)_{X/S})`
associated to an explicit coefficient tensor model. This construction does not require the
ordinary homotopy localization to be strong monoidal. -/
noncomputable def hodgeCupProductWith (f : X ⟶ S)
    [MonoidalCategory (coefficientDerived f)]
    [(globalDerivedFunctor f).LaxMonoidal]
    (T : CoefficientTensorModel f) (a b : ℕ) (i j : ℤ) :
    hodgeCohomologyObject f a i ⊗ hodgeCohomologyObject f b j ⟶
      hodgeCohomologyObject f (a + b) (i + j) :=
  (i * (b : ℤ)).negOnePow •
    (CategoryTheory.derivedCohomologyProductWith
        (hD := ModuleCat.hasDerivedCategory (coefficientRing f)) T i j
        (hodgeDerivedObject f a) (hodgeDerivedObject f b) ≫
      (DerivedCategory.homologyFunctor (coefficientModules f) (i + j)).map
        ((T.objIsoTensor (hodgeDerivedObject f a) (hodgeDerivedObject f b)).hom ≫
          hodgeDerivedMultiplication f a b))

/-- Compatibility interface for the Hodge cup product with an explicit tensor model.
Like `hodgeCupProductWith`, it needs no strong monoidal structure on the localization. -/
noncomputable def hodgeCupProduct (f : X ⟶ S)
    [MonoidalCategory (coefficientDerived f)]
    [(globalDerivedFunctor f).LaxMonoidal]
    (T : CoefficientTensorModel f) (a b : ℕ) (i j : ℤ) :
    hodgeCohomologyObject f a i ⊗ hodgeCohomologyObject f b j ⟶
      hodgeCohomologyObject f (a + b) (i + j) :=
  hodgeCupProductWith f T a b i j

/-- The termwise global-sections complex, using the same coefficient site as
`globalDerivedFunctor`. -/
noncomputable abbrev coefficientSectionsComplex (f : X ⟶ S)
    (K : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) :
    CochainComplex (coefficientModules f) ℤ :=
  letI := RingedSite.Hom.moduleGlobalSectionsFunctor_additive.{u, u, u, u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)
  ((RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).mapHomologicalComplex
      (up ℤ)).obj K

/-- The ordinary sections tensorator is the right-adjoint tensorator of the actual
associated-module adjunction. This is an ordinary, not a derived, lax structure. -/
@[implicit_reducible]
noncomputable def coefficientSectionsLaxMonoidal (f : X ⟶ S) :
    (RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).LaxMonoidal :=
  (coefficientSectionsAdjunction f).rightAdjointLaxMonoidal

/-- Totalize the ordinary sections tensorator in each bidegree. -/
noncomputable def coefficientSectionsTensorComponent (f : X ⟶ S)
    (K L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) (n : ℤ) :
    (HomologicalComplex.tensorObj (coefficientSectionsComplex f K) (coefficientSectionsComplex f L)).X n ⟶
      (coefficientSectionsComplex f (K ⊗ L)).X n :=
  letI := coefficientSectionsLaxMonoidal f
  HomologicalComplex.mapBifunctorDesc
    (K₁ := coefficientSectionsComplex f K) (K₂ := coefficientSectionsComplex f L)
    (F := curriedTensor (coefficientModules f)) (c := up ℤ) fun i j h ↦
    Functor.LaxMonoidal.μ
        (RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) (K.X i) (L.X j) ≫
      (RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).map
          (HomologicalComplex.ιTensorObj K L i j n h)

/-- The ordinary sections tensorator commutes with the total tensor differential. -/
theorem coefficientSectionsTensorComponent_comm (f : X ⟶ S)
    (K L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ)
    (i j : ℤ) (h : (up ℤ).Rel i j) :
    coefficientSectionsTensorComponent f K L i ≫
        (coefficientSectionsComplex f (K ⊗ L)).d i j =
      (HomologicalComplex.tensorObj (coefficientSectionsComplex f K) (coefficientSectionsComplex f L)).d i j ≫
        coefficientSectionsTensorComponent f K L j := sorry

/-- The ordinary sections pairing, with every component explicitly totalized. -/
noncomputable def coefficientSectionsTensorComparison (f : X ⟶ S)
    (K L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) :
    HomologicalComplex.tensorObj (coefficientSectionsComplex f K) (coefficientSectionsComplex f L) ⟶
      coefficientSectionsComplex f (K ⊗ L) :=
  HomologicalComplex.Hom.mk (coefficientSectionsTensorComponent f K L)
    (coefficientSectionsTensorComponent_comm f K L)

/-- The canonical comparison from cohomology of termwise sections to hypercohomology.
This uses the unit of the existing total right derived functor, without choosing an inverse. -/
noncomputable def coefficientSectionsCohomologyComparison (f : X ⟶ S)
    (K : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) (n : ℤ) :
    (coefficientSectionsComplex f K).homology n ⟶
      (DerivedCategory.homologyFunctor (coefficientModules f) n).obj
        ((globalDerivedFunctor f).obj K) :=
  (DerivedCategory.homologyFunctorFactors (coefficientModules f) n).inv.app
      (coefficientSectionsComplex f K) ≫
    (DerivedCategory.homologyFunctor (coefficientModules f) n).map
      ((@Functor.RightDerived.Homotopy.cochainUnit _ _ _
        (RingedSite.Hom.moduleCat_hasDerivedCategory.{u}
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) _ _ _
        (ModuleCat.hasDerivedCategory (coefficientRing f))
        (RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
        (RingedSite.Hom.moduleGlobalSectionsFunctor_additive.{u, u, u, u}
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
        (RingedSite.Hom.moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))).app K)

/-- Normalization of a cochain sections pairing by the canonical local pure-tensor map.
The formula on every summand and every site object characterizes the comparison completely. -/
def IsCoefficientSectionsTensorComparison (f : X ⟶ S)
    (K L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ)
    (b : HomologicalComplex.tensorObj (coefficientSectionsComplex f K) (coefficientSectionsComplex f L) ⟶
      coefficientSectionsComplex f (K ⊗ L)) : Prop :=
  ∀ (i j n : ℤ) (h : i + j = n)
    (x : (coefficientSectionsComplex f K).X i)
    (y : (coefficientSectionsComplex f L).X j)
    (U : (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom).carrierᵒᵖ),
    (Limits.limit.π (RingedSite.Hom.moduleGlobalSectionsDiagram
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) ((K ⊗ L).X n)) U)
        ((b.f n) ((HomologicalComplex.ιTensorObj
          (coefficientSectionsComplex f K) (coefficientSectionsComplex f L) i j n h)
            (x ⊗ₜ[coefficientRing f] y))) =
      ((HomologicalComplex.ιTensorObj K L i j n h).val.app U)
        (SheafOfModules.RingedSite.tensorSection
          (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom) U
          ((Limits.limit.π (RingedSite.Hom.moduleGlobalSectionsDiagram
            (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) (K.X i)) U) x)
          ((Limits.limit.π (RingedSite.Hom.moduleGlobalSectionsDiagram
            (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) (L.X j)) U) y))

/-- Evaluation on each open is the ordinary pure-tensor section, followed by the
inclusion of its bidegree into total degree. -/
theorem coefficientSectionsTensorComparison_normalized (f : X ⟶ S)
    (K L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) :
    IsCoefficientSectionsTensorComparison f K L
      (coefficientSectionsTensorComparison f K L) := sorry

/-- Ordinary sections and the right-derived unit normalize the canonical pairing.
This is a comparison of the constructed maps, not an input required of callers. -/
theorem canonicalCoefficientPairing_normalization (f : X ⟶ S)
    (K L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ)
    (i j : ℤ) :
    (coefficientSectionsCohomologyComparison f K i ⊗ₘ
        coefficientSectionsCohomologyComparison f L j) ≫
      CategoryTheory.kFlatDerivedCohomologyProductWith
        (hD := ModuleCat.hasDerivedCategory (coefficientRing f)) i j
        ((globalDerivedFunctor f).obj K) ((globalDerivedFunctor f).obj L) ≫
      (DerivedCategory.homologyFunctor (coefficientModules f) (i + j)).map
        (canonicalCoefficientPairing f K L) =
    CategoryTheory.cochainCohomologyProduct
        (coefficientSectionsComplex f K) (coefficientSectionsComplex f L) i j ≫
      (HomologicalComplex.homologyFunctor (coefficientModules f) (up ℤ) (i + j)).map
        (coefficientSectionsTensorComparison f K L) ≫
      coefficientSectionsCohomologyComparison f (K ⊗ L) (i + j) := sorry

/-- The ambient derived pairing agrees with the canonical sections pairing through the
right-derived unit. This is a property of the supplied monoidal structures, not extra pairing
data. It is imposed for all complexes and degrees, so in particular applies to injective
resolutions, where the comparison maps compute hypercohomology. The existential comparison is
fully characterized by local pure tensors; no data are extracted from this proposition.

There is no Gysin map or fundamental class in this condition. Simultaneously negating the lax
unit and tensorator violates it already on degree-zero sections over `Spec ℚ`. -/
def CoefficientCupCompatibility (f : X ⟶ S)
    [MonoidalCategory (coefficientDerived f)]
    [(globalDerivedFunctor f).LaxMonoidal]
    (T : CoefficientTensorModel f) : Prop :=
  ∀ K L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ,
    ∃ b : HomologicalComplex.tensorObj (coefficientSectionsComplex f K) (coefficientSectionsComplex f L) ⟶
        coefficientSectionsComplex f (K ⊗ L),
      IsCoefficientSectionsTensorComparison f K L b ∧
      ∀ i j : ℤ,
        (coefficientSectionsCohomologyComparison f K i ⊗ₘ
            coefficientSectionsCohomologyComparison f L j) ≫
          CategoryTheory.derivedCohomologyProductWith
            (hD := ModuleCat.hasDerivedCategory (coefficientRing f)) T i j
            ((globalDerivedFunctor f).obj K) ((globalDerivedFunctor f).obj L) ≫
          (DerivedCategory.homologyFunctor (coefficientModules f) (i + j)).map
            ((T.objIsoTensor ((globalDerivedFunctor f).obj K)
              ((globalDerivedFunctor f).obj L)).hom ≫
                Functor.LaxMonoidal.μ (globalDerivedFunctor f) K L) =
        CategoryTheory.cochainCohomologyProduct
            (coefficientSectionsComplex f K) (coefficientSectionsComplex f L) i j ≫
          (HomologicalComplex.homologyFunctor (coefficientModules f) (up ℤ) (i + j)).map b ≫
          coefficientSectionsCohomologyComparison f (K ⊗ L) (i + j)

/-- The component Hodge cup product associated to an explicit tensor model is associative. -/
theorem hodgeCupProduct_assoc (f : X ⟶ S)
    [MonoidalCategory (coefficientDerived f)]
    [(DerivedCategory.Qh : HomotopyCategory (coefficientModules f) (up ℤ) ⥤
      coefficientDerived f).Monoidal]
    [(globalDerivedFunctor f).LaxMonoidal]
    (T : CoefficientTensorModel f)
    (a b c : ℕ) (i j k : ℤ) :
    (hodgeCupProduct f T a b i j ▷ hodgeCohomologyObject f c k) ≫
        hodgeCupProduct f T (a + b) c (i + j) k =
      (α_ (hodgeCohomologyObject f a i) (hodgeCohomologyObject f b j)
        (hodgeCohomologyObject f c k)).hom ≫
        (hodgeCohomologyObject f a i ◁ hodgeCupProduct f T b c j k) ≫
        hodgeCupProduct f T a (b + c) i (j + k) ≫
        eqToHom (congrArg₂ (hodgeCohomologyObject f)
          (Nat.add_assoc a b c).symm (add_assoc i j k).symm) := sorry

/-- The component Hodge cup product associated to an explicit tensor model is graded
commutative for total Hodge degrees. -/
theorem hodgeCupProduct_gradedComm (f : X ⟶ S)
    [MonoidalCategory (coefficientDerived f)] [BraidedCategory (coefficientDerived f)]
    [(DerivedCategory.Qh : HomotopyCategory (coefficientModules f) (up ℤ) ⥤
      coefficientDerived f).Braided]
    [(globalDerivedFunctor f).LaxBraided]
    (T : CoefficientTensorModel f)
    (a b : ℕ) (i j : ℤ) :
    hodgeCupProduct f T a b i j =
      (((a : ℤ) + i) * ((b : ℤ) + j)).negOnePow •
        ((β_ (hodgeCohomologyObject f a i)
          (hodgeCohomologyObject f b j)).hom ≫
          hodgeCupProduct f T b a j i ≫
          eqToHom (congrArg₂ (hodgeCohomologyObject f)
            (Nat.add_comm b a) (add_comm j i))) := sorry

/-- The canonical Hodge cup product, constructed from derived coefficient sections and wedge.
The sign converts the ordinary sheaf cup product to the total Hodge grading. -/
noncomputable def canonicalHodgeCupProduct (f : X ⟶ S)
    (a b : ℕ) (i j : ℤ) :
    hodgeCohomologyObject f a i ⊗ hodgeCohomologyObject f b j ⟶
      hodgeCohomologyObject f (a + b) (i + j) :=
  (i * (b : ℤ)).negOnePow •
    (CategoryTheory.kFlatDerivedCohomologyProductWith
        (hD := ModuleCat.hasDerivedCategory (coefficientRing f)) i j
        (hodgeDerivedObject f a) (hodgeDerivedObject f b) ≫
      (DerivedCategory.homologyFunctor (coefficientModules f) (i + j)).map
        (canonicalCoefficientPairing f (hodgeComplex f a) (hodgeComplex f b) ≫
          (globalDerivedFunctor f).map (hodgeWedge f a b)))

/-- A supplied lax derived tensorator agrees with the specified canonical pairing.
This condition compares actual maps and does not identify arbitrary lax structures. -/
def IsCanonicalCoefficientPairing (f : X ⟶ S)
    [MonoidalCategory (coefficientDerived f)] [(globalDerivedFunctor f).LaxMonoidal]
    (T : CoefficientTensorModel f) : Prop :=
  ∀ K L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ,
    (T.objIsoTensor ((globalDerivedFunctor f).obj K)
      ((globalDerivedFunctor f).obj L)).hom ≫
        Functor.LaxMonoidal.μ (globalDerivedFunctor f) K L =
      canonicalCoefficientPairing f K L

/-- A parameterized cup product is canonical when its actual tensorator is canonical. -/
theorem hodgeCupProductWith_eq_canonical (f : X ⟶ S)
    [MonoidalCategory (coefficientDerived f)] [(globalDerivedFunctor f).LaxMonoidal]
    (T : CoefficientTensorModel f) (h : IsCanonicalCoefficientPairing f T)
    (a b : ℕ) (i j : ℤ) :
    hodgeCupProductWith f T a b i j = canonicalHodgeCupProduct f a b i j := by
  unfold hodgeCupProductWith canonicalHodgeCupProduct hodgeDerivedMultiplication
  simp only [← Category.assoc, CategoryTheory.derivedCohomologyProductWith]
  rw [h (hodgeComplex f a) (hodgeComplex f b)]

/-- The canonical component Hodge cup product is associative. -/
theorem canonicalHodgeCupProduct_assoc (f : X ⟶ S)
    (a b c : ℕ) (i j k : ℤ) :
    (canonicalHodgeCupProduct f a b i j ▷ hodgeCohomologyObject f c k) ≫
        canonicalHodgeCupProduct f (a + b) c (i + j) k =
      (α_ (hodgeCohomologyObject f a i) (hodgeCohomologyObject f b j)
        (hodgeCohomologyObject f c k)).hom ≫
        (hodgeCohomologyObject f a i ◁ canonicalHodgeCupProduct f b c j k) ≫
        canonicalHodgeCupProduct f a (b + c) i (j + k) ≫
        eqToHom (congrArg₂ (hodgeCohomologyObject f)
          (Nat.add_assoc a b c).symm (add_assoc i j k).symm) := sorry

/-- The canonical component Hodge cup product is graded commutative for total Hodge degrees. -/
theorem canonicalHodgeCupProduct_gradedComm (f : X ⟶ S)
    (a b : ℕ) (i j : ℤ) :
    canonicalHodgeCupProduct f a b i j =
      (((a : ℤ) + i) * ((b : ℤ) + j)).negOnePow •
        ((β_ (hodgeCohomologyObject f a i)
          (hodgeCohomologyObject f b j)).hom ≫
          canonicalHodgeCupProduct f b a j i ≫
          eqToHom (congrArg₂ (hodgeCohomologyObject f)
            (Nat.add_comm b a) (add_comm j i))) := sorry

end AlgebraicGeometry.Scheme.DeRham
