module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeFiltration
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeCupProduct
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FirstChern
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.Realization
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Even
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex ComplexShape
  CochainComplex.Brutal.Stage CategoryTheory.Functor.RightDerived.Homotopy

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

/-- Hypercohomology of the brutal truncation of the relative de Rham complex in degree `n`. -/
noncomputable abbrev hodgeSource (f : X ⟶ S) (p n : ℤ) : Type u :=
  @Functor.RightDerived.Homotopy.cochainCohomology
    (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) inferInstance
      inferInstance
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (ModuleCat.{u} (RingedSite.Hom.globalSectionsRing
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))) inferInstance inferInstance
      (ModuleCat.hasDerivedCategory (RingedSite.Hom.globalSectionsRing
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)))
    (RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (RingedSite.Hom.moduleGlobalSectionsFunctor_additive.{u, u, u, u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (RingedSite.Hom.moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor.{u, u, u, u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (CochainComplex.Brutal.Stage.obj
      ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).extend embeddingUpNat) p) n

/-- The module-valued cohomology group `H^q(X, Ωᵖ_{X/S})`. -/
noncomputable abbrev hodgeCohomology (f : X ⟶ S) (p q : ℕ) : Type u :=
  @Functor.RightDerived.Homotopy.cochainCohomology
    (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) inferInstance
      inferInstance
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (ModuleCat.{u} (RingedSite.Hom.globalSectionsRing
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))) inferInstance inferInstance
      (ModuleCat.hasDerivedCategory (RingedSite.Hom.globalSectionsRing
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)))
    (RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (RingedSite.Hom.moduleGlobalSectionsFunctor_additive.{u, u, u, u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    (RingedSite.Hom.moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor.{u, u, u, u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
    ((CochainComplex.singleFunctor _ (0 : ℤ)).obj
      ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).X p)) q

namespace CanonicalChern

-- Pin the canonical coefficient-site and global-sections models used in the bridge.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
  SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory
  RingedSite.Hom.moduleGlobalSectionsFunctor_additive
  RingedSite.Hom.moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor

/-- A relative form placed in an arbitrary integer degree. -/
abbrev formSingle (f : X ⟶ S) (a : ℕ) (p : ℤ) :=
  (CochainComplex.singleFunctor _ p).obj
    ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).X a)

/-- Ordinary ambient sheaf cohomology maps canonically to coefficient-module Hodge cohomology.
The map evaluates Ext representatives on the integer section and uses the fixed bridge. -/
def ambientToHodge (f : X ⟶ S) (a q : ℕ) :
    Sheaf.H.{u} (additiveTerm f a) q →+ hodgeCohomology f a q :=
  ((Functor.RightDerived.Homotopy.cochainCohomologyMap
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      ((HomologicalComplex.singleMapHomologicalComplex
        (RingedSite.Hom.underlyingAbelianSheafFunctor.{u}
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) (up ℤ) 0).inv.app
            ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).X a)) q ≫
      LogarithmicForms.forgetCohomologyComparisonOn f (formSingle f a 0) q).hom).comp
    ((Sheaf.derivedIntegerEvaluation (Opens.grothendieckTopology X)
      (DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor _ (0 : ℤ)).obj (additiveTerm f a))) q).comp
      Abelian.Ext.homAddEquiv.toAddMonoidHom)

/-- The Hodge first Chern homomorphism is induced by the ambient `dlog` on units. -/
def hodgeFirstChern (f : X ⟶ S) : X.PicardGroup →+ hodgeCohomology f 1 1 :=
  (ambientToHodge f 1 1).comp
    ((Sheaf.H.map (LogarithmicForms.ambientDlog f) 1).comp
      (SheafOfModules.RingedSite.PicardGroup.cohomologyClass X.sheaf))

/-- The context-free Picard-to-truncation homomorphism induced by the actual logarithmic
cochain map and the arbitrary-complex coefficient bridge. -/
def dlogCohomologyMap (f : X ⟶ S) : X.PicardGroup →+ hodgeSource f 1 2 :=
  (LogarithmicForms.unitsToTruncatedCohomology f).hom.comp
    (SheafOfModules.RingedSite.PicardGroup.cohomologyClass X.sheaf)

/-- The canonical truncated logarithmic class of a line bundle, without realization data. -/
def gammaOne (f : X ⟶ S) (L : X.Modules) [Scheme.Modules.Invertible L] :
    hodgeSource f 1 2 :=
  dlogCohomologyMap f (Scheme.Modules.picardClass L)

/-- Projection to `Ωᵃ[-a]`, followed by the canonical degree translation, induces
`H²ᵃ(σ≥a Ω) → Hᵃ(Ωᵃ)`. The inverse bridge is the unique inverse of the specified
coefficient-forgetting morphism; its invertibility is the named bridge theorem. -/
def hodgeProjection (f : X ⟶ S) (a : ℕ) :
    hodgeSource f a (2 * (a : ℤ)) →+ hodgeCohomology f a a := by
  let site := RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom
  let F := RingedSite.Hom.underlyingAbelianSheafFunctor.{u} site
  let Γ := Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let n : ℤ := (a : ℤ) + (a : ℤ)
  letI := LogarithmicForms.forgetCohomologyComparisonOn_isIso f
    (LogarithmicForms.truncatedComplex f a) n
  let projection :=
    inv (LogarithmicForms.forgetCohomologyComparisonOn f
      (LogarithmicForms.truncatedComplex f a) n) ≫
    Functor.RightDerived.Homotopy.cochainCohomologyMap Γ
      ((F.mapHomologicalComplex (up ℤ)).map
        (LogarithmicForms.truncatedProjection f a)) n ≫
    Functor.RightDerived.Homotopy.cochainCohomologyMap Γ
      ((HomologicalComplex.singleMapHomologicalComplex F (up ℤ) (a : ℤ)).hom.app
        ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).X a)) n ≫
    (LogarithmicForms.additiveSingleShiftCohomologyIso f (additiveTerm f a) a a).inv ≫
    Functor.RightDerived.Homotopy.cochainCohomologyMap Γ
      ((HomologicalComplex.singleMapHomologicalComplex F (up ℤ) 0).inv.app
        ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).X a)) a ≫
    LogarithmicForms.forgetCohomologyComparisonOn f (formSingle f a 0) a
  rw [two_mul]
  exact projection.hom

/-- The specified truncation class realizes the canonical de Rham Chern homomorphism. -/
theorem hodgeMap_dlog (f : X ⟶ S) (x : X.PicardGroup) :
    (hodgeMap f 1 2).hom (dlogCohomologyMap f x) = firstChernClassOfPicard f x :=
  sorry

/-- The specified projection of the truncation class agrees with ambient `dlog`,
independently of any Chern context or comparison structure. -/
theorem hodgeProjection_dlog (f : X ⟶ S) (x : X.PicardGroup) :
    hodgeProjection f 1 (dlogCohomologyMap f x) = hodgeFirstChern f x :=
  sorry

/-- The canonical single-class comparison with the de Rham first Chern class. -/
theorem hodgeMap_gammaOne (f : X ⟶ S) (L : X.Modules) [Scheme.Modules.Invertible L] :
    (hodgeMap f 1 2).hom (gammaOne f L) = firstChernClass f L :=
  hodgeMap_dlog f (Scheme.Modules.picardClass L)

/-- The canonical single-class comparison with the ambient Hodge first Chern class. -/
theorem hodgeProjection_gammaOne (f : X ⟶ S) (L : X.Modules)
    [Scheme.Modules.Invertible L] :
    hodgeProjection f 1 (gammaOne f L) = hodgeFirstChern f (Scheme.Modules.picardClass L) :=
  hodgeProjection_dlog f (Scheme.Modules.picardClass L)

end CanonicalChern

/-- The carrier of the `p`-th stage of the Hodge filtration in degree `n`. -/
noncomputable abbrev hodgeFiltrationStage (f : X ⟶ S) (n p : ℤ) : Type u :=
  (Subobject.underlying.obj ((hodgeFiltration f n).stage p) :
    ModuleCat.{u} (RingedSite.Hom.globalSectionsRing
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)))

/-- The canonical iterated de Rham cup product of degree-two classes. Its zero-fold value is the
canonical cohomological unit, and each successor is obtained by the actual de Rham cup morphism. -/
noncomputable def canonicalDeRhamCupProduct (f : X ⟶ S) :
    ∀ {a : ℕ}, (Fin a → cohomology f 2) → cohomology f (2 * (a : ℤ))
  | 0, _ => ClassAction.cohomologyOneCanonical f
  | a + 1, x =>
      (eqToHom (congrArg (cohomology f) (CanonicalAction.twiceSuccDegree a))).hom
        ((CanonicalAction.cupMorphism f (2 * (a : ℤ)) 2).hom
          (canonicalDeRhamCupProduct f (fun i ↦ x i.castSucc) ⊗ₜ x (Fin.last a)))

namespace CanonicalChern

/-- In cutoff zero the inclusion is an isomorphism: the de Rham complex is nonnegative.
Only this specified morphism is inverted to obtain the empty product. -/
theorem hodgeMap_zero_isIso (f : X ⟶ S) : IsIso (hodgeMap f 0 0) := by
  let K := (RingedSpace.DeRham.complex f.toLRSHom.toShHom).extend embeddingUpNat
  have hi : ∀ i : ℤ, IsIso ((CochainComplex.Brutal.Stage.ι K 0).f i) := by
    intro i
    by_cases h : 0 ≤ i
    · change IsIso (CochainComplex.stupidFiltrationSubobject K 0 i).arrow
      rw [CochainComplex.stupidFiltrationSubobject, if_pos h]
      infer_instance
    · have hs := CochainComplex.StupidFiltration.termIsZero_of_lt K 0 i (lt_of_not_ge h)
      have ht : IsZero (K.X i) :=
        HomologicalComplex.isZero_extend_X _ embeddingUpNat i (by
          intro n
          change (n : ℤ) ≠ i
          omega)
      exact hs.isIso ht _
  letI := hi
  letI := HomologicalComplex.Hom.isIso_of_components (CochainComplex.Brutal.Stage.ι K 0)
  exact Functor.map_isIso (cochainCohomologyFunctor
    (RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) 0)
    (CochainComplex.Brutal.Stage.ι K 0)

/-- The unit in cutoff zero, via the unique inverse of its canonical inclusion. -/
def truncatedOne (f : X ⟶ S) : hodgeSource f 0 0 :=
  letI := hodgeMap_zero_isIso f
  (inv (hodgeMap f 0 0)).hom (ClassAction.cohomologyOneCanonical f)

/-- The cutoff-zero unit maps to the canonical de Rham unit. -/
@[simp]
theorem hodgeMap_truncatedOne (f : X ⟶ S) :
    (hodgeMap f 0 0).hom (truncatedOne f) = ClassAction.cohomologyOneCanonical f := by
  letI := hodgeMap_zero_isIso f
  change (hodgeMap f 0 0).hom
    ((inv (hodgeMap f 0 0)).hom (ClassAction.cohomologyOneCanonical f)) = _
  rw [← ModuleCat.comp_apply, IsIso.inv_hom_id]
  rfl

/-- Finite products in truncated hypercohomology; the successor uses truncated wedge. -/
def truncatedCupProduct (f : X ⟶ S) :
    ∀ {a : ℕ}, (Fin a → hodgeSource f 1 2) → hodgeSource f a (2 * (a : ℤ))
  | 0, _ => truncatedOne f
  | a + 1, x =>
      (eqToHom (congrArg₂ (truncatedCohomologyObject f)
        (show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; rfl)
        (CanonicalAction.twiceSuccDegree a))).hom
        ((truncatedCupMorphism f a 1 (2 * (a : ℤ)) 2).hom
          (truncatedCupProduct f (fun i ↦ x i.castSucc) ⊗ₜ x (Fin.last a)))

/-- Finite Hodge products from the canonical wedge-induced pairing, including its unit. -/
def hodgeCupProduct (f : X ⟶ S) :
    ∀ {a : ℕ}, (Fin a → hodgeCohomology f 1 1) → hodgeCohomology f a a
  | 0, _ => hodgeProjection f 0 (truncatedOne f)
  | a + 1, x =>
      (eqToHom (congrArg (hodgeCohomologyObject f (a + 1))
        (show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; rfl))).hom
        ((canonicalHodgeCupProduct f a 1 a 1).hom
          (hodgeCupProduct f (fun i ↦ x i.castSucc) ⊗ₜ x (Fin.last a)))

/-- Inclusion of truncated complexes respects finite cup products. -/
theorem hodgeMap_cup (f : X ⟶ S) {a : ℕ} (x : Fin a → hodgeSource f 1 2) :
    (hodgeMap f a (2 * (a : ℤ))).hom (truncatedCupProduct f x) =
      canonicalDeRhamCupProduct f (fun i ↦ (hodgeMap f 1 2).hom (x i)) := sorry

/-- Projection to the leading forms respects finite cup products with total Hodge signs. -/
theorem hodgeProjection_cup (f : X ⟶ S) {a : ℕ} (x : Fin a → hodgeSource f 1 2) :
    hodgeProjection f a (truncatedCupProduct f x) =
      hodgeCupProduct f (fun i ↦ hodgeProjection f 1 (x i)) := sorry

/-- The canonical finite Chern product is the recursive truncated product of `gammaOne`. -/
def gammaCupProduct (f : X ⟶ S) {a : ℕ} (L : Fin a → X.Modules)
    [∀ i, Scheme.Modules.Invertible (L i)] : hodgeSource f a (2 * (a : ℤ)) :=
  truncatedCupProduct f (fun i ↦ gammaOne f (L i))

/-- The recursive Chern product realizes the canonical de Rham product. -/
theorem hodgeMap_gammaCupProduct (f : X ⟶ S) {a : ℕ} (L : Fin a → X.Modules)
    [∀ i, Scheme.Modules.Invertible (L i)] :
    (hodgeMap f a (2 * (a : ℤ))).hom (gammaCupProduct f L) =
      canonicalDeRhamCupProduct f (fun i ↦ firstChernClass f (L i)) := by
  simpa only [gammaCupProduct, hodgeMap_gammaOne] using
    (hodgeMap_cup f (fun i ↦ gammaOne f (L i)))

/-- The recursive Chern product projects to the wedge-induced Hodge product. -/
theorem hodgeProjection_gammaCupProduct (f : X ⟶ S) {a : ℕ} (L : Fin a → X.Modules)
    [∀ i, Scheme.Modules.Invertible (L i)] :
    hodgeProjection f a (gammaCupProduct f L) =
      hodgeCupProduct f (fun i ↦ hodgeFirstChern f (Scheme.Modules.picardClass (L i))) := by
  simpa only [gammaCupProduct, hodgeProjection_gammaOne] using
    (hodgeProjection_cup f (fun i ↦ gammaOne f (L i)))

end CanonicalChern

/-- The canonical direct-sum carrier of all nonnegative even de Rham cohomology groups. -/
abbrev canonicalEvenCohomology (f : X ⟶ S) : Type u :=
  Cohomology.Even.Carrier f

/-- Cup multiplication on the canonical even direct sum, induced by the actual de Rham
Yoneda cup product. -/
noncomputable abbrev canonicalEvenCup (f : X ⟶ S) :
    canonicalEvenCohomology f → canonicalEvenCohomology f → canonicalEvenCohomology f :=
  Cohomology.Even.cup f

/-- The canonical even cohomological unit. -/
noncomputable abbrev canonicalEvenOne (f : X ⟶ S) : canonicalEvenCohomology f :=
  Cohomology.Even.one f

/-- The canonical first Chern class as an element of the degree-one even summand. -/
noncomputable def canonicalEvenFirstChern (f : X ⟶ S) (L : X.Modules)
    [Scheme.Modules.Invertible L] : canonicalEvenCohomology f :=
  Cohomology.Even.firstChern f L

/-- The canonical logarithmic class, induced by `dlog` into `σ≥1 Ω`. -/
noncomputable abbrev gammaOne (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] : hodgeSource f 1 2 :=
  CanonicalChern.gammaOne f L

/-- The Hodge inclusion sends the canonical logarithmic class to the de Rham Chern class. -/
theorem hodgeMap_gammaOne (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    (hodgeMap f 1 2).hom (gammaOne f L) = firstChernClass f L :=
  CanonicalChern.hodgeMap_gammaOne f L

/-- Projection of the logarithmic class is the Hodge first Chern class. -/
theorem hodgeProjection_gammaOne (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    CanonicalChern.hodgeProjection f 1 (gammaOne f L) =
      CanonicalChern.hodgeFirstChern f (Scheme.Modules.picardClass L) :=
  CanonicalChern.hodgeProjection_gammaOne f L

/-- The de Rham first Chern class lies in the first Hodge-filtration stage. -/
theorem deRhamFirstChern_mem_hodgeFiltration (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    ∃ z : hodgeFiltrationStage f 2 1,
      ((hodgeFiltration f 2).stage 1).arrow.hom z = firstChernClass f L := by
  refine ⟨(factorThruImageSubobject (hodgeMap f 1 2)).hom (gammaOne f L), ?_⟩
  change ((factorThruImageSubobject (hodgeMap f 1 2) ≫
    (imageSubobject (hodgeMap f 1 2)).arrow).hom (gammaOne f L)) = _
  rw [imageSubobject_arrow_comp]
  exact hodgeMap_gammaOne f L

/-- The canonical recursive truncated product of logarithmic classes, including its unit. -/
noncomputable abbrev gammaCupProduct (f : X ⟶ S) {a : ℕ}
    (L : Fin a → X.Modules) [∀ i, Scheme.Modules.Invertible (L i)] :
    hodgeSource f (a : ℤ) (2 * (a : ℤ)) :=
  CanonicalChern.gammaCupProduct f L

/-- Inclusion sends the canonical truncated product to the de Rham cup product. -/
theorem hodgeMap_gammaCupProduct (f : X ⟶ S) {a : ℕ}
    (L : Fin a → X.Modules) [∀ i, Scheme.Modules.Invertible (L i)] :
    (hodgeMap f (a : ℤ) (2 * (a : ℤ))).hom (gammaCupProduct f L) =
      canonicalDeRhamCupProduct f (fun i ↦ firstChernClass f (L i)) :=
  CanonicalChern.hodgeMap_gammaCupProduct f L

/-- The canonical comparison with the de Rham cup product. -/
theorem hodgeMap_gammaCupProduct_canonical (f : X ⟶ S) {a : ℕ}
    (L : Fin a → X.Modules) [∀ i, Scheme.Modules.Invertible (L i)] :
    (hodgeMap f (a : ℤ) (2 * (a : ℤ))).hom (gammaCupProduct f L) =
      canonicalDeRhamCupProduct f (fun i ↦ firstChernClass f (L i)) :=
  hodgeMap_gammaCupProduct f L

/-- The unary canonical comparison. -/
theorem hodgeMap_gammaOne_canonical (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    (hodgeMap f 1 2).hom (gammaOne f L) = firstChernClass f L :=
  hodgeMap_gammaOne f L

/-- The iterated de Rham first Chern product lies in the `a`-th Hodge-filtration stage. -/
theorem deRhamFirstChernCupProduct_mem_hodgeFiltration
    (f : X ⟶ S) {a : ℕ}
    (L : Fin a → X.Modules) [∀ i, Scheme.Modules.Invertible (L i)] :
    ∃ z : hodgeFiltrationStage f (2 * (a : ℤ)) (a : ℤ),
      ((hodgeFiltration f (2 * (a : ℤ))).stage (a : ℤ)).arrow.hom z =
        canonicalDeRhamCupProduct f (fun i ↦ firstChernClass f (L i)) := by
  refine ⟨(factorThruImageSubobject
    (hodgeMap f (a : ℤ) (2 * (a : ℤ)))).hom (gammaCupProduct f L), ?_⟩
  change ((factorThruImageSubobject (hodgeMap f (a : ℤ) (2 * (a : ℤ))) ≫
    (imageSubobject (hodgeMap f (a : ℤ) (2 * (a : ℤ)))).arrow).hom
      (gammaCupProduct f L)) = _
  rw [imageSubobject_arrow_comp]
  exact hodgeMap_gammaCupProduct f L

/-- Projection of the canonical truncated product is the iterated Hodge product. -/
theorem hodgeProjection_gammaCupProduct (f : X ⟶ S) {a : ℕ}
    (L : Fin a → X.Modules) [∀ i, Scheme.Modules.Invertible (L i)] :
    CanonicalChern.hodgeProjection f a (gammaCupProduct f L) =
      CanonicalChern.hodgeCupProduct f
        (fun i ↦ CanonicalChern.hodgeFirstChern f (Scheme.Modules.picardClass (L i))) :=
  CanonicalChern.hodgeProjection_gammaCupProduct f L

end AlgebraicGeometry.Scheme.DeRham
