module

public import ReasLib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Products and homology of homological complexes

This leaf owns the canonical comparison from the homology of a termwise product of
homological complexes to the product of their homology objects.  The comparison is
defined by its composites with the product projections; exactness is used only to
prove that this explicit morphism is invertible.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u uI uι

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type uι} {c : ComplexShape ι} {I : Type uI}
variable [HasProductsOfShape I C]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- Use exactness of the limit functor itself. In particular the production
comparison does not depend on the unproved preservation instance in
`ShortComplex.Limits`. -/
attribute [-instance] CategoryTheory.ShortComplex.homologyFunctor_preservesLimitsOfShape_of_exact in
private theorem shortComplexHomology_preservesLimit
    [HasExactLimitsOfShape (Discrete I) C] (S : Discrete I ⥤ ShortComplex C) :
    PreservesLimit S (ShortComplex.homologyFunctor C) := by
  let T := (ShortComplex.functorEquivalence (Discrete I) C).inverse.obj S
  let L := lim (J := Discrete I) (C := C)
  let e₀ : limit S ≅ T.map L :=
    limit.isoLimitCone ⟨ShortComplex.limitCone S, ShortComplex.isLimitLimitCone S⟩
  let e₂ := ShortComplex.DiagramHomology.comparisonIso S
  let e : (limit S).homology ≅ limit (S ⋙ ShortComplex.homologyFunctor C) :=
    ShortComplex.homologyMapIso e₀ ≪≫ T.mapHomologyIso L ≪≫ L.mapIso e₂
  have hπ (j : Discrete I) :
      e₀.hom ≫ T.mapNatTrans (lim.π j) ≫
        ((ShortComplex.functorEquivalence (Discrete I) C).counitIso.app S).hom.app j =
          limit.π S j := by
    have h : T.mapNatTrans (lim.π j) ≫
        ((ShortComplex.functorEquivalence (Discrete I) C).counitIso.app S).hom.app j =
          (ShortComplex.limitCone S).π.app j := by
      ext <;> exact Category.comp_id _
    rw [h]
    exact limit.isoLimitCone_hom_π _ _
  have he (j : Discrete I) :
      e.hom ≫ limit.π (S ⋙ ShortComplex.homologyFunctor C) j =
        ShortComplex.homologyMap (limit.π S j) := by
    have h₂ : L.map e₂.hom ≫ limit.π (S ⋙ ShortComplex.homologyFunctor C) j =
        limit.π T.homology j ≫
          (T.mapHomologyIso ((evaluation (Discrete I) C).obj j)).inv ≫
          ShortComplex.homologyMap
            (((ShortComplex.functorEquivalence (Discrete I) C).counitIso.app S).hom.app j) := by
      rw [show L.map e₂.hom = limMap e₂.hom from rfl, limMap_π]
      rfl
    calc
      e.hom ≫ limit.π _ j = ShortComplex.homologyMap e₀.hom ≫
          ShortComplex.homologyMap (T.mapNatTrans (lim.π j)) ≫
          ShortComplex.homologyMap
            (((ShortComplex.functorEquivalence (Discrete I) C).counitIso.app S).hom.app j) := by
        dsimp only [e, Iso.trans_hom, ShortComplex.homologyMapIso, Functor.mapIso]
        simp only [Category.assoc, h₂, ShortComplex.homologyMap_mapNatTrans]
        rfl
      _ = ShortComplex.homologyMap (limit.π S j) := by
        rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hπ]
  apply preservesLimit_of_preserves_limit_cone (limit.isLimit S)
  exact IsLimit.ofIsoLimit (limit.isLimit (S ⋙ ShortComplex.homologyFunctor C))
    (Cone.ext e.symm (by
      intro j
      change limit.π _ j = e.inv ≫ ShortComplex.homologyMap (limit.π S j)
      rw [← he j, Iso.inv_hom_id_assoc]))

/-- The canonical comparison from the homology of a termwise product of complexes to the
product of their homology objects. -/
@[stacks 07KC]
noncomputable def piHomologyComparison (K : I → HomologicalComplex C c) (i : ι) :
    (∏ᶜ K).homology i ⟶ ∏ᶜ fun j ↦ (K j).homology i :=
  Pi.lift fun j ↦ homologyMap (Pi.π K j) i

/-- The homology-product comparison is characterized by the homology maps of the termwise
product projections. -/
@[stacks 07KC, simp, reassoc (attr := simp)]
theorem piHomologyComparison_π (K : I → HomologicalComplex C c) (i : ι) (j : I) :
    piHomologyComparison K i ≫ Pi.π (fun k ↦ (K k).homology i) j =
      homologyMap (Pi.π K j) i := by
  exact Pi.lift_π _ _

attribute [-instance] CategoryTheory.ShortComplex.homologyFunctor_preservesLimitsOfShape_of_exact in
/-- Exact products make the canonical comparison from homology of a termwise product to the
product of homology objects invertible. -/
@[stacks 07KC]
instance piHomologyComparison_isIso (K : I → HomologicalComplex C c) (i : ι)
    [HasExactLimitsOfShape (Discrete I) C] :
    IsIso (piHomologyComparison K i) := by
  let F := shortComplexFunctor C c i
  letI : PreservesLimit (Discrete.functor K) F :=
    preservesLimit_of_preserves_limit_cone (limit.isLimit (Discrete.functor K))
      (ShortComplex.isLimitOfIsLimitπ _
        (isLimitOfPreserves (eval C c (c.prev i)) (limit.isLimit (Discrete.functor K)))
        (isLimitOfPreserves (eval C c i) (limit.isLimit (Discrete.functor K)))
        (isLimitOfPreserves (eval C c (c.next i)) (limit.isLimit (Discrete.functor K))))
  letI : PreservesLimit (Discrete.functor K ⋙ F) (ShortComplex.homologyFunctor C) :=
    shortComplexHomology_preservesLimit _
  letI : PreservesLimit (Discrete.functor K) (F ⋙ ShortComplex.homologyFunctor C) :=
    Limits.comp_preservesLimit F (ShortComplex.homologyFunctor C)
  letI : PreservesLimit (Discrete.functor K) (homologyFunctor C c i) :=
    preservesLimit_of_natIso (Discrete.functor K) (homologyFunctorIso C c i).symm
  change IsIso (piComparison (homologyFunctor C c i) K)
  infer_instance

/-- The canonical homology-product comparison is natural in the family of complexes. -/
@[reassoc]
theorem piHomologyComparison_naturality {K L : I → HomologicalComplex C c}
    (g : ∀ j, K j ⟶ L j) (i : ι) :
    homologyMap (Limits.Pi.map g) i ≫ piHomologyComparison L i =
      piHomologyComparison K i ≫ Limits.Pi.map (fun j ↦ homologyMap (g j) i) := by
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc, piHomologyComparison_π, Limits.Pi.map_π,
    piHomologyComparison_π_assoc, ← homologyMap_comp, Limits.Pi.map_π]

/-- Exact products preserve quasi-isomorphisms through the canonical comparison. -/
theorem quasiIso_piMap {K L : I → HomologicalComplex C c}
    [HasExactLimitsOfShape (Discrete I) C]
    (g : ∀ j, K j ⟶ L j) (hg : ∀ j, QuasiIso (g j)) : QuasiIso (Limits.Pi.map g) := by
  letI (j : I) : QuasiIso (g j) := hg j
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := piHomologyComparison_naturality g i
  haveI : IsIso (homologyMap (Limits.Pi.map g) i ≫ piHomologyComparison L i) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (piHomologyComparison L i)

end HomologicalComplex
