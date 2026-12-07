module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.SheafPullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.AssociatedStructureSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelianYoneda.Weak

/-!
# Objectwise cohomology on groupoid fibrations

Cohomology at an object agrees with cohomology of the inverse image on the
big standard site of its underlying scheme. In the étale topology it also
agrees with cohomology of the small étale restriction, for both abelian
sheaves and structure-sheaf modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory GroupoidsOver

noncomputable section

universe u w

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- Restriction to the big site of the scheme underlying `x`, on abelian sheaves.
Its action on morphisms is precomposition with the existing Yoneda evaluation. -/
def pullbackSheafFunctor (𝒳 : GroupoidsOver S) (τ : StandardTopology)
    (x : 𝒳.total) :
    Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u} ⥤
      Sheaf (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u} where
  obj F := pullbackSheaf τ x F
  map f := ⟨Functor.whiskerLeft (yonedaEval x).op f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance pullbackSheafFunctor_additive (𝒳 : GroupoidsOver S) (τ : StandardTopology)
    (x : 𝒳.total) : (pullbackSheafFunctor 𝒳 τ x).Additive where
  map_add := by intros; rfl

/-- Restriction to the localized site preserves finite limits. -/
theorem pullbackSheafFunctor_preservesFiniteLimits (𝒳 : GroupoidsOver S)
    (τ : StandardTopology) (x : 𝒳.total) :
    CategoryTheory.Limits.PreservesFiniteLimits (pullbackSheafFunctor 𝒳 τ x) := by
  have : CategoryTheory.Limits.PreservesFiniteLimits
      (pullbackSheafFunctor 𝒳 τ x ⋙
        sheafToPresheaf (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u}) := by
    change CategoryTheory.Limits.PreservesFiniteLimits
      (sheafToPresheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u} ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (yonedaEval x).op)
    infer_instance
  exact CategoryTheory.Limits.preservesFiniteLimits_of_reflects_of_preserves
    (pullbackSheafFunctor 𝒳 τ x)
    (sheafToPresheaf (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u})

/-- Restriction to the localized site preserves finite colimits. -/
theorem pullbackSheafFunctor_preservesFiniteColimits (𝒳 : GroupoidsOver S)
    (τ : StandardTopology) (x : 𝒳.total) :
    CategoryTheory.Limits.PreservesFiniteColimits (pullbackSheafFunctor 𝒳 τ x) := sorry

attribute [local instance] pullbackSheafFunctor_preservesFiniteLimits
  pullbackSheafFunctor_preservesFiniteColimits

/-- The free-representable comparison for restriction to `x`. The identity generator
on the big site is sent to the section represented by the selected cartesian lift
into `x`, followed by the sheafification unit. No inverse is selected. -/
def cohomologyRestrictionGenerator (𝒳 : GroupoidsOver S) (τ : StandardTopology)
    (x : 𝒳.total)
    [HasSheafify (𝒳.associatedTopology τ) AddCommGrpCat.{u}]
    [HasSheafify (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u}] :
    GrothendieckTopology.FreeAbelianYoneda.obj
        (τ.overTopology (𝒳.p.obj x).left) (Over.mk (𝟙 (𝒳.p.obj x).left)) ⟶
      pullbackSheaf τ x
        (GrothendieckTopology.FreeAbelianYoneda.obj (𝒳.associatedTopology τ) x) :=
  (GrothendieckTopology.FreeAbelianYoneda.homEquiv
    (τ.overTopology (𝒳.p.obj x).left) (Over.mk (𝟙 (𝒳.p.obj x).left)) _).symm
      ((toSheafify (𝒳.associatedTopology τ) (CategoryTheory.FreeAbelianYoneda.obj x)).app
        (Opposite.op ((yonedaEval x).obj (Over.mk (𝟙 (𝒳.p.obj x).left))))
        (FreeAbelianGroup.of
          ((Functor.Cleavage.ofIsFibered 𝒳.p).cartesianHom
            ((Over.iteratedSliceBackward (𝒳.p.obj x)).obj
              (Over.mk (𝟙 (𝒳.p.obj x).left))).hom
            (⟨x, rfl⟩ : 𝒳.p.Fiber (𝒳.p.obj x)))))

/-- The canonical cohomological restriction: apply exact restriction to an Ext class
and precompose with the free-representable comparison. The output universe of Ext
is independent of the coefficient universe. -/
def cohomologyRestriction (𝒳 : GroupoidsOver S) (τ : StandardTopology)
    (x : 𝒳.total) (F : Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u}) (p : ℕ)
    [HasSheafify (𝒳.associatedTopology τ) AddCommGrpCat.{u}]
    [HasSheafify (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u}]
    [HasExt.{w} (Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u})] :
    Sheaf.H'.{w} F p x ⟶
      Sheaf.H'.{w} (pullbackSheaf τ x F) p (Over.mk (𝟙 (𝒳.p.obj x).left)) :=
  AddCommGrpCat.ofHom
    (((Abelian.Ext.mk₀.{w} (cohomologyRestrictionGenerator 𝒳 τ x)).precomp
      (pullbackSheaf τ x F) (zero_add p)).comp
        ((pullbackSheafFunctor 𝒳 τ x).mapExtAddHom.{w, w}
          (GrothendieckTopology.FreeAbelianYoneda.obj (𝒳.associatedTopology τ) x) F p))

/-- Stacks 075F: it is the canonical restriction map that is invertible. -/
theorem cohomologyRestriction_isIso (𝒳 : GroupoidsOver S) (τ : StandardTopology)
    (x : 𝒳.total) (F : Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u}) (p : ℕ)
    [HasSheafify (𝒳.associatedTopology τ) AddCommGrpCat.{u}]
    [HasSheafify (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u}]
    [HasExt.{w} (Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u})] :
    IsIso (cohomologyRestriction.{u, w} 𝒳 τ x F p) := sorry

/-- The canonical comparison for every CFG, without any Ext-smallness assumption.
The Ext groups are taken in `u + 1`, where `HasExt.standard` applies even if
there are `u + 1`-many components. The coefficients remain `u`-valued. -/
def cohomologyRestrictionLarge (𝒳 : GroupoidsOver S) (τ : StandardTopology)
    (x : 𝒳.total) (F : Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u}) (p : ℕ)
    [HasSheafify (𝒳.associatedTopology τ) AddCommGrpCat.{u}]
    [HasSheafify (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u}] :=
  letI := HasExt.standard (Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u})
  letI := HasExt.standard (Sheaf (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u})
  cohomologyRestriction.{u, u + 1} 𝒳 τ x F p

/-- The canonical big-site comparison in a universe available for every CFG. -/
@[stacks 075F]
theorem cohomologyRestrictionLarge_isIso (𝒳 : GroupoidsOver S) (τ : StandardTopology)
    (x : 𝒳.total) (F : Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u}) (p : ℕ)
    [HasSheafify (𝒳.associatedTopology τ) AddCommGrpCat.{u}]
    [HasSheafify (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u}] :
    IsIso (cohomologyRestrictionLarge 𝒳 τ x F p) := by
  letI := HasExt.standard (Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u})
  letI := HasExt.standard (Sheaf (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u})
  exact cohomologyRestriction_isIso 𝒳 τ x F p

/-- For a category fibred in groupoids `𝒳` over `(Sch/S)_fppf`,
a standard topology `τ`, an object `x` lying over `U = p(x)`, and an abelian
sheaf `F` on `𝒳_τ`, objectwise cohomology `H^p_τ(x, F)` agrees with
cohomology of `x⁻¹ F` on `(Sch/U)_τ`, in any available Ext output universe.
For arbitrary CFGs without an Ext-smallness assumption, use
`cohomologyRestrictionLarge_isIso`. -/
theorem cohomology_isomorphic_pullback (𝒳 : GroupoidsOver S)
    (τ : StandardTopology) (x : 𝒳.total)
    (F : Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u}) (p : ℕ)
    [HasSheafify (𝒳.associatedTopology τ) AddCommGrpCat.{u}]
    [HasSheafify (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u}]
    [HasExt.{w} (Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u})]
    [HasExt.{w} (Sheaf (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u})] :
    IsIsomorphic (Sheaf.H'.{w} F p x)
      (Sheaf.H'.{w} (pullbackSheaf τ x F) p (Over.mk (𝟙 (𝒳.p.obj x).left))) := by
  letI := cohomologyRestriction_isIso.{u, w} 𝒳 τ x F p
  exact ⟨asIso (cohomologyRestriction.{u, w} 𝒳 τ x F p)⟩

/-- For the étale topology, objectwise cohomology `H^p_étale(x, F)`
also agrees with cohomology of `F|_{U_étale}` on the small étale site of
`U = p(x)`. -/
theorem cohomology_isomorphic_smallEtale (𝒳 : GroupoidsOver S) (x : 𝒳.total)
    (F : Sheaf 𝒳.etaleTopology AddCommGrpCat.{u}) (p : ℕ)
    [HasSheafify 𝒳.etaleTopology AddCommGrpCat.{u}]
    [HasSheafify ((𝒳.p.obj x).left.smallEtaleTopology) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf 𝒳.etaleTopology AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf ((𝒳.p.obj x).left.smallEtaleTopology) AddCommGrpCat.{u})] :
    IsIsomorphic (F.H' p x)
      ((restrictEtaleSheaf x F).H' p (Scheme.Etale.mk (𝟙 (𝒳.p.obj x).left))) :=
  sorry

/-- Module-valued form of the big-site comparison: cohomology of an
`𝒪_𝒳`-module at `x` agrees with cohomology of the inverse image of its
underlying abelian sheaf on `(Sch/U)_τ`. -/
theorem cohomology_isomorphic_pullback_modules (𝒳 : GroupoidsOver S)
    (τ : StandardTopology) (x : 𝒳.total)
    (F : SheafOfModules.{u} (associatedStructureSheaf 𝒳 τ)) (p : ℕ)
    [HasSheafify (𝒳.associatedTopology τ) AddCommGrpCat.{u}]
    [HasSheafify (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (𝒳.associatedTopology τ) AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf (τ.overTopology (𝒳.p.obj x).left) AddCommGrpCat.{u})] :
    IsIsomorphic
      (((SheafOfModules.toSheaf (associatedStructureSheaf 𝒳 τ)).obj F).H' p x)
      ((pullbackSheaf τ x
          ((SheafOfModules.toSheaf (associatedStructureSheaf 𝒳 τ)).obj F)).H' p
        (Over.mk (𝟙 (𝒳.p.obj x).left))) := by
  exact cohomology_isomorphic_pullback 𝒳 τ x
    ((SheafOfModules.toSheaf (associatedStructureSheaf 𝒳 τ)).obj F) p

/-- Module-valued form of the small-étale comparison: cohomology of an étale
`𝒪_𝒳`-module at `x` agrees with cohomology of the small-étale restriction of
its underlying abelian sheaf. -/
theorem cohomology_isomorphic_smallEtale_modules (𝒳 : GroupoidsOver S)
    (x : 𝒳.total) (F : SheafOfModules.{u} (associatedStructureSheaf 𝒳 .etale))
    (p : ℕ)
    [HasSheafify 𝒳.etaleTopology AddCommGrpCat.{u}]
    [HasSheafify ((𝒳.p.obj x).left.smallEtaleTopology) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf 𝒳.etaleTopology AddCommGrpCat.{u})]
    [HasExt.{u} (Sheaf ((𝒳.p.obj x).left.smallEtaleTopology) AddCommGrpCat.{u})] :
    IsIsomorphic
      (((SheafOfModules.toSheaf (associatedStructureSheaf 𝒳 .etale)).obj F).H' p x)
      ((restrictEtaleSheaf x
          ((SheafOfModules.toSheaf (associatedStructureSheaf 𝒳 .etale)).obj F)).H' p
        (Scheme.Etale.mk (𝟙 (𝒳.p.obj x).left))) := by
  exact cohomology_isomorphic_smallEtale 𝒳 x
    ((SheafOfModules.toSheaf (associatedStructureSheaf 𝒳 .etale)).obj F) p


end AlgebraicGeometry.GroupoidsOver
