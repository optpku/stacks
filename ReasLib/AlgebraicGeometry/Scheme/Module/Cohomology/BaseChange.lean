module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite

/-!
# Base Change for Scheme Cohomology

This leaf records affine-base cohomology comparisons after extension of scalars
along flat and finite locally free algebras.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y : Scheme.{u}}

private theorem globalSectionsMap_pullback_comp
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B)))) :
    globalSectionsMap (h ≫ f) = (globalSectionsMap g).comp (algebraMap A B) := by
  rw [sq.w]
  rw [globalSectionsMap_eq_appTop, globalSectionsMap_eq_appTop]
  change (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap A B))).appTop ≫ g.appTop).hom) =
    ((CommRingCat.ofHom (algebraMap A B) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
      g.appTop).hom)
  have hΓ := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A B))
  have hΓ' := congrArg (fun k => k ≫ g.appTop) hΓ
  exact (congrArg (fun k => k.hom) hΓ').symm

theorem cohomology_scalar_object_eq
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (G : Y.Modules) (i : ℕ) :
    cohomology (h ≫ f) G i =
      (ModuleCat.restrictScalars (algebraMap A B)).obj (cohomology g G i) := by
  change (ModuleCat.restrictScalars (globalSectionsMap (h ≫ f))).obj _ = _
  rw [globalSectionsMap_pullback_comp f g h sq]
  rfl

theorem cohomologyPullback_map_add
    (f : X ⟶ Spec (CommRingCat.of A)) (h : Y ⟶ X)
    (F : X.Modules) (i : ℕ) (x y : cohomology f F i) :
    cohomologyPullback f h F i (x + y) =
      cohomologyPullback f h F i x + cohomologyPullback f h F i y := by
  simp only [cohomologyPullback, map_add]
  exact AddMonoidHom.map_add _ _ _

theorem cohomologyPullback_map_smul
    (f : X ⟶ Spec (CommRingCat.of A)) (h : Y ⟶ X)
    (F : X.Modules) (i : ℕ) (r : A) (x : cohomology f F i) :
    cohomologyPullback f h F i (r • x) =
      r • cohomologyPullback f h F i x := sorry

noncomputable def cohomologyPullbackHom
    (f : X ⟶ Spec (CommRingCat.of A)) (h : Y ⟶ X)
    (F : X.Modules) (i : ℕ) :
    cohomology f F i ⟶ cohomology (h ≫ f) ((Scheme.Modules.pullback h).obj F) i :=
  let l : (cohomology f F i) →ₗ[A]
      cohomology (h ≫ f) ((Scheme.Modules.pullback h).obj F) i :=
    { toFun := cohomologyPullback f h F i
      map_add' := cohomologyPullback_map_add f h F i
      map_smul' := cohomologyPullback_map_smul f h F i }
  ConcreteCategory.ofHom (C := ModuleCat A) l

/-- The canonical affine cohomology comparison attached to the cartesian square.

It is the scalar-extension transpose of the cohomology pullback induced by the cartesian
projection `h`; the scalar identification is the one forced by the square and the affine
`ΓSpecIso` naturality. -/
noncomputable def cohomologyBaseChangeHom
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (F : X.Modules) (i : ℕ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj (cohomology f F i) ⟶
      cohomology g ((Scheme.Modules.pullback h).obj F) i :=
  let e : cohomology (h ≫ f) ((Scheme.Modules.pullback h).obj F) i =
      (ModuleCat.restrictScalars (algebraMap A B)).obj
        (cohomology g ((Scheme.Modules.pullback h).obj F) i) :=
    cohomology_scalar_object_eq f g h sq ((Scheme.Modules.pullback h).obj F) i
  let β : cohomology (h ≫ f) ((Scheme.Modules.pullback h).obj F) i ⟶
      (ModuleCat.restrictScalars (algebraMap A B)).obj
        (cohomology g ((Scheme.Modules.pullback h).obj F) i) := eqToHom e
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _).symm
    (cohomologyPullbackHom f h F i ≫ β)

/-- The affine tensor comparison is characterized by the prescribed cohomology pullback,
with the scalar identification induced by the cartesian square. -/
theorem cohomologyBaseChangeHom_adjunction
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (F : X.Modules) (i : ℕ) :
    (ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _
        (cohomologyBaseChangeHom f g h sq F i) =
      cohomologyPullbackHom f h F i ≫
        eqToHom (cohomology_scalar_object_eq f g h sq
          ((Scheme.Modules.pullback h).obj F) i) := by
  exact Equiv.apply_symm_apply _ _

/-- On the tensor generators, the affine comparison is pullback of cohomology classes. -/
theorem cohomologyBaseChangeHom_one_tmul
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (F : X.Modules) (i : ℕ) (x : cohomology f F i) :
    cohomologyBaseChangeHom f g h sq F i ((1 : B) ⊗ₜ[A] x) =
      (eqToHom (cohomology_scalar_object_eq f g h sq
        ((Scheme.Modules.pullback h).obj F) i)) (cohomologyPullback f h F i x) := by
  change ((ModuleCat.extendRestrictScalarsAdj (algebraMap A B)).homEquiv _ _
    (cohomologyBaseChangeHom f g h sq F i)) x = _
  rw [cohomologyBaseChangeHom_adjunction]
  rfl

/-- Flat base change makes the specified affine cohomology comparison invertible. -/
theorem isIso_cohomologyBaseChangeHom
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [Module.Flat A B] [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIso (cohomologyBaseChangeHom f g h sq F i) := sorry

/-- In a cartesian square over `Spec A` and `Spec B`, the specified affine cohomology
comparison is invertible under flat base change. -/
theorem cohomology_baseChange_of_flat
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [Module.Flat A B] [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIso (cohomologyBaseChangeHom f g h sq F i) := by
  exact isIso_cohomologyBaseChangeHom f g h sq F i

/- The object-level affine comparison is retained as a corollary of the specified map.
The witness is `cohomologyBaseChangeHom`, so the scalar-extension comparison is preserved. -/
theorem cohomology_baseChange_of_flat_objects_isomorphic
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [Module.Flat A B] [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIsomorphic
      ((ModuleCat.extendScalars (algebraMap A B)).obj (cohomology f F i))
      (cohomology g ((Scheme.Modules.pullback h).obj F) i) := by
  letI : IsIso (cohomologyBaseChangeHom f g h sq F i) :=
    cohomology_baseChange_of_flat f g h sq F i
  exact ⟨asIso (cohomologyBaseChangeHom f g h sq F i)⟩

/-- In a cartesian square over `Spec A` and `Spec B`, extension of scalars along a finite
locally free `A`-algebra carries the cohomology of a quasicoherent module to the cohomology of
its pullback. -/
theorem cohomology_baseChange_of_finiteLocallyFree
    (f : X ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of B))
    (h : Y ⟶ X)
    (sq : IsPullback h g f (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [Module.FiniteLocallyFree A B]
    (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) :
    IsIsomorphic
      ((ModuleCat.extendScalars (algebraMap A B)).obj (cohomology f F i))
      (cohomology g ((Scheme.Modules.pullback h).obj F) i) := sorry

end AlgebraicGeometry.Scheme.Hom
