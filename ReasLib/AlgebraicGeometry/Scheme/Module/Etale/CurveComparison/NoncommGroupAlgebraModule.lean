module

public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Module.End
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedRing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ModuleRestrictionIso
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteFreeModuleResolution

@[expose] public section
open CategoryTheory
noncomputable section
universe u v

namespace NoncommGroupAlgebraModule
variable (R : Type u) [Ring R]
variable (G : Type v) [Group G]

/-- The representation carrier with its new group-algebra action. -/
def Carrier (M : Action (ModuleCat.{max u v} R) G) := M.V

instance carrier_addCommGroup (M : Action (ModuleCat.{max u v} R) G) : AddCommGroup (Carrier R G M) :=
  inferInstanceAs (AddCommGroup M.V)

/-- Finite group-algebra sums act by LEFT coefficients and the specified group action. -/
def scalar (M : Action (ModuleCat.{max u v} R) G) (r : MonoidAlgebra R G) (m : Carrier R G M) :
    Carrier R G M := r.coeff.sum (fun g a ↦ a • (M.ρ g).hom m)

@[simp]
theorem scalar_single (M : Action (ModuleCat.{max u v} R) G) (g : G) (a : R)
    (m : Carrier R G M) :
    scalar R G M (MonoidAlgebra.single g a) m = a • (M.ρ g).hom m := by
  change (Finsupp.single g a).sum (fun g a ↦ a • (M.ρ g).hom m) = _
  exact Finsupp.sum_single_index (by simp)

/-- The finite sum respects multiplication because the group maps are coefficient-linear. -/
theorem scalar_mul (M : Action (ModuleCat.{max u v} R) G) (r s : MonoidAlgebra R G)
    (x : Carrier R G M) :
    scalar R G M (r * s) x = scalar R G M r (scalar R G M s x) := by
  classical
  let ρ : G →* AddMonoid.End M.V :=
    { toFun := fun g ↦ (M.ρ g).hom.toAddMonoidHom
      map_one' := by
        ext x
        exact congrArg (fun k : End M.V ↦ k.hom x) M.ρ.map_one
      map_mul' := by
        intro g h
        ext x
        exact congrArg (fun k : End M.V ↦ k.hom x) (M.ρ.map_mul g h) }
  have hc (a : R) (g : G) : Commute (Module.toAddMonoidEnd R M.V a) (ρ g) := by
    ext x
    change a • (M.ρ g).hom x = (M.ρ g).hom (a • x)
    exact ((M.ρ g).hom.map_smul a x).symm
  let φ := MonoidAlgebra.liftNCRingHom (Module.toAddMonoidEnd R M.V) ρ hc
  have hφ (t : MonoidAlgebra R G) (m : M.V) : φ t m = scalar R G M t m := by
    change (t.coeff.sum (fun g a ↦ Module.toAddMonoidEnd R M.V a * ρ g)) m = _
    rw [Finsupp.sum_apply'' _ _ _ rfl (fun _ _ ↦ rfl)]
    rfl
  have hm := congrArg (fun k : AddMonoid.End M.V ↦ k x) (φ.map_mul r s)
  change φ (r * s) x = φ r (φ s x) at hm
  simpa only [hφ] using! hm

/-- This is an action by additive endomorphisms, without any CommRing premise. -/
instance groupAlgebraModule (M : Action (ModuleCat.{max u v} R) G) :
    Module (MonoidAlgebra R G) (Carrier R G M) where
  smul := scalar R G M
  one_smul := by
    classical
    intro m
    change (Finsupp.single (1 : G) (1 : R)).sum (fun g a ↦ a • (M.ρ g).hom m) = m
    calc
      _ = (fun g a ↦ a • (M.ρ g).hom m) 1 1 :=
        Finsupp.sum_single_index (a := (1 : G)) (b := (1 : R))
          (h := fun g a ↦ a • (M.ρ g).hom m) (by simp)
      _ = m := by simpa using (M.ρ.map_one.hom.hom m)
  mul_smul := scalar_mul R G M
  smul_zero := by
    classical
    intro r
    change r.coeff.sum (fun g a ↦ a • (M.ρ g).hom 0) = 0
    rw [Finsupp.sum]
    simp
  smul_add := by
    classical
    intro r x y
    change (∑ g ∈ r.coeff.support, r.coeff g • (M.ρ g).hom (x + y)) =
      (∑ g ∈ r.coeff.support, r.coeff g • (M.ρ g).hom x) +
        ∑ g ∈ r.coeff.support, r.coeff g • (M.ρ g).hom y
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g hg
    rw [← smul_add]
    exact congrArg (fun z ↦ r.coeff g • z) ((M.ρ g).hom.map_add x y)
  zero_smul := by
    classical
    intro m
    change (0 : G →₀ R).sum (fun g a ↦ a • (M.ρ g).hom m) = 0
    rw [Finsupp.sum]
    simp
  add_smul := by
    classical
    intro r s m
    change (r + s).coeff.sum (fun g a ↦ a • (M.ρ g).hom m) = _
    rw [show (r + s).coeff = r.coeff + s.coeff by rfl]
    apply Finsupp.sum_add_index
    · intro g hg
      simp
    · intro g hg a b
      rw [add_smul]

/-- Bundle exactly that action. -/
def module (M : Action (ModuleCat.{max u v} R) G) : ModuleCat.{max u v} (MonoidAlgebra R G) :=
  ModuleCat.of (MonoidAlgebra R G) (Carrier R G M)

/-- Equivariance and coefficient linearity commute with the specified finite sum. -/
theorem scalar_map {M N : Action (ModuleCat.{max u v} R) G} (f : M ⟶ N)
    (r : MonoidAlgebra R G) (m : Carrier R G M) :
    f.hom.hom (scalar R G M r m) = scalar R G N r (f.hom.hom m) := by
  classical
  change f.hom.hom (∑ g ∈ r.coeff.support, r.coeff g • (M.ρ g).hom m) =
    ∑ g ∈ r.coeff.support, r.coeff g • (N.ρ g).hom (f.hom.hom m)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [f.hom.hom.map_smul]
  exact congrArg (fun x ↦ r.coeff g • x)
    (congrArg (fun k : M.V ⟶ N.V ↦ k.hom m) (f.comm g))

/-- Equivariant R-linear maps are linear for the actual group-algebra sum action. -/
def toFunctor : Action (ModuleCat.{max u v} R) G ⥤ ModuleCat.{max u v} (MonoidAlgebra R G) where
  obj := module R G
  map f := ModuleCat.ofHom
    { toFun := fun x ↦ f.hom.hom x
      map_add' := f.hom.hom.map_add
      map_smul' := fun r m ↦ scalar_map R G f r m }
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- The actual noncommutative coefficient inclusion. -/
abbrev scalarHom : R →+* MonoidAlgebra R G := MonoidAlgebra.singleOneRingHom

/-- Group basis elements commute with the coefficient subring, so this
particular action is R-linear; general group-algebra elements need not be. -/
def groupLinear (M : ModuleCat.{max u v} (MonoidAlgebra R G)) (g : G) :
    (ModuleCat.restrictScalars (scalarHom R G)).obj M →ₗ[R]
      (ModuleCat.restrictScalars (scalarHom R G)).obj M :=
  -- Local instance justification (defeq pin): expose the actual scalar inclusion on this module carrier.
  letI := Module.compHom M (scalarHom R G)
  { toFun := fun x ↦ MonoidAlgebra.single g (1 : R) • (show M from x)
    map_add' := by intros; exact smul_add _ _ _
    map_smul' := by
      intro a x
      change MonoidAlgebra.single g (1 : R) • ((scalarHom R G) a • (x : M)) =
        (scalarHom R G) a • (MonoidAlgebra.single g (1 : R) • (x : M))
      rw [← mul_smul, ← mul_smul]
      congr 1
      simp [scalarHom, MonoidAlgebra.single_mul_single] }

/-- Recover the original coefficient and group actions from actual scalars and Dirac elements. -/
def fromFunctor : ModuleCat.{max u v} (MonoidAlgebra R G) ⥤ Action (ModuleCat.{max u v} R) G where
  obj M :=
    -- Local instance justification (defeq pin): the recovered group maps use this same coefficient restriction.
    letI := Module.compHom M (scalarHom R G)
    { V := (ModuleCat.restrictScalars (scalarHom R G)).obj M
      ρ := { toFun := fun g ↦ ModuleCat.ofHom (groupLinear R G M g)
             map_one' := by
               apply ModuleCat.hom_ext
               apply LinearMap.ext
               intro x
               change MonoidAlgebra.single (1 : G) (1 : R) • (x : M) = x
               exact one_smul _ _
             map_mul' := by
               intro g h
               apply ModuleCat.hom_ext
               apply LinearMap.ext
               intro x
               change MonoidAlgebra.single (g * h) (1 : R) • (x : M) =
                 MonoidAlgebra.single g (1 : R) • (MonoidAlgebra.single h (1 : R) • (x : M))
               rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul] } }
  map f := { hom := (ModuleCat.restrictScalars (scalarHom R G)).map f
             comm := fun g ↦ by
               ext x
               change f.hom (MonoidAlgebra.single g (1 : R) • x) =
                 MonoidAlgebra.single g (1 : R) • f.hom x
               exact f.hom.map_smul _ _ }
  map_id := by intros; rfl
  map_comp := by intros; rfl

instance fromFunctor_additive : (fromFunctor R G).Additive where
  map_add := by
    intros M N f g
    apply Action.hom_ext
    change (ModuleCat.restrictScalars (scalarHom R G)).map (f + g) =
      (ModuleCat.restrictScalars (scalarHom R G)).map f +
        (ModuleCat.restrictScalars (scalarHom R G)).map g
    exact (ModuleCat.restrictScalars (scalarHom R G)).map_add

instance fromFunctor_preservesHomology : (fromFunctor R G).PreservesHomology where
  preservesKernels {_X _Y} f :=
    Action.preservesLimit_of_preserves (fromFunctor R G) _
      (inferInstanceAs (Limits.PreservesLimit (Limits.parallelPair f 0)
        (ModuleCat.restrictScalars (scalarHom R G))))
  preservesCokernels {_X _Y} f :=
    Action.preservesColimit_of_preserves (fromFunctor R G) _
      (inferInstanceAs (Limits.PreservesColimit (Limits.parallelPair f 0)
        (ModuleCat.restrictScalars (scalarHom R G))))

/-- Identity on vectors identifies recovered actions with the given representation. -/
def actionIso (M : Action (ModuleCat.{max u v} R) G) :
    (fromFunctor R G).obj ((toFunctor R G).obj M) ≅ M :=
  Action.mkIso
    (ActualModuleRestriction.restrictionIso (scalarHom R G) (module R G M) M.V
      (AddEquiv.refl _) (by
        intro a x
        change scalar R G M (MonoidAlgebra.single 1 a) x = a • (show M.V from x)
        rw [scalar_single]
        exact congrArg (fun k : End M.V ↦ a • k.hom x) M.ρ.map_one)) (fun g ↦ by
          ext x
          change scalar R G M (MonoidAlgebra.single g 1) x = (M.ρ g).hom x
          simp)

@[simp]
theorem actionIso_hom_apply (M : Action (ModuleCat.{max u v} R) G) (x : M.V) :
    (actionIso R G M).hom.hom x = x := rfl

@[simp]
theorem actionIso_inv_apply (M : Action (ModuleCat.{max u v} R) G) (x : M.V) :
    (actionIso R G M).inv.hom x = x := rfl

/-- Finiteness of a group algebra is used only for a genuinely finite group. -/
theorem ring_finite [Finite R] [Finite G] : Finite (MonoidAlgebra R G) :=
  Finite.of_injective (fun x : MonoidAlgebra R G ↦ (x.coeff : G → R))
    (DFunLike.coe_injective.comp MonoidAlgebra.coeff_injective)

/-- The bundled group-algebra carrier is still the original finite set. -/
theorem module_finite (M : Action (ModuleCat.{max u v} R) G) [Finite M.V] :
    Finite (module R G M) := inferInstanceAs (Finite M.V)

end NoncommGroupAlgebraModule
