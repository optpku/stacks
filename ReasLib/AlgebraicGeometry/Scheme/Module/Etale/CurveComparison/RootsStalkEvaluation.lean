module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsModuleSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LinearHomStalk
public import ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
import all ReasLib.Algebra.Category.Ring.Sheaf.Units
import all ReasLib.Algebra.Category.Ring.Sheaf.Units.Map

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.AssociatedModule
noncomputable section
universe u

namespace ActualRootsStalk
set_option backward.isDefEq.respectTransparency false
variable {Y : Scheme.{u}} [ConnectedSpace Y] (xbar : GeometricPoint Y) (n : ℕ)
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]

local instance etaleLocallySmall : LocallySmall.{u} Y.Etale :=
  CategoryTheory.locallySmall_self _

local instance : CategoryTheory.Limits.HasLimitsOfShape
    CategoryTheory.Limits.WalkingParallelPair AddCommGrpCat.{u + 1} :=
  AddCommGrpCat.hasLimitsOfShape

local instance : CategoryTheory.Limits.HasLimitsOfShape
    CategoryTheory.Limits.WalkingParallelPair
    (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  letI : CategoryTheory.CreatesLimitsOfShape
      CategoryTheory.Limits.WalkingParallelPair
      (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    Sheaf.createsLimitsOfShape
  exact CategoryTheory.hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape
    (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})

local instance rootsSheaf_hasLimit (Y : Scheme.{u}) (n : ℕ) :
    CategoryTheory.Limits.HasLimit
      (CategoryTheory.Limits.parallelPair
        (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n) 0) := by
  exact CategoryTheory.Limits.HasLimitsOfShape.has_limit _

/-- Evaluate a lifted regular function at the specified geometric point of
the etale neighborhood, via global sections and the affine Spec counit. -/
def sectionRingMap (U : Y.Etale) (p : (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).fiber.obj U) :
    (smallCommStructureSheaf .etale Y).obj.obj (op U) →+* xbar.K :=
  ((Scheme.ΓSpecIso (CommRingCat.of xbar.K)).hom.hom.comp
    (Scheme.Γ.map p.left.op).hom).comp ULift.ringEquiv.toRingHom

/-- A roots section is evaluated through the actual kernel inclusion and
the units of the same structure-ring section. -/
def sectionValue (U : Y.Etale) (p : (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).fiber.obj U)
    (s : (ActualRootsModule.liftedSheaf Y n).obj.obj (op U)) :
    Additive (rootsOfUnity n xbar.K) :=
  Additive.ofMul ⟨Units.map (sectionRingMap xbar U p).toMonoidHom
    (Sheaf.unitsAddSheafUnit (smallCommStructureSheaf .etale Y)
      ((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app (op U) s)), by
      have h := congrArg
        (fun t ↦ ((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app
          (op U)).hom t) (ActualRootsModule.killed Y n (op U) s)
      erw [map_nsmul, map_zero] at h
      have hu := congrArg Additive.toMul h
      change (Sheaf.unitsAddSheafUnit (smallCommStructureSheaf .etale Y)
        ((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app (op U) s)) ^ n = 1 at hu
      apply (mem_rootsOfUnity' n _).mpr
      have hv := congrArg (fun z : xbar.Kˣ ↦ (z : xbar.K))
        (congrArg (Units.map (sectionRingMap xbar U p).toMonoidHom) hu)
      simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using hv⟩

/-- Evaluating the zero roots section gives the identity root. -/
theorem sectionValue_zero (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U) :
    sectionValue xbar n U p 0 = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change Units.map _ (Sheaf.unitsAddSheafUnit _
    (((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app (op U)) 0)) = 1
  erw [map_zero]
  exact (Units.map (sectionRingMap xbar U p).toMonoidHom).map_one

/-- Evaluation of roots sections preserves their additive (multiplicative-units) law. -/
theorem sectionValue_add (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U)
    (s t : (ActualRootsModule.liftedSheaf Y n).obj.obj (op U)) :
    sectionValue xbar n U p (s + t) = sectionValue xbar n U p s + sectionValue xbar n U p t := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change Units.map _ (Sheaf.unitsAddSheafUnit _
      (((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app (op U)) (s + t))) =
    Units.map _ (Sheaf.unitsAddSheafUnit _
      (((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app (op U)) s)) *
    Units.map _ (Sheaf.unitsAddSheafUnit _
      (((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app (op U)) t))
  erw [map_add]
  exact map_mul _ _ _

/-- Evaluation of ring sections commutes with restriction of pointed neighborhoods. -/
theorem sectionRingMap_restrict {U W : Y.Etale} (f : W ⟶ U)
    (p : xbar.toSmallEtalePoint.fiber.obj W)
    (s : (smallCommStructureSheaf .etale Y).obj.obj (op U)) :
    sectionRingMap xbar W p ((smallCommStructureSheaf .etale Y).obj.map f.op s) =
      sectionRingMap xbar U (xbar.toSmallEtalePoint.fiber.map f p) s := by
  change (Scheme.ΓSpecIso (CommRingCat.of xbar.K)).hom.hom
      ((Scheme.Γ.map p.left.op).hom ((Scheme.Γ.map f.left.op).hom s.down)) =
    (Scheme.ΓSpecIso (CommRingCat.of xbar.K)).hom.hom
      ((Scheme.Γ.map (p.left ≫ f.left).op).hom s.down)
  rw [op_comp, Scheme.Γ.map_comp]
  rfl

/-- The kernel inclusion and the ring evaluation both commute with restriction. -/
theorem sectionValue_restrict {U W : Y.Etale} (f : W ⟶ U)
    (p : xbar.toSmallEtalePoint.fiber.obj W)
    (s : (ActualRootsModule.liftedSheaf Y n).obj.obj (op U)) :
    sectionValue xbar n W p ((ActualRootsModule.liftedSheaf Y n).obj.map f.op s) =
      sectionValue xbar n U (xbar.toSmallEtalePoint.fiber.map f p) s := by
  have h := ConcreteCategory.congr_hom
    ((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.naturality f.op) s
  change (kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app (op W)
      ((ActualRootsModule.liftedSheaf Y n).obj.map f.op s) =
    (Sheaf.unitsAddSheaf (smallCommStructureSheaf .etale Y)).obj.map f.op
      ((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app (op U) s) at h
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change sectionRingMap xbar W p
      (Sheaf.unitsAddSheafValue (smallCommStructureSheaf .etale Y)
        ((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app (op W)
          ((ActualRootsModule.liftedSheaf Y n).obj.map f.op s))) =
    sectionRingMap xbar U (xbar.toSmallEtalePoint.fiber.map f p)
      (Sheaf.unitsAddSheafValue (smallCommStructureSheaf .etale Y)
        ((kernel.ι (Sheaf.unitsNsmul (smallCommStructureSheaf .etale Y) n)).hom.app (op U) s))
  erw [h]
  exact sectionRingMap_restrict xbar f p _


/- The sectionwise maps form a genuine cocone over the pointed-neighborhood
  diagram.  The stalk evaluation below is its colimit descendant; no section
  representative is selected. -/
def evaluationCoconeHom (U : Y.Etale)
    (p : xbar.toSmallEtalePoint.fiber.obj U) :
    (CategoryTheory.forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))
      AddCommGrpCat.{u + 1}).obj ((ActualRootsModule.liftedSheaf Y n).obj.obj (op U)) →+
      ULift.{u + 1} (Additive (rootsOfUnity n xbar.K)) :=
  { toFun := fun s ↦ ULift.up (sectionValue xbar n U p s)
    map_zero' := congrArg ULift.up (sectionValue_zero xbar n U p)
    map_add' := fun s t ↦ congrArg ULift.up (sectionValue_add xbar n U p s t) }

def evaluationCocone (U : Y.Etale)
    (p : xbar.toSmallEtalePoint.fiber.obj U) :
    (CategoryTheory.forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))
      AddCommGrpCat.{u + 1}).obj ((ActualRootsModule.liftedSheaf Y n).obj.obj (op U)) ⟶
      AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity n xbar.K))) :=
  AddCommGrpCat.ofHom (evaluationCoconeHom xbar n U p)

theorem evaluationCocone_naturality {U W : Y.Etale} (f : W ⟶ U)
    (p : xbar.toSmallEtalePoint.fiber.obj W) :
    AddCommGrpCat.ofHom
      (((ActualRootsModule.liftedSheaf Y n).obj.map f.op).hom.toAddMonoidHom) ≫
        evaluationCocone xbar n W p =
        evaluationCocone xbar n U (xbar.toSmallEtalePoint.fiber.map f p) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  exact congrArg ULift.up (sectionValue_restrict xbar n f p s)

def evaluationDesc :
    xbar.toSmallEtalePoint.presheafFiber.obj
        ((ActualRootsModule.liftedSheaf Y n).obj ⋙
          (CategoryTheory.forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))
            AddCommGrpCat.{u + 1})) ⟶
      AddCommGrpCat.of (ULift.{u + 1} (Additive (rootsOfUnity n xbar.K))) :=
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))
        AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))
        AddCommGrpCat.{u + 1})
  xbar.toSmallEtalePoint.presheafFiberDesc
    (fun U p ↦ evaluationCocone xbar n U p)
    (fun {_ _} f p ↦ evaluationCocone_naturality xbar n f p)

def evaluate
    (s : (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} n) xbar).obj
      (ActualRootsModule.liftedSheaf Y n)) : Additive (rootsOfUnity n xbar.K) :=
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))
        AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))
        AddCommGrpCat.{u + 1})
  let e := (xbar.toSmallEtalePoint.presheafFiberCompIso
    (CategoryTheory.forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))
      AddCommGrpCat.{u + 1})).app (ActualRootsModule.liftedSheaf Y n).obj
  ((evaluationDesc xbar n) (e.inv.hom s)).down

theorem evaluate_germ (U : Y.Etale)
    (p : xbar.toSmallEtalePoint.fiber.obj U)
    (s : (ActualRootsModule.liftedSheaf Y n).obj.obj (op U)) :
    evaluate xbar n (xbar.toSmallEtalePoint.toPresheafFiber U p
      (ActualRootsModule.liftedSheaf Y n).obj s) = sectionValue xbar n U p s := by
  let F := CategoryTheory.forget₂
    (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)) AddCommGrpCat.{u + 1}
  letI : PreservesFilteredColimitsOfSize.{u, u} F :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} F
  let P := (ActualRootsModule.liftedSheaf Y n).obj
  let e := (xbar.toSmallEtalePoint.presheafFiberCompIso F).app P
  have h : F.map (xbar.toSmallEtalePoint.toPresheafFiber U p P) ≫ e.inv =
      xbar.toSmallEtalePoint.toPresheafFiber U p (P ⋙ F) := by
    apply (Iso.comp_inv_eq e).mpr
    exact (xbar.toSmallEtalePoint.toPresheafFiber_presheafFiberCompIso_hom_app F U p P).symm
  have hdesc := ConcreteCategory.congr_hom
    (xbar.toSmallEtalePoint.toPresheafFiber_presheafFiberDesc
      (fun U p ↦ evaluationCocone xbar n U p)
      (fun {_ _} f p ↦ evaluationCocone_naturality xbar n f p) U p) s
  change ((evaluationDesc xbar n)
    ((F.map (xbar.toSmallEtalePoint.toPresheafFiber U p P) ≫ e.inv) s)).down = _
  rw [h]
  exact congrArg ULift.down hdesc

def map : (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} n) xbar).obj
    (ActualRootsModule.liftedSheaf Y n) →+ Additive (rootsOfUnity n xbar.K) where
  toFun := evaluate xbar n
  map_zero' := by
    have h := evaluate_germ xbar n (Etale.globalEtale Y)
      (Over.homMk xbar.hom (Category.comp_id _)) 0
    simpa only [map_zero, sectionValue_zero] using h
  map_add' := by
    intro s t
    letI : PreservesFilteredColimitsOfSize.{u, u}
        (CategoryTheory.forget (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))) :=
      preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
        (CategoryTheory.forget (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)))
    obtain ⟨U, p, a, b, rfl, rfl⟩ := xbar.toSmallEtalePoint.toPresheafFiber_jointly_surjective₂
      (P := (ActualRootsModule.liftedSheaf Y n).obj) s t
    erw [← map_add, evaluate_germ, evaluate_germ, evaluate_germ]
    exact sectionValue_add xbar n U p a b

/-- Smoothness of mu_n for n invertible ensures every residue-field root
lifts etale locally; the displayed evaluation map is then bijective. -/
theorem map_bijective (hn : IsUnit (n : xbar.K)) : Function.Bijective (map xbar n) := sorry

def equiv (hn : IsUnit (n : xbar.K)) :
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} n) xbar).obj
      (ActualRootsModule.liftedSheaf Y n) ≃+ Additive (rootsOfUnity n xbar.K) :=
  AddEquiv.ofBijective (map xbar n) (map_bijective xbar n hn)

end ActualRootsStalk
