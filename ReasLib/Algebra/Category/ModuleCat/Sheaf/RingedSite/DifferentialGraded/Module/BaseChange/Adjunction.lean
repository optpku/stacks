module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.BaseChange
public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars.Adjunction
public import Mathlib.CategoryTheory.Shift.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Homotopy.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Complex.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base-change adjunction for differential graded module sheaves

A monoidal adjunction `F ⊣ G` and a differential graded algebra morphism `F(A) ⟶ B`
determine both sides of a module adjunction.  Pullback is extension of scalars after transport
by `F`; pushforward transports by `G` and restricts scalars along the adjoint mate
`A ⟶ G(B)`.  The construction is transported through the canonical equivalence between
differential graded modules and right module objects.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe uC vC wC uD vD wD u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule.BaseChange

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{wC} RingCat.{wC})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{wD} RingCat.{wD})]
variable [HasWeakSheafify JC AddCommGrpCat.{wC}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{wC}]
variable [HasWeakSheafify JD AddCommGrpCat.{wD}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{wD}]
variable [UnivLE.{max uC vC, wC}] [UnivLE.{max uD vD, wD}]
variable {OC : Sheaf JC CommRingCat.{wC}} {OD : Sheaf JD CommRingCat.{wD}}

variable {F : CochainComplex
    (DifferentialGradedAlgebra.moduleCategory (J := JC) (𝒪 := OC)) ℤ ⥤
  CochainComplex
    (DifferentialGradedAlgebra.moduleCategory (J := JD) (𝒪 := OD)) ℤ}
variable {G : CochainComplex
    (DifferentialGradedAlgebra.moduleCategory (J := JD) (𝒪 := OD)) ℤ ⥤
  CochainComplex
    (DifferentialGradedAlgebra.moduleCategory (J := JC) (𝒪 := OC)) ℤ}
variable (adj : F ⊣ G)
variable [F.Monoidal] [G.LaxMonoidal] [adj.IsMonoidal]

/-- The differential graded algebra mate of `φ : F(A) ⟶ B` under the lifted monoidal
adjunction. -/
@[stacks 0FRU "differential graded algebra mate"]
noncomputable def mate {A : DGA(OC)} {B : DGA(OD)}
    (φ : (DifferentialGradedAlgebra.map F).obj A ⟶ B) :
    A ⟶ (DifferentialGradedAlgebra.map G).obj B :=
  DifferentialGradedAlgebra.mapHomEquiv G adj A B φ

/-- Passing the differential graded algebra mate to monoid objects gives the monoid-level
mate of the coefficient morphism. -/
theorem mate_toMon {A : DGA(OC)} {B : DGA(OD)}
    (φ : (DifferentialGradedAlgebra.map F).obj A ⟶ B) :
    (DifferentialGradedAlgebra.toMonFunctor (𝒪 := OC)).map (mate adj φ) ≫
        (DifferentialGradedAlgebra.toMonCounitIso
          (𝒪 := OC) (G.mapMon.obj B.toMon)).hom =
      adj.rightModuleMate (DifferentialGradedAlgebra.mapHomToMon F φ) := sorry

/-- Pushforward of right differential graded modules associated to
`φ : F(A) ⟶ B`: pass to right module objects, transport by `G`, restrict along the
adjoint mate of `φ`, and return to homogeneous differential graded modules. -/
@[stacks 0FRU "differential graded module pushforward"]
noncomputable def pushforward {A : DGA(OC)} {B : DGA(OD)}
    (φ : (DifferentialGradedAlgebra.map F).obj A ⟶ B) :
    Mod(B, d) ⥤ Mod(A, d) :=
  toBimodFunctor B ⋙
    adj.baseChangeRightPushforward
      (DifferentialGradedAlgebra.mapHomToMon F φ) ⋙
    ofBimodFunctor A

/-- Evaluating DG pushforward is transport of the corresponding right module object followed
by restriction along the coefficient mate. -/
@[simp]
theorem pushforward_obj {A : DGA(OC)} {B : DGA(OD)}
    (φ : (DifferentialGradedAlgebra.map F).obj A ⟶ B) (N : Mod(B, d)) :
    (pushforward adj φ).obj N =
      ofBimod ((adj.baseChangeRightPushforward
        (DifferentialGradedAlgebra.mapHomToMon F φ)).obj (toBimod N)) := sorry

/-- Differential graded module base change along `φ : F(A) ⟶ B` is left adjoint to
the explicit pushforward along its adjoint mate. -/
@[stacks 0FRU "differential graded module base-change adjunction"]
noncomputable def adjunction {A : DGA(OC)} {B : DGA(OD)}
    (φ : (DifferentialGradedAlgebra.map F).obj A ⟶ B) :
    DifferentialGradedModule.baseChange F φ ⊣ pushforward adj φ :=
  ((toBimodEquivalence A).toAdjunction.comp
    (adj.baseChangeRightAdjunction
      (DifferentialGradedAlgebra.mapHomToMon F φ))).comp
    (toBimodEquivalence B).symm.toAdjunction

/-- The standardly oriented Hom equivalence for differential graded module base change. -/
@[stacks 0FRU "differential graded module base-change Hom equivalence"]
noncomputable def homEquiv {A : DGA(OC)} {B : DGA(OD)}
    (φ : (DifferentialGradedAlgebra.map F).obj A ⟶ B)
    (M : Mod(A, d)) (N : Mod(B, d)) :
    ((DifferentialGradedModule.baseChange F φ).obj M ⟶ N) ≃
      (M ⟶ (pushforward adj φ).obj N) :=
  (adjunction adj φ).homEquiv M N

/-- Lemma 24.18.1 (0FRU), general form: maps into DG pushforward correspond canonically to
maps out of DG pullback. -/
@[stacks 0FRU "differential graded pullback-pushforward Hom equivalence"]
noncomputable def pullbackPushforwardHomEquiv
    {A : DGA(OC)} {B : DGA(OD)}
    (φ : (DifferentialGradedAlgebra.map F).obj A ⟶ B)
    (M : Mod(A, d)) (N : Mod(B, d)) :
    (M ⟶ (pushforward adj φ).obj N) ≃
      ((DifferentialGradedModule.baseChange F φ).obj M ⟶ N) :=
  (homEquiv adj φ M N).symm

end SheafOfModules.RingedSite.DifferentialGradedModule.BaseChange

namespace RingedSite.Hom.DGModule

open DifferentialGradedCategory
open CategoryTheory.MonoidalCategory
open CategoryTheory.Limits
open SheafOfModules.RingedSite

open SheafOfModules.RingedSite.DifferentialGradedModule
open scoped DifferentialGradedCategory

-- The DG enrichment currently uses coefficients in `max u v`.  Both presentations may
-- be universe-lifted to these common levels; no flatness hypothesis on the site map is used.
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J'.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasWeakSheafify J' AddCommGrpCat.{max u v}]
variable [J'.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {𝒪' : Sheaf J' CommRingCat.{max u v}}
variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf J 𝒪)
  (RingedSite.ofCommRingSheaf J' 𝒪'))
variable [(PresheafOfModules.pushforward.{max u v} f.structureSheafMap.hom).IsRightAdjoint]
variable {A : DGA(𝒪)} {B : DGA(𝒪')}

-- Local notation only: these are the actual generic owners specialized to the
-- canonical geometric complex adjunction, definitionally the geometric facade.
local notation "PB" => SheafOfModules.RingedSite.DifferentialGradedModule.baseChange
  f.modulePullbackComplex
local notation "PF" => SheafOfModules.RingedSite.DifferentialGradedModule.BaseChange.pushforward
  (RingedSite.Hom.modulePullbackPushforwardComplexAdjunction f)
local notation "AD" => SheafOfModules.RingedSite.DifferentialGradedModule.BaseChange.adjunction
  (RingedSite.Hom.modulePullbackPushforwardComplexAdjunction f)

/-- Geometric DG pushforward carries module-linear homotopies to homotopies.
The functor here is the specified pushforward determined by `(f, φ)`. -/
theorem pushforward_respectsHomotopy (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) :
    Homotopy.RespectsHomotopy (PF φ) := sorry

/-- Geometric DG pullback carries module-linear homotopies to homotopies.
This does not require flatness: homotopies are preserved before localization at
quasi-isomorphisms. -/
theorem pullback_respectsHomotopy (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) :
    Homotopy.RespectsHomotopy (PB φ) := sorry

/-- Pushforward on the DG homotopy category, with its actual geometric object and
morphism data.  A class is sent to the class of pushforward of a representative. -/
noncomputable def pushforwardHomotopy (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) :
    K ℤ Mod(A, d) ⥤ K ℤ Mod(B, d) :=
  Homotopy.lift (PF φ) (pushforward_respectsHomotopy f φ)

/-- Pullback on the DG homotopy category, before deriving with respect to
quasi-isomorphisms. -/
noncomputable def pullbackHomotopy (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) :
    K ℤ Mod(B, d) ⥤ K ℤ Mod(A, d) :=
  Homotopy.lift (PB φ) (pullback_respectsHomotopy f φ)

/-- The pushforward square with `toK` commutes by identity components. -/
noncomputable def pushforwardToKIso (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) :
    toK A ⋙ pushforwardHomotopy f φ ≅ PF φ ⋙ toK B :=
  Homotopy.liftFactors (PF φ) (pushforward_respectsHomotopy f φ)

/-- The pullback square with `toK` commutes by identity components. -/
noncomputable def pullbackToKIso (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) :
    toK B ⋙ pullbackHomotopy f φ ≅ PB φ ⋙ toK A :=
  Homotopy.liftFactors (PB φ) (pullback_respectsHomotopy f φ)

/-- Pushforward retains the actual pushed-forward module as representative. -/
@[simp]
theorem pushforwardHomotopy_obj (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) (X : K ℤ Mod(A, d)) :
    (pushforwardHomotopy f φ).obj X = (toK B).obj ((PF φ).obj X.obj) := rfl

/-- Pullback retains the actual pulled-back module as representative. -/
@[simp]
theorem pullbackHomotopy_obj (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) (X : K ℤ Mod(B, d)) :
    (pullbackHomotopy f φ).obj X = (toK A).obj ((PB φ).obj X.obj) := rfl

/-- Compute pushforward of a represented DG homotopy class. -/
@[simp]
theorem pushforwardHomotopy_map_rep (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A)
    {X Y : Mod(A, d)} (g : CompHom X Y) :
    (pushforwardHomotopy f φ).map (X := ⟨X⟩) (Y := ⟨Y⟩) g.toHomotopyClass =
      (toK B).map ((PF φ).map (compHomToHom g)) := rfl

/-- Compute pullback of a represented DG homotopy class. -/
@[simp]
theorem pullbackHomotopy_map_rep (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A)
    {X Y : Mod(B, d)} (g : CompHom X Y) :
    (pullbackHomotopy f φ).map (X := ⟨X⟩) (Y := ⟨Y⟩) g.toHomotopyClass =
      (toK A).map ((PB φ).map (compHomToHom g)) := rfl

/-- The pushforward comparison has identity forward components. -/
@[simp]
theorem pushforwardToKIso_hom_app (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) (M : Mod(A, d)) :
    (pushforwardToKIso f φ).hom.app M = 𝟙 ((toK B).obj ((PF φ).obj M)) := rfl

/-- The pushforward comparison has identity inverse components. -/
@[simp]
theorem pushforwardToKIso_inv_app (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) (M : Mod(A, d)) :
    (pushforwardToKIso f φ).inv.app M = 𝟙 ((toK B).obj ((PF φ).obj M)) := rfl

/-- The pullback comparison has identity forward components. -/
@[simp]
theorem pullbackToKIso_hom_app (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) (M : Mod(B, d)) :
    (pullbackToKIso f φ).hom.app M = 𝟙 ((toK A).obj ((PB φ).obj M)) := rfl

/-- The pullback comparison has identity inverse components. -/
@[simp]
theorem pullbackToKIso_inv_app (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) (M : Mod(B, d)) :
    (pullbackToKIso f φ).inv.app M = 𝟙 ((toK A).obj ((PB φ).obj M)) := rfl

section ShiftCompatibility

variable (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A)

/-- The forward degreewise pushforward shift comparison is linear over the
coefficient algebra, whose action is restricted along the mate of `φ`. -/
theorem pushforwardModuleShift_hom_comm (M : Mod(A, d)) (k n m : ℤ) :
    ((PF φ).obj (Shift.obj M k)).smul n m ≫
        ((f.modulePushforwardComplex.commShiftIso k).hom.app M.toComplex).f (n + m) =
      (((f.modulePushforwardComplex.commShiftIso k).hom.app M.toComplex).f n ▷
        B.toComplex.X m) ≫ (Shift.obj ((PF φ).obj M) k).smul n m := sorry

/-- The inverse degreewise pushforward shift comparison is linear over the
same coefficient algebra. -/
theorem pushforwardModuleShift_inv_comm (M : Mod(A, d)) (k n m : ℤ) :
    (Shift.obj ((PF φ).obj M) k).smul n m ≫
        ((f.modulePushforwardComplex.commShiftIso k).inv.app M.toComplex).f (n + m) =
      (((f.modulePushforwardComplex.commShiftIso k).inv.app M.toComplex).f n ▷
        B.toComplex.X m) ≫ ((PF φ).obj (Shift.obj M k)).smul n m := sorry

/-- Pushforward commutes with shifting a DG module.  Both maps are the actual
degreewise cochain comparison, with its module-linearity obligations separated. -/
noncomputable def pushforwardModuleShiftIsoApp (M : Mod(A, d)) (k : ℤ) :
    (PF φ).obj (Shift.obj M k) ≅ Shift.obj ((PF φ).obj M) k where
  hom :=
    { toCochainMap := (f.modulePushforwardComplex.commShiftIso k).hom.app M.toComplex
      comm := pushforwardModuleShift_hom_comm f φ M k }
  inv :=
    { toCochainMap := (f.modulePushforwardComplex.commShiftIso k).inv.app M.toComplex
      comm := pushforwardModuleShift_inv_comm f φ M k }
  hom_inv_id := by
    apply Hom.ext
    exact (f.modulePushforwardComplex.commShiftIso k).hom_inv_id_app M.toComplex
  inv_hom_id := by
    apply Hom.ext
    exact (f.modulePushforwardComplex.commShiftIso k).inv_hom_id_app M.toComplex

/-- The degreewise shift comparison is natural in the pushed-forward module. -/
noncomputable def pushforwardModuleShiftIso (k : ℤ) :
    CategoryTheory.shiftFunctor (Mod(A, d)) k ⋙ PF φ ≅
      PF φ ⋙ CategoryTheory.shiftFunctor (Mod(B, d)) k :=
  NatIso.ofComponents (fun M ↦ pushforwardModuleShiftIsoApp f φ M k) (by
    intro M N g
    apply Hom.ext
    exact (f.modulePushforwardComplex.commShiftIso k).hom.naturality g.toCochainMap)

/-- The module pushforward comparison respects zero shift. -/
theorem pushforwardModuleShiftIso_zero :
    pushforwardModuleShiftIso f φ 0 = Functor.CommShift.isoZero (PF φ) ℤ := sorry

/-- The module pushforward comparison respects addition of shifts. -/
theorem pushforwardModuleShiftIso_add (a b : ℤ) :
    pushforwardModuleShiftIso f φ (a + b) =
      Functor.CommShift.isoAdd (pushforwardModuleShiftIso f φ a)
        (pushforwardModuleShiftIso f φ b) := sorry

/-- The canonical integer-shift data on geometric DG module pushforward. -/
noncomputable instance pushforwardModuleCommShift : (PF φ).CommShift ℤ where
  commShiftIso k := pushforwardModuleShiftIso f φ k
  commShiftIso_zero := pushforwardModuleShiftIso_zero f φ
  commShiftIso_add := pushforwardModuleShiftIso_add f φ

/-- The pullback shift comparison is the canonical adjoint mate of the
degreewise pushforward comparison.  Mathlib constructs both maps from the
unit, counit, and inverse shifts; it does not choose an adjoint or an inverse. -/
noncomputable instance pullbackModuleCommShift : (PB φ).CommShift ℤ :=
  (AD φ).leftAdjointCommShift ℤ

/-- Geometric pushforward on DG homotopy categories commutes with integer shifts. -/
noncomputable instance pushforwardHomotopyCommShift :
    (pushforwardHomotopy f φ).CommShift ℤ :=
  Homotopy.liftCommShift (PF φ) (pushforward_respectsHomotopy f φ)

/-- Geometric pullback on DG homotopy categories commutes with integer shifts. -/
noncomputable instance pullbackHomotopyCommShift :
    (pullbackHomotopy f φ).CommShift ℤ :=
  Homotopy.liftCommShift (PB φ) (pullback_respectsHomotopy f φ)

end ShiftCompatibility

variable [HasBinaryBiproducts (SheafOfModules.RingedSite.ringedSiteModuleCategory J 𝒪)]
variable [HasBinaryBiproducts (SheafOfModules.RingedSite.ringedSiteModuleCategory J' 𝒪')]

/-- The actual geometric DG pushforward is exact on homotopy categories:
degreewise pushforward preserves the finite sums and differentials of mapping cones. -/
instance pushforwardHomotopyIsTriangulated (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) :
    (pushforwardHomotopy f φ).IsTriangulated := sorry

/-- The actual geometric DG pullback is exact on homotopy categories.
No flatness is needed to preserve mapping cones before passing to the derived category. -/
instance pullbackHomotopyIsTriangulated (φ : (DifferentialGradedAlgebra.map f.modulePullbackComplex).obj B ⟶ A) :
    (pullbackHomotopy f φ).IsTriangulated := sorry

end RingedSite.Hom.DGModule

end
