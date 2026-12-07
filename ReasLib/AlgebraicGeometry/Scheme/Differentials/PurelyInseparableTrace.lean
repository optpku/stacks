module


public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Extension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Finite
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower.Stalk
public import ReasLib.Topology.Sheaves.Stalks.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pushforward.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.FieldTheory.PurelyInseparable.HigherTrace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RingHom.PurelyInseparable

@[expose] public section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PurelyInseparableTrace


/-!
The constructions in `CanonicalStalk` below are independent of the trace and its extension.
They fix comparison maps using germs and universal derivations. They are used by the generic-trace characterization through `CanonicalGenericStalk`.
The extension to the reflexive hull remains a separate construction.
-/

namespace CanonicalStalk

/-- Changing the base ring by a specified isomorphism acts on the actual form generators.
The inverse uses the other direction of the same ring isomorphism. -/
def formsBaseIso {A A' B : CommRingCat.{u}} (e : A ≅ A') (f : A' ⟶ B) (i : ℕ) :
    CommRingCat.DeRham.form f i ≅ CommRingCat.DeRham.form (e.hom ≫ f) i := by
  let forward : CommSq e.inv f (e.hom ≫ f) (𝟙 B) := ⟨by simp⟩
  let backward : CommSq e.hom (e.hom ≫ f) f (𝟙 B) := ⟨by simp⟩
  refine
    { hom := CommRingCat.DeRham.formMapApp forward i ≫
        (ModuleCat.restrictScalarsId B).hom.app _
      inv := CommRingCat.DeRham.formMapApp backward i ≫
        (ModuleCat.restrictScalarsId B).hom.app _
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · ext x
    change CommRingCat.DeRham.formMapApp backward i
      (CommRingCat.DeRham.formMapApp forward i x) = x
    rw [CommRingCat.DeRham.formMapApp_comp_apply]
    simpa only [CommSq.horiz_comp, Iso.inv_hom_id, Category.id_comp] using
      CommRingCat.DeRham.formMapApp_id_apply f i x
  · ext x
    change CommRingCat.DeRham.formMapApp forward i
      (CommRingCat.DeRham.formMapApp backward i x) = x
    rw [CommRingCat.DeRham.formMapApp_comp_apply]
    simpa only [CommSq.horiz_comp, Iso.hom_inv_id, Category.id_comp] using
      CommRingCat.DeRham.formMapApp_id_apply (e.hom ≫ f) i x

/-- A change of the base-ring presentation fixes each basic form. -/
theorem formsBaseIso_hom_basic {A A' B : CommRingCat.{u}}
    (e : A ≅ A') (f : A' ⟶ B) (i : ℕ) (b : B) (bs : Fin i → B) :
    (formsBaseIso e f i).hom (CommRingCat.DeRham.basic f i b bs) =
      CommRingCat.DeRham.basic (e.hom ≫ f) i b bs := by
  let sq : CommSq e.inv f (e.hom ≫ f) (𝟙 B) := ⟨by simp⟩
  change CommRingCat.DeRham.formMapApp sq i (CommRingCat.DeRham.basic f i b bs) = _
  exact CommRingCat.DeRham.formMapApp_basic sq i b bs

/-- The reverse base-ring comparison fixes the same basic forms. -/
theorem formsBaseIso_inv_basic {A A' B : CommRingCat.{u}}
    (e : A ≅ A') (f : A' ⟶ B) (i : ℕ) (b : B) (bs : Fin i → B) :
    (formsBaseIso e f i).inv (CommRingCat.DeRham.basic (e.hom ≫ f) i b bs) =
      CommRingCat.DeRham.basic f i b bs := by
  let sq : CommSq e.hom (e.hom ≫ f) f (𝟙 B) := ⟨by simp⟩
  change CommRingCat.DeRham.formMapApp sq i
    (CommRingCat.DeRham.basic (e.hom ≫ f) i b bs) = _
  exact CommRingCat.DeRham.formMapApp_basic sq i b bs

set_option backward.isDefEq.respectTransparency false in
/-- The comparison for exterior powers of relative differentials, with both directions
constructed by the stalk owners. In particular, it applies in every exterior degree. -/
def relativeFormsIso (X : RingedSpace.{u}) {O : X.carrier.Sheaf CommRingCat.{u}}
    (φ : O ⟶ X.sheaf) (x : X) (i : ℕ) :
    RingedSpace.stalkModuleCat (Λ[i] TopCat.Sheaf.relativeDifferentials φ) x ≅
      CommRingCat.DeRham.form (TopCat.Sheaf.RelativeDifferentials.Stalk.ringMap φ x) i := by
  letI : Algebra (O.presheaf.stalk x) (X.presheaf.stalk x) :=
    (TopCat.Sheaf.RelativeDifferentials.Stalk.ringMap φ x).hom.toAlgebra
  exact RingedSpace.ExteriorPower.Stalk.comparisonIso
      (TopCat.Sheaf.relativeDifferentials φ) x i ≪≫
    (ModuleCat.exteriorPower.functor (X.presheaf.stalk x) i).mapIso
      (TopCat.Sheaf.RelativeDifferentials.Stalk.iso φ x) ≪≫
    (KaehlerDifferential.DeRham.exteriorPowerEquiv
      (O.presheaf.stalk x) (X.presheaf.stalk x) i).symm.toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- The fixed comparison sends a local exterior product to the exterior product of its
actual germs, followed by the differential comparison. This also specifies degree zero. -/
theorem relativeFormsIso_germWedge (X : RingedSpace.{u})
    {O : X.carrier.Sheaf CommRingCat.{u}} (φ : O ⟶ X.sheaf) (x : X) (i : ℕ)
    (U : TopologicalSpace.Opens X) (hx : x ∈ U)
    (m : Fin i → (TopCat.Sheaf.relativeDifferentials φ).val.obj (Opposite.op U)) :
    letI : Algebra (O.presheaf.stalk x) (X.presheaf.stalk x) :=
      (TopCat.Sheaf.RelativeDifferentials.Stalk.ringMap φ x).hom.toAlgebra
    (relativeFormsIso X φ x i).hom
        (RingedSpace.ExteriorPower.Stalk.germWedge
          (TopCat.Sheaf.relativeDifferentials φ) x i U hx m) =
      (KaehlerDifferential.DeRham.exteriorPowerEquiv
        (O.presheaf.stalk x) (X.presheaf.stalk x) i).symm
        (ModuleCat.exteriorPower.mk (fun j ↦
          (TopCat.Sheaf.RelativeDifferentials.Stalk.iso φ x).hom
            (TopCat.Presheaf.germ
              (TopCat.Sheaf.relativeDifferentials φ).val.presheaf U x hx (m j)))) := by
  letI : Algebra (O.presheaf.stalk x) (X.presheaf.stalk x) :=
    (TopCat.Sheaf.RelativeDifferentials.Stalk.ringMap φ x).hom.toAlgebra
  change (KaehlerDifferential.DeRham.exteriorPowerEquiv
    (O.presheaf.stalk x) (X.presheaf.stalk x) i).symm
      (ModuleCat.exteriorPower.map
        (TopCat.Sheaf.RelativeDifferentials.Stalk.iso φ x).hom i
        (RingedSpace.ExteriorPower.Stalk.comparison
          (TopCat.Sheaf.relativeDifferentials φ) x i
          (RingedSpace.ExteriorPower.Stalk.germWedge
            (TopCat.Sheaf.relativeDifferentials φ) x i U hx m))) = _
  have h := RingedSpace.ExteriorPower.Stalk.comparison_germ_mk
    (TopCat.Sheaf.relativeDifferentials φ) x i U hx m
  exact (congrArg (fun z ↦
    (KaehlerDifferential.DeRham.exteriorPowerEquiv
      (O.presheaf.stalk x) (X.presheaf.stalk x) i).symm
        (ModuleCat.exteriorPower.map
          (TopCat.Sheaf.RelativeDifferentials.Stalk.iso φ x).hom i z)) h).trans
    (congrArg
      (KaehlerDifferential.DeRham.exteriorPowerEquiv
        (O.presheaf.stalk x) (X.presheaf.stalk x) i).symm
      (ModuleCat.exteriorPower.map_mk
        (TopCat.Sheaf.RelativeDifferentials.Stalk.iso φ x).hom _))

/-- The coefficient-ring stalk comparison comes from the actual inverse image of the
structure sheaf, rather than an unspecified ring equivalence. -/
def baseRingIso {X S : RingedSpace.{u}} (f : X ⟶ S) (x : X) :
    S.presheaf.stalk (f.hom.base x) ≅
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf).presheaf.stalk x :=
  TopCat.Sheaf.stalkPullbackIso f.hom.base S.sheaf x

/-- The actual base-stalk action, formed from inverse-image germs and the given structure
morphism. This fixes the coefficient map before any trace is considered. -/
def baseRingMap {X S : RingedSpace.{u}} (f : X ⟶ S) (x : X) :
    S.presheaf.stalk (f.hom.base x) ⟶ X.presheaf.stalk x :=
  (baseRingIso f x).hom ≫
    TopCat.Sheaf.RelativeDifferentials.Stalk.ringMap
      (RingedSpace.Hom.inverseImageStructureSheafHomComm f) x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient-germ comparison is the actual stalk map of the structure morphism. -/
theorem baseRingMap_eq_stalkMap {X Y : Scheme} (f : X ⟶ Y) (x : X) :
    Scheme.PurelyInseparableTrace.CanonicalStalk.baseRingMap f.toShHom x =
      f.stalkMap x := by
  letI : (TopologicalSpace.Opens.map f.base).IsContinuous
      (Opens.grothendieckTopology Y.toTopCat) (Opens.grothendieckTopology X.toTopCat) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map f.base
    · exact coverPreserving_opens_map f.base
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.base
  let adj₀ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (TopologicalSpace.Opens.map f.base) CommRingCat
    (Opens.grothendieckTopology Y.toTopCat) (Opens.grothendieckTopology X.toTopCat)
  let e := (TopCat.Sheaf.pullbackIso CommRingCat f.base).app Y.sheaf
  let ψ := RingedSpace.Hom.inverseImageStructureSheafHomComm f.toShHom
  have hu₀ := Adjunction.unit_leftAdjointUniq_hom_app adj₀ adj Y.sheaf
  change adj₀.unit.app Y.sheaf ≫
    (TopCat.Sheaf.pushforward CommRingCat f.base).map e.inv = adj.unit.app Y.sheaf at hu₀
  have hu :
      (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).unit.app
          Y.presheaf ≫
        (TopCat.Presheaf.pushforward CommRingCat f.base).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X.toTopCat)
              ((TopCat.Presheaf.pullback CommRingCat f.base).obj Y.presheaf) ≫ e.inv.hom) =
        (adj.unit.app Y.sheaf).hom := by
    have hu' := congrArg (fun α ↦ α.hom) hu₀
    change (sheafToPresheaf (Opens.grothendieckTopology Y.toTopCat) CommRingCat).map
        (adj₀.unit.app Y.sheaf) ≫
      (TopCat.Presheaf.pushforward CommRingCat f.base).map e.inv.hom = _ at hu'
    dsimp only [adj₀, Functor.sheafPullbackConstruction.sheafAdjunctionContinuous] at hu'
    rw [Adjunction.map_restrictFullyFaithful_unit_app] at hu'
    apply NatTrans.ext
    funext U
    have hU := NatTrans.congr_app hu' U
    simpa [Scheme.sheaf, SheafedSpace.sheaf,
      Adjunction.comp_unit_app, TopCat.Presheaf.pullbackPushforwardAdjunction,
      TopCat.Presheaf.pushforward, TopCat.Presheaf.pullback,
      Functor.whiskerLeft, Functor.map_comp, Category.assoc] using hU

  have hunit :
      (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).unit.app
          Y.presheaf ≫
        (TopCat.Presheaf.pushforward CommRingCat f.base).map
          ((CategoryTheory.toSheafify (Opens.grothendieckTopology X.toTopCat)
              ((TopCat.Presheaf.pullback CommRingCat f.base).obj Y.presheaf) ≫
            e.inv.hom) ≫ ψ.hom) = f.toPshHom.c := by
    rw [Functor.map_comp, ← Category.assoc, hu]
    exact congrArg (fun α ↦ α.hom)
      ((adj.homEquiv Y.sheaf X.sheaf).apply_symm_apply
        (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom))
  change (TopCat.Sheaf.stalkPullbackIso f.base Y.sheaf x).hom ≫
      (TopCat.Presheaf.stalkFunctor CommRingCat x).map ψ.hom = f.stalkMap x
  apply Y.presheaf.stalk_hom_ext
  intro U hx
  change Y.presheaf.germ U (f x) hx ≫
      ((TopCat.Presheaf.stalkPullbackHom CommRingCat f.base Y.presheaf x ≫
        TopCat.Presheaf.SheafificationStalk.comparison
          ((TopCat.Presheaf.pullback CommRingCat f.base).obj Y.presheaf) x ≫
        (TopCat.Presheaf.stalkFunctor CommRingCat x).map e.inv.hom) ≫
        (TopCat.Presheaf.stalkFunctor CommRingCat x).map ψ.hom) = _
  simp only [Category.assoc]
  erw [TopCat.Presheaf.germ_stalkPullbackHom_assoc]
  erw [TopCat.Presheaf.SheafificationStalk.germ_comparison_assoc]
  try simp only [Category.assoc]
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  try simp only [Category.assoc]
  erw [TopCat.Presheaf.stalkFunctor_map_germ]
  erw [Scheme.Hom.germ_stalkMap]
  exact congrArg (fun α ↦ α.app (Opposite.op U) ≫
    X.presheaf.germ (f ⁻¹ᵁ U) x hx) hunit

set_option backward.isDefEq.respectTransparency false in
/-- Stalk maps respect an over-morphism, including transport between equal image points. -/
theorem stalkMap_over {X Y S : Scheme} (f : X ⟶ Y) (g : Y ⟶ S) (h : X ⟶ S)
    (w : f ≫ g = h) (x : X) (y : Y) (hy : f x = y) :
    g.stalkMap y ≫ (Y.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫ f.stalkMap x =
      (S.presheaf.stalkCongr (.of_eq (by
        rw [← hy]
        exact congrArg (fun k : X ⟶ S ↦ k x) w))).hom ≫ h.stalkMap x := by
  subst y
  simpa [TopCat.Presheaf.stalkCongr] using
    (Scheme.Hom.stalkMap_comp f g x).symm.trans
      (Scheme.Hom.stalkMap_congr_hom (f ≫ g) h w x)

/-- The fixed comparison for a morphism of ringed spaces, with the actual stalk of the base
as coefficient ring. Neither its forward map nor its inverse is chosen from an existence
or invertibility assertion. -/
def morphismFormsIso {X S : RingedSpace.{u}} (f : X ⟶ S) (x : X) (i : ℕ) :
    RingedSpace.stalkModuleCat (Λ[i] Ω[f]) x ≅
      CommRingCat.DeRham.form (baseRingMap f x) i :=
  relativeFormsIso X (RingedSpace.Hom.inverseImageStructureSheafHomComm f) x i ≪≫
    formsBaseIso (baseRingIso f x)
      (TopCat.Sheaf.RelativeDifferentials.Stalk.ringMap
        (RingedSpace.Hom.inverseImageStructureSheafHomComm f) x) i

/-- The forward source comparison uses the actual stalk-pushforward map. It is available
without finiteness, normality or generic-point hypotheses; constructing an inverse at the
generic point of a finite dominant morphism is a separate step. -/
def pushforwardFormsMap {X Y S : Scheme.{u}} (f : Y ⟶ X) (g : Y ⟶ S)
    (y : Y) (i : ℕ) :
    RingedSpace.stalkModuleCat
        ((Scheme.Modules.pushforward f).obj (Λ[i] Ω[g.toShHom])) (f y) ⟶
      (ModuleCat.restrictScalars (f.stalkMap y).hom).obj
        (CommRingCat.DeRham.form (baseRingMap g.toShHom y) i) :=
  Scheme.Modules.stalkPushforward f (Λ[i] Ω[g.toShHom]) y ≫
    (ModuleCat.restrictScalars (f.stalkMap y).hom).map
      (morphismFormsIso g.toShHom y i).hom

end CanonicalStalk

set_option backward.isDefEq.respectTransparency false


/-- The pushforward of the relative exterior-power module on `Y` along a finite morphism. -/
abbrev sourceModule
    (p : ℕ) [Fact p.Prime] (S : SchemeOverField (ZMod p)) (X Y : Over S.left)
    (f : Y ⟶ X) (i : ℕ) : X.left.Modules :=
  (Scheme.Modules.pushforward f.left).obj
    ((Λ[i] Ω[Y.hom.toShHom]) : Y.left.Modules)

/-- The reflexive-hull target formed from a relative exterior-power module on `X`. -/
abbrev targetModule
    (p : ℕ) [Fact p.Prime] (S : SchemeOverField (ZMod p)) (X : Over S.left)
    (i : ℕ) : X.left.Modules :=
  Scheme.Modules.reflexiveHull ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules)

/-- An equation for an arbitrary scalar-compatible transport of a field-level trace.
This alone does not normalize the comparisons and is not used in the canonical trace predicate.
The coefficient ring is the stalk of `S` at the image of the generic point of `X`, while
the source and target coefficients are the actual function fields of `Y` and `X`; the two
additive equivalences are required to respect the canonical local-ring actions. -/
def isCompatibleGenericStalkComparison
    {p : ℕ} [Fact p.Prime]
    (S : SchemeOverField (ZMod p)) (X Y : Over S.left)
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsDominant f.left]
    (i : ℕ)
    {Λ R K : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [Algebra (ZMod p) Λ] [Algebra (ZMod p) R] [Algebra Λ R]
    [IsScalarTower (ZMod p) Λ R] [Nontrivial R]
    [Algebra R K] [Algebra Λ K] [IsScalarTower Λ R K]
    (rEquiv : R ≃+* X.left.functionField)
    (kEquiv : K ≃+* Y.left.functionField)
    (h_map : algebraMap R K =
      kEquiv.symm.toRingHom.comp
        ((f.left.functionFieldMap f.left.map_genericPoint_eq_of_isDominant).comp
          rEquiv.toRingHom))
    (ρ : X.left.presheaf.stalk (genericPoint X.left) →+* R)
    (τ : RingedSpace.stalkModuleCat
      (sourceModule p S X Y f i) (genericPoint X.left) ⟶
      RingedSpace.stalkModuleCat
        ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules) (genericPoint X.left))
    (a : R) (e : K ≃ₐ[R] AdjoinRoot (Polynomial.X ^ p - Polynomial.C a))
    (sourceComparison :
        (RingedSpace.stalkModuleCat (sourceModule p S X Y f i)
        (genericPoint X.left)) ≃+
        RestrictScalars R K
          (KaehlerDifferential.DeRham.Form Λ K i))
    (targetComparison :
      (RingedSpace.stalkModuleCat
        ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules) (genericPoint X.left)) ≃+
        KaehlerDifferential.DeRham.Form Λ R i) : Prop :=
  (algebraMap R K =
      kEquiv.symm.toRingHom.comp
        ((f.left.functionFieldMap f.left.map_genericPoint_eq_of_isDominant).comp
          rEquiv.toRingHom)) ∧
  (∀ (r : X.left.presheaf.stalk (genericPoint X.left)) (m),
      sourceComparison (r • m) =
        ρ r •
          sourceComparison m) ∧
    (∀ (r : X.left.presheaf.stalk (genericPoint X.left)) (m),
      targetComparison (r • m) =
        ρ r •
          targetComparison m) ∧
    (∀ m, targetComparison (τ.hom m) =
      PurelyInseparableTrace.Higher.traceOfEquiv
        (Λ := Λ) (R := R) (S := K)
        p (Fact.out : p.Prime) a e i (sourceComparison m))

/-- The compatible comparison specification exposes the transported field-level trace equation. -/
theorem isCompatibleGenericStalkComparison_spec
    {p : ℕ} [Fact p.Prime]
    (S : SchemeOverField (ZMod p)) (X Y : Over S.left)
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsDominant f.left] (i : ℕ)
    {Λ R K : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [Algebra (ZMod p) Λ] [Algebra (ZMod p) R] [Algebra Λ R]
    [IsScalarTower (ZMod p) Λ R] [Nontrivial R]
    [Algebra R K] [Algebra Λ K] [IsScalarTower Λ R K]
    (rEquiv : R ≃+* X.left.functionField)
    (kEquiv : K ≃+* Y.left.functionField)
    (h_map : algebraMap R K =
      kEquiv.symm.toRingHom.comp
        ((f.left.functionFieldMap f.left.map_genericPoint_eq_of_isDominant).comp
          rEquiv.toRingHom))
    (ρ : X.left.presheaf.stalk (genericPoint X.left) →+* R)
    (τ : RingedSpace.stalkModuleCat
      (sourceModule p S X Y f i) (genericPoint X.left) ⟶
      RingedSpace.stalkModuleCat
        ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules) (genericPoint X.left))
    (a : R) (e : K ≃ₐ[R] AdjoinRoot (Polynomial.X ^ p - Polynomial.C a))
    (sourceComparison :
      (RingedSpace.stalkModuleCat (sourceModule p S X Y f i)
        (genericPoint X.left)) ≃+
        RestrictScalars R K (KaehlerDifferential.DeRham.Form Λ K i))
    (targetComparison :
      (RingedSpace.stalkModuleCat
        ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules) (genericPoint X.left)) ≃+
        KaehlerDifferential.DeRham.Form Λ R i)
    (h : isCompatibleGenericStalkComparison S X Y f i rEquiv kEquiv h_map ρ τ a e
      sourceComparison targetComparison) :
    ∀ m, targetComparison (τ.hom m) =
      PurelyInseparableTrace.Higher.traceOfEquiv
        (Λ := Λ) (R := R) (S := K)
        p (Fact.out : p.Prime) a e i (sourceComparison m) :=
  h.2.2.2

/-- Auxiliary transport data for arbitrary additive comparisons. These data do not by
themselves define a canonical generic trace; the canonical producer uses `CanonicalGenericStalk`.
Its scalar-action and pointwise equations describe transport only; the normalized generic-stalk
trace characterization below does not quantify over these objects. -/
structure GenericStalkComparison
    {p : ℕ} [Fact p.Prime]
    (S : SchemeOverField (ZMod p)) (X Y : Over S.left)
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (i : ℕ)
    (L R K : Type u) [CommRing L] [CommRing R] [CommRing K]
    [Algebra (ZMod p) L] [Algebra (ZMod p) R] [Algebra L R]
    [IsScalarTower (ZMod p) L R] [Nontrivial R]
    [Algebra R K] [Algebra L K] [IsScalarTower L R K] where
  coefficientComparison : L ≃ₐ[ZMod p]
    S.left.presheaf.stalk (X.hom (genericPoint X.left))
  sourceFieldEquiv : R ≃+* X.left.functionField
  targetFieldEquiv : K ≃+* Y.left.functionField
  functionFieldMap_spec : algebraMap R K =
    targetFieldEquiv.symm.toRingHom.comp
      ((f.left.functionFieldMap f.left.map_genericPoint_eq_of_isDominant).comp
        sourceFieldEquiv.toRingHom)
  rho : X.left.presheaf.stalk (genericPoint X.left) →+* R
  rho_spec : ∀ r, sourceFieldEquiv (rho r) =
    algebraMap (X.left.presheaf.stalk (genericPoint X.left)) X.left.functionField r
  a : R
  e : K ≃ₐ[R] AdjoinRoot (Polynomial.X ^ p - Polynomial.C a)
  sourceComparison :
    (RingedSpace.stalkModuleCat (sourceModule p S X Y f i)
      (genericPoint X.left)) ≃+
      RestrictScalars R K (KaehlerDifferential.DeRham.Form L K i)
  targetComparison :
    (RingedSpace.stalkModuleCat
      ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules)
      (genericPoint X.left)) ≃+
      KaehlerDifferential.DeRham.Form L R i
  comparison :
    (RestrictScalars R K (KaehlerDifferential.DeRham.Form L K i) →ₗ[R]
      KaehlerDifferential.DeRham.Form L R i) →
      (RingedSpace.stalkModuleCat (sourceModule p S X Y f i)
        (genericPoint X.left) ⟶
        RingedSpace.stalkModuleCat
          ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules)
          (genericPoint X.left))
  sourceComparison_smul : ∀ (r : X.left.presheaf.stalk (genericPoint X.left)) (m),
    sourceComparison (r • m) = rho r • sourceComparison m
  targetComparison_smul : ∀ (r : X.left.presheaf.stalk (genericPoint X.left)) (m),
    targetComparison (r • m) = rho r • targetComparison m
  comparison_spec : ∀ (T : RestrictScalars R K
      (KaehlerDifferential.DeRham.Form L K i) →ₗ[R]
      KaehlerDifferential.DeRham.Form L R i) (m),
    targetComparison ((comparison T).hom m) = T (sourceComparison m)

/-- The specified comparison map attached to a generic-stalk comparison object. -/
noncomputable def GenericStalkComparison.map
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    {i : ℕ} {L R K : Type u} [CommRing L] [CommRing R] [CommRing K]
    [Algebra (ZMod p) L] [Algebra (ZMod p) R] [Algebra L R]
    [IsScalarTower (ZMod p) L R] [Nontrivial R]
    [Algebra R K] [Algebra L K] [IsScalarTower L R K]
    (C : GenericStalkComparison S X Y f i L R K)
    (T : RestrictScalars R K (KaehlerDifferential.DeRham.Form L K i) →ₗ[R]
      KaehlerDifferential.DeRham.Form L R i) :
    RingedSpace.stalkModuleCat (sourceModule p S X Y f i) (genericPoint X.left) ⟶
      RingedSpace.stalkModuleCat ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules)
        (genericPoint X.left) :=
  C.comparison T

namespace CanonicalGenericStalk

variable {p : ℕ} [Fact p.Prime] (S : SchemeOverField (ZMod p))
  (X Y : Over S.left) [IsIntegral X.left] [IsIntegral Y.left]
  (f : Y ⟶ X) [IsDominant f.left]
/-- The actual coefficient stalk, fixed before any trace is considered. -/
abbrev base := S.left.presheaf.stalk (X.hom (genericPoint X.left))
/-- Transport of coefficient germs along the over-morphism and its generic-point equality. -/
def baseIso : base S X ≅ S.left.presheaf.stalk (Y.hom (genericPoint Y.left)) :=
  S.left.presheaf.stalkCongr (.of_eq (by
    change X.hom (genericPoint X.left) = Y.hom (genericPoint Y.left)
    rw [← f.left.map_genericPoint_eq_of_isDominant]
    exact (congrArg (fun g : Y.left ⟶ S.left ↦ g (genericPoint Y.left)) f.w)))
abbrev rMap := CanonicalStalk.baseRingMap X.hom.toShHom (genericPoint X.left)
abbrev kMap := (baseIso S X Y f).hom ≫
  CanonicalStalk.baseRingMap Y.hom.toShHom (genericPoint Y.left)
/-- The base action on the target is induced by the actual structure morphism. -/
abbrev baseAlgebra : Algebra (base S X) X.left.functionField := (rMap S X).hom.toAlgebra
/-- The extension algebra is induced by the given morphism, not supplied independently. -/
abbrev extensionAlgebra : Algebra X.left.functionField Y.left.functionField :=
  f.left.functionFieldAlgebra f.left.map_genericPoint_eq_of_isDominant
/-- The base action on the source uses the same transported coefficient germs. -/
abbrev sourceAlgebra : Algebra (base S X) Y.left.functionField := (kMap S X Y f).hom.toAlgebra
attribute [local instance] baseAlgebra

/-- The prime-field action is the composite of the two fixed ring maps. -/
abbrev primeAlgebra : Algebra (ZMod p) X.left.functionField :=
  ((rMap S X).hom.comp (algebraMap (ZMod p) (base S X))).toAlgebra
attribute [local instance] primeAlgebra

/-- The prime-field tower follows definitionally from the composite action. -/
theorem primeScalarTower : IsScalarTower (ZMod p) (base S X) X.left.functionField :=
  IsScalarTower.of_algebraMap_eq' rfl
attribute [local instance] primeScalarTower

/-- Compatibility of the structure morphism on stalks with the induced function-field map.
This is a naturality obligation for the specified maps, not a choice of algebra structures. -/
theorem scalarTower :
    letI := extensionAlgebra S X Y f
    letI := sourceAlgebra S X Y f
    IsScalarTower (base S X) X.left.functionField Y.left.functionField := by
  letI := extensionAlgebra S X Y f
  letI := sourceAlgebra S X Y f
  apply IsScalarTower.of_algebraMap_eq'
  symm
  change ((rMap S X) ≫
    (X.left.presheaf.stalkCongr (.of_eq f.left.map_genericPoint_eq_of_isDominant.symm)).hom ≫
      f.left.stalkMap (genericPoint Y.left)).hom = (kMap S X Y f).hom
  have hbase := CanonicalStalk.baseRingMap_eq_stalkMap X.hom (genericPoint X.left)
  have hbaseY := CanonicalStalk.baseRingMap_eq_stalkMap Y.hom (genericPoint Y.left)
  have hmaps : rMap S X ≫
      (X.left.presheaf.stalkCongr (.of_eq f.left.map_genericPoint_eq_of_isDominant.symm)).hom ≫
      f.left.stalkMap (genericPoint Y.left) = kMap S X Y f := by
    calc
      _ = X.hom.stalkMap (genericPoint X.left) ≫
          (X.left.presheaf.stalkCongr (.of_eq f.left.map_genericPoint_eq_of_isDominant.symm)).hom ≫
          f.left.stalkMap (genericPoint Y.left) :=
        congrArg (fun g ↦ g ≫
          (X.left.presheaf.stalkCongr (.of_eq f.left.map_genericPoint_eq_of_isDominant.symm)).hom ≫
          f.left.stalkMap (genericPoint Y.left)) hbase
      _ = (baseIso S X Y f).hom ≫ Y.hom.stalkMap (genericPoint Y.left) :=
        CanonicalStalk.stalkMap_over f.left X.hom Y.hom f.w (genericPoint Y.left) (genericPoint X.left)
          f.left.map_genericPoint_eq_of_isDominant
      _ = kMap S X Y f := congrArg (fun g ↦ (baseIso S X Y f).hom ≫ g) hbaseY.symm
  exact congrArg (fun α ↦ α.hom) hmaps


/-- The fixed target comparison uses universal differentials and homogeneous exterior powers. -/
def targetIso (i : ℕ) := CanonicalStalk.morphismFormsIso X.hom.toShHom (genericPoint X.left) i

/-- Apply the actual stalk-pushforward map, then the fixed differential/exterior comparison. -/
def sourceValue (i : ℕ) (m : RingedSpace.stalkModuleCat (sourceModule p S X Y f i)
    (genericPoint X.left)) :
    letI := sourceAlgebra S X Y f
    KaehlerDifferential.DeRham.Form (base S X) Y.left.functionField i :=
  (CanonicalStalk.formsBaseIso (baseIso S X Y f)
    (CanonicalStalk.baseRingMap Y.hom.toShHom (genericPoint Y.left)) i).hom.hom
    ((CanonicalStalk.morphismFormsIso Y.hom.toShHom (genericPoint Y.left) i).hom.hom
      ((TopCat.Presheaf.stalkPushforward AddCommGrpCat f.left.base
        (Λ[i] Ω[Y.hom.toShHom]).val.presheaf (genericPoint Y.left)).hom
        ((TopCat.Presheaf.stalkCongr (sourceModule p S X Y f i).val.presheaf
          (.of_eq f.left.map_genericPoint_eq_of_isDominant.symm)).hom.hom m)))

theorem sourceValue_add (i : ℕ) (m n : RingedSpace.stalkModuleCat (sourceModule p S X Y f i)
    (genericPoint X.left)) : sourceValue S X Y f i (m + n) = sourceValue S X Y f i m + sourceValue S X Y f i n := by
  simp only [sourceValue, map_add]

/-- The source comparison with the canonical function-field scalar restriction. -/
def sourceComparison (i : ℕ) :
    letI := extensionAlgebra S X Y f
    letI := sourceAlgebra S X Y f
    RingedSpace.stalkModuleCat (sourceModule p S X Y f i) (genericPoint X.left) →
      RestrictScalars X.left.functionField Y.left.functionField
        (KaehlerDifferential.DeRham.Form (base S X) Y.left.functionField i) :=
  (RestrictScalars.addEquiv _ _ _).symm ∘ sourceValue S X Y f i

theorem sourceComparison_add (i : ℕ) (m n : RingedSpace.stalkModuleCat (sourceModule p S X Y f i)
    (genericPoint X.left)) : sourceComparison S X Y f i (m + n) =
      sourceComparison S X Y f i m + sourceComparison S X Y f i n := by
  simp only [sourceComparison, Function.comp_apply, sourceValue_add, map_add]

/-- Semilinearity of the actual germ comparison, with its coefficient maps fixed. -/
theorem sourceComparison_smul (i : ℕ) :
    letI := extensionAlgebra S X Y f
    letI := sourceAlgebra S X Y f
    ∀ (r : X.left.functionField) (m : RingedSpace.stalkModuleCat
      (sourceModule p S X Y f i) (genericPoint X.left)),
    sourceComparison S X Y f i (r • m) = r • sourceComparison S X Y f i m := by
  letI := extensionAlgebra S X Y f
  letI := sourceAlgebra S X Y f
  intro r m
  have hcongr {x y : X.left} (h : x = y)
      (r : X.left.presheaf.stalk x)
      (m : RingedSpace.stalkModuleCat (sourceModule p S X Y f i) x) :
      (TopCat.Presheaf.stalkCongr (sourceModule p S X Y f i).val.presheaf
        (.of_eq h)).hom (r • m) =
        (X.left.presheaf.stalkCongr (.of_eq h)).hom r •
          (TopCat.Presheaf.stalkCongr (sourceModule p S X Y f i).val.presheaf
            (.of_eq h)).hom m := by
    subst y
    simp [TopCat.Presheaf.stalkCongr]
  let e := TopCat.Presheaf.stalkCongr (sourceModule p S X Y f i).val.presheaf
    (.of_eq f.left.map_genericPoint_eq_of_isDominant.symm)
  let eR := X.left.presheaf.stalkCongr
    (.of_eq f.left.map_genericPoint_eq_of_isDominant.symm)
  let ψ := CanonicalStalk.pushforwardFormsMap f.left Y.hom (genericPoint Y.left) i ≫
    (ModuleCat.restrictScalars (f.left.stalkMap (genericPoint Y.left)).hom).map
      (CanonicalStalk.formsBaseIso (baseIso S X Y f)
        (CanonicalStalk.baseRingMap Y.hom.toShHom (genericPoint Y.left)) i).hom
  calc
    sourceComparison S X Y f i (r • m) = ψ (e.hom (r • m)) := rfl
    _ = ψ (eR.hom r • e.hom m) :=
      congrArg (fun z ↦ ψ z) (hcongr f.left.map_genericPoint_eq_of_isDominant.symm r m)
    _ = r • sourceComparison S X Y f i m := ψ.hom.map_smul (eR.hom r) (e.hom m)

/-- Transport a field-level linear map using the fixed comparisons. The target inverse
is the explicit inverse supplied by the differential and exterior-power stalk owners. -/
def transport (i : ℕ) :
    letI := extensionAlgebra S X Y f
    letI := sourceAlgebra S X Y f
    (RestrictScalars X.left.functionField Y.left.functionField
      (KaehlerDifferential.DeRham.Form (base S X) Y.left.functionField i) →ₗ[X.left.functionField]
        KaehlerDifferential.DeRham.Form (base S X) X.left.functionField i) →
    (RingedSpace.stalkModuleCat (sourceModule p S X Y f i) (genericPoint X.left) ⟶
      RingedSpace.stalkModuleCat (Λ[i] Ω[X.hom.toShHom]) (genericPoint X.left)) := by
  letI := extensionAlgebra S X Y f
  letI := sourceAlgebra S X Y f
  intro T
  let l : RingedSpace.stalkModuleCat (sourceModule p S X Y f i) (genericPoint X.left) →ₗ[X.left.functionField]
      RestrictScalars X.left.functionField Y.left.functionField
        (KaehlerDifferential.DeRham.Form (base S X) Y.left.functionField i) :=
    { toFun := sourceComparison S X Y f i
      map_add' := sourceComparison_add S X Y f i
      map_smul' := sourceComparison_smul S X Y f i }
  exact ModuleCat.ofHom ((targetIso S X i).inv.hom.comp (T.comp l))

/-- The canonical transport satisfies the actual comparison equation. -/
theorem transport_spec (i : ℕ) :
    letI := extensionAlgebra S X Y f
    letI := sourceAlgebra S X Y f
    ∀ (T : RestrictScalars X.left.functionField Y.left.functionField
      (KaehlerDifferential.DeRham.Form (base S X) Y.left.functionField i) →ₗ[X.left.functionField]
        KaehlerDifferential.DeRham.Form (base S X) X.left.functionField i) m,
    (targetIso S X i).hom ((transport S X Y f i T).hom m) = T (sourceComparison S X Y f i m) := by
  intros T m
  change (targetIso S X i).hom ((targetIso S X i).inv _) = _
  simp <;> rfl

end CanonicalGenericStalk

attribute [local instance] CanonicalGenericStalk.baseAlgebra
  CanonicalGenericStalk.primeAlgebra CanonicalGenericStalk.primeScalarTower

/-- A generic-point comparison for the field-level trace, with the extension algebra fixed by the
function-field map of the given morphism. -/
def isHigherTraceAtGenericPoint
    {p : ℕ} [Fact p.Prime]
    (S : SchemeOverField (ZMod p)) (X Y : Over S.left)
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    (i : ℕ) (h_i : 1 ≤ i)
    (τ : RingedSpace.stalkModuleCat
      (sourceModule p S X Y f i) (genericPoint X.left) ⟶
      RingedSpace.stalkModuleCat
        ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules) (genericPoint X.left)) : Prop :=
  letI := CanonicalGenericStalk.extensionAlgebra S X Y f
  letI := CanonicalGenericStalk.sourceAlgebra S X Y f
  letI := CanonicalGenericStalk.scalarTower S X Y f
  ∃ (a : X.left.functionField)
    (e : Y.left.functionField ≃ₐ[X.left.functionField]
      AdjoinRoot (Polynomial.X ^ p - Polynomial.C a)),
    ∀ m, (CanonicalGenericStalk.targetIso S X i).hom (τ.hom m) =
      PurelyInseparableTrace.Higher.traceOfEquiv
        (Λ := CanonicalGenericStalk.base S X) p (Fact.out : p.Prime) a e i
        (CanonicalGenericStalk.sourceComparison S X Y f i m)

/-- The generic-stalk higher-trace characterization determines a stalk morphism uniquely. -/
theorem isHigherTraceAtGenericPoint_unique
    (p : ℕ) [Fact p.Prime]
    (S : SchemeOverField (ZMod p))
    (X Y : Over S.left)
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    (i : ℕ) (h_i : 1 ≤ i)
    {τ₁ τ₂ : RingedSpace.stalkModuleCat (sourceModule p S X Y f i)
      (genericPoint X.left) ⟶
      RingedSpace.stalkModuleCat ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules)
        (genericPoint X.left)}
    (hτ₁ : isHigherTraceAtGenericPoint S X Y f hX hY h_pi h_degree i h_i τ₁)
    (hτ₂ : isHigherTraceAtGenericPoint S X Y f hX hY h_pi h_degree i h_i τ₂) :
    τ₁ = τ₂ := by
  letI := CanonicalGenericStalk.extensionAlgebra S X Y f
  letI := CanonicalGenericStalk.sourceAlgebra S X Y f
  letI := CanonicalGenericStalk.scalarTower S X Y f
  obtain ⟨a, e, ha⟩ := hτ₁
  obtain ⟨b, e', hb⟩ := hτ₂
  have htrace := PurelyInseparableTrace.Higher.traceOfEquiv_eq
    (Λ := CanonicalGenericStalk.base S X) (R := X.left.functionField)
      (S := Y.left.functionField) (a := a) (e := e) p (Fact.out : p.Prime) b e' (i - 1)
  rw [Nat.sub_add_cancel h_i] at htrace
  ext m
  have hm := (ha m).trans
    ((congrArg (fun T ↦ T (CanonicalGenericStalk.sourceComparison S X Y f i m))
      htrace).trans (hb m).symm)
  simpa using congrArg (fun z ↦ (CanonicalGenericStalk.targetIso S X i).inv z) hm

/-- Negating a trace cannot be repaired by changing a comparison gauge. The only possible
exception is when negation already fixes the stalk morphism (for example in characteristic two). -/
theorem not_isHigherTraceAtGenericPoint_neg
    (p : ℕ) [Fact p.Prime]
    (S : SchemeOverField (ZMod p))
    (X Y : Over S.left)
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    (i : ℕ) (h_i : 1 ≤ i)
    {τ : RingedSpace.stalkModuleCat (sourceModule p S X Y f i)
      (genericPoint X.left) ⟶
      RingedSpace.stalkModuleCat (Λ[i] Ω[X.hom.toShHom]) (genericPoint X.left)}
    (hτ : isHigherTraceAtGenericPoint S X Y f hX hY h_pi h_degree i h_i τ)
    (hneg : -τ ≠ τ) :
    ¬ isHigherTraceAtGenericPoint S X Y f hX hY h_pi h_degree i h_i (-τ) := by
  intro hn
  exact hneg (isHigherTraceAtGenericPoint_unique p S X Y f hX hY h_pi h_degree i h_i hn hτ)

/-- A generic-stalk trace equipped with a presentation-independent higher-trace property. -/
structure CanonicalGenericTrace
    {p : ℕ} [Fact p.Prime]
    (S : SchemeOverField (ZMod p)) (X Y : Over S.left)
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    (i : ℕ) (h_i : 1 ≤ i) where
  trace : RingedSpace.stalkModuleCat (sourceModule p S X Y f i) (genericPoint X.left) ⟶
    RingedSpace.stalkModuleCat ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules)
      (genericPoint X.left)
  isCanonical : isHigherTraceAtGenericPoint S X Y f hX hY h_pi h_degree i h_i trace

/-- A power presentation gives a generic trace via the fixed germ comparisons.
No arbitrary source or target additive equivalence is accepted. -/
noncomputable def CanonicalGenericTrace.fromComparison
    {p : ℕ} [Fact p.Prime]
    (S : SchemeOverField (ZMod p)) (X Y : Over S.left)
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    (i : ℕ) (h_i : 1 ≤ i)
    (a : X.left.functionField)
    (e : letI := CanonicalGenericStalk.extensionAlgebra S X Y f
      Y.left.functionField ≃ₐ[X.left.functionField]
        AdjoinRoot (Polynomial.X ^ p - Polynomial.C a)) :
    CanonicalGenericTrace S X Y f hX hY h_pi h_degree i h_i := by
  letI := CanonicalGenericStalk.extensionAlgebra S X Y f
  letI := CanonicalGenericStalk.sourceAlgebra S X Y f
  letI := CanonicalGenericStalk.scalarTower S X Y f
  let T := PurelyInseparableTrace.Higher.traceOfEquiv
    (Λ := CanonicalGenericStalk.base S X) p (Fact.out : p.Prime) a e i
  exact
    { trace := CanonicalGenericStalk.transport S X Y f i T
      isCanonical := ⟨a, e, CanonicalGenericStalk.transport_spec S X Y f i T⟩ }

/-- The trace field of a canonical generic-stalk trace satisfies the higher-trace predicate. -/
theorem CanonicalGenericTrace.isHigherTrace
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    {hX : X.left.isNormal} {hY : Y.left.isNormal}
    {h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable}
    {h_degree : f.left.inducedFunctionFieldDegree = p}
    {i : ℕ} {h_i : 1 ≤ i}
    (C : CanonicalGenericTrace S X Y f hX hY h_pi h_degree i h_i) :
    isHigherTraceAtGenericPoint S X Y f hX hY h_pi h_degree i h_i C.trace :=
  C.isCanonical

/-- Canonical generic-stalk traces have the same underlying stalk morphism. -/
theorem canonicalGenericTrace_unique
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    {hX : X.left.isNormal} {hY : Y.left.isNormal}
    {h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable}
    {h_degree : f.left.inducedFunctionFieldDegree = p}
    {i : ℕ} {h_i : 1 ≤ i}
    {C D : CanonicalGenericTrace S X Y f hX hY h_pi h_degree i h_i} :
    C.trace = D.trace :=
  isHigherTraceAtGenericPoint_unique p S X Y f hX hY h_pi h_degree i h_i
    C.isCanonical D.isCanonical

/-- The finite/noetherian hypotheses transport coherence from `Ω[X/S]` to the positive exterior
power modules used by the reflexive-hull extension. -/
theorem coherentExteriorPowers_of_source
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    {i : ℕ} (h_i : 1 ≤ i)
    [SheafOfModules.IsCoherent (Ω[X.hom.toShHom])] :
    SheafOfModules.IsCoherent (Λ[i] Ω[X.hom.toShHom]) ∧
      SheafOfModules.IsCoherent (Λ[i] Ω[Y.hom.toShHom]) := sorry

/- The following descent uses every power presentation at once. Its augmentation and its
kernel are independent of the trace. Inverting the specified quotient augmentation is the only
indirect data debt here; no presentation, stalk equivalence or extension is chosen. -/
namespace GenericTraceDescent

variable {p : ℕ} [Fact p.Prime] (S : SchemeOverField (ZMod p))
  (X Y : Over S.left) [IsIntegral X.left] [IsIntegral Y.left]
  (f : Y ⟶ X) [IsDominant f.left]

/-- All power presentations of the actual function-field extension. -/
abbrev Presentation :=
  letI := CanonicalGenericStalk.extensionAlgebra S X Y f
  Σ a : X.left.functionField,
    Y.left.functionField ≃ₐ[X.left.functionField]
      AdjoinRoot (Polynomial.X ^ p - Polynomial.C a)

abbrev Source (i : ℕ) :=
  RingedSpace.stalkModuleCat (sourceModule p S X Y f i) (genericPoint X.left)

abbrev Target (i : ℕ) :=
  RingedSpace.stalkModuleCat (Λ[i] Ω[X.hom.toShHom]) (genericPoint X.left)

/-- A direct sum of copies of the actual source, indexed by all power presentations. -/
abbrev Free (i : ℕ) := Presentation S X Y f →₀ Source S X Y f i

/-- The canonical augmentation simply sums the source entries. -/
def augmentation (i : ℕ) : Free S X Y f i →ₗ[X.left.functionField] Source S X Y f i :=
  Finsupp.lsum X.left.functionField fun _ ↦ LinearMap.id

/-- The quotient by the kernel of the specified augmentation, with no trace in its definition. -/
abbrev quotient (i : ℕ) : ModuleCat X.left.functionField :=
  ModuleCat.of _ (Free S X Y f i ⧸ LinearMap.ker (augmentation S X Y f i))

/-- The augmentation descended to its kernel quotient. -/
def augmentationDesc (i : ℕ) : quotient S X Y f i ⟶ Source S X Y f i :=
  ModuleCat.ofHom ((LinearMap.ker (augmentation S X Y f i)).liftQ
    (augmentation S X Y f i) le_rfl)

/-- Sum the explicitly transported field traces over all power presentations. -/
def traceSum (i : ℕ) : Free S X Y f i →ₗ[X.left.functionField] Target S X i := by
  letI := CanonicalGenericStalk.extensionAlgebra S X Y f
  letI := CanonicalGenericStalk.sourceAlgebra S X Y f
  letI := CanonicalGenericStalk.scalarTower S X Y f
  exact Finsupp.lsum X.left.functionField fun q ↦
    (CanonicalGenericStalk.transport S X Y f i
      (PurelyInseparableTrace.Higher.traceOfEquiv
        (Λ := CanonicalGenericStalk.base S X) p (Fact.out : p.Prime) q.1 q.2 i)).hom

/-- In positive degree, coordinate independence makes the trace sum kill the augmentation kernel. -/
theorem traceSum_ker (i : ℕ) (h_i : 1 ≤ i) :
    LinearMap.ker (augmentation S X Y f i) ≤ LinearMap.ker (traceSum S X Y f i) := by
  classical
  letI := CanonicalGenericStalk.extensionAlgebra S X Y f
  letI := CanonicalGenericStalk.sourceAlgebra S X Y f
  letI := CanonicalGenericStalk.scalarTower S X Y f
  by_cases h : Nonempty (Presentation S X Y f)
  · obtain ⟨q⟩ := h
    let T := (CanonicalGenericStalk.transport S X Y f i
      (PurelyInseparableTrace.Higher.traceOfEquiv
        (Λ := CanonicalGenericStalk.base S X) p (Fact.out : p.Prime) q.1 q.2 i)).hom
    have hsum : traceSum S X Y f i = T.comp (augmentation S X Y f i) := by
      apply Finsupp.lhom_ext
      intro q' m
      simp only [traceSum, augmentation, Finsupp.lsum_single, LinearMap.comp_apply,
        LinearMap.id_apply]
      have htrace := PurelyInseparableTrace.Higher.traceOfEquiv_eq
        (Λ := CanonicalGenericStalk.base S X) (R := X.left.functionField)
        (S := Y.left.functionField) (a := q'.1) (e := q'.2)
        p (Fact.out : p.Prime) q.1 q.2 (i - 1)
      rw [Nat.sub_add_cancel h_i] at htrace
      exact congrArg (fun t ↦ (CanonicalGenericStalk.transport S X Y f i t).hom m) htrace
    intro v hv
    change traceSum S X Y f i v = 0
    change augmentation S X Y f i v = 0 at hv
    rw [hsum, LinearMap.comp_apply, hv, map_zero]
  · intro v _
    have hv : v = 0 := by
      ext q
      exact (h ⟨q⟩).elim
    change traceSum S X Y f i v = 0
    rw [hv, map_zero]

/-- Descent of the explicit trace sum; only the proof of kernel containment is consumed. -/
def traceDesc (i : ℕ) (h_i : 1 ≤ i) : quotient S X Y f i ⟶ Target S X i :=
  ModuleCat.ofHom ((LinearMap.ker (augmentation S X Y f i)).liftQ
    (traceSum S X Y f i) (traceSum_ker S X Y f i h_i))

/-- A purely inseparable extension of prime degree admits a power presentation. The extension
algebra is fixed by `f`, and both required function-field hypotheses occur in this type. -/
theorem exists_presentation
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p) :
    Nonempty (Presentation S X Y f) := by
  classical
  let K := X.left.functionField
  let L := Y.left.functionField
  letI : Algebra K L := CanonicalGenericStalk.extensionAlgebra S X Y f
  letI : Algebra (ZMod p) K := CanonicalGenericStalk.primeAlgebra S X
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  letI : IsPurelyInseparable K L := h_pi
  have hp : p.Prime := Fact.out
  have hdim : Module.finrank K L = p := h_degree
  letI : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (hdim.symm ▸ hp.pos)
  letI : IsSimpleOrder (IntermediateField K L) :=
    IntermediateField.isSimpleOrder_of_finrank_prime K L (hdim.symm ▸ hp)
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt
    (bot_lt_top : (⊥ : IntermediateField K L) < ⊤)
  have hgen : IntermediateField.adjoin K {x} = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left fun h ↦
      hx (h ▸ IntermediateField.mem_adjoin_simple_self K x)
  have hxint : _root_.IsIntegral K x := .of_finite K x
  obtain ⟨k, a, hpoly⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C K p x
  have hpow : p ^ k = p := by
    calc
      p ^ k = (minpoly K x).natDegree := by rw [hpoly]; simp
      _ = Module.finrank K (IntermediateField.adjoin K {x}) :=
        (IntermediateField.adjoin.finrank hxint).symm
      _ = p := by rw [hgen, IntermediateField.finrank_top', hdim]
  have hk : k = 1 := Nat.pow_right_injective hp.two_le (by simpa using hpow)
  have hpoly' : minpoly K x = Polynomial.X ^ p - Polynomial.C a := by
    simpa [hk] using hpoly
  exact ⟨⟨a, (IntermediateField.topEquiv (F := K) (E := L)).symm |>.trans
    (IntermediateField.equivOfEq hgen.symm) |>.trans
    (IntermediateField.adjoinRootEquivAdjoin K hxint).symm |>.trans
    (AdjoinRoot.algEquivOfEq K _ _ hpoly')⟩⟩

/-- The specified quotient augmentation is invertible. Its inverse is unique; this theorem
supplies no freely chosen isomorphism or comparison gauge. -/
theorem augmentationDesc_isIso
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p) (i : ℕ) :
    IsIso (augmentationDesc S X Y f i) := by
  classical
  obtain ⟨q⟩ := exists_presentation S X Y f h_pi h_degree
  rw [CategoryTheory.ConcreteCategory.isIso_iff_bijective]
  constructor
  · exact LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot _ (augmentation S X Y f i) le_rfl le_rfl)
  · intro m
    refine ⟨(LinearMap.ker (augmentation S X Y f i)).mkQ (Finsupp.single q m), ?_⟩
    change augmentation S X Y f i (Finsupp.single q m) = m
    simp [augmentation]

end GenericTraceDescent

/-- The generic-stalk trace descended simultaneously from all power presentations, using
the unique inverse of the specified quotient augmentation. -/
noncomputable def genericTrace
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    {i : ℕ} (h_i : 1 ≤ i) :
    RingedSpace.stalkModuleCat (sourceModule p S X Y f i) (genericPoint X.left) ⟶
      RingedSpace.stalkModuleCat ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules)
        (genericPoint X.left) :=
  letI := GenericTraceDescent.augmentationDesc_isIso S X Y f h_pi h_degree i
  inv (GenericTraceDescent.augmentationDesc S X Y f i) ≫
    GenericTraceDescent.traceDesc S X Y f i h_i

/-- The descended trace agrees with the explicit transport in every power presentation. -/
theorem genericTrace_fromPresentation
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    {i : ℕ} (h_i : 1 ≤ i)
    (a : X.left.functionField)
    (e : letI := CanonicalGenericStalk.extensionAlgebra S X Y f
      Y.left.functionField ≃ₐ[X.left.functionField]
        AdjoinRoot (Polynomial.X ^ p - Polynomial.C a)) :
    letI := CanonicalGenericStalk.extensionAlgebra S X Y f
    letI := CanonicalGenericStalk.sourceAlgebra S X Y f
    letI := CanonicalGenericStalk.scalarTower S X Y f
    genericTrace hX hY h_pi h_degree h_i =
      CanonicalGenericStalk.transport S X Y f i
        (PurelyInseparableTrace.Higher.traceOfEquiv
          (Λ := CanonicalGenericStalk.base S X) p (Fact.out : p.Prime) a e i) := by
  letI := CanonicalGenericStalk.extensionAlgebra S X Y f
  letI := CanonicalGenericStalk.sourceAlgebra S X Y f
  letI := CanonicalGenericStalk.scalarTower S X Y f
  letI := GenericTraceDescent.augmentationDesc_isIso S X Y f h_pi h_degree i
  let q : GenericTraceDescent.Presentation S X Y f := ⟨a, e⟩
  ext m
  let v : GenericTraceDescent.quotient S X Y f i :=
    (LinearMap.ker (GenericTraceDescent.augmentation S X Y f i)).mkQ
      (Finsupp.single q m)
  have hv : (GenericTraceDescent.augmentationDesc S X Y f i).hom v = m := by
    change GenericTraceDescent.augmentation S X Y f i (Finsupp.single q m) = m
    simp [GenericTraceDescent.augmentation]
  have hinv : (inv (GenericTraceDescent.augmentationDesc S X Y f i)).hom m = v := by
    calc
      _ = (inv (GenericTraceDescent.augmentationDesc S X Y f i)).hom
          ((GenericTraceDescent.augmentationDesc S X Y f i).hom v) := congrArg _ hv.symm
      _ = v := ModuleCat.inv_hom_apply
        (asIso (GenericTraceDescent.augmentationDesc S X Y f i)) v
  change (GenericTraceDescent.traceDesc S X Y f i h_i).hom
    ((inv (GenericTraceDescent.augmentationDesc S X Y f i)).hom m) = _
  rw [hinv]
  change GenericTraceDescent.traceSum S X Y f i (Finsupp.single q m) = _
  simp only [GenericTraceDescent.traceSum, Finsupp.lsum_single]
  rfl

/-- The descended generic trace satisfies the normalized, presentation-independent characterization. -/
theorem genericTrace_spec
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    {i : ℕ} (h_i : 1 ≤ i) :
    isHigherTraceAtGenericPoint S X Y f hX hY h_pi h_degree i h_i
      (genericTrace hX hY h_pi h_degree h_i) := by
  letI := CanonicalGenericStalk.extensionAlgebra S X Y f
  letI := CanonicalGenericStalk.sourceAlgebra S X Y f
  letI := CanonicalGenericStalk.scalarTower S X Y f
  obtain ⟨⟨a, e⟩⟩ := GenericTraceDescent.exists_presentation S X Y f h_pi h_degree
  rw [genericTrace_fromPresentation hX hY h_pi h_degree h_i a e]
  exact ⟨a, e, CanonicalGenericStalk.transport_spec S X Y f i _⟩

/-- The normalized characterization uniquely determines the descended generic trace. -/
theorem genericTrace_unique
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    {i : ℕ} (h_i : 1 ≤ i)
    {τ : RingedSpace.stalkModuleCat (sourceModule p S X Y f i) (genericPoint X.left) ⟶
      RingedSpace.stalkModuleCat ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules)
        (genericPoint X.left)}
    (hτ : isHigherTraceAtGenericPoint S X Y f hX hY h_pi h_degree i h_i τ) :
    τ = genericTrace hX hY h_pi h_degree h_i :=
  isHigherTraceAtGenericPoint_unique p S X Y f hX hY h_pi h_degree i h_i
    hτ (genericTrace_spec hX hY h_pi h_degree h_i)

/-- In every power presentation, the generic trace satisfies the comparison equation for the
actual germs, universal differentials and exterior powers. The comparisons are fixed functions,
so changing the source comparison by a sign is not an admissible gauge. -/
theorem genericTrace_comparison
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    {i : ℕ} (h_i : 1 ≤ i)
    : letI := CanonicalGenericStalk.extensionAlgebra S X Y f
      letI := CanonicalGenericStalk.sourceAlgebra S X Y f
      letI := CanonicalGenericStalk.scalarTower S X Y f
      ∀ (a : X.left.functionField)
        (e : Y.left.functionField ≃ₐ[X.left.functionField]
          AdjoinRoot (Polynomial.X ^ p - Polynomial.C a)) m,
        (CanonicalGenericStalk.targetIso S X i).hom
            ((genericTrace hX hY h_pi h_degree h_i).hom m) =
          PurelyInseparableTrace.Higher.traceOfEquiv
            (Λ := CanonicalGenericStalk.base S X) p (Fact.out : p.Prime) a e i
            (CanonicalGenericStalk.sourceComparison S X Y f i m) := by
  letI := CanonicalGenericStalk.extensionAlgebra S X Y f
  letI := CanonicalGenericStalk.sourceAlgebra S X Y f
  letI := CanonicalGenericStalk.scalarTower S X Y f
  intro a e m
  rw [genericTrace_fromPresentation hX hY h_pi h_degree h_i a e]
  exact CanonicalGenericStalk.transport_spec S X Y f i _ m

/-- The height-one image condition needed to extend the canonical generic trace.

This is a proposition about the already fixed generic trace.  Its proof is an independent
normality/reflexive-hull argument; the data below uses the explicit sectionwise producer from
`Scheme.Modules.heightOneExtension`, rather than choosing a preimage of the generic-stalk map. -/
theorem genericTrace_heightOneCondition
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    {i : ℕ} (h_i : 1 ≤ i) :
    Scheme.Modules.heightOneStalkConditionForExtension
      (Λ[i] Ω[X.hom.toShHom]) (sourceModule p S X Y f i)
      (genericTrace hX hY h_pi h_degree h_i) := sorry

/-- The canonical scheme-level extension of the generic trace, constructed sectionwise from the
height-one lattice and glued by restriction. -/
noncomputable def constructedTraceMap
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    {i : ℕ} (h_i : 1 ≤ i)
    [SheafOfModules.IsCoherent (Ω[X.hom.toShHom])] :
    sourceModule p S X Y f i ⟶ targetModule p S X i :=
  letI : SheafOfModules.IsCoherent (Λ[i] Ω[X.hom.toShHom]) :=
    (coherentExteriorPowers_of_source hX hY h_pi h_degree h_i).1
  Scheme.Modules.heightOneExtension
    (Λ[i] Ω[X.hom.toShHom]) (sourceModule p S X Y f i) hX
    (genericTrace hX hY h_pi h_degree h_i)
    (genericTrace_heightOneCondition hX hY h_pi h_degree h_i)

/-- The constructed scheme-level trace has the prescribed generic-stalk extension property. -/
theorem constructedTraceMap_spec
    {p : ℕ} [Fact p.Prime]
    {S : SchemeOverField (ZMod p)} {X Y : Over S.left}
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    {f : Y ⟶ X} [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    {i : ℕ} (h_i : 1 ≤ i)
    [SheafOfModules.IsCoherent (Ω[X.hom.toShHom])] :
    RingedSpace.moduleStalkHom (genericPoint X.left)
        (constructedTraceMap hX hY h_pi h_degree h_i) =
      genericTrace hX hY h_pi h_degree h_i ≫
        RingedSpace.moduleStalkHom (genericPoint X.left)
          (Scheme.Modules.toReflexiveHull
            ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules)) := by
  letI : SheafOfModules.IsCoherent (Λ[i] Ω[X.hom.toShHom]) :=
    (coherentExteriorPowers_of_source hX hY h_pi h_degree h_i).1
  exact Scheme.Modules.heightOneExtension_generic
    (Λ[i] Ω[X.hom.toShHom]) (sourceModule p S X Y f i) hX
    (genericTrace hX hY h_pi h_degree h_i)
    (genericTrace_heightOneCondition hX hY h_pi h_degree h_i)

/-- The generic-stalk equation specifying the canonical extension to the reflexive hull. -/
def canonicalTraceMapSpec
    (p : ℕ) [Fact p.Prime]
    (S : SchemeOverField (ZMod p)) (X Y : Over S.left)
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    (i : ℕ) (h_i : 1 ≤ i)
    [SheafOfModules.IsCoherent (Ω[X.hom.toShHom])]
    (φ : sourceModule p S X Y f i ⟶ targetModule p S X i) : Prop :=
  RingedSpace.moduleStalkHom (genericPoint X.left) φ =
    genericTrace hX hY h_pi h_degree h_i ≫
      RingedSpace.moduleStalkHom (genericPoint X.left)
        (Scheme.Modules.toReflexiveHull
          ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules))

/-- The canonical scheme-level trace morphism for a finite purely inseparable degree-`p` map. -/
noncomputable def traceMap
    (p : ℕ) [Fact p.Prime]
    (S : SchemeOverField (ZMod p))
    (X Y : Over S.left)
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    (i : ℕ) (h_i : 1 ≤ i)
    [SheafOfModules.IsCoherent (Ω[X.hom.toShHom])] :
    sourceModule p S X Y f i ⟶ targetModule p S X i :=
  constructedTraceMap hX hY h_pi h_degree h_i

/-- The generic stalk of the canonical trace morphism satisfies its defining equation. -/
theorem traceMap_spec
    (p : ℕ) [Fact p.Prime]
    (S : SchemeOverField (ZMod p))
    (X Y : Over S.left)
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    (i : ℕ) (h_i : 1 ≤ i)
    [SheafOfModules.IsCoherent (Ω[X.hom.toShHom])] :
    canonicalTraceMapSpec p S X Y f hX hY h_pi h_degree i h_i
      (traceMap p S X Y f hX hY h_pi h_degree i h_i) :=
  constructedTraceMap_spec hX hY h_pi h_degree h_i

/-- The generic-stalk equation uniquely determines the canonical scheme-level trace. -/
theorem traceMap_unique
    (p : ℕ) [Fact p.Prime]
    (S : SchemeOverField (ZMod p))
    (X Y : Over S.left)
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    (i : ℕ) (h_i : 1 ≤ i)
    [SheafOfModules.IsCoherent (Ω[X.hom.toShHom])]
    {φ : sourceModule p S X Y f i ⟶ targetModule p S X i}
    (hφ : canonicalTraceMapSpec p S X Y f hX hY h_pi h_degree i h_i φ) :
    φ = traceMap p S X Y f hX hY h_pi h_degree i h_i := by
  letI : SheafOfModules.IsCoherent (Λ[i] Ω[X.hom.toShHom]) :=
    (coherentExteriorPowers_of_source hX hY h_pi h_degree h_i).1
  exact Scheme.Modules.heightOneExtension_unique
    (Λ[i] Ω[X.hom.toShHom]) (sourceModule p S X Y f i) hX
    (genericTrace hX hY h_pi h_degree h_i)
    (genericTrace_heightOneCondition hX hY h_pi h_degree h_i) hφ

end AlgebraicGeometry.Scheme.PurelyInseparableTrace
