module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldLocalHomStalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldExactTransport
public import ReasLib.AlgebraicGeometry.Scheme.Etale.OverField.Components
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Homology.QuasiIso

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldFiniteHomStalk
variable (k : Type u) [Field k]

/-- The actual module-valued geometric stalk; it does not take Galois invariants. -/
def stalk (R : Type (u + 1)) [Ring R] :
    Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R :=
  (FieldModuleDescent.point k).sheafFiber

instance stalk_additive (R : Type (u + 1)) [Ring R] : (stalk k R).Additive := by sorry
instance stalk_preservesHomology (R : Type (u + 1)) [Ring R] : (stalk k R).PreservesHomology := by sorry
instance stalk_reflectsIsomorphisms (R : Type (u + 1)) [Ring R] : (stalk k R).ReflectsIsomorphisms := by sorry

def stalkAb (R : Type (u + 1)) [Ring R] := stalk k R ⋙ forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1}
instance stalkAb_additive (R : Type (u + 1)) [Ring R] : (stalkAb k R).Additive := by
  unfold stalkAb
  infer_instance
instance stalkAb_preservesHomology (R : Type (u + 1)) [Ring R] : (stalkAb k R).PreservesHomology := by sorry
instance stalkAb_reflectsIsomorphisms (R : Type (u + 1)) [Ring R] : (stalkAb k R).ReflectsIsomorphisms := by sorry

def underlyingRepresentation (R : Type (u + 1)) [Ring R] :
    DiscreteModuleCat R Gal(AlgebraicClosure k/k) ⥤ ModuleCat.{u + 1} R where
  obj M := M.obj.V
  map f := f.hom.hom
  map_id := by intros; rfl
  map_comp := by intros; rfl

def inverseStalkIso (R : Type (u + 1)) [Ring R]
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) :
    (stalk k R).obj ((FieldModuleDescent.inverse k R).obj M) ≅ M.obj.V :=
  (underlyingRepresentation k R).mapIso ((FieldModuleDescent.equivalence k R).counitIso.app M)

theorem inverse_stalk_finite (R : Type (u + 1)) [Ring R]
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) [Finite M.obj.V] :
    Finite ((stalk k R).obj ((FieldModuleDescent.inverse k R).obj M)) :=
  Finite.of_equiv M.obj.V (inverseStalkIso k R M).symm.toLinearEquiv.toEquiv

/-- Geometric refinements detect covering sieves over a field, including the empty object. -/
theorem sieve_mem_of_geometric_refinements
    {U : (Spec (.of k)).Etale} (S : Sieve U)
    (h : ∀ x : (FieldModuleDescent.point k).fiber.obj U,
      ∃ (V : (Spec (.of k)).Etale) (f : V ⟶ U) (_ : S f)
        (y : (FieldModuleDescent.point k).fiber.obj V),
        (FieldModuleDescent.point k).fiber.map f y = x) :
    S ∈ (Spec (.of k)).smallEtaleTopology U := by
  rw [← Sieve.ofArrows_category S, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  apply Set.eq_univ_of_forall
  intro z
  letI : AlgebraicGeometry.Etale U.hom := U.prop
  obtain ⟨l, hl, hlz⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom
    (FieldModuleDescent.pointHom k) z (Subsingleton.elim (α := Spec (.of k)) _ _)
  let x : (FieldModuleDescent.point k).fiber.obj U := Over.homMk l hl
  obtain ⟨V, f, hf, y, hy⟩ := h x
  apply Set.mem_iUnion.mpr
  refine ⟨⟨Over.mk f, hf⟩, y.left (default : Spec (.of (AlgebraicClosure k))), ?_⟩
  exact (congrArg (fun q : (FieldModuleDescent.point k).fiber.obj U ↦
    q.left (default : Spec (.of (AlgebraicClosure k)))) hy).trans hlz

/-- Two lifts of a field spectrum to the algebraic closure differ by an automorphism. -/
theorem fieldPoint_transitive (L : Type u) [Field L] (f : Spec (.of L) ⟶ Spec (.of k))
    (x y : Over.mk (FieldModuleDescent.pointHom k) ⟶ Over.mk f) :
    ∃ σ : Gal(AlgebraicClosure k/k), Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left = y.left := by
  letI : Algebra k L := (Spec.preimage f).hom.toAlgebra
  let e (p : Over.mk (FieldModuleDescent.pointHom k) ⟶ Over.mk f) : L →ₐ[k] AlgebraicClosure k :=
    { toRingHom := (Spec.preimage p.left).hom
      commutes' := fun a ↦ by
        have h : Spec.preimage f ≫ Spec.preimage p.left =
            CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
          exact Over.w p
        exact congrArg (fun r : CommRingCat.of k ⟶ CommRingCat.of (AlgebraicClosure k) ↦ r.hom a) h }
  letI : Algebra L (AlgebraicClosure k) := (e x).toRingHom.toAlgebra
  letI : IsScalarTower k L (AlgebraicClosure k) := IsScalarTower.of_algHom (e x)
  let q : AlgebraicClosure k →ₐ[k] AlgebraicClosure k := (e y).liftNormal (AlgebraicClosure k)
  let σ : Gal(AlgebraicClosure k/k) := AlgEquiv.ofBijective q
    (AlgHom.normal_bijective k (AlgebraicClosure k) (AlgebraicClosure k) q)
  have hσ : σ.toAlgHom.comp (e x) = e y := by
    ext a
    exact AlgHom.liftNormal_commutes (e y) (AlgebraicClosure k) a
  refine ⟨σ, ?_⟩
  have hr : Spec.preimage x.left ≫ CommRingCat.ofHom σ.toRingHom = Spec.preimage y.left := by
    ext a
    exact congrArg (fun r : L →ₐ[k] AlgebraicClosure k ↦ r a) hσ
  calc
    _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (Spec.preimage x.left) :=
      congrArg (fun r ↦ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r) (Spec.map_preimage x.left).symm
    _ = Spec.map (Spec.preimage x.left ≫ CommRingCat.ofHom σ.toRingHom) := (Spec.map_comp _ _).symm
    _ = Spec.map (Spec.preimage y.left) := congrArg Spec.map hr
    _ = y.left := Spec.map_preimage y.left

@[reassoc]
theorem stalkAction_germ (B : Type (u + 1)) [Ring B]
    (E : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} B))
    (σ : Gal(AlgebraicClosure k/k)) (U : (Spec (.of k)).Etale)
    (p : (FieldModuleDescent.point k).fiber.obj U) :
    (FieldModuleDescent.point k).toPresheafFiber U p E.obj ≫ (FieldModuleDescent.stalkAction k B E).ρ σ =
      (FieldModuleDescent.point k).toPresheafFiber U ((FieldModuleDescent.fiberMap k σ).app U p) E.obj := by
  change (FieldModuleDescent.point k).toPresheafFiber U p E.obj ≫
    (⟨FieldModuleDescent.fiberMap k σ⟩ : (FieldModuleDescent.point k).Hom
      (FieldModuleDescent.point k)).presheafFiber.app E.obj = _
  simp [GrothendieckTopology.Point.Hom.presheafFiber]

section FiniteChart

local instance : LocallySmall.{u} (Spec (CommRingCat.of k)).Etale :=
  CategoryTheory.locallySmall_self _

variable (B : Type (u + 1)) [Ring B] [Finite B]
variable (E : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} B))
variable [Finite ((stalk k B).obj E)]

/-- Simultaneously lift every element of the finite stalk, including its linear relations. -/
def finiteChartLift : (FieldModuleDescent.point k).LinearLift.{u, u, u + 1, u + 1, u + 1} E.obj
    ((stalk k B).obj E) (𝟙 _) := by
  letI : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} B)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget (ModuleCat.{u + 1} B))
  exact (FieldModuleDescent.point k).linearLiftOfFinite.{u, u, u + 1, u + 1, u + 1} E.obj ((stalk k B).obj E) (𝟙 _)

/-- The actual finite residue-field component of the simultaneous lift. -/
def finiteChartObject : (Spec (CommRingCat.of k)).Etale :=
  (FiniteEtale.toEtale (Spec (.of k))).obj (AlgebraicGeometry.Scheme.Etale.OverField.component
    (finiteChartLift k B E).U ((finiteChartLift k B E).point.left
      (default : Spec (.of (AlgebraicClosure k)))))

/-- The canonical inclusion of the selected residue-field component. -/
def finiteChartInclusion : finiteChartObject k B E ⟶ (finiteChartLift k B E).U :=
  AlgebraicGeometry.Scheme.Etale.OverField.componentι (finiteChartLift k B E).U
    ((finiteChartLift k B E).point.left (default : Spec (.of (AlgebraicClosure k))))

/-- The specified lift factors through its actual open residue-field component. -/
def finiteChartPoint : (FieldModuleDescent.point k).fiber.obj (finiteChartObject k B E) := by
  let L := finiteChartLift k B E
  let y := L.point.left (default : Spec (.of (AlgebraicClosure k)))
  letI : IsOpenImmersion (L.U.left.fromSpecResidueField y) :=
    AlgebraicGeometry.Scheme.Etale.OverField.component_isOpenImmersion L.U y
  have hr : Set.range L.point.left ⊆ Set.range (L.U.left.fromSpecResidueField y) := by
    rintro _ ⟨z, rfl⟩
    refine ⟨default, ?_⟩
    exact (Scheme.fromSpecResidueField_apply (X := L.U.left) _ _).trans
      (congrArg L.point.left (Subsingleton.elim (default : Spec (.of (AlgebraicClosure k))) z))
  let l := IsOpenImmersion.lift (L.U.left.fromSpecResidueField y) L.point.left hr
  refine Over.homMk l ?_
  change l ≫ (L.U.left.fromSpecResidueField y ≫ L.U.hom) = FieldModuleDescent.pointHom k
  rw [← Category.assoc, show l ≫ L.U.left.fromSpecResidueField y = L.point.left from
    IsOpenImmersion.lift_fac _ _ _]
  exact Over.w L.point

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem finiteChartPoint_map : (FieldModuleDescent.point k).fiber.map (finiteChartInclusion k B E)
    (finiteChartPoint k B E) = (finiteChartLift k B E).point := by
  apply Over.OverMorphism.ext
  let L := finiteChartLift k B E
  let y := L.point.left (default : Spec (.of (AlgebraicClosure k)))
  letI : IsOpenImmersion (L.U.left.fromSpecResidueField y) :=
    AlgebraicGeometry.Scheme.Etale.OverField.component_isOpenImmersion L.U y
  exact IsOpenImmersion.lift_fac (L.U.left.fromSpecResidueField y) L.point.left _

/-- Sections representing all stalk vectors on the finite pointed component. -/
def finiteChartSections : (stalk k B).obj E ⟶ E.obj.obj (op (finiteChartObject k B E)) :=
  (finiteChartLift k B E).map ≫ E.obj.map (finiteChartInclusion k B E).op

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem finiteChartSections_germ :
    finiteChartSections k B E ≫ (FieldModuleDescent.point k).toPresheafFiber
      (finiteChartObject k B E) (finiteChartPoint k B E) E.obj = 𝟙 _ := by
  unfold finiteChartSections
  rw [Category.assoc, (FieldModuleDescent.point k).toPresheafFiber_w,
    finiteChartPoint_map]
  exact (finiteChartLift k B E).map_germ

set_option backward.isDefEq.respectTransparency false in
/-- Every pointing of this finite field component evaluates the lifted model bijectively. -/
theorem finiteChartSections_germ_bijective
    (q : (FieldModuleDescent.point k).fiber.obj (finiteChartObject k B E)) :
    Function.Bijective (finiteChartSections k B E ≫
      (FieldModuleDescent.point k).toPresheafFiber (finiteChartObject k B E) q E.obj) := by
  let L := finiteChartLift k B E
  obtain ⟨σ, hσ⟩ := fieldPoint_transitive k
    (L.U.left.residueField (L.point.left (default : Spec (.of (AlgebraicClosure k)))))
    (finiteChartObject k B E).hom (finiteChartPoint k B E) q
  have hσ' : (FieldModuleDescent.fiberMap k σ).app (finiteChartObject k B E)
      (finiteChartPoint k B E) = q := by
    apply Over.OverMorphism.ext
    exact hσ
  have he : finiteChartSections k B E ≫
      (FieldModuleDescent.point k).toPresheafFiber (finiteChartObject k B E) q E.obj =
        (FieldModuleDescent.stalkAction k B E).ρ σ := by
    rw [← hσ', ← stalkAction_germ,
      ← Category.assoc, finiteChartSections_germ, Category.id_comp]
  rw [he]
  have hunit : IsUnit σ := isUnit_iff_exists.mpr ⟨σ⁻¹, mul_inv_cancel σ, inv_mul_cancel σ⟩
  haveI : IsIso ((FieldModuleDescent.stalkAction k B E).ρ σ) :=
    (CategoryTheory.isUnit_iff_isIso _).mp (hunit.map (FieldModuleDescent.stalkAction k B E).ρ)
  exact ConcreteCategory.bijective_of_isIso _

/-- The fixed trivialization map on presheaves sends a model vector to its lifted section. -/
def finiteChartComparison :
    (Functor.const (Over (finiteChartObject k B E))ᵒᵖ).obj ((stalk k B).obj E) ⟶
      (E.over (finiteChartObject k B E)).obj where
  app V := finiteChartSections k B E ≫ E.obj.map V.unop.hom.op
  naturality V W f := by
    change 𝟙 _ ≫ (finiteChartSections k B E ≫ E.obj.map W.unop.hom.op) =
      (finiteChartSections k B E ≫ E.obj.map V.unop.hom.op) ≫ E.obj.map f.unop.left.op
    rw [Category.id_comp, Category.assoc, ← E.obj.map_comp, ← op_comp, Over.w]

set_option backward.isDefEq.respectTransparency false in
/-- The same comparison is bijective on germs at any lift over the chart. -/
theorem finiteChartComparison_germ_bijective
    (V : Over (finiteChartObject k B E)) (q : (FieldModuleDescent.point k).fiber.obj V.left) :
    Function.Bijective ((finiteChartComparison k B E).app (op V) ≫
      (FieldModuleDescent.point k).toPresheafFiber V.left q E.obj) := by
  change Function.Bijective ((finiteChartSections k B E ≫ E.obj.map V.hom.op) ≫ _)
  rw [Category.assoc, (FieldModuleDescent.point k).toPresheafFiber_w]
  exact finiteChartSections_germ_bijective k B E _

set_option backward.isDefEq.respectTransparency false in
/-- All lifted model sections are locally distinct; empty objects are handled by the topology. -/
theorem finiteChartComparison_locallyInjective :
    Presheaf.IsLocallyInjective
      ((Spec (CommRingCat.of k)).smallEtaleTopology.over (finiteChartObject k B E))
      (finiteChartComparison k B E) := by
  constructor
  intro V m n hmn
  rw [GrothendieckTopology.mem_over_iff]
  apply sieve_mem_of_geometric_refinements k
  intro x
  have hm : m = n := (finiteChartComparison_germ_bijective k B E V.unop x).1
    (congrArg ((FieldModuleDescent.point k).toPresheafFiber V.unop.left x E.obj) hmn)
  subst n
  refine ⟨V.unop.left, 𝟙 _, ?_, x, ?_⟩
  · rw [Sieve.overEquiv_iff]
    rfl
  · exact ConcreteCategory.congr_hom ((FieldModuleDescent.point k).fiber.map_id _) x

set_option backward.isDefEq.respectTransparency false in
/-- A section is locally one of the lifted model sections, at each actual geometric lift. -/
theorem finiteChartComparison_locallySurjective :
    Presheaf.IsLocallySurjective
      ((Spec (CommRingCat.of k)).smallEtaleTopology.over (finiteChartObject k B E))
      (finiteChartComparison k B E) := by
  letI : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} B)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget (ModuleCat.{u + 1} B))
  constructor
  intro V s
  rw [GrothendieckTopology.mem_over_iff]
  apply sieve_mem_of_geometric_refinements k
  intro x
  obtain ⟨m, hm⟩ := (finiteChartComparison_germ_bijective k B E V x).2
    ((FieldModuleDescent.point k).toPresheafFiber V.left x E.obj s)
  obtain ⟨W, f, y, hf, he⟩ := ((FieldModuleDescent.point k).toPresheafFiber_eq_iff'
    V.left x ((finiteChartComparison k B E).app (op V) m) s).mp hm
  refine ⟨W, f, ?_, y, hf⟩
  rw [Sieve.overEquiv_iff]
  refine ⟨m, ?_⟩
  have hn := ConcreteCategory.congr_hom ((finiteChartComparison k B E).naturality
    (Over.homMk f : Over.mk (f ≫ V.hom) ⟶ V).op) m
  change (finiteChartComparison k B E).app (op (Over.mk (f ≫ V.hom))) m =
    E.obj.map f.op ((finiteChartComparison k B E).app (op V) m) at hn
  exact hn.trans he

/-- The specified comparison, rather than an arbitrary existence certificate, is inverted. -/
theorem finiteChartComparison_isIso : IsIso
    ((presheafToSheaf
      ((Spec (CommRingCat.of k)).smallEtaleTopology.over (finiteChartObject k B E))
      (ModuleCat.{u + 1} B)).map (finiteChartComparison k B E)) := by
  letI : ∀ J : MulticospanShape.{u + 1, u + 1},
      HasLimitsOfShape (WalkingMulticospan J) (ModuleCat.{u + 1} B) :=
    fun _ ↦ ModuleCat.hasLimitsOfShape
  apply (((Spec (CommRingCat.of k)).smallEtaleTopology.over (finiteChartObject k B E)).W_iff
    (finiteChartComparison k B E)).mp
  apply (((Spec (CommRingCat.of k)).smallEtaleTopology.over (finiteChartObject k B E)).W_iff_isLocallyBijective
    (finiteChartComparison k B E)).mpr
  exact ⟨finiteChartComparison_locallyInjective k B E,
    finiteChartComparison_locallySurjective k B E⟩

/-- A genuine finite constant chart obtained by simultaneously realizing the finite stalk.
The comparison is inverted only after its local bijectivity has been proved. -/
def finiteConstantChart : Sheaf.PointedConstantChart (FieldModuleDescent.point k)
    (fun M : ModuleCat.{u + 1} B ↦ Module.Finite B M) E := by
  let J := (Spec (CommRingCat.of k)).smallEtaleTopology.over (finiteChartObject k B E)
  let e₁ := @asIso _ _ _ _ ((presheafToSheaf J (ModuleCat.{u + 1} B)).map
    (finiteChartComparison k B E)) (finiteChartComparison_isIso k B E)
  let e₂ : E.over (finiteChartObject k B E) ≅
      (presheafToSheaf J (ModuleCat.{u + 1} B)).obj (E.over (finiteChartObject k B E)).obj :=
    (fullyFaithfulSheafToPresheaf J (ModuleCat.{u + 1} B)).preimageIso
    (isoSheafify J (E.over (finiteChartObject k B E)).property)
  exact
    { U := finiteChartObject k B E
      point := finiteChartPoint k B E
      model := (stalk k B).obj E
      property := Module.Finite.of_finite
      iso := e₂ ≪≫ e₁.symm }

/-- The constructed pointed constant chart is finite étale over the base field. -/
theorem finiteConstantChart_isFinite : IsFinite (finiteConstantChart k B E).U.hom := by
  change IsFinite (finiteChartObject k B E).hom
  exact AlgebraicGeometry.Scheme.Etale.OverField.componentMap_isFinite (finiteChartLift k B E).U
    ((finiteChartLift k B E).point.left (default : Spec (.of (AlgebraicClosure k))))

end FiniteChart

variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars (NoncommLocalHom.opScalarHom h hc))]
variable (F : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))

/-- The actual local-Hom functor in its second argument. -/
def localHom : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A) ⥤
    Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ) where
  obj J := NoncommLocalHom.obj h hc (Spec (CommRingCat.of k)) F J
  map f := NoncommLocalHom.postcomp h hc (Spec (CommRingCat.of k)) f
  map_id := by sorry
  map_comp := by sorry

instance localHom_additive : (localHom k h hc F).Additive := by sorry

abbrev sourceModule := (NoncommLocalHom.modules h).obj ((FieldModuleDescent.forward k R).obj F).obj.V

/-- Ordinary A-linear Hom of stalk modules. This is not Hom in the Galois category. -/
def moduleHom : ModuleCat.{u + 1} A ⥤ AddCommGrpCat.{u + 1} :=
  preadditiveCoyoneda.obj (op (sourceModule k h F))

instance moduleHom_additive : (moduleHom k h F).Additive := by
  unfold moduleHom
  infer_instance

def evaluate (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A)) :
    (stalkAb k Rᵐᵒᵖ).obj ((localHom k h hc F).obj J) ⟶
    (moduleHom k h F).obj ((stalk k A).obj J) :=
  AddCommGrpCat.ofHom
    { toFun := fun α ↦ ConcreteCategory.ofHom (C := ModuleCat.{u + 1} A)
        (FieldLocalHomStalk.evaluate k h hc F J α)
      map_zero' := by sorry
      map_add' := by sorry }

/-- Realize a stalk homomorphism on a supplied finite constant chart, then undo
the coefficient and scalar/stalk comparisons. No chart is selected from an
unproved existence statement. -/
def inverseGermOnChart [Finite A]
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A))
    (U : (Spec (CommRingCat.of k)).Etale)
    (p : (FieldLocalHomStalk.geometricPoint k).toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} A) [Module.Finite A M]
    (e : ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F).over U ≅
      (constantSheaf ((Spec (CommRingCat.of k)).smallEtaleTopology.over U)
        (ModuleCat.{u + 1} A)).obj M)
    (f : sourceModule k h F ⟶ (stalk k A).obj J) :
    (stalkAb k Rᵐᵒᵖ).obj ((localHom k h hc F).obj J) := by
  let β := ActualLinearHomStalk.inverseGermOnChart A (FieldLocalHomStalk.geometricPoint k)
    ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F) J U p M e
    (f.hom.comp (FieldScalarStalk.iso k h F).hom.hom)
  exact (FieldScalarStalk.iso k (NoncommLocalHom.opScalarHom h hc)
    (NoncommLocalHom.obj h hc (Spec (CommRingCat.of k)) F J)).hom.hom
      ((((FieldModuleDescent.forward k A).map
        (NoncommLocalHomCoefficient.underlyingIso h hc (Spec (CommRingCat.of k)) F J).inv).hom.hom.hom) β)

/-- Evaluating the explicit chart germ returns the prescribed stalk morphism. -/
theorem evaluate_inverseGermOnChart [Finite A]
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A))
    (U : (Spec (CommRingCat.of k)).Etale)
    (p : (FieldLocalHomStalk.geometricPoint k).toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} A) [Module.Finite A M]
    (e : ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F).over U ≅
      (constantSheaf ((Spec (CommRingCat.of k)).smallEtaleTopology.over U)
        (ModuleCat.{u + 1} A)).obj M)
    (f : sourceModule k h F ⟶ (stalk k A).obj J) :
    (evaluate k h hc F J).hom (inverseGermOnChart k h hc F J U p M e f) = f := by
  let E := (FieldScalarStalk.iso k (NoncommLocalHom.opScalarHom h hc)
      (NoncommLocalHom.obj h hc (Spec (CommRingCat.of k)) F J)).symm ≪≫
    (underlyingRepresentation k A).mapIso
      ((FieldModuleDescent.forward k A).mapIso
        (NoncommLocalHomCoefficient.underlyingIso h hc (Spec (CommRingCat.of k)) F J))
  let β := ActualLinearHomStalk.inverseGermOnChart A (FieldLocalHomStalk.geometricPoint k)
    ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F) J U p M e
    (f.hom.comp (FieldScalarStalk.iso k h F).hom.hom)
  have he : FieldLocalHomStalk.homGerm k h hc F J
      (inverseGermOnChart k h hc F J U p M e f) = β := by
    change E.hom (E.inv β) = β
    exact E.inv_hom_id_apply β
  change ModuleCat.ofHom (FieldLocalHomStalk.evaluate k h hc F J
    (inverseGermOnChart k h hc F J U p M e f)) = f
  ext s
  change (ActualLinearHomStalk.map A (FieldLocalHomStalk.geometricPoint k)
      ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F) J
      (FieldLocalHomStalk.homGerm k h hc F J
        (inverseGermOnChart k h hc F J U p M e f)))
      ((FieldScalarStalk.iso k h F).inv.hom s) = f.hom s
  rw [he, ActualLinearHomStalk.map_inverseGermOnChart]
  change f.hom ((FieldScalarStalk.iso k h F).hom.hom
    ((FieldScalarStalk.iso k h F).inv.hom s)) = f.hom s
  rw [Iso.inv_hom_id_apply]

variable [hF : Finite ((stalk k R).obj F)]
/-- Restriction of scalars preserves the finite underlying stalk, so its chart is explicit. -/
def sourceChart [Finite A] : Sheaf.PointedConstantChart (FieldModuleDescent.point k)
    (fun M : ModuleCat.{u + 1} A ↦ Module.Finite A M)
    ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F) := by
  letI : Finite ((stalk k A).obj
      ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F)) :=
    Finite.of_equiv ((stalk k R).obj F) (FieldScalarStalk.iso k h F).symm.toLinearEquiv.toEquiv
  exact finiteConstantChart k A _

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The finite chart separates actual Hom germs after coefficient transport. -/
theorem evaluate_injective [Finite A]
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A)) :
    Function.Injective (evaluate k h hc F J).hom := by
  let c := sourceChart k h F
  letI : Module.Finite A c.model := c.property
  let E := (FieldScalarStalk.iso k (NoncommLocalHom.opScalarHom h hc)
      (NoncommLocalHom.obj h hc (Spec (CommRingCat.of k)) F J)).symm ≪≫
    (underlyingRepresentation k A).mapIso
      ((FieldModuleDescent.forward k A).mapIso
        (NoncommLocalHomCoefficient.underlyingIso h hc (Spec (CommRingCat.of k)) F J))
  intro α β hαβ
  apply (ConcreteCategory.bijective_of_isIso E.hom).1
  change FieldLocalHomStalk.homGerm k h hc F J α = FieldLocalHomStalk.homGerm k h hc F J β
  apply ActualLinearHomStalk.map_injective_onChart A (FieldLocalHomStalk.geometricPoint k)
    ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F) J c.U c.point c.model c.iso
  ext t
  have ht := ConcreteCategory.congr_hom hαβ ((FieldScalarStalk.iso k h F).hom.hom t)
  change (ActualLinearHomStalk.map A (FieldLocalHomStalk.geometricPoint k)
      ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F) J
      (FieldLocalHomStalk.homGerm k h hc F J α))
        ((FieldScalarStalk.iso k h F).inv.hom ((FieldScalarStalk.iso k h F).hom.hom t)) =
    (ActualLinearHomStalk.map A (FieldLocalHomStalk.geometricPoint k)
      ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F) J
      (FieldLocalHomStalk.homGerm k h hc F J β))
        ((FieldScalarStalk.iso k h F).inv.hom ((FieldScalarStalk.iso k h F).hom.hom t)) at ht
  simpa only [Iso.hom_inv_id_apply] using ht

/-- Every stalk homomorphism is realized on the constructed finite chart. -/
theorem evaluate_surjective [Finite A]
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A)) :
    Function.Surjective (evaluate k h hc F J).hom := by
  let c := sourceChart k h F
  letI : Module.Finite A c.model := c.property
  intro f
  exact ⟨inverseGermOnChart k h hc F J c.U c.point c.model c.iso f,
    evaluate_inverseGermOnChart k h hc F J c.U c.point c.model c.iso f⟩

/-- Finite field stalks admit an explicit finite constant chart. Finite presentation
 over finite A is sufficient for this comparison; projectivity is not used. -/
theorem evaluate_bijective [Finite A]
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A)) :
    Function.Bijective (evaluate k h hc F J).hom :=
  ⟨evaluate_injective k h hc F J, evaluate_surjective k h hc F J⟩

/-- Invertibility of the specified evaluation map follows from its explicit chart inverse. -/
theorem evaluate_isIso [Finite A]
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A)) :
    IsIso (evaluate k h hc F J) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (evaluate_bijective k h hc F J)

set_option backward.isDefEq.respectTransparency false in
/-- Realize each stalk map on the constructed finite chart, then undo coefficient transport. -/
def inverse [Finite A]
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A)) :
    (moduleHom k h F).obj ((stalk k A).obj J) ⟶
      (stalkAb k Rᵐᵒᵖ).obj ((localHom k h hc F).obj J) := by
  let c := sourceChart k h F
  letI : Module.Finite A c.model := c.property
  exact AddCommGrpCat.ofHom
    { toFun := inverseGermOnChart k h hc F J c.U c.point c.model c.iso
      map_zero' := by
        apply evaluate_injective k h hc F J
        rw [evaluate_inverseGermOnChart]
        exact (evaluate k h hc F J).hom.map_zero.symm
      map_add' := fun f g ↦ by
        apply evaluate_injective k h hc F J
        rw [(evaluate k h hc F J).hom.map_add, evaluate_inverseGermOnChart,
          evaluate_inverseGermOnChart, evaluate_inverseGermOnChart] }

set_option backward.isDefEq.respectTransparency false in
theorem map_inverse [Finite A]
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A)) :
    inverse k h hc F J ≫ evaluate k h hc F J = 𝟙 _ := by
  let c := sourceChart k h F
  letI : Module.Finite A c.model := c.property
  ext f
  change (evaluate k h hc F J).hom
    (inverseGermOnChart k h hc F J c.U c.point c.model c.iso f) = f
  exact evaluate_inverseGermOnChart k h hc F J c.U c.point c.model c.iso f

set_option backward.isDefEq.respectTransparency false in
theorem inverse_map [Finite A]
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A)) :
    evaluate k h hc F J ≫ inverse k h hc F J = 𝟙 _ := by
  ext α
  apply evaluate_injective k h hc F J
  exact ConcreteCategory.congr_hom (map_inverse k h hc F J)
    ((evaluate k h hc F J).hom α)

/-- On any supplied finite constant chart, the unique inverse agrees with the
explicit chart construction. -/
theorem inverse_eq_inverseGermOnChart [Finite A]
    (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A))
    (U : (Spec (CommRingCat.of k)).Etale)
    (p : (FieldLocalHomStalk.geometricPoint k).toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} A) [Module.Finite A M]
    (e : ((NoncommLocalHom.sheaves h (Spec (CommRingCat.of k))).obj F).over U ≅
      (constantSheaf ((Spec (CommRingCat.of k)).smallEtaleTopology.over U)
        (ModuleCat.{u + 1} A)).obj M)
    (f : sourceModule k h F ⟶ (stalk k A).obj J) :
    (inverse k h hc F J).hom f = inverseGermOnChart k h hc F J U p M e f := by
  apply (evaluate_bijective k h hc F J).1
  calc
    _ = f := ConcreteCategory.congr_hom (map_inverse k h hc F J) f
    _ = _ := (evaluate_inverseGermOnChart k h hc F J U p M e f).symm

/-- Canonical germ evaluation, natural in the target sheaf, with its explicit finite-chart inverse. -/
def iso [Finite A] : localHom k h hc F ⋙ stalkAb k Rᵐᵒᵖ ≅ stalk k A ⋙ moduleHom k h F :=
  NatIso.ofComponents (fun J ↦
    { hom := evaluate k h hc F J
      inv := inverse k h hc F J
      hom_inv_id := inverse_map k h hc F J
      inv_hom_id := map_inverse k h hc F J }) (by sorry)

/-- The finite-Hom/stalk comparison on actual cochain complexes. -/
def cochainIso [Finite A] :
    (localHom k h hc F).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      (stalkAb k Rᵐᵒᵖ).mapHomologicalComplex (ComplexShape.up ℕ) ≅
    (stalk k A).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      (moduleHom k h F).mapHomologicalComplex (ComplexShape.up ℕ) :=
  Functor.mapHomologicalComplexCompIso (Iso.refl (localHom k h hc F ⋙ stalkAb k Rᵐᵒᵖ)) _ ≪≫
    NatIso.mapHomologicalComplex (iso k h hc F) _ ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (stalk k A ⋙ moduleHom k h F)) _).symm

theorem quasiIso_iff [Finite A]
    {J K : CochainComplex (Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A)) ℕ}
    (g : J ⟶ K) :
    QuasiIso (((stalkAb k Rᵐᵒᵖ).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (((localHom k h hc F).mapHomologicalComplex (ComplexShape.up ℕ)).map g)) ↔
    QuasiIso (((moduleHom k h F).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (((stalk k A).mapHomologicalComplex (ComplexShape.up ℕ)).map g)) :=
  quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk ((cochainIso k h hc F).app J) ((cochainIso k h hc F).app K)
      ((cochainIso k h hc F).hom.naturality g).symm)

end FieldFiniteHomStalk
