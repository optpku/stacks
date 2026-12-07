module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback.KanExtension
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Detection
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZeroStalk
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Adjunction.Triple

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.GrothendieckTopology.Point

universe u

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Restricting an étale object back along a monomorphism recovers the object.
The inverse of the map/base-change unit is the first pullback projection. -/
theorem etaleRestriction_mapPullbackAdj_unit_isIso
    (j : U ⟶ X) [Etale j] [Mono j] :
    IsIso (MorphismProperty.Over.mapPullbackAdj @Etale ⊤ j
      (inferInstance : Etale j) trivial).unit := by
  let a : etaleRestriction j ⊣ smallEtalePullback j :=
    MorphismProperty.Over.mapPullbackAdj @Etale ⊤ j
    (inferInstance : Etale j) trivial
  change IsIso a.unit
  haveI (V : U.Etale) : IsIso (a.unit.app V) := by
    have hw : pullback.fst (V.hom ≫ j) j ≫ V.hom = pullback.snd (V.hom ≫ j) j := by
      apply (cancel_mono j).1
      simpa only [Category.assoc] using (pullback.condition (f := V.hom ≫ j) (g := j))
    refine ⟨⟨MorphismProperty.Over.homMk (pullback.fst (V.hom ≫ j) j) hw, ?_, ?_⟩⟩
    · apply MorphismProperty.Over.Hom.ext
      change pullback.lift (𝟙 _) V.hom _ ≫ pullback.fst _ _ = 𝟙 _
      simp
    · apply MorphismProperty.Over.Hom.ext
      change pullback.fst (V.hom ≫ j) j ≫ pullback.lift (𝟙 _) V.hom _ = 𝟙 _
      apply pullback.hom_ext <;> simp [Category.assoc, hw]
  exact NatIso.isIso_of_isIso_app _

set_option backward.isDefEq.respectTransparency false in
/-- For an open immersion, the extension-by-zero/restriction adjunction unit
at every abelian étale sheaf is an isomorphism. -/
instance abelianExtensionByZero_unit_isIso_of_isOpenImmersion
    (j : U ⟶ X) [IsOpenImmersion j]
    [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((abelianExtensionByZero_adjunction j).unit.app F) := by
  let a : etaleRestriction j ⊣ smallEtalePullback j :=
    MorphismProperty.Over.mapPullbackAdj @Etale ⊤ j
    (inferInstance : Etale j) trivial
  haveI : IsIso a.unit := etaleRestriction_mapPullbackAdj_unit_isIso j
  haveI : IsIso a.op.counit := by
    change IsIso (NatTrans.op a.unit)
    infer_instance
  let b := a.sheafPushforwardContinuous (E := AddCommGrpCat.{u})
    U.smallEtaleTopology X.smallEtaleTopology
  haveI : IsIso b.counit := by
    haveI (G : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) : IsIso (b.counit.app G) := by
      apply (isIso_iff_of_reflects_iso _
        (sheafToPresheaf U.smallEtaleTopology AddCommGrpCat.{u})).mp
      change IsIso ((a.op.whiskerLeft _).counit.app G.obj)
      dsimp [Adjunction.whiskerLeft]
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  let t : Adjunction.Triple (abelianExtensionByZero j)
      (etaleRestrictionSheaf j AddCommGrpCat.{u})
      ((smallEtalePullback j).sheafPushforwardContinuous AddCommGrpCat.{u}
        X.smallEtaleTopology U.smallEtaleTopology) :=
    ⟨abelianExtensionByZero_adjunction j, b⟩
  haveI : IsIso t.adj₁.unit := t.isIso_unit_iff_isIso_counit.mpr inferInstance
  exact inferInstance

/-- For an open immersion, the pullback/direct-image adjunction counit
at every abelian étale sheaf is an isomorphism. -/
instance abelianDirectImage_counit_isIso_of_isOpenImmersion
    (j : U ⟶ X) [IsOpenImmersion j]
    [((smallEtalePullback j).sheafPushforwardContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology U.smallEtaleTopology).IsRightAdjoint]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (((smallEtalePullback j).sheafAdjunctionContinuous
      AddCommGrpCat.{u} X.smallEtaleTopology U.smallEtaleTopology).counit.app F) := sorry

/-- The canonical comparison `j_! F ⟶ G` attached to an identification
`e : j⁻¹ G ≅ F`: the adjoint of `e.inv : F ⟶ j⁻¹ G` under the
extension-by-zero/restriction adjunction. -/
noncomputable def abelianExtensionByZeroComparison
    (j : U ⟶ X) [IsOpenImmersion j]
    [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (e : (etaleRestrictionSheaf j AddCommGrpCat.{u}).obj G ≅ F) :
    (abelianExtensionByZero j).obj F ⟶ G :=
  ((abelianExtensionByZero_adjunction j).homEquiv F G).symm e.inv

/-- The comparison `j_! F ⟶ G` restricts, after the unit of the adjunction, to the
given identification `F ≅ j⁻¹ G`. -/
theorem abelianExtensionByZeroComparison_adjunction_unit
    (j : U ⟶ X) [IsOpenImmersion j]
    [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (e : (etaleRestrictionSheaf j AddCommGrpCat.{u}).obj G ≅ F) :
    (abelianExtensionByZero_adjunction j).unit.app F ≫
        (etaleRestrictionSheaf j AddCommGrpCat.{u}).map
          (abelianExtensionByZeroComparison j F G e) =
      e.inv :=
  (((abelianExtensionByZero_adjunction j).homEquiv_unit F G
      (abelianExtensionByZeroComparison j F G e)).symm.trans
    (Equiv.apply_symm_apply _ e.inv))

/-- A geometric point outside the open has no lift to an étale object over that open. -/
theorem etaleRestriction_fiber_isEmpty_of_not_mem_opensRange
    (j : U ⟶ X) [IsOpenImmersion j]
    (xbar : GeometricPoint X) (hx : xbar.image ∉ j.opensRange)
    (V : U.Etale) :
    IsEmpty ((GeometricPoint.toSmallEtalePoint xbar).fiber.obj
      ((etaleRestriction j).obj V)) := by
  letI := xbar.field
  refine ⟨fun y ↦ hx ?_⟩
  refine ⟨V.hom (y.left (default : Spec (.of xbar.K))), ?_⟩
  have h := congrArg (fun f : Spec (.of xbar.K) ⟶ X ↦ f default) (Over.w y)
  exact h

/-- Extension by zero along an open immersion has zero stalk at every
geometric point outside the image of the immersion. -/
theorem abelianExtensionByZero_stalk_isZero_of_not_mem_opensRange
    (j : U ⟶ X) [IsOpenImmersion j]
    [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (xbar : GeometricPoint X) (hx : xbar.image ∉ j.opensRange) :
    IsZero ((GeometricPoint.toSmallEtalePoint xbar).sheafFiber.obj
      ((abelianExtensionByZero j).obj F)) := by
  let Φ := GeometricPoint.toSmallEtalePoint xbar
  let Z := Φ.sheafFiber.obj ((abelianExtensionByZero j).obj F)
  -- Use the actual extension/restriction and fiber/skyscraper adjunctions.
  -- On every object over U the skyscraper is an empty product.
  let e := ((abelianExtensionByZero_adjunction j).comp
    Φ.skyscraperSheafAdjunction).homEquiv F Z
  apply (IsZero.iff_id_eq_zero _).2
  apply e.injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply Pi.hom_ext
  intro y
  exact False.elim ((etaleRestriction_fiber_isEmpty_of_not_mem_opensRange
    j xbar hx V.unop).false y)

set_option maxHeartbeats 1000000 in
private theorem abelianEtaleInverseImage_sheafFiber_comp_eq_id_local
    {X : Scheme.{u}} [HasColimitsOfSize.{u, u} AddCommGrpCat.{u}]
    {p q : X.smallEtaleTopology.Point} (f : p.fiber ⟶ q.fiber)
    (g : q.fiber ⟶ p.fiber) (h : f ≫ g = 𝟙 p.fiber)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (Hom.sheafFiber ⟨f⟩).app G ≫ (Hom.sheafFiber ⟨g⟩).app G = 𝟙 _ := by
  have h' : (⟨g⟩ : p ⟶ q) ≫ (⟨f⟩ : q ⟶ p) = 𝟙 p := by
    apply hom_ext
    exact h
  simpa only [Hom.sheafFiber_comp, NatTrans.comp_app,
    Hom.sheafFiber_id, NatTrans.id_app] using
    congrArg (fun k : p ⟶ p ↦ (Hom.sheafFiber (A := AddCommGrpCat.{u}) k).app G) h'

set_option backward.isDefEq.respectTransparency false in
/-- An abelian étale sheaf `G` with an identification `j⁻¹ G ≅ F` and with zero
geometric stalks outside the open makes the canonical comparison `j_! F ⟶ G`
an isomorphism. -/
theorem isIso_abelianExtensionByZeroComparison
    (j : U ⟶ X) [IsOpenImmersion j]
    [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (e : (etaleRestrictionSheaf j AddCommGrpCat.{u}).obj G ≅ F)
    (hG : ∀ xbar : GeometricPoint X, xbar.image ∉ j.opensRange →
      IsZero ((GeometricPoint.toSmallEtalePoint xbar).sheafFiber.obj G)) :
    IsIso (abelianExtensionByZeroComparison j F G e) := by
  let c := abelianExtensionByZeroComparison j F G e
  have hc : IsIso ((etaleRestrictionSheaf j AddCommGrpCat.{u}).map c) := by
    haveI : IsIso ((abelianExtensionByZero_adjunction j).unit.app F ≫
        (etaleRestrictionSheaf j AddCommGrpCat.{u}).map c) := by
      rw [abelianExtensionByZeroComparison_adjunction_unit]
      infer_instance
    exact IsIso.of_isIso_comp_left ((abelianExtensionByZero_adjunction j).unit.app F) _
  apply Etale.sheafAbelian_isIso_of_geometricStalk
  intro xbar
  by_cases hx : xbar.image ∈ j.opensRange
  · letI := xbar.field
    letI := xbar.isAlgClosed
    have hrange : Set.range xbar.hom ⊆ Set.range j := by
      rintro _ ⟨x, rfl⟩
      have hx' : xbar.hom default ∈ (j.opensRange : Set X) := hx
      rw [Scheme.Hom.coe_opensRange] at hx'
      simpa only [Subsingleton.elim x default] using hx'
    let l := IsOpenImmersion.lift j xbar.hom hrange
    let ubar : GeometricPoint U := GeometricPoint.of xbar.K l
    have heq : @GeometricPoint.of X ubar.K ubar.field ubar.isAlgClosed (ubar.hom ≫ j) = xbar := by
      change GeometricPoint.of xbar.K (l ≫ j) = xbar
      rw [IsOpenImmersion.lift_fac]
      rfl
    let i := etaleRestrictionSheaf_geometricStalkIso j ubar
    haveI : IsIso ((etaleRestrictionSheaf j AddCommGrpCat.{u} ⋙
        ubar.toSmallEtalePoint.sheafFiber).map c) := by
      dsimp only [Functor.comp_map]
      infer_instance
    haveI : IsIso (i.hom.app ((abelianExtensionByZero j).obj F) ≫
        (GeometricPoint.toSmallEtalePoint
          (@GeometricPoint.of X ubar.K ubar.field ubar.isAlgClosed (ubar.hom ≫ j))).sheafFiber.map c) := by
      rw [← i.hom.naturality]
      infer_instance
    have hi := IsIso.of_isIso_comp_left (i.hom.app ((abelianExtensionByZero j).obj F))
      ((GeometricPoint.toSmallEtalePoint
        (@GeometricPoint.of X ubar.K ubar.field ubar.isAlgClosed (ubar.hom ≫ j))).sheafFiber.map c)
    rw [← heq]
    exact hi
  · exact (abelianExtensionByZero_stalk_isZero_of_not_mem_opensRange j F xbar hx).isIso
      (hG xbar hx) _

/-- Uniqueness of extension by zero: an abelian étale sheaf restricting to `F`
along an open immersion and having zero geometric stalks outside the open is
identified with `j_! F` by the inverse of the canonical comparison. -/
noncomputable def abelianExtensionByZeroIsoOfRestriction
    (j : U ⟶ X) [IsOpenImmersion j]
    [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (e : (etaleRestrictionSheaf j AddCommGrpCat.{u}).obj G ≅ F)
    (hG : ∀ xbar : GeometricPoint X, xbar.image ∉ j.opensRange →
      IsZero ((GeometricPoint.toSmallEtalePoint xbar).sheafFiber.obj G)) :
    G ≅ (abelianExtensionByZero j).obj F :=
  haveI := isIso_abelianExtensionByZeroComparison j F G e hG
  (asIso (abelianExtensionByZeroComparison j F G e)).symm

/-- The inverse of the uniqueness isomorphism is the canonical comparison. -/
@[simp]
theorem abelianExtensionByZeroIsoOfRestriction_inv
    (j : U ⟶ X) [IsOpenImmersion j]
    [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (e : (etaleRestrictionSheaf j AddCommGrpCat.{u}).obj G ≅ F)
    (hG : ∀ xbar : GeometricPoint X, xbar.image ∉ j.opensRange →
      IsZero ((GeometricPoint.toSmallEtalePoint xbar).sheafFiber.obj G)) :
    (abelianExtensionByZeroIsoOfRestriction j F G e hG).inv =
      abelianExtensionByZeroComparison j F G e :=
  rfl

end AlgebraicGeometry.Scheme
