module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Presheaf

/-!
# Graph comparison from étale extension by zero to finite-support lower shriek

The canonical presheaf map `j_{p!} ⟶ f_{p!}` along an étale morphism, induced
by sending a section on `W : U.Etale` to the finite-support term of its graph
in `U ×_X W`, then left Kan extending and sheafifying.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open FiniteSupport

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- The graph of `W.hom : W.left ⟶ U` as a morphism into the base change
`U ×_X W`. -/
def graphHom (W : U.Etale) :
    W.left ⟶ baseChangeScheme j ((etaleRestriction j).obj W) :=
  pullback.lift (𝟙 W.left) W.hom

/-- The first projection of the graph is the identity on `W`. -/
theorem graphHom_fst (W : U.Etale) :
    graphHom j W ≫ pullback.fst ((etaleRestriction j).obj W).hom j = 𝟙 W.left :=
  pullback.lift_fst _ _ _

/-- The second projection of the graph recovers `W.hom`. -/
theorem graphHom_snd (W : U.Etale) :
    graphHom j W ≫ pullback.snd ((etaleRestriction j).obj W).hom j = W.hom :=
  pullback.lift_snd _ _ _

/-- The graph of an étale `U`-scheme into `U ×_X W` is an open immersion. -/
instance graphHom_isOpenImmersion (W : U.Etale) :
    IsOpenImmersion (graphHom j W) :=
  sorry

/-- The composite of the graph with the projection to `W` is finite. -/
instance graphHom_toBase_isFinite (W : U.Etale) :
    IsFinite
      (graphHom j W ≫ baseChangeToBase j ((etaleRestriction j).obj W)) :=
  sorry

/-- The open-range inclusion of the graph, composed with the structure map to
`U`, is étale. -/
instance graphRange_hom_etale (W : U.Etale) :
    Etale
      ((graphHom j W).opensRange.ι ≫
        baseChangeToSource j ((etaleRestriction j).obj W)) :=
  sorry

/-- The open image of the graph, as an object of `U.Etale`. -/
def graphRangeObject (W : U.Etale) : U.Etale :=
  Scheme.Etale.mk
    ((graphHom j W).opensRange.ι ≫
      baseChangeToSource j ((etaleRestriction j).obj W))

/-- The canonical range isomorphism of the graph respects structure maps to
`U`. -/
theorem graphRangeIso_over (W : U.Etale) :
    (graphHom j W).isoOpensRange.hom ≫ (graphRangeObject j W).hom = W.hom :=
  sorry

/-- The source of the graph is canonically its open range, over `U`. -/
def graphRangeIso (W : U.Etale) : W ≅ graphRangeObject j W :=
  MorphismProperty.Over.isoMk (graphHom j W).isoOpensRange (graphRangeIso_over j W)

variable [LocallyQuasiFinite j]

/-- The finite-support pair `(Z_φ, s_φ)` associated to a section on `W`: the
open graph of `W.hom` in `U ×_X W`, with the section transported along the
range isomorphism. -/
def graphTerm (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (W : U.Etale)
    (s : F.obj.obj (op W)) :
    FiniteSupportTerm j F ((etaleRestriction j).obj W) := by
  refine FiniteSupportTerm.of j F ((etaleRestriction j).obj W) W.left (graphHom j W)
    (graphHom j W).opensRange ?_ ?_
    ((F.obj.map (graphRangeIso j W).inv.op).hom s) ?_
  all_goals sorry

/-- An admissible graph pair records the graph immersion, its open range, and
the transported section. -/
theorem graphTerm_spec (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (W : U.Etale) (s : F.obj.obj (op W)) :
    (graphTerm j F W s).ι = graphHom j W ∧
      (graphTerm j F W s).ambient = (graphHom j W).opensRange ∧
      (graphTerm j F W s).sec = (F.obj.map (graphRangeIso j W).inv.op).hom s :=
  ⟨rfl, rfl, rfl⟩

/-- The objectwise graph coprojection `F(W) ⟶ f_{p!} F(j(W))`. -/
def extensionByZeroUnitApp (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (W : U.Etale) :
    F.obj.obj (op W) ⟶
      ((lowerShriekPresheaf j).obj F).obj (op ((etaleRestriction j).obj W)) := by
  refine AddCommGrpCat.ofHom
    { toFun := fun s ↦
        ofTerm j F ((etaleRestriction j).obj W) (graphTerm j F W s)
      map_zero' := ?_
      map_add' := ?_ }
  all_goals sorry

/-- The objectwise graph coprojection sends a section to the colimit class of
its graph pair. -/
theorem extensionByZeroUnitApp_apply
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (W : U.Etale)
    (s : F.obj.obj (op W)) :
    (extensionByZeroUnitApp j F W).hom s =
      ofTerm j F ((etaleRestriction j).obj W) (graphTerm j F W s) :=
  rfl

/-- The lan-adjunction unit sending a section on `W` to the graph pair in
`f_{p!} F(j(W))`. -/
def extensionByZeroUnit (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    F.obj ⟶ (etaleRestriction j).op ⋙ (lowerShriekPresheaf j).obj F where
  app W := extensionByZeroUnitApp j F W.unop
  naturality := sorry

/-- The lan unit at `W` is the graph coprojection. -/
theorem extensionByZeroUnit_app (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (W : U.Etale) :
    (extensionByZeroUnit j F).app (op W) = extensionByZeroUnitApp j F W :=
  rfl

/-- Evaluating the lan unit at a section recovers the colimit class of the
graph pair. -/
theorem extensionByZeroUnit_app_apply
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (W : U.Etale)
    (s : F.obj.obj (op W)) :
    ((extensionByZeroUnit j F).app (op W)).hom s =
      ofTerm j F ((etaleRestriction j).obj W) (graphTerm j F W s) :=
  rfl

variable
    [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]

/-- The canonical comparison of abelian presheaves `j_{p!} ⟶ f_{p!}`, obtained
by left Kan extending the graph unit along `(etaleRestriction j).op`. -/
def extensionByZeroToLowerShriekPresheaf :
    sheafToPresheaf U.smallEtaleTopology AddCommGrpCat.{u} ⋙
        (etaleRestriction j).op.lan ⟶
      lowerShriekPresheaf j where
  app F :=
    (((etaleRestriction j).op.lanAdjunction AddCommGrpCat.{u}).homEquiv
        F.obj ((lowerShriekPresheaf j).obj F)).symm
      (extensionByZeroUnit j F)
  naturality := sorry

/-- The presheaf comparison at `F` is the lan-adjunction transpose of the graph
unit. -/
theorem extensionByZeroToLowerShriekPresheaf_app
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    (extensionByZeroToLowerShriekPresheaf j).app F =
      (((etaleRestriction j).op.lanAdjunction AddCommGrpCat.{u}).homEquiv
          F.obj ((lowerShriekPresheaf j).obj F)).symm
        (extensionByZeroUnit j F) :=
  rfl

variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]

/-- The sheafified comparison `j_! ⟶ (f_{p!})^#`, obtained by transporting the
presheaf graph map across `sheafPullbackIso` and sheafification. -/
def extensionByZeroToLowerShriek :
    abelianExtensionByZero j ⟶
      lowerShriekPresheaf j ⋙
        presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (sheafPullbackConstruction.sheafPullbackIso (etaleRestriction j)
        AddCommGrpCat.{u} U.smallEtaleTopology X.smallEtaleTopology).hom ≫
    whiskerRight (extensionByZeroToLowerShriekPresheaf j)
      (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- The sheafified comparison is `sheafPullbackIso.hom` followed by the
sheafified graph map. -/
theorem extensionByZeroToLowerShriek_hom :
    extensionByZeroToLowerShriek j =
      (sheafPullbackConstruction.sheafPullbackIso (etaleRestriction j)
            AddCommGrpCat.{u} U.smallEtaleTopology X.smallEtaleTopology).hom ≫
        whiskerRight (extensionByZeroToLowerShriekPresheaf j)
          (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A pointed étale neighbourhood of a geometric lift is a pointed
neighbourhood of the base point after composition with `j`. -/
def extensionByZeroGraphStalkLift (xbar : GeometricPoint X)
    (x : GeometricPoint.Fiber j xbar) (W : U.Etale)
    (w : x.point.toSmallEtalePoint.fiber.obj W) :
    xbar.toSmallEtalePoint.fiber.obj ((etaleRestriction j).obj W) :=
  Over.homMk w.left (by
    change w.left ≫ (W.hom ≫ j) = xbar.hom
    have hw : w.left ≫ W.hom = x.point.hom := Over.w w
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun h ↦ h ≫ j) hw).trans (GeometricPoint.Fiber.point_comp x)))

set_option backward.isDefEq.respectTransparency false in
/-- The coprojection to the extension-by-zero stalk, constructed from the
adjunction unit on pointed étale neighbourhoods. This uses only restriction,
rather than an auxiliary choice of inverse image. -/
def extensionByZeroGraphStalkι
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (xbar : GeometricPoint X) (x : GeometricPoint.Fiber j xbar) :
    x.point.toSmallEtalePoint.sheafFiber.obj F ⟶
      xbar.toSmallEtalePoint.sheafFiber.obj ((abelianExtensionByZero j).obj F) :=
  x.point.toSmallEtalePoint.presheafFiberDesc
    (fun W w ↦ ((abelianExtensionByZero_adjunction j).unit.app F).hom.app (op W) ≫
      xbar.toSmallEtalePoint.toPresheafFiber ((etaleRestriction j).obj W)
        (extensionByZeroGraphStalkLift j xbar x W w)
        ((abelianExtensionByZero j).obj F).obj)
    (by
      intro W W' g w
      let η : F.obj ⟶ (etaleRestriction j).op ⋙ ((abelianExtensionByZero j).obj F).obj :=
        ((abelianExtensionByZero_adjunction j).unit.app F).hom
      change F.obj.map g.op ≫ (η.app (op W) ≫ _) = η.app (op W') ≫ _
      rw [← Category.assoc, η.naturality g.op, Category.assoc]
      congr 1
      exact xbar.toSmallEtalePoint.toPresheafFiber_w ((etaleRestriction j).map g)
        (extensionByZeroGraphStalkLift j xbar x W w) _)

/-- The canonical coproduct-to-stalk map for extension by zero, with each
coprojection induced by the adjunction unit. -/
def extensionByZeroGraphStalkComparison
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (xbar : GeometricPoint X) :
    (abelianStalkCoproduct j xbar).obj F ⟶
      xbar.toSmallEtalePoint.sheafFiber.obj ((abelianExtensionByZero j).obj F) :=
  Sigma.desc fun x ↦ extensionByZeroGraphStalkι j F xbar x

omit [LocallyQuasiFinite j] in
@[reassoc (attr := simp)]
theorem extensionByZeroGraphStalkComparison_ι
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (xbar : GeometricPoint X) (x : GeometricPoint.Fiber j xbar) :
    Sigma.ι (fun x : GeometricPoint.Fiber j xbar ↦
        (x.point.toSmallEtalePoint).sheafFiber.obj F) x ≫
      extensionByZeroGraphStalkComparison j F xbar =
        extensionByZeroGraphStalkι j F xbar x :=
  Sigma.ι_desc _ _

/-- The usual extension-by-zero stalk computation: the unit-induced
coprojections identify the stalk with the direct sum over geometric lifts.
This is the top horizontal identification in the diagram in 0F6Q. -/
theorem extensionByZeroGraphStalkComparison_isIso
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (xbar : GeometricPoint X) :
    IsIso (extensionByZeroGraphStalkComparison j F xbar) :=
  sorry

/-- The stalk diagram of 0F6Q commutes. The graph of a section sends its germ
at a geometric lift to that same summand of the finite-support stalk.
Sheafification is removed using the canonical stalk comparison. -/
theorem extensionByZeroToLowerShriek_stalk_comm
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (xbar : GeometricPoint X) :
    extensionByZeroGraphStalkComparison j F xbar ≫
        xbar.toSmallEtalePoint.sheafFiber.map ((extensionByZeroToLowerShriek j).app F) ≫
        (xbar.toSmallEtalePoint.presheafToSheafCompSheafFiberIso
          AddCommGrpCat.{u}).hom.app ((lowerShriekPresheaf j).obj F) ≫
        (lowerShriekPresheafStalkIso j xbar).hom.app F = 𝟙 _ :=
  sorry

/-- The graph comparison is invertible on every geometric stalk. -/
theorem extensionByZeroToLowerShriek_stalk_isIso
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (xbar : GeometricPoint X) :
    IsIso (xbar.toSmallEtalePoint.sheafFiber.map
      ((extensionByZeroToLowerShriek j).app F)) := by
  letI := extensionByZeroGraphStalkComparison_isIso j F xbar
  haveI : IsIso (extensionByZeroGraphStalkComparison j F xbar ≫
      xbar.toSmallEtalePoint.sheafFiber.map ((extensionByZeroToLowerShriek j).app F) ≫
      (xbar.toSmallEtalePoint.presheafToSheafCompSheafFiberIso
        AddCommGrpCat.{u}).hom.app ((lowerShriekPresheaf j).obj F) ≫
      (lowerShriekPresheafStalkIso j xbar).hom.app F) := by
    rw [extensionByZeroToLowerShriek_stalk_comm]
    infer_instance
  haveI := IsIso.of_isIso_comp_left (extensionByZeroGraphStalkComparison j F xbar)
    (xbar.toSmallEtalePoint.sheafFiber.map ((extensionByZeroToLowerShriek j).app F) ≫
      (xbar.toSmallEtalePoint.presheafToSheafCompSheafFiberIso
        AddCommGrpCat.{u}).hom.app ((lowerShriekPresheaf j).obj F) ≫
      (lowerShriekPresheafStalkIso j xbar).hom.app F)
  let e := (xbar.toSmallEtalePoint.presheafToSheafCompSheafFiberIso
      AddCommGrpCat.{u}).app ((lowerShriekPresheaf j).obj F) ≪≫
    (lowerShriekPresheafStalkIso j xbar).app F
  haveI : IsIso e.hom := e.isIso_hom
  haveI : IsIso (xbar.toSmallEtalePoint.sheafFiber.map
      ((extensionByZeroToLowerShriek j).app F) ≫ e.hom) := by
    change IsIso (xbar.toSmallEtalePoint.sheafFiber.map
      ((extensionByZeroToLowerShriek j).app F) ≫
      (xbar.toSmallEtalePoint.presheafToSheafCompSheafFiberIso
        AddCommGrpCat.{u}).hom.app ((lowerShriekPresheaf j).obj F) ≫
      (lowerShriekPresheafStalkIso j xbar).hom.app F)
    infer_instance
  exact IsIso.of_isIso_comp_right _ e.hom

/-- The sheafified graph comparison `j_! ⟶ (f_{p!})^#` is an isomorphism,
by the geometric-stalk criterion and the stalk diagram of 0F6Q. -/
instance extensionByZeroToLowerShriek_isIso :
    IsIso (extensionByZeroToLowerShriek j) := by
  let s (x : X) : Spec (.of (AlgebraicClosure (X.residueField x))) ⟶ X :=
    (SpecToEquivOfField _ X).symm
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩
  have hs : ⋃ x, Set.range (s x) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, by simp [s, SpecToEquivOfField]⟩
  haveI : ∀ F, IsIso ((extensionByZeroToLowerShriek j).app F) := by
    intro F
    rw [((Scheme.isConservative_pointSmallEtale s hs).jointlyReflectIsomorphisms
      AddCommGrpCat.{u}).isIso_iff]
    rintro ⟨_, ⟨x⟩⟩
    exact extensionByZeroToLowerShriek_stalk_isIso j F
      (GeometricPoint.of _ (s x))
  exact NatIso.isIso_of_isIso_app _

/-- Étale extension by zero is naturally isomorphic to the sheafification of
the finite-support lower-shriek presheaf. -/
def extensionByZeroIsoLowerShriek :
    abelianExtensionByZero j ≅
      lowerShriekPresheaf j ⋙
        presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  asIso (extensionByZeroToLowerShriek j)

/-- The forward map of `extensionByZeroIsoLowerShriek` is the sheafified graph
comparison. -/
theorem extensionByZeroIsoLowerShriek_hom :
    (extensionByZeroIsoLowerShriek j).hom = extensionByZeroToLowerShriek j :=
  rfl

end AlgebraicGeometry.Scheme.Etale

end
