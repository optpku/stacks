module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SmallEtaleComparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison

/-!
# Restriction of étale modules to a representing algebraic space

Restriction through a representing equivalence is module pushforward from the
associated étale ringed site to the small étale ringed site of the space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor Opposite
open FiberedCategoryOver.Groupoids
open RingedSite.Hom
open CategoryTheory.Limits
open CategoryTheory.Sheaf.InternalModule
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- Restriction of an étale sheaf of `𝒪_X`-modules to the small étale site of a
representing algebraic space `U`, as `F |_{U_étale} = π_{U,*} F`. -/
def restrictModules {U : AlgebraicSpace S} {X : GroupoidsOver S} (e : U.toGroupoids ≌ X) :
    SheafOfModules.{u} (etaleRingedSite X).structureSheaf ⥤
      SheafOfModules.{u} (AlgebraicSpace.structureSheaf U) :=
  (pi U X e).modulePushforward.{u}

/-- `restrictModules e` is module pushforward along `π_U`. -/
theorem restrictModules_eq {U : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : U.toGroupoids ≌ X) :
    restrictModules e = (pi U X e).modulePushforward.{u} :=
  rfl

/-- Sections of a restricted module sheaf over `W` étale over `U` are the original
sections on `u(W)`, after restriction of scalars along the structure-sheaf map
of `π_U`. -/
theorem restrictModules_obj {U : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : U.toGroupoids ≌ X)
    (F : SheafOfModules.{u} (etaleRingedSite X).structureSheaf)
    (W : AlgebraicSpace.smallEtaleSite U) :
    ((restrictModules e).obj F).val.obj (op W) =
      (ModuleCat.restrictScalars ((pi U X e).structureSheafMap.hom.app (op W)).hom).obj
        (F.val.obj (op ((smallEtaleFunctor U X e).obj W))) :=
  rfl


section ChartComparison

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The usual scheme étale charts of a chart `U → A`, followed by
postcomposition with `U → A`. This is the base functor for restricting an
`A`-module first to `U` and then to the scheme small étale site. -/
def smallEtaleChartFunctor {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) :
    U.left.left.Etale ⥤ AlgebraicSpace.smallEtaleSite A :=
  AlgebraicSpace.schemeEtaleToSmallEtale U.left ⋙
    @AlgebraicSpace.Modules.restrictPostcompose S (AlgebraicSpace.ofOver U.left) A
      U.hom U.prop

/-- The structural arrow from a scheme étale neighborhood of a chart to
that chart, retaining the actual scheme morphism. -/
def smallEtaleChartToBase {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    (smallEtaleChartFunctor U).obj W ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk
    (AlgebraicSpace.schemeEtaleOverHom U.left W) trivial rfl

/-- The chart structural arrow lies over the same morphism as the chosen
Cartesian lift at the corresponding total object. -/
theorem smallEtaleChartToBase_isHomLift {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    A.toGroupoids.p.IsHomLift (etaleOver (toGroupoidsObj U) W).hom
      (toGroupoidsMap (smallEtaleChartToBase U W)) :=
  IsHomLift.map A.toGroupoids.p (toGroupoidsMap (smallEtaleChartToBase U W))

namespace ChartElements

universe uC vC wF

/-- Direct factorization in the opposite category of elements. -/
def factor {C : Type uC} [Category.{vC} C] (F : Cᵒᵖ ⥤ Type wF)
    {a b c : F.Elementsᵒᵖ} (φ : a ⟶ c) (ψ : b ⟶ c)
    (g : a.unop.1.unop ⟶ b.unop.1.unop)
    (h : g ≫ ψ.unop.val.unop = φ.unop.val.unop) : a ⟶ b :=
  (CategoryOfElements.homMk b.unop a.unop g.op (by
    have hs := ψ.unop.property
    have ht := φ.unop.property
    change F.map (ψ.unop.val.unop).op c.unop.2 = b.unop.2 at hs
    change F.map (φ.unop.val.unop).op c.unop.2 = a.unop.2 at ht
    rw [← hs, ← ht]
    simpa only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] using
      congrArg (fun f => F.map f.op c.unop.2) h)).op

theorem factor_base {C : Type uC} [Category.{vC} C] (F : Cᵒᵖ ⥤ Type wF)
    {a b c : F.Elementsᵒᵖ} (φ : a ⟶ c) (ψ : b ⟶ c)
    (g : a.unop.1.unop ⟶ b.unop.1.unop)
    (h : g ≫ ψ.unop.val.unop = φ.unop.val.unop) :
    (factor F φ ψ g h).unop.val.unop = g := rfl

theorem factor_comp {C : Type uC} [Category.{vC} C] (F : Cᵒᵖ ⥤ Type wF)
    {a b c : F.Elementsᵒᵖ} (φ : a ⟶ c) (ψ : b ⟶ c)
    (g : a.unop.1.unop ⟶ b.unop.1.unop)
    (h : g ≫ ψ.unop.val.unop = φ.unop.val.unop) :
    factor F φ ψ g h ≫ ψ = φ := by
  apply Quiver.Hom.unop_inj
  apply CategoryOfElements.ext F
  exact Quiver.Hom.unop_inj h

/-- Both directions are explicitly the prescribed base maps. -/
def iso {C : Type uC} [Category.{vC} C] (F : Cᵒᵖ ⥤ Type wF)
    {a b c : F.Elementsᵒᵖ} (φ : a ⟶ c) (ψ : b ⟶ c)
    (g : a.unop.1.unop ≅ b.unop.1.unop)
    (h : g.hom ≫ ψ.unop.val.unop = φ.unop.val.unop) : a ≅ b where
  hom := factor F φ ψ g.hom h
  inv := factor F ψ φ g.inv (by rw [← h]; simp)
  hom_inv_id := by
    apply Quiver.Hom.unop_inj
    apply CategoryOfElements.ext F
    apply Quiver.Hom.unop_inj
    exact g.hom_inv_id
  inv_hom_id := by
    apply Quiver.Hom.unop_inj
    apply CategoryOfElements.ext F
    apply Quiver.Hom.unop_inj
    exact g.inv_hom_id

/-- The projection is faithful directly by equality of the stored arrows. -/
theorem projection_faithful {C : Type uC} [Category.{vC} C] (F : Cᵒᵖ ⥤ Type wF) :
    ((CategoryOfElements.π F).leftOp).Faithful where
  map_injective := by
    intro a b φ ψ h
    apply Quiver.Hom.unop_inj
    apply CategoryOfElements.ext F
    exact Quiver.Hom.unop_inj h

/-- The actual category-of-elements arrow satisfies the Cartesian property,
with its factor supplied by the explicit formula. -/
theorem isStronglyCartesian {C : Type uC} [Category.{vC} C] (F : Cᵒᵖ ⥤ Type wF)
    {a b : F.Elementsᵒᵖ} (φ : a ⟶ b) :
    ((CategoryOfElements.π F).leftOp).IsStronglyCartesian
      (((CategoryOfElements.π F).leftOp).map φ) φ := by
  let p := (CategoryOfElements.π F).leftOp
  refine { toIsHomLift := IsHomLift.map p φ, universal_property' := ?_ }
  intro a' g φ' hφ'
  have h : g ≫ φ.unop.val.unop = φ'.unop.val.unop :=
    IsHomLift.eq_of_isHomLift p (g ≫ p.map φ) φ'
  refine ⟨factor F φ' φ g h, ⟨?_, factor_comp F φ' φ g h⟩, ?_⟩
  · apply IsHomLift.of_fac' p g _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · intro η hη
    letI := hη.1
    apply (projection_faithful F).map_injective
    exact (IsHomLift.eq_of_isHomLift p g η).symm

/-- A factor is determined by its prescribed underlying arrow. -/
theorem factor_unique {C : Type uC} [Category.{vC} C] (F : Cᵒᵖ ⥤ Type wF)
    {a b c : F.Elementsᵒᵖ} (φ : a ⟶ c) (ψ : b ⟶ c)
    (g : a.unop.1.unop ⟶ b.unop.1.unop)
    (h : g ≫ ψ.unop.val.unop = φ.unop.val.unop)
    (η : a ⟶ b) (hη : η.unop.val.unop = g) :
    η = factor F φ ψ g h := by
  apply Quiver.Hom.unop_inj
  apply CategoryOfElements.ext F
  exact Quiver.Hom.unop_inj hη

/-- The forward arrow of the explicit comparison has the prescribed base map. -/
theorem iso_hom_base {C : Type uC} [Category.{vC} C] (F : Cᵒᵖ ⥤ Type wF)
    {a b c : F.Elementsᵒᵖ} (φ : a ⟶ c) (ψ : b ⟶ c)
    (g : a.unop.1.unop ≅ b.unop.1.unop)
    (h : g.hom ≫ ψ.unop.val.unop = φ.unop.val.unop) :
    (iso F φ ψ g h).hom.unop.val.unop = g.hom := rfl

/-- The inverse arrow of the explicit comparison has the prescribed inverse base map. -/
theorem iso_inv_base {C : Type uC} [Category.{vC} C] (F : Cᵒᵖ ⥤ Type wF)
    {a b c : F.Elementsᵒᵖ} (φ : a ⟶ c) (ψ : b ⟶ c)
    (g : a.unop.1.unop ≅ b.unop.1.unop)
    (h : g.hom ≫ ψ.unop.val.unop = φ.unop.val.unop) :
    (iso F φ ψ g h).inv.unop.val.unop = g.inv := rfl

end ChartElements

/-- The actual structural arrow of a chart neighborhood is Cartesian. -/
theorem smallEtaleChartToBase_isStronglyCartesian {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    A.toGroupoids.p.IsStronglyCartesian (etaleOver (toGroupoidsObj U) W).hom
      (toGroupoidsMap (smallEtaleChartToBase U W)) :=
  ChartElements.isStronglyCartesian A.functorOfPoints
    (toGroupoidsMap (smallEtaleChartToBase U W))

set_option maxHeartbeats 1600000 in
/-- Comparison with the selected Cartesian lift. Both arrows are explicit
category-of-elements morphisms over the domain identification. Their element
equations follow from the two actual structural arrows; no Cartesian
existence certificate is used to select either direction. -/
def smallEtaleChartLiftIso {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    (smallEtaleToGroupoids A).obj ((smallEtaleChartFunctor U).obj W) ≅
      (smallEtaleEval (toGroupoidsObj U)).obj W := by
  let p := A.toGroupoids.p
  let c := smallEtaleEval_toBase (toGroupoidsObj U) W
  let h := IsHomLift.domain_eq p (etaleOver (toGroupoidsObj U) W).hom c
  exact ChartElements.iso A.functorOfPoints
    (toGroupoidsMap (smallEtaleChartToBase U W)) c (eqToIso h.symm) (by
      change eqToHom h.symm ≫ p.map c = p.map (toGroupoidsMap (smallEtaleChartToBase U W))
      rw [IsHomLift.fac' p (etaleOver (toGroupoidsObj U) W).hom c]
      simp only [eqToHom_refl, Category.comp_id, eqToHom_trans_assoc]
      rfl)

/-- The forward chart comparison is the explicit domain identification on base arrows. -/
theorem smallEtaleChartLiftIso_hom_base {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    A.toGroupoids.p.map (smallEtaleChartLiftIso U W).hom =
      eqToHom (IsHomLift.domain_eq A.toGroupoids.p
        (etaleOver (toGroupoidsObj U) W).hom
        (smallEtaleEval_toBase (toGroupoidsObj U) W)).symm := rfl

/-- The reverse chart comparison is the inverse domain identification on base arrows. -/
theorem smallEtaleChartLiftIso_inv_base {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    A.toGroupoids.p.map (smallEtaleChartLiftIso U W).inv =
      eqToHom (IsHomLift.domain_eq A.toGroupoids.p
        (etaleOver (toGroupoidsObj U) W).hom
        (smallEtaleEval_toBase (toGroupoidsObj U) W)) := rfl

set_option maxHeartbeats 1600000 in
/-- The forward chart comparison is the specified factorization through
the selected Cartesian lift. -/
@[reassoc]
theorem smallEtaleChartLiftIso_hom_comp {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    (smallEtaleChartLiftIso U W).hom ≫
        smallEtaleEval_toBase (toGroupoidsObj U) W =
      toGroupoidsMap (smallEtaleChartToBase U W) := by
  dsimp only [smallEtaleChartLiftIso, ChartElements.iso]
  exact ChartElements.factor_comp _ _ _ _ _

/-- The reverse chart comparison is the specified factorization through
the actual chart structural arrow. -/
@[reassoc]
theorem smallEtaleChartLiftIso_inv_comp {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    (smallEtaleChartLiftIso U W).inv ≫
        toGroupoidsMap (smallEtaleChartToBase U W) =
      smallEtaleEval_toBase (toGroupoidsObj U) W := by
  rw [← smallEtaleChartLiftIso_hom_comp U W]
  simp

/-- The forward chart comparison lies over the identity of the scheme neighborhood. -/
theorem smallEtaleChartLiftIso_hom_isHomLift {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    A.toGroupoids.p.IsHomLift (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W))
      (smallEtaleChartLiftIso U W).hom := by
  let p := A.toGroupoids.p
  let c := smallEtaleEval_toBase (toGroupoidsObj U) W
  let h := IsHomLift.domain_eq p (etaleOver (toGroupoidsObj U) W).hom c
  apply IsHomLift.of_fac' p _ _ rfl h
  change eqToHom h.symm = 𝟙 _ ≫ 𝟙 _ ≫ eqToHom h.symm
  simp

/-- The inverse chart comparison also lies over the identity of the scheme neighborhood. -/
theorem smallEtaleChartLiftIso_inv_isHomLift {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    A.toGroupoids.p.IsHomLift (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W))
      (smallEtaleChartLiftIso U W).inv := by
  let p := A.toGroupoids.p
  let c := smallEtaleEval_toBase (toGroupoidsObj U) W
  let h := IsHomLift.domain_eq p (etaleOver (toGroupoidsObj U) W).hom c
  apply IsHomLift.of_fac' p _ _ h rfl
  change eqToHom h = eqToHom h ≫ 𝟙 _ ≫ 𝟙 _
  simp

/-- Uniqueness of the forward chart factorization over the identity, proved
by the stored category-of-elements arrow rather than lift uniqueness certificates. -/
theorem smallEtaleChartLiftIso_hom_unique {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale)
    (η : (smallEtaleToGroupoids A).obj ((smallEtaleChartFunctor U).obj W) ⟶
      (smallEtaleEval (toGroupoidsObj U)).obj W)
    [A.toGroupoids.p.IsHomLift (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W)) η] :
    η = (smallEtaleChartLiftIso U W).hom := by
  apply (ChartElements.projection_faithful A.functorOfPoints).map_injective
  change A.toGroupoids.p.map η = A.toGroupoids.p.map _
  rw [IsHomLift.fac' A.toGroupoids.p (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W)) η,
    smallEtaleChartLiftIso_hom_base]
  simp only [eqToHom_refl, Category.id_comp]

/-- Uniqueness of the reverse chart factorization over the identity. -/
theorem smallEtaleChartLiftIso_inv_unique {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale)
    (η : (smallEtaleEval (toGroupoidsObj U)).obj W ⟶
      (smallEtaleToGroupoids A).obj ((smallEtaleChartFunctor U).obj W))
    [A.toGroupoids.p.IsHomLift (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W)) η] :
    η = (smallEtaleChartLiftIso U W).inv := by
  apply (ChartElements.projection_faithful A.functorOfPoints).map_injective
  change A.toGroupoids.p.map η = A.toGroupoids.p.map _
  rw [IsHomLift.fac' A.toGroupoids.p (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W)) η,
    smallEtaleChartLiftIso_inv_base]
  simp only [eqToHom_refl, Category.comp_id]

set_option maxHeartbeats 1600000 in
/-- The canonical Cartesian comparison commutes with morphisms of scheme
étale neighborhoods of the fixed chart. -/
@[reassoc]
theorem smallEtaleChartLiftIso_naturality {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) {W Z : U.left.left.Etale} (f : W ⟶ Z) :
    (smallEtaleToGroupoids A).map ((smallEtaleChartFunctor U).map f) ≫
        (smallEtaleChartLiftIso U Z).hom =
      (smallEtaleChartLiftIso U W).hom ≫ (smallEtaleEval (toGroupoidsObj U)).map f := by
  let p := A.toGroupoids.p
  letI := smallEtaleChartLiftIso_hom_isHomLift U W
  letI := smallEtaleChartLiftIso_hom_isHomLift U Z
  letI : p.IsHomLift
      (((Over.iteratedSliceBackward U.left).map ((Scheme.Etale.forget U.left.left).map f)).left)
      ((smallEtaleEval (toGroupoidsObj U)).map f) :=
    Cleavage.SliceSection.map_isHomLift (Cleavage.ofIsFibered p)
      (⟨toGroupoidsObj U, rfl⟩ : p.Fiber U.left)
      ((Over.iteratedSliceBackward U.left).map ((Scheme.Etale.forget U.left.left).map f))
  have hp : p.Faithful :=
    { map_injective := by
        intro a b f g h
        apply Quiver.Hom.unop_inj
        apply CategoryOfElements.ext A.functorOfPoints
        change f.unop.val.unop = g.unop.val.unop at h
        exact Quiver.Hom.unop_inj h }
  apply hp.map_injective
  rw [p.map_comp, p.map_comp]
  rw [IsHomLift.fac' p (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W))
      (smallEtaleChartLiftIso U W).hom,
    IsHomLift.fac' p (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left Z))
      (smallEtaleChartLiftIso U Z).hom]
  rw [IsHomLift.fac' p
    (((Over.iteratedSliceBackward U.left).map ((Scheme.Etale.forget U.left.left).map f)).left)
    ((smallEtaleEval (toGroupoidsObj U)).map f)]
  simp only [eqToHom_refl, Category.id_comp, eqToHom_trans_assoc]
  rfl

/-- The actual chart functor and the selected Cartesian evaluation are
canonically isomorphic as functors, rather than just objectwise. -/
def smallEtaleChartEvaluationIso {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) :
    smallEtaleChartFunctor U ⋙ smallEtaleToGroupoids A ≅
      smallEtaleEval (toGroupoidsObj U) :=
  NatIso.ofComponents (smallEtaleChartLiftIso U)
    (smallEtaleChartLiftIso_naturality U)

/-- The chart pullback square commutes on its actual morphisms in `Over S`. -/
theorem smallEtaleChartPullbackOver_comp {A : AlgebraicSpace S}
    {U V : AlgebraicSpace.smallEtaleSite A} (a : U ⟶ V) (W : V.left.left.Etale) :
    AlgebraicSpace.schemeEtaleOverHom U.left
          ((Scheme.smallEtalePullback a.left.left).obj W) ≫ a.left =
      comparisonPushOverHom (toGroupoidsMap a) W ≫
        AlgebraicSpace.schemeEtaleOverHom V.left W := by
  apply Over.OverMorphism.ext
  exact pullback.condition.symm

/-- The actual chart arrow in the pullback square attached to a morphism
of charts. Its underlying scheme map is the fibre-product projection. -/
def smallEtaleChartPullbackHom {A : AlgebraicSpace S}
    {U V : AlgebraicSpace.smallEtaleSite A} (a : U ⟶ V) (W : V.left.left.Etale) :
    (smallEtaleChartFunctor U).obj
        ((Scheme.smallEtalePullback a.left.left).obj W) ⟶
      (smallEtaleChartFunctor V).obj W :=
  MorphismProperty.CostructuredArrow.homMk
    (comparisonPushOverHom (toGroupoidsMap a) W) trivial (by
      change (AlgebraicSpace.ofOverFunctor S).map _ ≫
          ((AlgebraicSpace.ofOverFunctor S).map _ ≫ V.hom) =
        (AlgebraicSpace.ofOverFunctor S).map _ ≫ U.hom
      rw [← Category.assoc, ← (AlgebraicSpace.ofOverFunctor S).map_comp,
        ← smallEtaleChartPullbackOver_comp a W,
        (AlgebraicSpace.ofOverFunctor S).map_comp, Category.assoc,
        AlgebraicSpace.smallEtaleSite.w a])

/-- The chart pullback arrow gives the specified commutative square of charts. -/
@[reassoc]
theorem smallEtaleChartPullbackHom_comp {A : AlgebraicSpace S}
    {U V : AlgebraicSpace.smallEtaleSite A} (a : U ⟶ V) (W : V.left.left.Etale) :
    smallEtaleChartPullbackHom a W ≫ smallEtaleChartToBase V W =
      smallEtaleChartToBase U ((Scheme.smallEtalePullback a.left.left).obj W) ≫ a := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  exact (smallEtaleChartPullbackOver_comp a W).symm

set_option maxHeartbeats 1600000 in
/-- The chart identifications commute with the specified Cartesian fill-in
for a morphism of charts. This identifies the arrow, not just its endpoints. -/
@[reassoc]
theorem smallEtaleChartLiftIso_chart_naturality {A : AlgebraicSpace S}
    {U V : AlgebraicSpace.smallEtaleSite A} (a : U ⟶ V) (W : V.left.left.Etale) :
    toGroupoidsMap (smallEtaleChartPullbackHom a W) ≫
        (smallEtaleChartLiftIso V W).hom =
      (smallEtaleChartLiftIso U ((Scheme.smallEtalePullback a.left.left).obj W)).hom ≫
        comparisonPushHom (toGroupoidsMap a) W := by
  let p := A.toGroupoids.p
  let T := (Scheme.smallEtalePullback a.left.left).obj W
  letI := smallEtaleChartLiftIso_hom_isHomLift U T
  letI := smallEtaleChartLiftIso_hom_isHomLift V W
  letI : p.IsHomLift (comparisonPushOverHom (toGroupoidsMap a) W)
      (comparisonPushHom (toGroupoidsMap a) W) := by
    unfold comparisonPushHom
    infer_instance
  have hp : p.Faithful :=
    { map_injective := by
        intro x y f g h
        apply Quiver.Hom.unop_inj
        apply CategoryOfElements.ext A.functorOfPoints
        change f.unop.val.unop = g.unop.val.unop at h
        exact Quiver.Hom.unop_inj h }
  apply hp.map_injective
  rw [p.map_comp, p.map_comp,
    IsHomLift.fac' p (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left T))
      (smallEtaleChartLiftIso U T).hom,
    IsHomLift.fac' p (𝟙 (AlgebraicSpace.schemeEtaleOverObj V.left W))
      (smallEtaleChartLiftIso V W).hom,
    IsHomLift.fac' p (comparisonPushOverHom (toGroupoidsMap a) W)
      (comparisonPushHom (toGroupoidsMap a) W)]
  simp only [eqToHom_refl, Category.id_comp, eqToHom_trans_assoc]
  rfl

/-- Restriction to a scheme chart after space restriction, with the actual
postcomposition carrier and its coefficient maps. -/
def restrictModulesToChart {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A) :
    etaleModules X ⥤
      RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left.left) :=
  restrictModules e ⋙
    @AlgebraicSpace.Modules.restrictFunctor S (AlgebraicSpace.ofOver U.left) A U.hom U.prop ⋙
    (AlgebraicSpace.schemeEtaleRingedHom U.left).modulePushforward.{u}


/-- On underlying abelian-group presheaves, double restriction is actual
precomposition with the chart functor. In particular this exposes its
section and restriction-map formulas without unfolding scalar transports. -/
def restrictModulesToChartSectionsIso {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    (F : etaleModules X) :
    ((restrictModulesToChart e U).obj F).val.presheaf ≅
      (smallEtaleChartFunctor U ⋙ smallEtaleFunctor A X e).op ⋙ F.val.presheaf :=
  Iso.refl _

end ChartComparison

end AlgebraicGeometry.GroupoidsOver
