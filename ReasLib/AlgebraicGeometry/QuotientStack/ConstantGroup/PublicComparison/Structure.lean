module

public import ReasLib.AlgebraicGeometry.QuotientStack.ConstantGroup.PublicComparison.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Quotient.Comparison

/-!
# Structure interfaces for the public constant-group comparison

The pullback comparisons below use two specified cartesian arrows, rather than
selecting a new pullback object. Their universal properties determine both maps.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Functor

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry.QuotientStack.AbstractGroup
open AlgebraicGeometry.AlgebraicSpace

noncomputable section
universe u

namespace AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison

/-- Comparing a specified cartesian arrow with itself gives the identity.
This applies to both pullback comparison definitions below. -/
theorem pullbackComparison_self {C D : Type*} [Category C] [Category D]
    (p : C ⥤ D) {U V : D} (f : V ⟶ U) {a t : C} (α : a ⟶ t)
    [p.IsCartesian f α] :
    Functor.IsCartesian.domainUniqueUpToIso p f α α = Iso.refl a := by
  apply Iso.ext
  exact Functor.IsCartesian.map_self p f α

/-- Comparison of specified pullbacks commutes with composition of base maps.
With `p` equal to either torsor projection and the `α` arrows the images under
the corresponding cartesian functor, this is the composition rule for the
pullback isomorphisms below. No extra pullback object or isomorphism is chosen. -/
theorem pullbackComparison_comp {C D : Type*} [Category C] [Category D]
    (p : C ⥤ D) {U V W : D} (f : V ⟶ U) (g : W ⟶ V)
    {a₀ a₁ b₀ b₁ t : C} (α₀ : a₀ ⟶ a₁) (α₁ : a₁ ⟶ t)
    (β₀ : b₀ ⟶ b₁) (β₁ : b₁ ⟶ t)
    [p.IsStronglyCartesian g α₀] [p.IsStronglyCartesian f α₁]
    [p.IsStronglyCartesian g β₀] [p.IsStronglyCartesian f β₁] :
    (Functor.IsCartesian.domainUniqueUpToIso p (g ≫ f) (β₀ ≫ β₁) (α₀ ≫ α₁)).hom ≫ β₀ =
      α₀ ≫ (Functor.IsCartesian.domainUniqueUpToIso p f β₁ α₁).hom := by
  apply Functor.IsStronglyCartesian.ext p f β₁ g
  simp only [Functor.IsCartesian.domainUniqueUpToIso_hom, Category.assoc,
    Functor.IsCartesian.fac]

variable {S : Scheme.{u}} {G : Type u} [Group G] {X : AlgebraicSpace S}

/-- The actual structure point of a public object; this retains `b`, not just `U`. -/
abbrev structureProjection (ρ : G →* Aut X) :=
  GroupAction.structureProjection (publicGroup S G)
    (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)

/-- Reverse comparison stores the prescribed structural point. -/
theorem toPublicObj_structure (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (toPublicObj ρ ξ).b = AlgebraicSpace.SchemeRealization.toBase (ofOver ξ.U) := rfl

/-- A public arrow lies over its specified point of the base algebraic space. -/
theorem publicMap_over (ρ : G →* Aut X) {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') : ξ.b = ofOverMap α.f ≫ ξ'.b := α.comm

/-- Compare a specified sheaf pullback with the image of a specified public pullback.
Both input arrows must be cartesian over exactly the supplied base arrow. -/
def sheafPullbackIso (ρ : G →* Aut X) {ξ ξ' : PublicObj ρ}
    {η : BaseChange.Obj ρ} {U V : Over S} (f : V ⟶ U)
    (α : ξ ⟶ ξ') (β : η ⟶ toSheafObj ρ ξ')
    (hα : (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f α)
    (hβ : (BaseChange.forget ρ).IsStronglyCartesian f β) :
    toSheafObj ρ ξ ≅ η := by
  letI hmap : (BaseChange.forget ρ).IsStronglyCartesian f
      (toSheafMap α) := toSheaf_preserves_pullback ρ f α hα
  letI htarget := hβ
  exact Functor.IsCartesian.domainUniqueUpToIso (BaseChange.forget ρ) f β
    (toSheafMap α)

/-- Compare a specified public pullback with the image of a specified sheaf pullback. -/
def publicPullbackIso (ρ : G →* Aut X) {ξ ξ' : BaseChange.Obj ρ}
    {η : PublicObj ρ} {U V : Over S} (f : V ⟶ U)
    (α : ξ ⟶ ξ') (β : η ⟶ toPublicObj ρ ξ')
    (hα : (BaseChange.forget ρ).IsStronglyCartesian f α)
    (hβ : (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f β) :
    toPublicObj ρ ξ ≅ η := by
  letI hmap : (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f
      (toPublicMap α) := toPublic_preserves_pullback ρ f α hα
  letI htarget := hβ
  exact Functor.IsCartesian.domainUniqueUpToIso
    (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)) f β
    (toPublicMap α)

/-- The forward pullback comparison commutes with the specified cartesian arrows. -/
theorem sheafPullbackIso_fac (ρ : G →* Aut X) {ξ ξ' : PublicObj ρ}
    {η : BaseChange.Obj ρ} {U V : Over S} (f : V ⟶ U)
    (α : ξ ⟶ ξ') (β : η ⟶ toSheafObj ρ ξ')
    (hα : (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f α)
    (hβ : (BaseChange.forget ρ).IsStronglyCartesian f β) :
    (sheafPullbackIso ρ f α β hα hβ).hom ≫ β = (toSheafFunctor ρ).map α := by
  letI hmap : (BaseChange.forget ρ).IsStronglyCartesian f
      (toSheafMap α) := toSheaf_preserves_pullback ρ f α hα
  letI htarget := hβ
  exact Functor.IsCartesian.fac (BaseChange.forget ρ) f β (toSheafMap α)

/-- The reverse pullback comparison commutes with the specified cartesian arrows. -/
theorem publicPullbackIso_fac (ρ : G →* Aut X) {ξ ξ' : BaseChange.Obj ρ}
    {η : PublicObj ρ} {U V : Over S} (f : V ⟶ U)
    (α : ξ ⟶ ξ') (β : η ⟶ toPublicObj ρ ξ')
    (hα : (BaseChange.forget ρ).IsStronglyCartesian f α)
    (hβ : (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f β) :
    (publicPullbackIso ρ f α β hα hβ).hom ≫ β = (toPublicFunctor ρ).map α := by
  letI hmap : (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f
      (toPublicMap α) := toPublic_preserves_pullback ρ f α hα
  letI htarget := hβ
  exact Functor.IsCartesian.fac
    (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)) f β
    (toPublicMap α)

section
variable (ρ : G →* Aut X) {ξ ξ' : PublicObj ρ}
    {η : BaseChange.Obj ρ} {U V : Over S} (f : V ⟶ U)
    (α : ξ ⟶ ξ') (β : η ⟶ toSheafObj ρ ξ')
    (hα : (GroupAction.forget (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f α)
    (hβ : (BaseChange.forget ρ).IsStronglyCartesian f β)

/-- The specified comparison is vertical over the source of the base arrow. -/
theorem sheafPullbackIso_isHomLift :
    (BaseChange.forget ρ).IsHomLift (𝟙 V)
      (sheafPullbackIso ρ f α β hα hβ).hom := by
  letI hmap : (BaseChange.forget ρ).IsStronglyCartesian f
      (toSheafMap α) := toSheaf_preserves_pullback ρ f α hα
  letI htarget := hβ
  unfold sheafPullbackIso
  infer_instance

/-- The comparison is uniquely characterized by its verticality and cartesian square. -/
theorem sheafPullbackIso_unique (k : toSheafObj ρ ξ ⟶ η)
    (hk : (BaseChange.forget ρ).IsHomLift (𝟙 V) k)
    (hw : k ≫ β = (toSheafFunctor ρ).map α) :
    k = (sheafPullbackIso ρ f α β hα hβ).hom := by
  letI hmap : (BaseChange.forget ρ).IsStronglyCartesian f
      (toSheafMap α) := toSheaf_preserves_pullback ρ f α hα
  letI htarget := hβ
  letI hvertical := hk
  exact Functor.IsCartesian.map_uniq (BaseChange.forget ρ) f β
    (toSheafMap α) k hw

/-- The actual sheaf-torsor isomorphism underlying the forward comparison. -/
abbrev sheafPullbackCarrierIso := (sheafPullbackIso ρ f α β hα hβ).hom.g

/-- The forward comparison intertwines the represented group actions. -/
theorem sheafPullbackIso_equivariant :
    BaseChange.IsEquivariantIso (P := (toSheafObj ρ ξ).P) (P' := η.P)
      (sheafPullbackIso ρ f α β hα hβ).hom.f
      (sheafPullbackCarrierIso ρ f α β hα hβ) :=
  (sheafPullbackIso ρ f α β hα hβ).hom.equivariant

/-- The forward comparison preserves the specified maps to the target. -/
theorem sheafPullbackIso_triangle :
    (toSheafObj ρ ξ).φ =
      BaseChange.triangleMap (ξ := toSheafObj ρ ξ) (ξ' := η)
        (sheafPullbackIso ρ f α β hα hβ).hom.f
        (sheafPullbackCarrierIso ρ f α β hα hβ) :=
  (sheafPullbackIso ρ f α β hα hβ).hom.comm

/-- Evaluation of total sections commutes with the specified sheaf pullback
comparison, including its torsor and target-map data. -/
theorem sheafPullbackIso_evaluation :
    (toSheafFunctor ρ).map ((toPublicFunctor ρ).map
        (sheafPullbackIso ρ f α β hα hβ).hom) ≫
        (sheafCounitComponent ρ η).hom =
      (sheafCounitComponent ρ (toSheafObj ρ ξ)).hom ≫
        (sheafPullbackIso ρ f α β hα hβ).hom :=
  sheafCounit_naturality ρ (sheafPullbackIso ρ f α β hα hβ).hom

end

section
variable (ρ : G →* Aut X) {ξ ξ' : BaseChange.Obj ρ}
    {η : PublicObj ρ} {U V : Over S} (f : V ⟶ U)
    (α : ξ ⟶ ξ') (β : η ⟶ toPublicObj ρ ξ')
    (hα : (BaseChange.forget ρ).IsStronglyCartesian f α)
    (hβ : (GroupAction.forget (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f β)

/-- The specified comparison is vertical over the source of the base arrow. -/
theorem publicPullbackIso_isHomLift :
    (GroupAction.forget (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsHomLift (𝟙 V)
      (publicPullbackIso ρ f α β hα hβ).hom := by
  letI hmap : (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f
      (toPublicMap α) := toPublic_preserves_pullback ρ f α hα
  letI htarget := hβ
  unfold publicPullbackIso
  infer_instance

/-- The comparison is uniquely characterized by its verticality and cartesian square. -/
theorem publicPullbackIso_unique (k : toPublicObj ρ ξ ⟶ η)
    (hk : (GroupAction.forget (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsHomLift (𝟙 V) k)
    (hw : k ≫ β = (toPublicFunctor ρ).map α) :
    k = (publicPullbackIso ρ f α β hα hβ).hom := by
  letI hmap : (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f
      (toPublicMap α) := toPublic_preserves_pullback ρ f α hα
  letI htarget := hβ
  letI hvertical := hk
  exact Functor.IsCartesian.map_uniq
    (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)) f β
    (toPublicMap α) k hw

/-- The actual isomorphism of torsors underlying the reverse pullback comparison. -/
abbrev publicPullbackCarrierIso := (publicPullbackIso ρ f α β hα hβ).hom.g

/-- The reverse pullback comparison retains the full over-`B` equation. -/
theorem publicPullbackIso_over :
    (toPublicObj ρ ξ).b =
      ofOverMap (publicPullbackIso ρ f α β hα hβ).hom.f ≫ η.b :=
  (publicPullbackIso ρ f α β hα hβ).hom.comm

/-- The specified pullback comparison intertwines the public actions. -/
theorem publicPullbackIso_equivariant :
    GroupAction.IsEquivariant (ξ := toPublicObj ρ ξ) (ξ' := η)
      (publicPullbackIso ρ f α β hα hβ).hom.f
      (publicPullbackIso ρ f α β hα hβ).hom.comm
      (publicPullbackCarrierIso ρ f α β hα hβ) :=
  (publicPullbackIso ρ f α β hα hβ).hom.equivariant

/-- The specified pullback comparison preserves the maps to the pulled-back target. -/
theorem publicPullbackIso_triangle :
    (toPublicObj ρ ξ).φ =
      GroupAction.triangleMap (ξ := toPublicObj ρ ξ) (ξ' := η)
        (publicPullbackIso ρ f α β hα hβ).hom.f
        (publicPullbackIso ρ f α β hα hβ).hom.comm
        (publicPullbackCarrierIso ρ f α β hα hβ) :=
  (publicPullbackIso ρ f α β hα hβ).hom.triangle

/-- The public evaluation unit commutes with the specified reverse pullback
comparison, as a square of public torsor morphisms. -/
theorem publicPullbackIso_evaluation :
    (publicPullbackIso ρ f α β hα hβ).hom ≫ (publicUnitComponent ρ η).hom =
      (publicUnitComponent ρ (toPublicObj ρ ξ)).hom ≫
        (toPublicFunctor ρ).map ((toSheafFunctor ρ).map
          (publicPullbackIso ρ f α β hα hβ).hom) :=
  publicUnit_naturality ρ (publicPullbackIso ρ f α β hα hβ).hom

end

/-! ## Independent regular torsors for constant groups

The carrier is the represented group sheaf itself. The comparison reads public
group points as locally constant functions and represents these by G_S.
-/

/-- The represented constant group on the slice over U. -/
abbrev representedGroup (U : Over S) :=
  (restrictGrp U).obj (GroupScheme.representableGroup .fppf
    (ConstantGroup.baseChange S (GrpCat.of G)))

/-- The independent regular torsor, with left multiplication. -/
def sheafTrivialTorsor (U : Over S) : Sheaf.Torsor (representedGroup (G := G) U) :=
  Sheaf.Torsor.trivial (representedGroup (G := G) U)

/-- The public trivial torsor associated to the original point x. -/
abbrev publicTrivialObj (ρ : G →* Aut X) {U : Over S} (x : ofOver U ⟶ X) :=
  GroupAction.trivialObj (publicGroup S G)
    (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ) x

/-- Act on the restriction of x by the locally constant values of the represented section. -/
def sheafTrivialTargetApp (ρ : G →* Aut X) {U : Over S} (x : ofOver U ⟶ X)
    (V : Over U.left) (s : (representedGroup (G := G) U).obj.obj (op V)) :
    X.functorOfPoints.obj (op ((Over.map U.hom).obj V)) :=
  yonedaEquiv (ConstantGroup.LocallyConstantAction.act ρ ((Over.map U.hom).obj V)
    (ConstantGroup.baseChangeHomEquiv S (GrpCat.of G) ((Over.map U.hom).obj V) s)
    (ofOverMap (overMapHom V) ≫ x))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the sectionwise target formula. -/
theorem sheafTrivialTarget_naturality (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) {V W : (Over U.left)ᵒᵖ} (f : V ⟶ W) :
    (sheafTrivialTorsor (G := G) U).carrier.obj.map f ≫
        TypeCat.ofHom (sheafTrivialTargetApp ρ x W.unop) =
      TypeCat.ofHom (sheafTrivialTargetApp ρ x V.unop) ≫
        ((restrict U).obj (toSmallSheaf X)).obj.map f := by
  ext s
  change sheafTrivialTargetApp ρ x W.unop
      (((Over.map U.hom).map f.unop) ≫ s) =
    X.functorOfPoints.map ((Over.map U.hom).map f.unop).op
      (sheafTrivialTargetApp ρ x V.unop s)
  unfold sheafTrivialTargetApp
  erw [yonedaEquiv_naturality]
  erw [ConstantGroup.LocallyConstantAction.act_naturality]
  congr 2
  symm
  erw [← Category.assoc, ← ofOverMap_comp]
  congr 1
  apply congrArg ofOverMap
  apply Over.OverMorphism.ext
  exact f.unop.w

/-- The target map of the independent regular torsor. -/
def sheafTrivialTarget (ρ : G →* Aut X) {U : Over S} (x : ofOver U ⟶ X) :
    (sheafTrivialTorsor (G := G) U).carrier ⟶ (restrict U).obj (toSmallSheaf X) :=
  Sheaf.homEquiv.symm
    { app V := TypeCat.ofHom (sheafTrivialTargetApp ρ x V.unop)
      naturality := fun _ _ f ↦ sheafTrivialTarget_naturality ρ x f }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equivariance of the independent target map. -/
theorem sheafTrivialTarget_equivariant (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) : BaseChange.IsEquivariant ρ (sheafTrivialTarget ρ x) := by
  intro g
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  ext s
  change (representedGroup (G := G) U).obj.obj V at s
  change sheafTrivialTargetApp ρ x V.unop (BaseChange.constSection U V.unop g * s) =
    (autSheaf ρ g).hom.app _ (sheafTrivialTargetApp ρ x V.unop s)
  unfold sheafTrivialTargetApp
  erw [ConstantGroup.baseChangeHomEquiv_map_mul,
    show ConstantGroup.baseChangeHomEquiv S (GrpCat.of G) _
      (BaseChange.constSection U V.unop g) = LocallyConstant.const _ g from
        Equiv.apply_symm_apply _ _,
    ConstantGroup.LocallyConstantAction.act_mul,
    ConstantGroup.LocallyConstantAction.act_const]
  rfl

/-- The independent sheaf object, built from the regular represented group torsor. -/
def sheafTrivialObj (ρ : G →* Aut X) {U : Over S} (x : ofOver U ⟶ X) :
    BaseChange.Obj ρ where
  U := U
  P := sheafTrivialTorsor U
  φ := sheafTrivialTarget ρ x
  equivariant := sheafTrivialTarget_equivariant ρ x

/-- The independent action is multiplication of represented sections. -/
theorem sheafTrivialObj_action (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left)
    (s t : (representedGroup (G := G) U).obj.obj (op V)) :
    ((sheafTrivialObj ρ x).P.mulAction V).smul s t = s * t := rfl

/-- Computation of the independent target map on represented sections. -/
theorem sheafTrivialObj_φ (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left)
    (s : (representedGroup (G := G) U).obj.obj (op V)) :
    (sheafTrivialObj ρ x).φ.hom.app (op V) s = sheafTrivialTargetApp ρ x V s := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Constant sections recover the original automorphisms. -/
theorem sheafTrivialTargetApp_const (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left) (g : G) :
    sheafTrivialTargetApp ρ x V (BaseChange.constSection U V g) =
      yonedaEquiv (ofOverMap (overMapHom V) ≫ x ≫ (ρ g).hom) := by
  unfold sheafTrivialTargetApp BaseChange.constSection
  rw [Equiv.apply_symm_apply, ConstantGroup.LocallyConstantAction.act_const, Category.assoc]
  rfl

/-- Both carrier maps are explicit composites of the section/Yoneda equivalence,
the pullback adjunction, and the two locally constant descriptions. -/
def trivialCarrierEquiv (ρ : G →* Aut X) {U : Over S} (x : ofOver U ⟶ X)
    (V : Over U.left) :
    Section (publicTrivialObj ρ x).P.X V ≃
      (representedGroup (G := G) U).obj.obj (op V) :=
  (sectionPointEquiv (publicTrivialObj ρ x).P.X V).trans
    (((Over.mapPullbackAdj (publicTrivialObj ρ x).b).homEquiv
      (Over.mk (ofOverMap (overMapHom V))) (publicGroup S G).X).symm.trans
      ((ConstantGroup.homMulEquiv (GrpCat.of G) ((Over.map U.hom).obj V)
        (ofOverMap (overMapHom V) ≫ (publicTrivialObj ρ x).b)).toEquiv.trans
        (ConstantGroup.baseChangeHomEquiv S (GrpCat.of G)
          ((Over.map U.hom).obj V)).symm))

/-- Forward formula: both sections have the same locally constant values. -/
theorem trivialCarrierEquiv_values (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left) (p : Section (publicTrivialObj ρ x).P.X V) :
    ConstantGroup.baseChangeHomEquiv S (GrpCat.of G) ((Over.map U.hom).obj V)
        (trivialCarrierEquiv ρ x V p) =
      ConstantGroup.homMulEquiv (GrpCat.of G) ((Over.map U.hom).obj V)
        (ofOverMap (overMapHom V) ≫ (publicTrivialObj ρ x).b)
        (((Over.mapPullbackAdj (publicTrivialObj ρ x).b).homEquiv
          (Over.mk (ofOverMap (overMapHom V))) (publicGroup S G).X).symm
          (sectionPoint (publicTrivialObj ρ x).P.X V p)) :=
  Equiv.apply_symm_apply _ _

/-- Inverse formula: form the public group point and lift it by the pullback adjunction. -/
theorem trivialCarrierEquiv_symm_apply (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left)
    (s : (representedGroup (G := G) U).obj.obj (op V)) :
    (trivialCarrierEquiv ρ x V).symm s =
      (sectionPointEquiv (publicTrivialObj ρ x).P.X V).symm
        (groupPoint ρ (publicTrivialObj ρ x) V s) := rfl

/-- The carrier formulas are inverse on public sections. -/
theorem trivialCarrierEquiv_left_inv (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left) (p : Section (publicTrivialObj ρ x).P.X V) :
    (trivialCarrierEquiv ρ x V).symm (trivialCarrierEquiv ρ x V p) = p :=
  (trivialCarrierEquiv ρ x V).symm_apply_apply p

/-- The carrier formulas are inverse on represented sections. -/
theorem trivialCarrierEquiv_right_inv (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left)
    (s : (representedGroup (G := G) U).obj.obj (op V)) :
    trivialCarrierEquiv ρ x V ((trivialCarrierEquiv ρ x V).symm s) = s :=
  (trivialCarrierEquiv ρ x V).apply_symm_apply s

/-- Compatibility with restriction of test schemes. -/
theorem trivialCarrierEquiv_naturality (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) {V W : Over U.left} (f : W ⟶ V)
    (p : Section (publicTrivialObj ρ x).P.X V) :
    trivialCarrierEquiv ρ x W (sectionRes (publicTrivialObj ρ x).P.X f p) =
      (representedGroup (G := G) U).obj.map f.op (trivialCarrierEquiv ρ x V p) := sorry

/-- The comparison intertwines the public regular action and multiplication. -/
theorem trivialCarrierEquiv_action (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left)
    (s : (representedGroup (G := G) U).obj.obj (op V))
    (p : Section (publicTrivialObj ρ x).P.X V) :
    trivialCarrierEquiv ρ x V (act ρ (publicTrivialObj ρ x) V s p) =
      s * trivialCarrierEquiv ρ x V p := sorry

/-- The comparison preserves the specified maps to X. -/
theorem trivialCarrierEquiv_target (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left) (p : Section (publicTrivialObj ρ x).P.X V) :
    (toSheafObj ρ (publicTrivialObj ρ x)).φ.hom.app (op V) p =
      sheafTrivialTargetApp ρ x V (trivialCarrierEquiv ρ x V p) := sorry

/-- Inverse computation for the actions. -/
theorem trivialCarrierEquiv_symm_action (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left)
    (s t : (representedGroup (G := G) U).obj.obj (op V)) :
    (trivialCarrierEquiv ρ x V).symm (s * t) =
      act ρ (publicTrivialObj ρ x) V s ((trivialCarrierEquiv ρ x V).symm t) := by
  apply (trivialCarrierEquiv ρ x V).injective
  rw [Equiv.apply_symm_apply, trivialCarrierEquiv_action, Equiv.apply_symm_apply]

/-- Inverse computation for the maps to X. -/
theorem trivialCarrierEquiv_symm_target (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left)
    (s : (representedGroup (G := G) U).obj.obj (op V)) :
    (toSheafObj ρ (publicTrivialObj ρ x)).φ.hom.app (op V)
        ((trivialCarrierEquiv ρ x V).symm s) =
      sheafTrivialTargetApp ρ x V s := by
  rw [trivialCarrierEquiv_target, Equiv.apply_symm_apply]

/-- The carrier isomorphism with the displayed sectionwise inverse. -/
def trivialCarrierIso (ρ : G →* Aut X) {U : Over S} (x : ofOver U ⟶ X) :
    (toSheafObj ρ (publicTrivialObj ρ x)).P.carrier ≅ (sheafTrivialObj ρ x).P.carrier :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun V ↦ (trivialCarrierEquiv ρ x V.unop).toIso) (by
      intro V W f
      ext p
      exact trivialCarrierEquiv_naturality ρ x f.unop p))

/-- Forward computation of the sheaf isomorphism. -/
theorem trivialCarrierIso_hom_app (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left) (p : Section (publicTrivialObj ρ x).P.X V) :
    (trivialCarrierIso ρ x).hom.hom.app (op V) p = trivialCarrierEquiv ρ x V p := rfl

/-- Inverse computation of the sheaf isomorphism. -/
theorem trivialCarrierIso_inv_app (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) (V : Over U.left)
    (s : (representedGroup (G := G) U).obj.obj (op V)) :
    (trivialCarrierIso ρ x).inv.hom.app (op V) s = (trivialCarrierEquiv ρ x V).symm s := rfl

/-- Add the canonical identity inverse-image comparison to the carrier isomorphism. -/
def trivialComparisonCarrierIso (ρ : G →* Aut X) {U : Over S} (x : ofOver U ⟶ X) :
    (toSheafObj ρ (publicTrivialObj ρ x)).P.carrier ≅
      (inverseImage (𝟙 U)).obj (sheafTrivialObj ρ x).P.carrier :=
  trivialCarrierIso ρ x ≪≫ (inverseImageId U).symm.app _

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equivariance including the identity inverse-image comparison. -/
theorem trivialComparison_equivariant (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) :
    BaseChange.IsEquivariantIso (P := (toSheafObj ρ (publicTrivialObj ρ x)).P)
      (P' := (sheafTrivialObj ρ x).P) (𝟙 U) (trivialComparisonCarrierIso ρ x) := by
  intro g
  have h : BaseChange.torsorAut (toSheafObj ρ (publicTrivialObj ρ x)).P g ≫
      (trivialCarrierIso ρ x).hom =
      (trivialCarrierIso ρ x).hom ≫ BaseChange.torsorAut (sheafTrivialObj ρ x).P g := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    ext p
    exact trivialCarrierEquiv_action ρ x V.unop (BaseChange.constSection U V.unop g) p
  change _ ≫ ((trivialCarrierIso ρ x).hom ≫ _) =
    ((trivialCarrierIso ρ x).hom ≫ _) ≫ _
  erw [← Category.assoc, h, Category.assoc, Category.assoc]
  exact congrArg (fun q : (sheafTrivialObj ρ x).P.carrier ⟶
      (inverseImage (𝟙 U)).obj (sheafTrivialObj ρ x).P.carrier ↦
    (trivialCarrierIso ρ x).hom ≫ q)
    ((inverseImageId U).inv.naturality (BaseChange.torsorAut (sheafTrivialObj ρ x).P g))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The target triangle including the identity inverse-image comparison. -/
theorem trivialComparison_triangle (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) :
    (toSheafObj ρ (publicTrivialObj ρ x)).φ =
      BaseChange.triangleMap (ξ := toSheafObj ρ (publicTrivialObj ρ x))
        (ξ' := sheafTrivialObj ρ x) (𝟙 U) (trivialComparisonCarrierIso ρ x) := by
  have h : (toSheafObj ρ (publicTrivialObj ρ x)).φ =
      (trivialCarrierIso ρ x).hom ≫ (sheafTrivialObj ρ x).φ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    ext p
    exact trivialCarrierEquiv_target ρ x V.unop p
  erw [h, BaseChange.id_comm (sheafTrivialObj ρ x)]
  simp only [sheafTrivialObj, BaseChange.triangleMap, trivialComparisonCarrierIso, Iso.trans_hom,
    Iso.app_hom, Iso.symm_hom, Category.assoc]
  rfl

/-- The specified vertical comparison to the independent model. -/
def trivialComparisonHom (ρ : G →* Aut X) {U : Over S} (x : ofOver U ⟶ X) :
    toSheafObj ρ (publicTrivialObj ρ x) ⟶ sheafTrivialObj ρ x where
  f := 𝟙 U
  g := trivialComparisonCarrierIso ρ x
  equivariant := trivialComparison_equivariant ρ x
  comm := trivialComparison_triangle ρ x

/-- Invertibility of the fixed comparison, rather than existence of an unspecified iso. -/
theorem trivialComparisonHom_isIso (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) : IsIso (trivialComparisonHom ρ x) := by
  let p := BaseChange.forget ρ
  let α := trivialComparisonHom ρ x
  letI : p.IsStronglyCartesian (p.map α) α :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian p (p.map α) α
  letI : IsIso (p.map α) := inferInstanceAs (IsIso (𝟙 U))
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso p (p.map α) α

/-- The object comparison uses only the unique inverse of the fixed morphism (D1).
The carrier isomorphism above already provides both explicit sectionwise maps. -/
def sheafTrivialComparison (ρ : G →* Aut X) {U : Over S} (x : ofOver U ⟶ X) :
    toSheafObj ρ (publicTrivialObj ρ x) ≅ sheafTrivialObj ρ x := by
  letI := trivialComparisonHom_isIso ρ x
  exact asIso (trivialComparisonHom ρ x)

/-- The forward arrow of the object isomorphism is the specified comparison. -/
theorem sheafTrivialComparison_hom (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) :
    (sheafTrivialComparison ρ x).hom = trivialComparisonHom ρ x := rfl

/-- The actual comparison lies over the identity of U. -/
theorem trivialComparisonHom_base (ρ : G →* Aut X) {U : Over S}
    (x : ofOver U ⟶ X) : (trivialComparisonHom ρ x).f = 𝟙 U := rfl


/-- The specified action, retained as an abbreviation for the diagram API. -/
abbrev comparisonAction (ρ : G →* Aut X) :=
  ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ

/-- The action prestack on which the comparison is natural. -/
abbrev comparisonPrestack (ρ : G →* Aut X) :=
  GroupAction.actionPrestackTotal (publicGroup S G) (comparisonAction ρ)

/-- Transport a functor along specified objectwise isomorphisms. -/
def transportFunctor {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (obj : C → D) (e : ∀ x, F.obj x ≅ obj x) : C ⥤ D where
  obj := obj
  map {x y} f := (e x).inv ≫ F.map f ≫ (e y).hom
  map_id x := by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp f g := by
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- The specified isomorphisms give a natural comparison with transport. -/
def transportComparison {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (obj : C → D) (e : ∀ x, F.obj x ≅ obj x) :
    F ≅ transportFunctor F obj e :=
  NatIso.ofComponents e (by
    intro x y f
    change F.map f ≫ (e y).hom = (e x).hom ≫ ((e x).inv ≫ F.map f ≫ (e y).hom)
    simp only [Iso.hom_inv_id_assoc])

/-- Regular sheaf torsors on all prestack arrows. Transport is along the fixed
sectionwise comparisons, so no object or isomorphism is selected. -/
def sheafPreFunctor (ρ : G →* Aut X) : comparisonPrestack ρ ⥤ BaseChange.Obj ρ :=
  transportFunctor
    (GroupAction.preHomFunctor (publicGroup S G) (comparisonAction ρ) ⋙ toSheafFunctor ρ)
    (fun ξ ↦ sheafTrivialObj ρ ξ.fiber)
    (fun ξ ↦ sheafTrivialComparison ρ ξ.fiber)

set_option maxHeartbeats 1600000 in
/-- Naturality for arbitrary base arrows and arbitrary group labels, rather
than only vertical arrows or the identity label. -/
def preSheafComparison (ρ : G →* Aut X) :
    GroupAction.preHomFunctor (publicGroup S G) (comparisonAction ρ) ⋙
      toSheafFunctor ρ ≅ sheafPreFunctor ρ :=
  transportComparison
    (GroupAction.preHomFunctor (publicGroup S G) (comparisonAction ρ) ⋙ toSheafFunctor ρ)
    (fun ξ ↦ sheafTrivialObj ρ ξ.fiber)
    (fun ξ ↦ sheafTrivialComparison ρ ξ.fiber)

/-- The general naturality square has the original comparison as its components. -/
theorem preSheafComparison_naturality (ρ : G →* Aut X)
    {ξ ξ' : comparisonPrestack ρ} (p : ξ ⟶ ξ') :
    (toSheafFunctor ρ).map
        ((GroupAction.preHomFunctor (publicGroup S G) (comparisonAction ρ)).map p) ≫
        (sheafTrivialComparison ρ ξ'.fiber).hom =
      (sheafTrivialComparison ρ ξ.fiber).hom ≫ (sheafPreFunctor ρ).map p :=
  (preSheafComparison ρ).hom.naturality p

/-- The conjugated arrow retains the given scheme arrow. -/
theorem sheafPreFunctor_map_base (ρ : G →* Aut X)
    {ξ ξ' : comparisonPrestack ρ} (p : ξ ⟶ ξ') :
    ((sheafPreFunctor ρ).map p).f = p.base := by
  have h := congrArg (fun α ↦ (BaseChange.forget ρ).map α)
    (preSheafComparison_naturality ρ p)
  change p.base ≫ 𝟙 ξ'.base = 𝟙 ξ.base ≫ ((sheafPreFunctor ρ).map p).f at h
  change ((sheafPreFunctor ρ).map p).f = p.base
  exact (Category.id_comp _).symm.trans (h.symm.trans (Category.comp_id _))

/-- The group label on a test scheme, read through the public constant group. -/
def preSheafLabel (ρ : G →* Aut X) {ξ ξ' : comparisonPrestack ρ}
    (p : ξ ⟶ ξ') (V : Over ξ.base.left) :
    (representedGroup (G := G) ξ.base).obj.obj (op V) :=
  (ConstantGroup.baseChangeHomEquiv S (GrpCat.of G) ((Over.map ξ.base.hom).obj V)).symm
    (ConstantGroup.homMulEquiv (GrpCat.of G) ((Over.map ξ.base.hom).obj V)
      (ofOverMap (overMapHom V) ≫
        GroupAction.pointBase (publicGroup S G) (comparisonAction ρ) ξ.fiber)
      (Over.homMk (ofOverMap (overMapHom V) ≫
        GroupAction.preHomGroup (publicGroup S G) (comparisonAction ρ) p)
        (by
          exact (SchemeRealization.eq_toBase _).trans
            (SchemeRealization.eq_toBase _).symm)))

/-- Explicit right multiplication by the inverse label. The target is tested
on the slice transported along the actual base arrow; the order is s * g⁻¹. -/
theorem preSheafComparison_right_inverse (ρ : G →* Aut X)
    {ξ ξ' : comparisonPrestack ρ} (p : ξ ⟶ ξ') (V : Over ξ.base.left)
    (s : (representedGroup (G := G) ξ.base).obj.obj (op V)) :
    trivialCarrierEquiv ρ ξ'.fiber ((Over.map p.base.left).obj V)
      (sectionMapEquiv
        (GroupAction.preHomFunctorMap (publicGroup S G) (comparisonAction ρ) p) V
        ((trivialCarrierEquiv ρ ξ.fiber V).symm s)) =
      BaseChange.mapGroupSection p.base V (s * (preSheafLabel ρ p V)⁻¹) := by
  sorry

/-- The prestack atlas into the independent regular sheaf torsors. -/
def sheafTrivialAtlas (ρ : G →* Aut X) :=
  (GroupoidAlgebraicSpace.atlasToPreQuotient
    (GroupoidAlgebraicSpace.ofAction (publicGroup S G) (comparisonAction ρ))).toFunctor ⋙
      sheafPreFunctor ρ

/-- The public trivial atlas, followed by toSheafFunctor, is the independent
sheaf trivial atlas. This square includes the actual public/sheaf comparison. -/
def trivialAtlasSheafComparison (ρ : G →* Aut X) :
    ((GroupoidAlgebraicSpace.atlasToPreQuotient
      (GroupoidAlgebraicSpace.ofAction (publicGroup S G) (comparisonAction ρ))).toFunctor ⋙
      GroupAction.preHomFunctor (publicGroup S G) (comparisonAction ρ)) ⋙
        toSheafFunctor ρ ≅ sheafTrivialAtlas ρ :=
  isoWhiskerLeft _ (preSheafComparison ρ)

/-- The quotient atlas square, with the public quotient comparison and
public-to-sheaf functor both present. -/
def atlasSheafComparison (ρ : G →* Aut X) :
    ((GroupoidAlgebraicSpace.fppfAtlas
      (GroupoidAlgebraicSpace.ofAction (publicGroup S G) (comparisonAction ρ))).toFunctor ⋙
      (GroupAction.equivalent (publicGroup S G) (comparisonAction ρ)).toFunctor) ⋙
        toSheafFunctor ρ ≅ sheafTrivialAtlas ρ :=
  isoWhiskerRight
    (BasedNatIso.toNatIso (CartesianBasedFunctor.toBasedIso
      (GroupAction.atlasComparison (publicGroup S G) (comparisonAction ρ))))
    (toSheafFunctor ρ) ≪≫ trivialAtlasSheafComparison ρ

/-- The sheaf projection uses the explicit total-space realization. Its
stored point is the structural map of U, as recorded by toPublicObj_structure. -/
def sheafStructureFunctor (ρ : G →* Aut X) :=
  toPublicFunctor ρ ⋙ GroupAction.structureFunctor (publicGroup S G) (comparisonAction ρ)

/-- The sheaf structure projection retains the actual point of the base. -/
theorem sheafStructureFunctor_obj (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (sheafStructureFunctor ρ).obj ξ =
      op ⟨op ξ.U, yonedaEquiv (SchemeRealization.toBase (ofOver ξ.U))⟩ := rfl

/-- On arrows the structure projection uses exactly the given base map. -/
theorem sheafStructureFunctor_map_arrow (ρ : G →* Aut X)
    {ξ ξ' : BaseChange.Obj ρ} (α : ξ ⟶ ξ') :
    ((sheafStructureFunctor ρ).map α).unop.val = α.f.op := rfl

/-- Compatibility of toSheafFunctor with the full structure projection. -/
def toSheafStructureComparison (ρ : G →* Aut X) :
    toSheafFunctor ρ ⋙ sheafStructureFunctor ρ ≅
      GroupAction.structureFunctor (publicGroup S G) (comparisonAction ρ) :=
  (CategoryTheory.Functor.associator (toSheafFunctor ρ) (toPublicFunctor ρ)
    (GroupAction.structureFunctor (publicGroup S G) (comparisonAction ρ))).symm ≪≫
    isoWhiskerRight (BasedNatIso.toNatIso (publicUnitIso ρ)).symm
      (GroupAction.structureFunctor (publicGroup S G) (comparisonAction ρ)) ≪≫
    CategoryTheory.Functor.leftUnitor
      (GroupAction.structureFunctor (publicGroup S G) (comparisonAction ρ))

/-- The atlas square followed by the sheaf structure projection. All four
edges are the actual functors, including the public-to-sheaf comparison. -/
def atlasSheaf_structure (ρ : G →* Aut X) :
    sheafTrivialAtlas ρ ⋙ sheafStructureFunctor ρ ≅
      (stackInSets.map (comparisonAction ρ).X.hom).toFunctor :=
  let Q := (GroupoidAlgebraicSpace.fppfAtlas
    (GroupoidAlgebraicSpace.ofAction (publicGroup S G) (comparisonAction ρ))).toFunctor ⋙
      (GroupAction.equivalent (publicGroup S G) (comparisonAction ρ)).toFunctor
  isoWhiskerRight (atlasSheafComparison ρ).symm (sheafStructureFunctor ρ) ≪≫
    CategoryTheory.Functor.associator Q (toSheafFunctor ρ) (sheafStructureFunctor ρ) ≪≫
    isoWhiskerLeft Q (toSheafStructureComparison ρ) ≪≫
      BasedNatIso.toNatIso (CartesianBasedFunctor.toBasedIso
        (GroupAction.atlas_structure (publicGroup S G) (comparisonAction ρ)))

/-- The over-B formula for the general prestack arrow, before comparison. -/
theorem preSheafComparison_over (ρ : G →* Aut X)
    {ξ ξ' : comparisonPrestack ρ} (p : ξ ⟶ ξ') :
    (publicTrivialObj ρ ξ.fiber).b =
      ofOverMap p.base ≫ (publicTrivialObj ρ ξ'.fiber).b :=
  (GroupAction.preHomFunctorMap (publicGroup S G) (comparisonAction ρ) p).comm

end AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison
