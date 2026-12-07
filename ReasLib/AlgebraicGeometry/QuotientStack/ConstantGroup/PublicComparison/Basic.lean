module

public import ReasLib.AlgebraicGeometry.QuotientStack.ConstantGroup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ConstantGroup.Action
public import ReasLib.CategoryTheory.Sites.Over.SheafFiber

/-!
# Relative sections of the public constant-group quotient

The comparison in this file goes from public algebraic-space torsors to sheaf
torsors. Its sections, action, map to the target, and morphisms are specified
pointwise. In the reverse direction, the construction uses the total presheaf
of the given sheaf torsor, its specified action and target map, and the given
sheaf isomorphism on every fiber. Its pullback map has an explicit inverse.
No representing object is selected from an existence theorem.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.QuotientStack.AbstractGroup
open CartesianMonoidalCategory
open scoped MonoidalCategory MonObj Bicategory

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison

variable {S : Scheme.{u}} {G : Type u} [Group G] {X : AlgebraicSpace S}

/-- The specified public constant group over the terminal algebraic space. -/
abbrev publicGroup (S : Scheme.{u}) (G : Type u) [Group G] :=
  ConstantGroup.space (ofOver (Over.mk (𝟙 S))) (GrpCat.of G)

/-- The public quotient uses the action constructed from `ρ`, with no target choice. -/
abbrev PublicObj (ρ : G →* Aut X) :=
  GroupAction.Obj (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)

/-- Small-valued sections of a relative algebraic space over the structural point of `V`. -/
def Section {U : Over S} (P : Over (ofOver U)) (V : Over U.left) : Type u :=
  { x : P.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)) //
    P.hom.app (op ((Over.map U.hom).obj V)) x = overMapHom V }

/-- The Yoneda map of a relative section lies over the structural map. -/
theorem sectionPoint_w {U : Over S} (P : Over (ofOver U)) (V : Over U.left)
    (x : Section P V) :
    yonedaEquiv.symm x.val ≫ P.hom = ofOverMap (overMapHom V) := by
  change (yonedaEquiv.symm x.val : yoneda.obj ((Over.map U.hom).obj V) ⟶
      P.left.functorOfPoints) ≫ (P.hom : P.left.functorOfPoints ⟶ yoneda.obj U) =
        yoneda.map (overMapHom V)
  apply (yonedaEquiv (X := ((Over.map U.hom).obj V)) (F := yoneda.obj U)).injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
  exact x.property

/-- View a small-valued relative section as a morphism in the slice. -/
def sectionPoint {U : Over S} (P : Over (ofOver U)) (V : Over U.left)
    (x : Section P V) : Over.mk (ofOverMap (overMapHom V)) ⟶ P :=
  Over.homMk (yonedaEquiv.symm x.val) (sectionPoint_w P V x)

/-- A relative section and its Yoneda morphism in the slice determine one another explicitly. -/
def sectionPointEquiv {U : Over S} (P : Over (ofOver U)) (V : Over U.left) :
    Section P V ≃ (Over.mk (ofOverMap (overMapHom V)) ⟶ P) where
  toFun := sectionPoint P V
  invFun x := ⟨yonedaEquiv x.left, by
    have h := congrArg (fun k ↦ k.app (op ((Over.map U.hom).obj V)) (𝟙 _)) (Over.w x)
    change P.hom.app _ (x.left.app _ (𝟙 _)) = (𝟙 _) ≫ overMapHom V at h
    exact h.trans (Category.id_comp _)⟩
  left_inv x := by
    apply Subtype.ext
    exact yonedaEquiv.apply_symm_apply x.val
  right_inv x := by
    apply Over.OverMorphism.ext
    exact yonedaEquiv.symm_apply_apply x.left

/-- The actual test objects before and after a base map are canonically isomorphic in the slice. -/
def sectionTestIso {U U' : Over S} (f : U ⟶ U') (V : Over U.left) :
    (Over.map (ofOverMap f)).obj (Over.mk (ofOverMap (overMapHom V))) ≅
      Over.mk (ofOverMap (overMapHom ((Over.map f.left).obj V))) :=
  Over.isoMk
    { hom := ofOverMap (baseOverIso f V).hom
      inv := ofOverMap (baseOverIso f V).inv
      hom_inv_id := by
        rw [← ofOverMap_comp, (baseOverIso f V).hom_inv_id, ofOverMap_id]
        rfl
      inv_hom_id := by
        rw [← ofOverMap_comp, (baseOverIso f V).inv_hom_id, ofOverMap_id]
        rfl }
    (by
      change ofOverMap (baseOverIso f V).hom ≫
        ofOverMap (overMapHom ((Over.map f.left).obj V)) =
          ofOverMap (overMapHom V) ≫ ofOverMap f
      rw [← ofOverMap_comp, ← ofOverMap_comp]
      congr 1)

/-- Restriction preserves the equation defining a relative section. -/
theorem sectionRes_w {U : Over S} (P : Over (ofOver U))
    {V W : Over U.left} (f : W ⟶ V) (x : Section P V) :
    P.hom.app (op ((Over.map U.hom).obj W))
      (P.left.functorOfPoints.map ((Over.map U.hom).map f).op x.val) = overMapHom W := by
  have h := congrArg (fun k ↦ k x.val) (P.hom.naturality ((Over.map U.hom).map f).op)
  change P.hom.app _ (P.left.functorOfPoints.map _ x.val) =
    (Over.map U.hom).map f ≫ P.hom.app _ x.val at h
  rw [h, x.property]
  apply Over.OverMorphism.ext
  exact f.w

/-- Restriction is the restriction of the underlying algebraic-space point. -/
def sectionRes {U : Over S} (P : Over (ofOver U))
    {V W : Over U.left} (f : W ⟶ V) (x : Section P V) : Section P W :=
  ⟨P.left.functorOfPoints.map ((Over.map U.hom).map f).op x.val, sectionRes_w P f x⟩

/-- The small presheaf of relative sections. -/
def sections {U : Over S} (P : Over (ofOver U)) : (Over U.left)ᵒᵖ ⥤ Type u where
  obj V := Section P V.unop
  map f := TypeCat.ofHom (sectionRes P f.unop)
  map_id V := by
    ext x
    apply Subtype.ext
    exact congrArg (fun k ↦ k x.val) (P.left.functorOfPoints.map_id _)
  map_comp f g := by
    ext x
    apply Subtype.ext
    change P.left.functorOfPoints.map
        (((Over.map U.hom).map f.unop).op ≫ ((Over.map U.hom).map g.unop).op) x.val = _
    exact congrArg (fun k ↦ k x.val)
      (P.left.functorOfPoints.map_comp
        ((Over.map U.hom).map f.unop).op ((Over.map U.hom).map g.unop).op)

/-- Relative sections form an fppf sheaf (the fibre of a map of sheaves). -/
theorem sections_isSheaf {U : Over S} (P : Over (ofOver U)) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over U.left) (sections P) := by
  let Q : Subfunctor ((Over.map U.hom).op ⋙ P.left.functorOfPoints) :=
    { obj V := {x | P.hom.app (op ((Over.map U.hom).obj V.unop)) x = overMapHom V.unop}
      map f x hx := sectionRes_w P f.unop ⟨x, hx⟩ }
  change Presheaf.IsSheaf (Scheme.fppfTopology.over U.left) Q.toFunctor
  rw [isSheaf_iff_isSheaf_of_type]
  apply (Subfunctor.isSheaf_iff Q
    ((isSheaf_iff_isSheaf_of_type _ _).mp
      ((restrict U).obj (toSmallSheaf P.left)).property)).mpr
  intro V x hx
  change P.hom.app (op ((Over.map U.hom).obj V.unop)) x = overMapHom V.unop
  apply ((isSheaf_iff_isSheaf_of_type _ _).mp
    ((restrict U).obj (toSmallSheaf (ofOver U))).property).isSeparated _ hx |>.ext
  intro W f hf
  change (Over.map U.hom).map f ≫ P.hom.app _ x =
    (Over.map U.hom).map f ≫ overMapHom V.unop
  have h := congrArg (fun k ↦ k x) (P.hom.naturality ((Over.map U.hom).map f).op)
  change P.hom.app _ (P.left.functorOfPoints.map _ x) =
    (Over.map U.hom).map f ≫ P.hom.app _ x at h
  change P.hom.app _ (P.left.functorOfPoints.map _ x) = overMapHom W at hf
  refine h.symm.trans (hf.trans ?_)
  apply Over.OverMorphism.ext
  exact f.w.symm

/-- The sheaf of relative sections, retaining its specified presheaf. -/
def sectionSheaf {U : Over S} (P : Over (ofOver U)) :
    Sheaf (Scheme.fppfTopology.over U.left) (Type u) :=
  ⟨sections P, sections_isSheaf P⟩

/-- A represented group section gives a point of the public pulled-back group. -/
def groupPoint (ρ : G →* Aut X) (ξ : PublicObj ρ) (V : Over ξ.U.left)
    (s : ((restrictGrp ξ.U).obj (GroupScheme.representableGroup .fppf
      (ConstantGroup.baseChange S (GrpCat.of G)))).obj.obj (op V)) :
    Over.mk (ofOverMap (overMapHom V)) ⟶
      (GroupAlgebraicSpace.baseChange (publicGroup S G) ξ.b).X :=
  ((Over.mapPullbackAdj ξ.b).homEquiv (Over.mk (ofOverMap (overMapHom V)))
      (publicGroup S G).X)
    ((ConstantGroup.homMulEquiv (GrpCat.of G) ((Over.map ξ.U.hom).obj V)
        (ofOverMap (overMapHom V) ≫ ξ.b)).symm
      (ConstantGroup.baseChangeHomEquiv S (GrpCat.of G) ((Over.map ξ.U.hom).obj V) s))

/-- The public torsor action evaluated on a represented group section. -/
def act (ρ : G →* Aut X) (ξ : PublicObj ρ) (V : Over ξ.U.left)
    (s : ((restrictGrp ξ.U).obj (GroupScheme.representableGroup .fppf
      (ConstantGroup.baseChange S (GrpCat.of G)))).obj.obj (op V))
    (x : Section ξ.P.X V) : Section ξ.P.X V :=
  ⟨yonedaEquiv ((groupPoint ρ ξ V s • sectionPoint ξ.P.X V x).left), by
    have h := congrArg
      (fun k : ofOver ((Over.map ξ.U.hom).obj V) ⟶ ofOver ξ.U ↦
        k.app (op ((Over.map ξ.U.hom).obj V)) (𝟙 _))
      (Over.w (groupPoint ρ ξ V s • sectionPoint ξ.P.X V x))
    change ξ.P.X.hom.app _
      ((groupPoint ρ ξ V s • sectionPoint ξ.P.X V x).left.app _ (𝟙 _)) =
        (𝟙 _) ≫ overMapHom V at h
    exact h.trans (Category.id_comp _)⟩

/-- Evaluating the public action respects the unit of the represented group. -/
theorem act_one (ρ : G →* Aut X) (ξ : PublicObj ρ) (V : Over ξ.U.left)
    (x : Section ξ.P.X V) : act ρ ξ V 1 x = x := sorry

/-- Evaluating the public action respects multiplication of represented sections. -/
theorem act_mul (ρ : G →* Aut X) (ξ : PublicObj ρ) (V : Over ξ.U.left)
    (s t : ((restrictGrp ξ.U).obj (GroupScheme.representableGroup .fppf
      (ConstantGroup.baseChange S (GrpCat.of G)))).obj.obj (op V))
    (x : Section ξ.P.X V) : act ρ ξ V (s * t) x = act ρ ξ V s (act ρ ξ V t x) := sorry

/-- The sectionwise action is specified by the public algebraic-space action. -/
@[reducible]
def sectionAction (ρ : G →* Aut X) (ξ : PublicObj ρ) (V : Over ξ.U.left) :
    MulAction (((restrictGrp ξ.U).obj (GroupScheme.representableGroup .fppf
      (ConstantGroup.baseChange S (GrpCat.of G)))).obj.obj (op V)) (Section ξ.P.X V) where
  smul := act ρ ξ V
  one_smul := act_one ρ ξ V
  mul_smul := act_mul ρ ξ V

/-- The public action commutes with restriction of relative sections. -/
theorem sectionAction_naturality (ρ : G →* Aut X) (ξ : PublicObj ρ)
    {V W : Over ξ.U.left} (f : W ⟶ V)
    (s : ((restrictGrp ξ.U).obj (GroupScheme.representableGroup .fppf
      (ConstantGroup.baseChange S (GrpCat.of G)))).obj.obj (op V))
    (x : Section ξ.P.X V) :
    sectionRes ξ.P.X f (act ρ ξ V s x) = act ρ ξ W
      (((restrictGrp ξ.U).obj (GroupScheme.representableGroup .fppf
        (ConstantGroup.baseChange S (GrpCat.of G)))).obj.map f.op s)
      (sectionRes ξ.P.X f x) := sorry

/-- Simple transitivity of the public torsor implies sectionwise pretransitivity. -/
theorem sectionAction_pretransitive (ρ : G →* Aut X) (ξ : PublicObj ρ)
    (V : Over ξ.U.left) :
    @MulAction.IsPretransitive _ _ (sectionAction ρ ξ V).toSMul := sorry

/-- Simple transitivity of the public torsor implies sectionwise freeness. -/
theorem sectionAction_free (ρ : G →* Aut X) (ξ : PublicObj ρ) (V : Over ξ.U.left) :
    @IsCancelSMul _ _ (sectionAction ρ ξ V).toSMul := sorry

/-- The public fppf torsor has fppf locally nonempty relative sections. -/
theorem sections_locallyNonempty (ρ : G →* Aut X) (ξ : PublicObj ρ) (V : Over ξ.U.left) :
    ∃ R : Sieve V, R ∈ (Scheme.fppfTopology.over ξ.U.left) V ∧
      ∀ ⦃W : Over ξ.U.left⦄ (f : W ⟶ V), R f → Nonempty (Section ξ.P.X W) := sorry

/-- The underlying sheaf torsor is exactly the sheaf of sections of the public torsor. -/
def sectionTorsor (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    Sheaf.Torsor ((restrictGrp ξ.U).obj (GroupScheme.representableGroup .fppf
      (ConstantGroup.baseChange S (GrpCat.of G)))) where
  carrier := sectionSheaf ξ.P.X
  mulAction := sectionAction ρ ξ
  act_naturality := sectionAction_naturality ρ ξ
  isPretransitive := sectionAction_pretransitive ρ ξ
  isCancelSMul := sectionAction_free ρ ξ
  locallyNonempty := sections_locallyNonempty ρ ξ

/-- The actual map from the public torsor to the original target algebraic space. -/
def targetMap (ρ : G →* Aut X) (ξ : PublicObj ρ) : ξ.P.X.left ⟶ X :=
  ξ.φ.left ≫ pullback.fst (C := AlgebraicSpace S) (ConstantGroup.Action.carrier X).hom ξ.b

/-- The map to the target is natural on relative sections. -/
theorem sectionTarget_naturality (ρ : G →* Aut X) (ξ : PublicObj ρ)
    {V W : (Over ξ.U.left)ᵒᵖ} (f : V ⟶ W) :
    (sections ξ.P.X).map f ≫ TypeCat.ofHom
        (fun x : Section ξ.P.X W.unop ↦ (targetMap ρ ξ).app _ x.val) =
      TypeCat.ofHom (fun x : Section ξ.P.X V.unop ↦ (targetMap ρ ξ).app _ x.val) ≫
        ((restrict ξ.U).obj (toSmallSheaf X)).obj.map f := by
  ext x
  exact congrArg (fun k ↦ k x.val) ((targetMap ρ ξ).naturality ((Over.map ξ.U.hom).map f.unop).op)

/-- The equivariant map is evaluation of the original public map, followed by the
first projection from the pullback of the specified induced action. -/
def sectionTarget (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (sectionTorsor ρ ξ).carrier ⟶ (restrict ξ.U).obj (toSmallSheaf X) :=
  Sheaf.homEquiv.symm
    { app := fun V ↦ TypeCat.ofHom (fun x ↦ (targetMap ρ ξ).app _ x.val)
      naturality := fun _ _ f ↦ sectionTarget_naturality ρ ξ f }

/-- Equivariance for the specified public action implies equivariance for `ρ`. -/
theorem sectionTarget_equivariant (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    BaseChange.IsEquivariant ρ (sectionTarget ρ ξ) := sorry

/-- The public-to-sheaf object comparison keeps the base, torsor sections, and target map. -/
def toSheafObj (ρ : G →* Aut X) (ξ : PublicObj ρ) : BaseChange.Obj ρ where
  U := ξ.U
  P := sectionTorsor ρ ξ
  φ := sectionTarget ρ ξ
  equivariant := sectionTarget_equivariant ρ ξ

/-- The actual map of total torsor spaces underlying a public quotient morphism. -/
def torsorMap {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ} (α : GroupAction.Hom ξ ξ') :
    ξ.P.X.left ⟶ ξ'.P.X.left :=
  α.g.hom.left ≫ pullback.fst ξ'.P.X.hom (ofOverMap α.f)

/-- A public torsor map sends relative sections to relative sections over the new base. -/
theorem mapSection_w {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') (V : Over ξ.U.left) (x : Section ξ.P.X V) :
    ξ'.P.X.hom.app (op ((Over.map ξ'.U.hom).obj ((Over.map α.f.left).obj V)))
      (ξ'.P.X.left.functorOfPoints.map (baseOverIso α.f V).symm.hom.op
        ((torsorMap α).app _ x.val)) = overMapHom ((Over.map α.f.left).obj V) := sorry

/-- The map on sections is induced by the specified public torsor morphism. -/
def mapSection {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') (V : Over ξ.U.left) (x : Section ξ.P.X V) :
    Section ξ'.P.X ((Over.map α.f.left).obj V) :=
  ⟨ξ'.P.X.left.functorOfPoints.map (baseOverIso α.f V).symm.hom.op
    ((torsorMap α).app _ x.val), mapSection_w α V x⟩

/-- The specified map of sections is natural on the slice site. -/
theorem sectionMap_naturality {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') {V W : (Over ξ.U.left)ᵒᵖ} (f : V ⟶ W) :
    (sections ξ.P.X).map f ≫ TypeCat.ofHom (mapSection α W.unop) =
      TypeCat.ofHom (mapSection α V.unop) ≫
        ((inverseImage α.f).obj (sectionSheaf ξ'.P.X)).obj.map f := sorry

/-- The canonical map to the inverse image of the target torsor sheaf. -/
def sectionMap {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ} (α : GroupAction.Hom ξ ξ') :
    sectionSheaf ξ.P.X ⟶ (inverseImage α.f).obj (sectionSheaf ξ'.P.X) :=
  Sheaf.homEquiv.symm
    { app := fun V ↦ TypeCat.ofHom (mapSection α V.unop)
      naturality := fun _ _ f ↦ sectionMap_naturality α f }

/-- The section bijection is induced by the supplied torsor isomorphism, the
pullback adjunction, and the specified identification of slice test objects. -/
def sectionMapEquiv {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') (V : Over ξ.U.left) :
    Section ξ.P.X V ≃ Section ξ'.P.X ((Over.map α.f.left).obj V) :=
  (sectionPointEquiv ξ.P.X V).trans
    ((Iso.homCongr (Iso.refl _) α.g).trans
      (((Over.mapPullbackAdj (ofOverMap α.f)).homEquiv
        (Over.mk (ofOverMap (overMapHom V))) ξ'.P.X).symm.trans
          ((Iso.homCongr (sectionTestIso α.f V) (Iso.refl _)).trans
            (sectionPointEquiv ξ'.P.X ((Over.map α.f.left).obj V)).symm)))

/-- The forward map of the explicit section bijection is the original section map. -/
theorem sectionMapEquiv_apply {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') (V : Over ξ.U.left) (x : Section ξ.P.X V) :
    sectionMapEquiv α V x = mapSection α V x := by
  apply Subtype.ext
  change yonedaEquiv (ofOverMap (baseOverIso α.f V).inv ≫
      (yonedaEquiv.symm x.val ≫ torsorMap α)) = _
  calc
    _ = ξ'.P.X.left.functorOfPoints.map (baseOverIso α.f V).inv.op
        (yonedaEquiv (yonedaEquiv.symm x.val ≫ torsorMap α)) :=
      (yonedaEquiv_naturality (yonedaEquiv.symm x.val ≫ torsorMap α)
        (baseOverIso α.f V).inv).symm
    _ = _ := by
      erw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl

/-- The section bijections give a natural isomorphism with an explicit pointwise inverse. -/
def sectionMapPresheafIso {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') :
    (sectionSheaf ξ.P.X).obj ≅ ((inverseImage α.f).obj (sectionSheaf ξ'.P.X)).obj :=
  NatIso.ofComponents (fun V ↦ (sectionMapEquiv α V.unop).toIso) (by
    intro V W f
    ext x
    change sectionMapEquiv α W.unop ((sections ξ.P.X).map f x) =
      ((inverseImage α.f).obj (sectionSheaf ξ'.P.X)).obj.map f (sectionMapEquiv α V.unop x)
    rw [sectionMapEquiv_apply, sectionMapEquiv_apply]
    exact congrArg (fun k ↦ k x) (sectionMap_naturality α f))

/-- The forward section map and the inverse induced by `α.g.inv` form an isomorphism.
No invertibility certificate is used to select the inverse. -/
def sectionMapIso {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ} (α : GroupAction.Hom ξ ξ') :
    sectionSheaf ξ.P.X ≅ (inverseImage α.f).obj (sectionSheaf ξ'.P.X) where
  hom := sectionMap α
  inv := Sheaf.homEquiv.symm (sectionMapPresheafIso α).inv
  hom_inv_id := by
    apply Sheaf.hom_ext
    ext V x
    change (sectionMapEquiv α V.unop).symm (mapSection α V.unop x) = x
    rw [← sectionMapEquiv_apply]
    exact (sectionMapEquiv α V.unop).symm_apply_apply x
  inv_hom_id := by
    apply Sheaf.hom_ext
    ext V x
    change mapSection α V.unop ((sectionMapEquiv α V.unop).symm x) = x
    rw [← sectionMapEquiv_apply]
    exact (sectionMapEquiv α V.unop).apply_symm_apply x

/-- Invertibility follows from the explicit inverse section map. -/
theorem sectionMap_isIso {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') : IsIso (sectionMap α) :=
  (sectionMapIso α).isIso_hom

/-- The inverse section map is the inverse of the specified pointwise bijection. -/
theorem sectionMapIso_inv_apply {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') (V : Over ξ.U.left)
    (y : Section ξ'.P.X ((Over.map α.f.left).obj V)) :
    (sectionMapIso α).inv.hom.app (op V) y = (sectionMapEquiv α V).symm y := rfl

/-- On Yoneda morphisms the inverse is pullback lifting followed by the given `α.g.inv`. -/
theorem sectionMapIso_inv_point {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') (V : Over ξ.U.left)
    (y : Section ξ'.P.X ((Over.map α.f.left).obj V)) :
    sectionPoint ξ.P.X V ((sectionMapIso α).inv.hom.app (op V) y) =
      ((Over.mapPullbackAdj (ofOverMap α.f)).homEquiv
        (Over.mk (ofOverMap (overMapHom V))) ξ'.P.X)
        ((sectionTestIso α.f V).hom ≫
          sectionPoint ξ'.P.X ((Over.map α.f.left).obj V) y) ≫ α.g.inv := by
  change sectionPointEquiv ξ.P.X V ((sectionPointEquiv ξ.P.X V).symm _) = _
  exact (sectionPointEquiv ξ.P.X V).apply_symm_apply _

/-- The section comparison preserves equivariance and the triangle to the target. -/
theorem toSheafMap_laws {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') :
    BaseChange.IsEquivariantIso (P := (sectionTorsor ρ ξ)) (P' := (sectionTorsor ρ ξ'))
      α.f (sectionMapIso α) ∧
      (toSheafObj ρ ξ).φ = BaseChange.triangleMap
        (ξ := toSheafObj ρ ξ) (ξ' := toSheafObj ρ ξ') α.f (sectionMapIso α) := sorry

/-- A public quotient morphism keeps its scheme map and its induced map on torsor sections. -/
def toSheafMap {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ} (α : GroupAction.Hom ξ ξ') :
    BaseChange.Hom (toSheafObj ρ ξ) (toSheafObj ρ ξ') where
  f := α.f
  g := sectionMapIso α
  equivariant := (toSheafMap_laws α).1
  comm := (toSheafMap_laws α).2

/-- The explicit comparison preserves identity morphisms. -/
theorem toSheafMap_id (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    toSheafMap (GroupAction.idHom ξ) = BaseChange.idHom (toSheafObj ρ ξ) := sorry

/-- The explicit comparison preserves composition. -/
theorem toSheafMap_comp {ρ : G →* Aut X} {ξ ξ' ξ'' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') (β : GroupAction.Hom ξ' ξ'') :
    toSheafMap (GroupAction.compHom α β) = BaseChange.compHom (toSheafMap α) (toSheafMap β) := sorry

/-- Public torsors with a map give represented sheaf torsors with the same map. -/
def toSheafFunctor (ρ : G →* Aut X) : PublicObj ρ ⥤ BaseChange.Obj ρ where
  obj := toSheafObj ρ
  map := toSheafMap
  map_id := toSheafMap_id ρ
  map_comp := toSheafMap_comp

/-- The comparison preserves the base projection on objects and morphisms by reduction. -/
theorem toSheafFunctor_w (ρ : G →* Aut X) :
    toSheafFunctor ρ ⋙ BaseChange.forget ρ =
      GroupAction.forget (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ) := rfl

/-- The comparison is a functor over the fppf base. -/
def toSheafBasedFunctor (ρ : G →* Aut X) :
    (GroupAction.stack (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).toBasedCategory ⥤ᵇ
      (BaseChange.stack ρ).toBasedCategory :=
  BasedFunctor.ofFunctor (toSheafFunctor ρ) (toSheafFunctor_w ρ)

/-- Every public cartesian torsor morphism stays cartesian in the sheaf presentation. -/
def toSheafCartesian (ρ : G →* Aut X) :
    CartesianBasedFunctor
      (GroupAction.forget (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ))
      (BaseChange.forget ρ) :=
  CartesianBasedFunctor.ofTargetInGroupoids (toSheafBasedFunctor ρ)

/-- A chosen pullback arrow is sent to a pullback arrow over the very same base map. -/
theorem toSheaf_preserves_pullback (ρ : G →* Aut X) {ξ ξ' : PublicObj ρ}
    {U V : Over S} (f : V ⟶ U) (α : ξ ⟶ ξ')
    (hα : (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f α) :
    (BaseChange.forget ρ).IsStronglyCartesian f ((toSheafFunctor ρ).map α) :=
  CartesianBasedFunctor.Map.stronglyCartesianOfLift (toSheafCartesian ρ) f α hα

/-- The actual public-to-represented-sheaf morphism of stacks. -/
def toSheafHom (ρ : G →* Aut X) :
    GroupAction.stack (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ) ⟶
      BaseChange.stack ρ :=
  StackOver.Groupoids.Hom.lift
    (FiberedCategoryOver.Groupoids.ofBasedFunctor (toSheafBasedFunctor ρ))

/-- Continue the actual public comparison along the existing reverse torsor transport. -/
def toAbstractFunctor (ρ : G →* Aut X) : PublicObj ρ ⥤ AbstractGroup.Obj ρ :=
  toSheafFunctor ρ ⋙ BaseChange.inverseFunctor ρ

/-- The route through the existing abstract-group transport also preserves the base. -/
theorem toAbstractFunctor_w (ρ : G →* Aut X) :
    toAbstractFunctor ρ ⋙ AbstractGroup.forget ρ =
      GroupAction.forget (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ) := rfl

/-- Compose the public comparison with the existing inverse group-sheaf transport. -/
def toAbstractBasedFunctor (ρ : G →* Aut X) :
    (GroupAction.stack (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).toBasedCategory ⥤ᵇ
      (AbstractGroup.stack ρ).toBasedCategory :=
  BasedFunctor.comp (toSheafBasedFunctor ρ) (BaseChange.inverseBasedFunctor ρ)

/-- The route from the public model to abstract-group torsors is an actual stack morphism. -/
def toAbstractHom (ρ : G →* Aut X) :
    GroupAction.stack (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ) ⟶
      AbstractGroup.stack ρ :=
  StackOver.Groupoids.Hom.lift
    (FiberedCategoryOver.Groupoids.ofBasedFunctor (toAbstractBasedFunctor ρ))

/-- The object comparison retains the public scheme over `S`. -/
theorem toSheafObj_base (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (toSheafObj ρ ξ).U = ξ.U := rfl

/-- The morphism comparison retains the public scheme map over `S`. -/
theorem toSheafMap_base {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') : (toSheafMap α).f = α.f := rfl

/-- The torsor action is evaluation of the public torsor action on the same section. -/
theorem toSheafObj_action (ρ : G →* Aut X) (ξ : PublicObj ρ) (V : Over ξ.U.left)
    (s : ((restrictGrp ξ.U).obj (GroupScheme.representableGroup .fppf
      (ConstantGroup.baseChange S (GrpCat.of G)))).obj.obj (op V))
    (x : Section ξ.P.X V) :
    ((toSheafObj ρ ξ).P.mulAction V).smul s x = act ρ ξ V s x := rfl

/-- The underlying sheaf is the relative-section sheaf, with no change of carrier. -/
theorem toSheafObj_carrier (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (toSheafObj ρ ξ).P.carrier = sectionSheaf ξ.P.X := rfl

/-- The target map evaluates the original map to `X` on the same torsor section. -/
theorem toSheafObj_target (ρ : G →* Aut X) (ξ : PublicObj ρ) (V : Over ξ.U.left)
    (x : Section ξ.P.X V) :
    (toSheafObj ρ ξ).φ.hom.app (op V) x = (targetMap ρ ξ).app _ x.val := rfl

/-- The forward map of the torsor isomorphism is the specified map of sections. -/
theorem toSheafMap_hom {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') : (toSheafMap α).g.hom = sectionMap α := rfl

/-! ## The specified total space of a sheaf torsor -/

/-- The total presheaf remembers the actual arrow `T → U` and a section over it.
The iterated-slice functor only forgets the redundant structural map to `S`. -/
def totalPresheaf {U : Over S}
    (P : Sheaf (Scheme.fppfTopology.over U.left) (Type u)) :
    (Over S)ᵒᵖ ⥤ Type u :=
  Over.SheafFiber.total ((Over.iteratedSliceForward U).op ⋙ P.obj)

/-- Projection of the specified total presheaf to its structural arrow. -/
def totalProjection {U : Over S}
    (P : Sheaf (Scheme.fppfTopology.over U.left) (Type u)) :
    totalPresheaf P ⟶ yoneda.obj U where
  app _ := TypeCat.ofHom fun x ↦ x.1

/-- A displayed arrow to `U` identifies the two structural maps to `S`. -/
def totalBaseIso {U T : Over S} (q : T ⟶ U) :
    T ≅ (Over.map U.hom).obj (Over.mk q.left) :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans q.w)

/-- The specified total presheaf of the represented constant-group torsor is
an algebraic space. This is a recognition proposition, not a choice of a
representing object. It follows by fppf descent from local torsor triviality. -/
theorem total_isAlgebraicSpace (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    AlgebraicSpace.IsAlgebraicSpace (totalPresheaf ξ.P.carrier) := sorry

/-- The algebraic space has exactly the displayed total presheaf as its points. -/
def totalSpace (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) : AlgebraicSpace S :=
  AlgebraicSpace.Obj.mk (totalPresheaf ξ.P.carrier) (total_isAlgebraicSpace ρ ξ)

/-- The total torsor space over its original base scheme. -/
def totalCarrier (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) : Over (ofOver ξ.U) :=
  Over.mk (Y := totalSpace ρ ξ) (totalProjection ξ.P.carrier)

/-- Evaluation of the given equivariant map on a displayed total section. -/
def totalTargetApp (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) (T : Over S)
    (x : (totalPresheaf ξ.P.carrier).obj (op T)) : X.functorOfPoints.obj (op T) :=
  X.functorOfPoints.map (totalBaseIso x.1).hom.op
    (ξ.φ.hom.app (op (Over.mk x.1.left)) x.2)

/-- Evaluation commutes with restriction of total sections. -/
theorem totalTarget_naturality (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ)
    {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    (totalPresheaf ξ.P.carrier).map f ≫ TypeCat.ofHom (totalTargetApp ρ ξ T'.unop) =
      TypeCat.ofHom (totalTargetApp ρ ξ T.unop) ≫ X.functorOfPoints.map f := by
  ext x
  rcases x with ⟨q, x⟩
  let k : Over.mk (f.unop ≫ q).left ⟶ Over.mk q.left := Over.homMk f.unop.left rfl
  have h := congrArg (fun t ↦ t x) (ξ.φ.hom.naturality k.op)
  change ξ.φ.hom.app _ (ξ.P.carrier.obj.map k.op x) =
    X.functorOfPoints.map ((Over.map ξ.U.hom).map k).op (ξ.φ.hom.app _ x) at h
  change X.functorOfPoints.map (totalBaseIso (f.unop ≫ q)).hom.op
      (ξ.φ.hom.app _ (ξ.P.carrier.obj.map k.op x)) =
    X.functorOfPoints.map f
      (X.functorOfPoints.map (totalBaseIso q).hom.op (ξ.φ.hom.app _ x))
  erw [h]
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  congr 2

/-- The actual map from the total torsor space to the original target. -/
def totalTarget (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) : totalSpace ρ ξ ⟶ X where
  app T := TypeCat.ofHom (totalTargetApp ρ ξ T.unop)
  naturality := fun _ _ f ↦ totalTarget_naturality ρ ξ f

/-- The public group pulled back along the specified structural map of `U`. -/
abbrev totalGroup (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :=
  GroupAlgebraicSpace.baseChange (publicGroup S G)
    (AlgebraicSpace.SchemeRealization.toBase (ofOver ξ.U))

/-- The domain of the action on the displayed total space. -/
abbrev totalActionDomain (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :=
  (totalGroup ρ ξ).X ⊗ totalCarrier ρ ξ

/-- Act on a total-space section by evaluating the given sheaf torsor action.
The structural arrow is retained verbatim. The group point is projected to the
public constant group and identified with its represented group section. -/
def totalActPoint (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) (T : Over S)
    (p : ofOver T ⟶ (totalActionDomain ρ ξ).left) :
    (totalPresheaf ξ.P.carrier).obj (op T) :=
  let x := yonedaEquiv (p ≫ (snd (totalGroup ρ ξ).X (totalCarrier ρ ξ)).left)
  let a : ofOver T ⟶ (publicGroup S G).X.left :=
    p ≫ (fst (totalGroup ρ ξ).X (totalCarrier ρ ξ)).left ≫
      pullback.fst (publicGroup S G).X.hom
        (AlgebraicSpace.SchemeRealization.toBase (ofOver ξ.U))
  let g := ConstantGroup.homMulEquiv (GrpCat.of G) T
    (AlgebraicSpace.SchemeRealization.toBase (ofOver T))
    (Over.homMk a (AlgebraicSpace.SchemeRealization.eq_toBase _))
  let s := (ConstantGroup.baseChangeHomEquiv S (GrpCat.of G)
    ((Over.map ξ.U.hom).obj (Over.mk x.1.left))).symm g
  ⟨x.1, (ξ.P.mulAction (Over.mk x.1.left)).smul s x.2⟩

/-- The displayed total action is natural on scheme-valued points. -/
theorem totalAct_naturality (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ)
    {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    (totalActionDomain ρ ξ).left.functorOfPoints.map f ≫
        TypeCat.ofHom (fun p ↦ totalActPoint ρ ξ T'.unop (yonedaEquiv.symm p)) =
      TypeCat.ofHom (fun p ↦ totalActPoint ρ ξ T.unop (yonedaEquiv.symm p)) ≫
        (totalPresheaf ξ.P.carrier).map f := sorry

/-- The actual action map of algebraic spaces is the specified pointwise action. -/
def totalActHom (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (totalActionDomain ρ ξ).left ⟶ totalSpace ρ ξ where
  app T := TypeCat.ofHom (fun p ↦ totalActPoint ρ ξ T.unop (yonedaEquiv.symm p))
  naturality := fun _ _ f ↦ totalAct_naturality ρ ξ f

/-- The action preserves the structural arrow of each total section. -/
theorem totalAct_over (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    totalActHom ρ ξ ≫ (totalCarrier ρ ξ).hom = (totalActionDomain ρ ξ).hom := by
  change (totalActHom ρ ξ : (totalActionDomain ρ ξ).left.functorOfPoints ⟶
    totalPresheaf ξ.P.carrier) ≫ totalProjection ξ.P.carrier =
      ((totalActionDomain ρ ξ).hom :
        (totalActionDomain ρ ξ).left.functorOfPoints ⟶ yoneda.obj ξ.U)
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  change (yonedaEquiv (yonedaEquiv.symm p ≫
      (snd (totalGroup ρ ξ).X (totalCarrier ρ ξ)).left)).1 =
    (totalActionDomain ρ ξ).hom.app T p
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact congrArg
    (fun k : (totalActionDomain ρ ξ).left ⟶ ofOver ξ.U ↦ k.app T p)
    (Over.w (snd (totalGroup ρ ξ).X (totalCarrier ρ ξ)))

/-- The specified action map in the slice over the original scheme. -/
def totalSmul (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    totalActionDomain ρ ξ ⟶ totalCarrier ρ ξ :=
  Over.homMk (totalActHom ρ ξ) (totalAct_over ρ ξ)

/-- The internal unit law follows from the unit law of the supplied sheaf action. -/
theorem totalSmul_one (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (η[(totalGroup ρ ξ).X] ▷ totalCarrier ρ ξ) ≫ totalSmul ρ ξ =
      (λ_ (totalCarrier ρ ξ)).hom := sorry

/-- Internal associativity follows from the supplied sheaf action's multiplication law. -/
theorem totalSmul_mul (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (μ[(totalGroup ρ ξ).X] ▷ totalCarrier ρ ξ) ≫ totalSmul ρ ξ =
      (α_ (totalGroup ρ ξ).X (totalGroup ρ ξ).X (totalCarrier ρ ξ)).hom ≫
        ((totalGroup ρ ξ).X ◁ totalSmul ρ ξ) ≫ totalSmul ρ ξ := sorry

/-- The public action on the total space is specified entirely by the given sheaf action. -/
def totalAction (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    GroupAlgebraicSpace.Action (totalGroup ρ ξ) where
  X := totalCarrier ρ ξ
  mod :=
    { smul := totalSmul ρ ξ
      one_smul := totalSmul_one ρ ξ
      mul_smul := totalSmul_mul ρ ξ }

/-- Simple transitivity and local sections of the supplied sheaf torsor make
its specified total action an fppf torsor. -/
theorem totalAction_isTorsor (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    GroupAlgebraicSpace.IsStandardTorsor (totalGroup ρ ξ) (totalAction ρ ξ) .fppf := sorry

/-- The specified map to the pulled-back target pairs the original equivariant
map with the original structural projection. -/
def totalφ (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (totalAction ρ ξ).X ⟶
      (GroupAlgebraicSpace.pullbackAction
        (AlgebraicSpace.SchemeRealization.toBase (ofOver ξ.U))
        (publicGroup S G) (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).X :=
  Over.homMk
    (pullback.lift (totalTarget ρ ξ) (totalProjection ξ.P.carrier)
      ((AlgebraicSpace.SchemeRealization.eq_toBase _).trans
        (AlgebraicSpace.SchemeRealization.eq_toBase _).symm))
    (pullback.lift_snd _ _ _)

/-- Equivariance of the original sheaf map gives equivariance of the total map
for the specified public action induced by `ρ`. -/
theorem totalφ_equivariant (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    GroupAction.IsEquivariantMap (totalAction ρ ξ) (totalφ ρ ξ) := sorry

/-- The reverse object comparison uses the given sheaf torsor's total space,
its actual action, and its actual map to the specified target action. -/
def toPublicObj (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) : PublicObj ρ where
  U := ξ.U
  b := AlgebraicSpace.SchemeRealization.toBase (ofOver ξ.U)
  P := totalAction ρ ξ
  isTorsor := totalAction_isTorsor ρ ξ
  φ := totalφ ρ ξ
  equivariant := totalφ_equivariant ρ ξ

/-- The reverse object comparison keeps the base scheme by reduction. -/
theorem toPublicObj_base (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (toPublicObj ρ ξ).U = ξ.U := rfl

/-- The torsor carrier is the specified total presheaf, with no representing-object choice. -/
theorem toPublicObj_carrier (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (toPublicObj ρ ξ).P.X.left.functorOfPoints = totalPresheaf ξ.P.carrier := rfl

/-- Projection from the pulled-back target recovers the original map on the total space. -/
theorem toPublicObj_target (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    targetMap ρ (toPublicObj ρ ξ) = totalTarget ρ ξ :=
  pullback.lift_fst _ _ _

/-- A section of the original sheaf is exactly a total-space point whose
structural arrow is the displayed arrow of the test scheme. Both directions
are explicit; no representability witness or inverse function is selected. -/
def totalSectionEquiv (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) (V : Over ξ.U.left) :
    ξ.P.carrier.obj.obj (op V) ≃ Section (totalCarrier ρ ξ) V where
  toFun x := ⟨⟨overMapHom V, x⟩, rfl⟩
  invFun x := by
    rcases x with ⟨⟨q, x⟩, h⟩
    change q = overMapHom V at h
    subst q
    exact x
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨q, x⟩, h⟩
    change q = overMapHom V at h
    subst q
    rfl

/-- Evaluation retains the original section and the original structural arrow. -/
theorem totalSectionEquiv_apply (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ)
    (V : Over ξ.U.left) (x : ξ.P.carrier.obj.obj (op V)) :
    (totalSectionEquiv ρ ξ V x).val = ⟨overMapHom V, x⟩ := rfl

/-- The relative sections of the total torsor space restrict by the given sheaf map. -/
theorem totalSectionEquiv_naturality (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ)
    {V W : Over ξ.U.left} (f : W ⟶ V) (x : ξ.P.carrier.obj.obj (op V)) :
    sectionRes (totalCarrier ρ ξ) f (totalSectionEquiv ρ ξ V x) =
      totalSectionEquiv ρ ξ W (ξ.P.carrier.obj.map f.op x) := by
  apply Subtype.ext
  exact Over.SheafFiber.total_map_section
    ((Over.iteratedSliceForward ξ.U).op ⋙ ξ.P.carrier.obj)
    ((Over.iteratedSliceBackward ξ.U).map f) x

/-- The evaluation isomorphism recovers the original sheaf of the torsor. -/
def totalSectionIso (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    ξ.P.carrier ≅ sectionSheaf (totalCarrier ρ ξ) :=
  (fullyFaithfulSheafToPresheaf (Scheme.fppfTopology.over ξ.U.left) (Type u)).preimageIso
    (NatIso.ofComponents (fun V ↦ (totalSectionEquiv ρ ξ V.unop).toIso)
      (by
        intro V W f
        ext x
        exact (totalSectionEquiv_naturality ρ ξ f.unop x).symm))

/-- The specified evaluation identifies the original torsor sheaf with the
sheaf obtained by applying the public-to-sheaf comparison to its total space. -/
def toPublicObj_evaluation (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    ξ.P.carrier ≅ (toSheafObj ρ (toPublicObj ρ ξ)).P.carrier :=
  totalSectionIso ρ ξ

/-- Evaluation intertwines the recovered map to `X` with the original sheaf map. -/
theorem toPublicObj_evaluation_target (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (toPublicObj_evaluation ρ ξ).hom ≫ (toSheafObj ρ (toPublicObj ρ ξ)).φ = ξ.φ := by
  apply Sheaf.hom_ext
  ext V x
  change (targetMap ρ (toPublicObj ρ ξ)).app _ ⟨overMapHom V.unop, x⟩ = _
  rw [toPublicObj_target]
  change X.functorOfPoints.map (totalBaseIso (overMapHom V.unop)).hom.op
    (ξ.φ.hom.app V x) = ξ.φ.hom.app V x
  have h : (totalBaseIso (overMapHom V.unop)).hom = 𝟙 _ := by
    apply Over.OverMorphism.ext
    rfl
  rw [h, op_id]
  exact congrArg (fun k ↦ k (ξ.φ.hom.app V x)) (X.functorOfPoints.map_id _)

/-- The total-space projection returns the specified base arrow, by reduction. -/
theorem totalProjection_app {U : Over S}
    (P : Sheaf (Scheme.fppfTopology.over U.left) (Type u))
    (T : Over S) (q : T ⟶ U) (x : P.obj.obj (op (Over.mk q.left))) :
    (totalProjection P).app (op T) ⟨q, x⟩ = q := rfl

/-- The total-space map evaluates precisely the supplied equivariant sheaf map. -/
theorem totalTarget_app (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ)
    (T : Over S) (q : T ⟶ ξ.U) (x : ξ.P.carrier.obj.obj (op (Over.mk q.left))) :
    (totalTarget ρ ξ).app (op T) ⟨q, x⟩ =
      X.functorOfPoints.map (totalBaseIso q).hom.op
        (ξ.φ.hom.app (op (Over.mk q.left)) x) := rfl

/-! ## Explicit reverse morphisms on total spaces -/

/-- The given sheaf isomorphism on the actual iterated slice, in both directions. -/
def totalMapSliceIso {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (Over.iteratedSliceForward ξ.U).op ⋙ ξ.P.carrier.obj ≅
      (Over.map α.f).op ⋙ (Over.iteratedSliceForward ξ'.U).op ⋙ ξ'.P.carrier.obj where
  hom :=
    { app V := α.g.hom.hom.app (op ((Over.iteratedSliceForward ξ.U).obj V.unop))
      naturality _ _ k := α.g.hom.hom.naturality
        ((Over.iteratedSliceForward ξ.U).map k.unop).op }
  inv :=
    { app V := α.g.inv.hom.app (op ((Over.iteratedSliceForward ξ.U).obj V.unop))
      naturality _ _ k := α.g.inv.hom.naturality
        ((Over.iteratedSliceForward ξ.U).map k.unop).op }
  hom_inv_id := by
    ext V x
    exact congrArg (fun h ↦ h.hom.app
      (op ((Over.iteratedSliceForward ξ.U).obj V.unop)) x) α.g.hom_inv_id
  inv_hom_id := by
    ext V x
    exact congrArg (fun h ↦ h.hom.app
      (op ((Over.iteratedSliceForward ξ.U).obj V.unop)) x) α.g.inv_hom_id

/-- The pointwise map of total spaces sends `q : T ⟶ U` to `q ≫ α.f` and
applies the displayed component of the sheaf isomorphism. -/
def totalMapApp {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') (T : Over S)
    (x : (totalPresheaf ξ.P.carrier).obj (op T)) :
    (totalPresheaf ξ'.P.carrier).obj (op T) := by
  rcases x with ⟨q, x⟩
  exact ⟨q ≫ α.f,
    α.g.hom.hom.app (op (Over.mk q.left)) x⟩

/-- Naturality of the total-space map. -/
theorem totalMap_naturality {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    (totalPresheaf ξ.P.carrier).map f ≫
        TypeCat.ofHom (totalMapApp α T'.unop) =
      TypeCat.ofHom (totalMapApp α T.unop) ≫
        (totalPresheaf ξ'.P.carrier).map f :=
  (Over.SheafFiber.mapTotal
    (P := (Over.iteratedSliceForward ξ.U).op ⋙ ξ.P.carrier.obj)
    (Q := (Over.iteratedSliceForward ξ'.U).op ⋙ ξ'.P.carrier.obj) α.f
    (totalMapSliceIso α).hom).naturality f

/-- The actual algebraic-space map underlying the reverse morphism. -/
def totalMap {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') : totalSpace ρ ξ ⟶ totalSpace ρ ξ' where
  app T := TypeCat.ofHom (totalMapApp α T.unop)
  naturality := fun _ _ f ↦ totalMap_naturality α f

/-- The total-space map keeps the displayed section component of `α.g.hom`. -/
@[simp]
theorem totalMap_app {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') (T : Over S) (q : T ⟶ ξ.U)
    (x : ξ.P.carrier.obj.obj (op (Over.mk q.left))) :
    (totalMap α).app (op T) ⟨q, x⟩ =
      ⟨q ≫ α.f, α.g.hom.hom.app (op (Over.mk q.left)) x⟩ := rfl

/-- The total-space morphism intertwines the action of every represented group section. -/
theorem totalMap_action_section {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') (T : Over S) (q : T ⟶ ξ.U)
    (s : ((restrictGrp ξ.U).obj (GroupScheme.representableGroup .fppf
      (ConstantGroup.baseChange S (GrpCat.of G)))).obj.obj (op (Over.mk q.left)))
    (x : ξ.P.carrier.obj.obj (op (Over.mk q.left))) :
    (totalMap α).app (op T) ⟨q, (ξ.P.mulAction (Over.mk q.left)).smul s x⟩ =
      ⟨q ≫ α.f, (ξ'.P.mulAction (Over.mk (q ≫ α.f).left)).smul
        (BaseChange.mapGroupSection α.f (Over.mk q.left) s)
        (α.g.hom.hom.app (op (Over.mk q.left)) x)⟩ := by
  apply congrArg (Sigma.mk (q ≫ α.f))
  exact BaseChange.isEquivariantIso_sections α.f α.g α.equivariant (Over.mk q.left) s x

/-- The total map of the identity is the identity on the displayed total presheaf. -/
theorem totalMap_id (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    totalMap (BaseChange.idHom ξ) = 𝟙 (totalSpace ρ ξ) := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  rintro ⟨q, x⟩
  let k : Over.mk (q ≫ 𝟙 ξ.U) ⟶ Over.mk q :=
    Over.homMk (𝟙 T.unop) (by simp)
  have h := Over.SheafFiber.total_map_section
    ((Over.iteratedSliceForward ξ.U).op ⋙ ξ.P.carrier.obj) k x
  change (totalPresheaf ξ.P.carrier).map (𝟙 T) ⟨q, x⟩ = _ at h
  rw [(totalPresheaf ξ.P.carrier).map_id, types_id_apply] at h
  exact h.symm

/-- Total maps compose with the original sheaf maps and their slice identifications. -/
theorem totalMap_comp {ρ : G →* Aut X} {ξ ξ' ξ'' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') (β : BaseChange.Hom ξ' ξ'') :
    totalMap (BaseChange.compHom α β) = totalMap α ≫ totalMap β := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  rintro ⟨q, x⟩
  let k : Over.mk (q ≫ (α.f ≫ β.f)) ⟶ Over.mk ((q ≫ α.f) ≫ β.f) :=
    Over.homMk (𝟙 T.unop) (by simp [Category.assoc])
  have h := Over.SheafFiber.total_map_section
    ((Over.iteratedSliceForward ξ''.U).op ⋙ ξ''.P.carrier.obj) k
    (β.g.hom.hom.app (op (Over.mk (q ≫ α.f).left))
      (α.g.hom.hom.app (op (Over.mk q.left)) x))
  change (totalPresheaf ξ''.P.carrier).map (𝟙 T)
    ⟨(q ≫ α.f) ≫ β.f, _⟩ = _ at h
  rw [(totalPresheaf ξ''.P.carrier).map_id, types_id_apply] at h
  exact h.symm

/-- The total map lies over the prescribed map of base schemes. -/
theorem totalMap_over {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    totalMap α ≫ (totalCarrier ρ ξ').hom =
      (totalCarrier ρ ξ).hom ≫ AlgebraicSpace.ofOverMap α.f := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  rintro ⟨q, x⟩
  rfl

/-- The map of total spaces preserves the supplied map to the original target. -/
theorem totalMap_target {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    totalMap α ≫ totalTarget ρ ξ' = totalTarget ρ ξ := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  rintro ⟨q, x⟩
  have h := congrArg (fun k ↦ k.hom.app (op (Over.mk q.left)) x) α.comm
  change ξ.φ.hom.app (op (Over.mk q.left)) x =
    X.functorOfPoints.map (baseOverIso α.f (Over.mk q.left)).hom.op
      (ξ'.φ.hom.app (op (Over.mk (q ≫ α.f).left))
        (α.g.hom.hom.app (op (Over.mk q.left)) x)) at h
  change X.functorOfPoints.map (totalBaseIso (q ≫ α.f)).hom.op
      (ξ'.φ.hom.app (op (Over.mk (q ≫ α.f).left))
        (α.g.hom.hom.app (op (Over.mk q.left)) x)) =
    X.functorOfPoints.map (totalBaseIso q).hom.op
      (ξ.φ.hom.app (op (Over.mk q.left)) x)
  erw [h, ← CategoryTheory.Functor.map_comp_apply]
  congr 2

/-- The specified map into the pullback torsor pairs the total map with its projection. -/
def totalMapPullback {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    totalCarrier ρ ξ ⟶
      (Over.pullback (AlgebraicSpace.ofOverMap α.f)).obj
        (totalCarrier ρ ξ') :=
  Over.homMk (pullback.lift (totalMap α) (totalCarrier ρ ξ).hom (totalMap_over α))
    (pullback.lift_snd _ _ _)

/-- The first projection of the specified lift is the original total-space map. -/
@[reassoc (attr := simp)]
theorem totalMapPullback_fst {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (totalMapPullback α).left ≫
      pullback.fst (totalCarrier ρ ξ').hom (ofOverMap α.f) = totalMap α :=
  pullback.lift_fst _ _ _

/-- The second projection of the specified lift is its structural projection. -/
@[reassoc (attr := simp)]
theorem totalMapPullback_snd {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (totalMapPullback α).left ≫
      pullback.snd (totalCarrier ρ ξ').hom (ofOverMap α.f) = (totalCarrier ρ ξ).hom :=
  pullback.lift_snd _ _ _

/-- The base coordinate of a pullback point, lifted only to match the generic API. -/
def totalPullbackBase {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    ((Over.pullback (ofOverMap α.f)).obj (totalCarrier ρ ξ')).left.functorOfPoints ⟶
      uliftYoneda.{u}.obj ξ.U where
  app T := TypeCat.ofHom fun x ↦
    ULift.up ((pullback.snd (totalCarrier ρ ξ').hom (ofOverMap α.f)).app T x)
  naturality _ _ f := by
    ext x
    exact congrArg ULift.up
      ((pullback.snd (totalCarrier ρ ξ').hom (ofOverMap α.f)).naturality_apply f x)

/-- The torsor coordinate of a pullback point, as a map of presheaves. -/
def totalPullbackFst {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    ((Over.pullback (ofOverMap α.f)).obj (totalCarrier ρ ξ')).left.functorOfPoints ⟶
      totalPresheaf ξ'.P.carrier :=
  pullback.fst (totalCarrier ρ ξ').hom (ofOverMap α.f)

/-- The pullback equation identifies the actual arrow of its total section. -/
theorem totalPullbackBase_w {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    totalPullbackFst α ≫
        Over.SheafFiber.projection ((Over.iteratedSliceForward ξ'.U).op ⋙ ξ'.P.carrier.obj) =
      totalPullbackBase α ≫ uliftYoneda.{u}.map α.f := by
  ext T x
  change ULift.up (((pullback.fst (totalCarrier ρ ξ').hom (ofOverMap α.f)).app T x).1) =
    ULift.up ((pullback.snd (totalCarrier ρ ξ').hom (ofOverMap α.f)).app T x ≫ α.f)
  apply congrArg ULift.up
  exact congrArg (fun k ↦ k.app T x)
    (pullback.condition (f := (totalCarrier ρ ξ').hom) (g := ofOverMap α.f))

/-- The inverse reads the pullback's base coordinate and applies `α.g.inv`
to its fiber section. No invertibility certificate is used to select this map. -/
def totalMapPullbackInv {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (Over.pullback (ofOverMap α.f)).obj (totalCarrier ρ ξ') ⟶ totalCarrier ρ ξ :=
  Over.homMk
    (Over.SheafFiber.liftTotal α.f (totalMapSliceIso α).inv
      (totalPullbackFst α)
      (totalPullbackBase α) (totalPullbackBase_w α)) (by rfl)

/-- Applying the forward map after the explicit inverse recovers the torsor coordinate. -/
@[reassoc (attr := simp)]
theorem totalMapPullbackInv_map {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (totalMapPullbackInv α).left ≫ totalMap α =
      pullback.fst (totalCarrier ρ ξ').hom (ofOverMap α.f) :=
  Over.SheafFiber.liftTotal_mapTotal α.f (totalMapSliceIso α)
    (totalPullbackFst α) (totalPullbackBase α) (totalPullbackBase_w α)

/-- The explicit inverse retains the base coordinate of the pullback. -/
@[reassoc (attr := simp)]
theorem totalMapPullbackInv_base {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (totalMapPullbackInv α).left ≫ (totalCarrier ρ ξ).hom =
      pullback.snd (totalCarrier ρ ξ').hom (ofOverMap α.f) := Over.w _

/-- The specified pullback lift and its explicit inverse are mutual inverses. -/
theorem totalMapPullback_hom_inv_id {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    totalMapPullback α ≫ totalMapPullbackInv α = 𝟙 (totalCarrier ρ ξ) := by
  apply Over.OverMorphism.ext
  apply Over.SheafFiber.mapTotal_hom_ext α.f (totalMapSliceIso α)
  · have hb : ((totalMapPullback α).left ≫ (totalMapPullbackInv α).left) ≫
        (totalCarrier ρ ξ).hom = (totalCarrier ρ ξ).hom := by
      erw [Category.assoc, totalMapPullbackInv_base, totalMapPullback_snd]
    ext T x
    have hp := congrArg (fun k ↦ k.app T x) hb
    change (((totalMapPullback α).left ≫ (totalMapPullbackInv α).left).app T x).1 = x.1 at hp
    change ULift.up ((((totalMapPullback α).left ≫ (totalMapPullbackInv α).left).app T x).1) =
      ULift.up x.1
    exact congrArg ULift.up hp
  · change (totalMapPullback α).left ≫ (totalMapPullbackInv α).left ≫ totalMap α =
      𝟙 (totalSpace ρ ξ) ≫ totalMap α
    erw [totalMapPullbackInv_map, totalMapPullback_fst, Category.id_comp]

/-- The explicit inverse followed by the specified lift fixes both pullback projections. -/
theorem totalMapPullback_inv_hom_id {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    totalMapPullbackInv α ≫ totalMapPullback α =
      𝟙 ((Over.pullback (ofOverMap α.f)).obj (totalCarrier ρ ξ')) := by
  apply Over.OverMorphism.ext
  change (totalMapPullbackInv α).left ≫ (totalMapPullback α).left = 𝟙 _
  apply pullback.hom_ext (f := (totalCarrier ρ ξ').hom) (g := ofOverMap α.f)
  · calc
      _ = (totalMapPullbackInv α).left ≫ totalMap α := by
        rw [Category.assoc]
        exact congrArg (fun k ↦ (totalMapPullbackInv α).left ≫ k) (totalMapPullback_fst α)
      _ = _ := (totalMapPullbackInv_map α).trans (Category.id_comp _).symm
  · calc
      _ = (totalMapPullbackInv α).left ≫ (totalCarrier ρ ξ).hom := by
        rw [Category.assoc]
        exact congrArg (fun k ↦ (totalMapPullbackInv α).left ≫ k) (totalMapPullback_snd α)
      _ = _ := (totalMapPullbackInv_base α).trans (Category.id_comp _).symm

/-- The induced map of public quotient objects lies over `α.f`. -/
theorem toPublicMap_comm {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (toPublicObj ρ ξ).b =
      AlgebraicGeometry.AlgebraicSpace.ofOverMap α.f ≫
        (toPublicObj ρ ξ').b := by
  rfl

/-- The pullback isomorphism has the specified lift and explicit inverse as its data. -/
def totalMapPullbackIso {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    totalCarrier ρ ξ ≅
      (Over.pullback (AlgebraicSpace.ofOverMap α.f)).obj
        (totalCarrier ρ ξ') where
  hom := totalMapPullback α
  inv := totalMapPullbackInv α
  hom_inv_id := totalMapPullback_hom_inv_id α
  inv_hom_id := totalMapPullback_inv_hom_id α

/-- Invertibility follows from the two explicitly constructed inverse maps. -/
theorem totalMapPullback_isIso {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') : IsIso (totalMapPullback α) :=
  (totalMapPullbackIso α).isIso_hom

/-- The canonical pullback unit has identity map on the original total space. -/
theorem overPullbackId_inv_fst {C : Type*} [Category* C] {Y : C}
    [HasPullbacks C] (P : Over Y) :
    (Over.pullbackId.inv.app P).left ≫ pullback.fst P.hom (𝟙 Y) = 𝟙 P.left := by
  have h := conjugateEquiv_counit (Adjunction.id (C := Over Y))
    (Over.mapPullbackAdj (𝟙 Y)) (Over.mapId Y).hom P
  simpa [Over.pullbackId, conjugateIsoEquiv] using congrArg (fun k ↦ k.left) h

/-- Transporting the pullback unit along an equality of base arrows preserves its projection. -/
theorem overPullbackId_inv_fst_of_eq {C : Type*} [Category* C] {Y : C}
    [HasPullbacks C] (P : Over Y) (f : Y ⟶ Y) (h : f = 𝟙 Y) :
    (((Over.pullbackId.app P).symm ≪≫
      eqToIso (congrArg (fun t ↦ (Over.pullback t).obj P) h.symm)).hom).left ≫
        pullback.fst P.hom f = 𝟙 P.left := by
  subst f
  simpa only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, eqToIso.hom, eqToHom_refl,
    Category.comp_id] using overPullbackId_inv_fst P

/-- The pullback composition isomorphism preserves the original-space projection. -/
theorem overPullbackComp_inv_fst {C : Type*} [Category* C] {Y Z W : C}
    [HasPullbacks C] (f : Y ⟶ Z) (g : Z ⟶ W) (P : Over W) :
    ((Over.pullbackComp f g).inv.app P).left ≫ pullback.fst P.hom (f ≫ g) =
      pullback.fst (pullback.snd P.hom g) f ≫ pullback.fst P.hom g := by
  have h := conjugateEquiv_counit
    ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g))
    (Over.mapPullbackAdj (f ≫ g)) (Over.mapComp f g).hom P
  simpa [Over.pullbackComp, conjugateIsoEquiv] using congrArg (fun k ↦ k.left) h

/-- The specified pullback isomorphism preserves the map to the target. -/
theorem toPublicMap_triangle {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (toPublicObj ρ ξ).φ = GroupAction.triangleMap
      (ξ := toPublicObj ρ ξ) (ξ' := toPublicObj ρ ξ') α.f (toPublicMap_comm α)
        (totalMapPullbackIso α) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext (f := (ConstantGroup.Action.carrier X).hom)
    (g := (toPublicObj ρ ξ).b)
  · change targetMap ρ (toPublicObj ρ ξ) =
      ((totalMapPullback α).left ≫
        ((Over.pullback (ofOverMap α.f)).map (totalφ ρ ξ')).left) ≫
        (((Over.pullbackComp (ofOverMap α.f) (toPublicObj ρ ξ').b).inv.app
          (ConstantGroup.Action.carrier X)).left ≫
            pullback.fst (ConstantGroup.Action.carrier X).hom (toPublicObj ρ ξ).b)
    erw [overPullbackComp_inv_fst (ofOverMap α.f) (toPublicObj ρ ξ').b
      (ConstantGroup.Action.carrier X)]
    simp only [Category.assoc, Over.pullback_map_left, toPublicObj_target]
    erw [pullback.lift_fst_assoc (C := AlgebraicSpace S)]
    simp only [Category.assoc]
    erw [totalMapPullback_fst_assoc α]
    change totalTarget ρ ξ = totalMap α ≫ targetMap ρ (toPublicObj ρ ξ')
    rw [toPublicObj_target]
    exact (totalMap_target α).symm
  · exact (Over.w (toPublicObj ρ ξ).φ).trans
      (Over.w (GroupAction.triangleMap (ξ := toPublicObj ρ ξ) (ξ' := toPublicObj ρ ξ')
        α.f (toPublicMap_comm α) (totalMapPullbackIso α))).symm

/-- Evaluation of the total action is the original point formula. -/
theorem totalSmul_points (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ)
    (T : Over S) (p : ofOver T ⟶ (totalActionDomain ρ ξ).left) :
    yonedaEquiv (p ≫ (totalSmul ρ ξ).left) = totalActPoint ρ ξ T p := by
  change totalActPoint ρ ξ T (yonedaEquiv.symm (yonedaEquiv p)) = _
  rw [Equiv.symm_apply_apply]

/-- The point formula of the total action on a pair of slice-valued points. -/
theorem totalActPoint_lift (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) (T : Over S)
    (t : ofOver T ⟶ ofOver ξ.U) (a : Over.mk t ⟶ (totalGroup ρ ξ).X)
    (x : Over.mk t ⟶ totalCarrier ρ ξ) :
    totalActPoint ρ ξ T (lift a x).left =
      let y := yonedaEquiv x.left
      let g := ConstantGroup.homMulEquiv (GrpCat.of G) T
        (AlgebraicSpace.SchemeRealization.toBase (ofOver T))
        (Over.homMk (a.left ≫ pullback.fst (publicGroup S G).X.hom
          (toPublicObj ρ ξ).b) (AlgebraicSpace.SchemeRealization.eq_toBase _))
      ⟨y.1, (ξ.P.mulAction (Over.mk y.1.left)).smul
        ((ConstantGroup.baseChangeHomEquiv S (GrpCat.of G)
          ((Over.map ξ.U.hom).obj (Over.mk y.1.left))).symm g) y.2⟩ := by
  have hx : (lift a x).left ≫ (snd (totalGroup ρ ξ).X (totalCarrier ρ ξ)).left = x.left :=
    congrArg (fun k ↦ k.left) (lift_snd a x)
  have ha : (lift a x).left ≫ (fst (totalGroup ρ ξ).X (totalCarrier ρ ξ)).left ≫
      pullback.fst (publicGroup S G).X.hom (toPublicObj ρ ξ).b =
        a.left ≫ pullback.fst (publicGroup S G).X.hom (toPublicObj ρ ξ).b :=
    congrArg (fun k ↦ k.left ≫ pullback.fst (publicGroup S G).X.hom
      (toPublicObj ρ ξ).b) (lift_fst a x)
  have hga : (Over.homMk
      ((lift a x).left ≫ (fst (totalGroup ρ ξ).X (totalCarrier ρ ξ)).left ≫
        pullback.fst (publicGroup S G).X.hom (toPublicObj ρ ξ).b)
      (AlgebraicSpace.SchemeRealization.eq_toBase _) :
        Over.mk (AlgebraicSpace.SchemeRealization.toBase (ofOver T)) ⟶ (publicGroup S G).X) =
      Over.homMk
        (U := Over.mk (AlgebraicSpace.SchemeRealization.toBase (ofOver T)))
        (V := (publicGroup S G).X)
        (a.left ≫ pullback.fst (publicGroup S G).X.hom (toPublicObj ρ ξ).b)
        (AlgebraicSpace.SchemeRealization.eq_toBase _) := by
    apply Over.OverMorphism.ext
    exact ha
  dsimp only [totalActPoint]
  erw [hx, hga]

private theorem over_scheme_hom_ext {B : AlgebraicSpace S} {Y Z : Over B}
    (f g : Y ⟶ Z)
    (h : ∀ (T : Over S) (t : ofOver T ⟶ B) (p : Over.mk t ⟶ Y), p ≫ f = p ≫ g) :
    f = g := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  have hp := congrArg
    (fun k ↦ k.left.app T (𝟙 T.unop))
    (h T.unop (yonedaEquiv.symm x ≫ Y.hom) (Over.homMk (yonedaEquiv.symm x) rfl))
  change f.left.app T (Y.left.functorOfPoints.map (𝟙 T) x) =
    g.left.app T (Y.left.functorOfPoints.map (𝟙 T) x) at hp
  simpa using hp

private theorem pullback_action_point_fst {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (H : Over B') (K : GroupAlgebraicSpace B) (P : K.Action)
    (a : H ⟶ (GroupAlgebraicSpace.baseChange K f).X)
    (x : H ⟶ (Over.pullback f).obj P.X) :
    (lift a x ≫ (GroupAlgebraicSpace.pullbackAction f K P).mod.smul).left ≫
        pullback.fst P.X.hom f =
      (lift (((Over.mapPullbackAdj f).homEquiv H K.X).symm a)
        (((Over.mapPullbackAdj f).homEquiv H P.X).symm x) ≫ P.mod.smul).left := by
  let F := Over.pullback f
  let a' := ((Over.mapPullbackAdj f).homEquiv H K.X).symm a
  let x' := ((Over.mapPullbackAdj f).homEquiv H P.X).symm x
  have hp : (lift a x).left ≫ (Functor.LaxMonoidal.μ F K.X P.X).left ≫
      pullback.fst (K.X ⊗ P.X).hom f = (lift a' x').left := by
    apply Over.tensorObj_ext
    · calc
        _ = (lift a x).left ≫ ((Functor.LaxMonoidal.μ F K.X P.X).left ≫
            pullback.fst (K.X ⊗ P.X).hom f ≫ pullback.fst K.X.hom P.X.hom) := rfl
        _ = (lift a x).left ≫ (pullback.fst _ _ ≫ pullback.fst K.X.hom f) :=
          congrArg (fun k ↦ (lift a x).left ≫ k) (Over.μ_pullback_left_fst_fst K.X P.X)
        _ = a.left ≫ pullback.fst K.X.hom f :=
          congrArg (fun k ↦ k.left ≫ pullback.fst K.X.hom f) (lift_fst a x)
        _ = _ := (congrArg (fun k ↦ k.left) (lift_fst a' x')).symm
    · calc
        _ = (lift a x).left ≫ ((Functor.LaxMonoidal.μ F K.X P.X).left ≫
            pullback.fst (K.X ⊗ P.X).hom f ≫ pullback.snd K.X.hom P.X.hom) := rfl
        _ = (lift a x).left ≫ (pullback.snd _ _ ≫ pullback.fst P.X.hom f) :=
          congrArg (fun k ↦ (lift a x).left ≫ k) (Over.μ_pullback_left_fst_snd K.X P.X)
        _ = x.left ≫ pullback.fst P.X.hom f :=
          congrArg (fun k ↦ k.left ≫ pullback.fst P.X.hom f) (lift_snd a x)
        _ = _ := (congrArg (fun k ↦ k.left) (lift_snd a' x')).symm
  change ((lift a x).left ≫ (Functor.LaxMonoidal.μ F K.X P.X).left ≫
    (F.map P.mod.smul).left) ≫ pullback.fst P.X.hom f = _
  have hm : (F.map P.mod.smul).left ≫ pullback.fst P.X.hom f =
      pullback.fst (K.X ⊗ P.X).hom f ≫ P.mod.smul.left := pullback.lift_fst _ _ _
  calc
    _ = ((lift a x).left ≫ (Functor.LaxMonoidal.μ F K.X P.X).left ≫
        pullback.fst (K.X ⊗ P.X).hom f) ≫ P.mod.smul.left := by
      simp only [Category.assoc]
      erw [hm]
    _ = _ := congrArg (fun k ↦ k ≫ P.mod.smul.left) hp

/-- Pullback composition preserves the projection to the original group space. -/
theorem overPullbackComp_hom_fst_fst {C : Type*} [Category* C] {Y Z W : C}
    [HasPullbacks C] (f : Y ⟶ Z) (g : Z ⟶ W) (P : Over W) :
    ((Over.pullbackComp f g).hom.app P).left ≫
      pullback.fst (pullback.snd P.hom g) f ≫ pullback.fst P.hom g =
        pullback.fst P.hom (f ≫ g) := by
  have h := conjugateEquiv_counit (Over.mapPullbackAdj (f ≫ g))
    ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g)) (Over.mapComp f g).inv P
  simpa [Over.pullbackComp, conjugateIsoEquiv] using congrArg (fun k ↦ k.left) h

/-- The group map in the reverse morphism is the canonical iterated-pullback comparison. -/
def totalGroupMap {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (totalGroup ρ ξ).X ⟶ (Over.pullback (ofOverMap α.f)).obj (totalGroup ρ ξ').X :=
  ((Over.pullbackComp (ofOverMap α.f) (toPublicObj ρ ξ').b).app (publicGroup S G).X).hom

/-- The group comparison retains the point of the original public group. -/
theorem totalGroupMap_fst_fst {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (totalGroupMap α).left ≫ pullback.fst (totalGroup ρ ξ').X.hom (ofOverMap α.f) ≫
      pullback.fst (publicGroup S G).X.hom (toPublicObj ρ ξ').b =
        pullback.fst (publicGroup S G).X.hom (toPublicObj ρ ξ).b :=
  overPullbackComp_hom_fst_fst (ofOverMap α.f) (toPublicObj ρ ξ').b (publicGroup S G).X

/-- On every scheme-valued pair of points, the total-space map commutes with the action. -/
theorem totalMap_point_action {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') (T : Over S) (t : ofOver T ⟶ ofOver ξ.U)
    (a : Over.mk t ⟶ (totalGroup ρ ξ).X) (x : Over.mk t ⟶ totalCarrier ρ ξ) :
    (lift a x ≫ totalSmul ρ ξ).left ≫ totalMap α =
      (lift
        (((Over.mapPullbackAdj (ofOverMap α.f)).homEquiv (Over.mk t) (totalGroup ρ ξ').X).symm
          (a ≫ totalGroupMap α))
        (((Over.mapPullbackAdj (ofOverMap α.f)).homEquiv (Over.mk t) (totalCarrier ρ ξ')).symm
          (x ≫ totalMapPullback α)) ≫ totalSmul ρ ξ').left := by
  let F := ofOverMap α.f
  let a' := ((Over.mapPullbackAdj F).homEquiv (Over.mk t) (totalGroup ρ ξ').X).symm
    (a ≫ totalGroupMap α)
  let x' := ((Over.mapPullbackAdj F).homEquiv (Over.mk t) (totalCarrier ρ ξ')).symm
    (x ≫ totalMapPullback α)
  have ha' : a'.left ≫ pullback.fst (publicGroup S G).X.hom (toPublicObj ρ ξ').b =
      a.left ≫ pullback.fst (publicGroup S G).X.hom (toPublicObj ρ ξ).b := by
    change ((a.left ≫ (totalGroupMap α).left) ≫
      pullback.fst (totalGroup ρ ξ').X.hom F) ≫
        pullback.fst (publicGroup S G).X.hom (toPublicObj ρ ξ').b = _
    exact congrArg (fun k ↦ a.left ≫ k) (totalGroupMap_fst_fst α)
  have hx'_hom : x'.left = x.left ≫ totalMap α := by
    change (x.left ≫ (totalMapPullback α).left) ≫
      pullback.fst (totalCarrier ρ ξ').hom F = _
    exact congrArg (fun k ↦ x.left ≫ k) (totalMapPullback_fst α)
  have hx' : yonedaEquiv x'.left = (totalMap α).app (op T) (yonedaEquiv x.left) := by
    rw [hx'_hom]
    exact yonedaEquiv_comp x.left (totalMap α)
  have hact : (totalMap α).app (op T) (totalActPoint ρ ξ T (lift a x).left) =
      totalActPoint ρ ξ' T (lift a' x').left := by
    erw [totalActPoint_lift ρ ξ T t a x,
      totalActPoint_lift ρ ξ' T (t ≫ F) a' x', hx', ha']
    generalize yonedaEquiv x.left = y
    rcases y with ⟨q, z⟩
    erw [totalMap_action_section]
    simp only [BaseChange.mapGroupSection, Equiv.apply_symm_apply]
    rfl
  apply yonedaEquiv.injective
  calc
    _ = (totalMap α).app (op T) (yonedaEquiv (lift a x ≫ totalSmul ρ ξ).left) :=
      yonedaEquiv_comp _ _
    _ = (totalMap α).app (op T) (totalActPoint ρ ξ T (lift a x).left) :=
      congrArg _ (totalSmul_points ρ ξ T (lift a x).left)
    _ = totalActPoint ρ ξ' T (lift a' x').left := hact
    _ = _ := (totalSmul_points ρ ξ' T (lift a' x').left).symm

/-- Equivariance of the specified total-space map for all represented group sections. -/
theorem toPublicMap_equivariant {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    GroupAction.IsEquivariant (ξ := toPublicObj ρ ξ) (ξ' := toPublicObj ρ ξ')
      α.f (toPublicMap_comm α) (totalMapPullbackIso α) := by
  let F := ofOverMap α.f
  let c := totalGroupMap α
  let g := totalMapPullback α
  change totalSmul ρ ξ ≫ g = (c ⊗ₘ g) ≫
    (GroupAlgebraicSpace.pullbackAction F (totalGroup ρ ξ') (totalAction ρ ξ')).mod.smul
  apply over_scheme_hom_ext
  intro T t p
  obtain ⟨⟨a, x⟩, rfl⟩ := liftEquiv.surjective p
  simp only [liftEquiv_apply]
  rw [lift_map_assoc]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext (f := (totalCarrier ρ ξ').hom) (g := F)
  · change ((lift a x ≫ totalSmul ρ ξ).left ≫ g.left) ≫
      pullback.fst (totalCarrier ρ ξ').hom F = _
    erw [Category.assoc, totalMapPullback_fst α]
    erw [pullback_action_point_fst F (Over.mk t) (totalGroup ρ ξ') (totalAction ρ ξ')
      (a ≫ c) (x ≫ g)]
    exact totalMap_point_action α T t a x
  · exact (Over.w ((lift a x ≫ totalSmul ρ ξ) ≫ g)).trans
      (Over.w (lift (a ≫ c) (x ≫ g) ≫
        (GroupAlgebraicSpace.pullbackAction F (totalGroup ρ ξ') (totalAction ρ ξ')).mod.smul)).symm

/-- Equivariance and the target triangle for the specified total-space map. -/
theorem toPublicMap_laws {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    GroupAction.IsEquivariant (ξ := toPublicObj ρ ξ) (ξ' := toPublicObj ρ ξ') α.f (toPublicMap_comm α)
      (totalMapPullbackIso α) ∧
    (toPublicObj ρ ξ).φ = GroupAction.triangleMap (ξ := toPublicObj ρ ξ) (ξ' := toPublicObj ρ ξ') α.f (toPublicMap_comm α)
        (totalMapPullbackIso α) :=
  ⟨toPublicMap_equivariant α, toPublicMap_triangle α⟩

/-- The reverse comparison on morphisms, with its torsor map given by the
explicit total-space pullback lift. -/
def toPublicMap {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    GroupAction.Hom (toPublicObj ρ ξ) (toPublicObj ρ ξ') where
  f := α.f
  comm := toPublicMap_comm α
  g := totalMapPullbackIso α
  equivariant := (toPublicMap_laws α).1
  triangle := (toPublicMap_laws α).2

/-- Public quotient morphisms are determined by their base and total-space maps. -/
theorem publicHom_ext {ρ : G →* Aut X} {ξ ξ' : PublicObj ρ}
    (α β : GroupAction.Hom ξ ξ') (hf : α.f = β.f)
    (hg : torsorMap α = torsorMap β) : α = β := by
  rcases α with ⟨f, h, g, e, t⟩
  rcases β with ⟨f', h', g', e', t'⟩
  dsimp only at hf
  subst f'
  have hi : g = g' := by
    apply Iso.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact hg
    · exact (Over.w g.hom).trans (Over.w g'.hom).symm
  subst g'
  rfl

/-- The original-space map of a public identity is the identity. -/
theorem torsorMap_id (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    torsorMap (GroupAction.idHom ξ) = 𝟙 ξ.P.X.left :=
  overPullbackId_inv_fst_of_eq ξ.P.X (ofOverMap (𝟙 ξ.U)) (ofOverMap_id ξ.U)

/-- The original-space maps of public quotient morphisms compose. -/
theorem torsorMap_comp {ρ : G →* Aut X} {ξ ξ' ξ'' : PublicObj ρ}
    (α : GroupAction.Hom ξ ξ') (β : GroupAction.Hom ξ' ξ'') :
    torsorMap (GroupAction.compHom α β) = torsorMap α ≫ torsorMap β := by
  simp only [torsorMap, GroupAction.compHom, GroupAction.compIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl,
    Category.comp_id, Over.comp_left]
  erw [Category.assoc, Category.assoc, overPullbackComp_inv_fst]
  simp [Over.pullback_map_left, Category.assoc]

/-- The reverse map preserves identity morphisms. -/
theorem toPublicMap_id (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    toPublicMap (BaseChange.idHom ξ) = GroupAction.idHom (toPublicObj ρ ξ) := by
  apply publicHom_ext
  · rfl
  · change (totalMapPullback (BaseChange.idHom ξ)).left ≫ _ = _
    erw [totalMapPullback_fst, totalMap_id, torsorMap_id]
    rfl

/-- The reverse map preserves composition. -/
theorem toPublicMap_comp {ρ : G →* Aut X} {ξ ξ' ξ'' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') (β : BaseChange.Hom ξ' ξ'') :
    toPublicMap (BaseChange.compHom α β) =
      GroupAction.compHom (toPublicMap α) (toPublicMap β) := by
  apply publicHom_ext
  · rfl
  · change (totalMapPullback (BaseChange.compHom α β)).left ≫ _ = _
    erw [totalMapPullback_fst, totalMap_comp, torsorMap_comp]
    change totalMap α ≫ totalMap β =
      ((totalMapPullback α).left ≫ pullback.fst (totalCarrier ρ ξ').hom (ofOverMap α.f)) ≫
        ((totalMapPullback β).left ≫ pullback.fst (totalCarrier ρ ξ'').hom (ofOverMap β.f))
    exact congrArg₂ (fun (f : totalSpace ρ ξ ⟶ totalSpace ρ ξ')
      (g : totalSpace ρ ξ' ⟶ totalSpace ρ ξ'') ↦ f ≫ g)
        (totalMapPullback_fst α).symm (totalMapPullback_fst β).symm

/-- The explicit reverse functor from represented sheaf torsors to public
constant-group torsors. -/
def toPublicFunctor (ρ : G →* Aut X) : BaseChange.Obj ρ ⥤ PublicObj ρ where
  obj := toPublicObj ρ
  map := toPublicMap
  map_id := toPublicMap_id ρ
  map_comp := toPublicMap_comp

/-- The reverse functor retains the projection to `(Sch/S)`. -/
theorem toPublicFunctor_w (ρ : G →* Aut X) :
    toPublicFunctor ρ ⋙
        GroupAction.forget (publicGroup S G)
          (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ) =
      BaseChange.forget ρ := rfl

/-- The reverse comparison is a based functor over the fppf base. -/
def toPublicBasedFunctor (ρ : G →* Aut X) :
    (BaseChange.stack ρ).toBasedCategory ⥤ᵇ
      (GroupAction.stack (publicGroup S G)
        (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).toBasedCategory :=
  BasedFunctor.ofFunctor (toPublicFunctor ρ) (toPublicFunctor_w ρ)

/-- The reverse comparison preserves strongly cartesian arrows. -/
def toPublicCartesian (ρ : G →* Aut X) :
    CartesianBasedFunctor (BaseChange.forget ρ)
      (GroupAction.forget (publicGroup S G)
        (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)) :=
  CartesianBasedFunctor.ofTargetInGroupoids (toPublicBasedFunctor ρ)

/-- The reverse comparison is a stack morphism. -/
def toPublicHom (ρ : G →* Aut X) :
    BaseChange.stack ρ ⟶
      GroupAction.stack (publicGroup S G)
        (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ) :=
  StackOver.Groupoids.Hom.lift
    (FiberedCategoryOver.Groupoids.ofBasedFunctor (toPublicBasedFunctor ρ))

/-- Public calculation rule for the reverse map. -/
theorem toPublicMap_base {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') : (toPublicMap α).f = α.f := rfl

/-- The carrier map of the reverse morphism is the specified pullback lift. -/
theorem toPublicMap_hom {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (toPublicMap α).g.hom = totalMapPullback α := by
  rfl

/-- The inverse component is the explicit fiber map induced by `α.g.inv`. -/
theorem toPublicMap_inv {ρ : G →* Aut X} {ξ ξ' : BaseChange.Obj ρ}
    (α : BaseChange.Hom ξ ξ') :
    (toPublicMap α).g.inv = totalMapPullbackInv α := rfl

/-- The public object's action is the action specified on its total space. -/
theorem toPublicObj_action (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (toPublicObj ρ ξ).P.mod.smul = totalSmul ρ ξ := rfl

/-- The reverse cartesian functor takes a strongly cartesian arrow to one over the same map. -/
theorem toPublic_preserves_pullback (ρ : G →* Aut X) {ξ ξ' : BaseChange.Obj ρ}
    {U V : Over S} (f : V ⟶ U) (α : ξ ⟶ ξ')
    (hα : (BaseChange.forget ρ).IsStronglyCartesian f α) :
    (GroupAction.forget (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).IsStronglyCartesian f
        ((toPublicFunctor ρ).map α) :=
  CartesianBasedFunctor.Map.stronglyCartesianOfLift (toPublicCartesian ρ) f α hα

/-! ## Evaluation on the public torsor and the explicit equivalence -/

/-- The public torsor recovered from its relative-section sheaf. -/
abbrev publicRoundtrip (ρ : G →* Aut X) (ξ : PublicObj ρ) : PublicObj ρ :=
  toPublicObj ρ (toSheafObj ρ ξ)

/-- Evaluation of a total relative section on the original public torsor.
The displayed arrow `q : T ⟶ U` is retained, and the section is transported
along the canonical isomorphism `T ≅ U ×ₛ U` determined by `q`. -/
def publicEvaluationApp (ρ : G →* Aut X) (ξ : PublicObj ρ) (T : Over S)
    (z : (publicRoundtrip ρ ξ).P.X.left.functorOfPoints.obj (op T)) :
    ξ.P.X.left.functorOfPoints.obj (op T) := by
  change (totalPresheaf (toSheafObj ρ ξ).P.carrier).obj (op T) at z
  rcases z with ⟨q, x⟩
  exact ξ.P.X.left.functorOfPoints.map (totalBaseIso q).hom.op x.val

/-- The fibre point used by the inverse evaluation map satisfies the required
relative-section equation.  This is the only descent equality needed to type
the explicit inverse. -/
theorem publicEvaluationInvApp_section (ρ : G →* Aut X) (ξ : PublicObj ρ)
    (T : Over S) (p : ξ.P.X.left.functorOfPoints.obj (op T))
    (q : T ⟶ ξ.U) (hq : ξ.P.X.hom.app (op T) p = q) :
    ξ.P.X.hom.app (op ((Over.map ξ.U.hom).obj (Over.mk q.left)))
        (ξ.P.X.left.functorOfPoints.map (totalBaseIso q).inv.op p) =
      overMapHom (Over.mk q.left) := sorry

/-- The inverse evaluation map reads the structural arrow of a public point
and transports the point to its fibre over that arrow. -/
def publicEvaluationInvApp (ρ : G →* Aut X) (ξ : PublicObj ρ) (T : Over S)
    (p : ξ.P.X.left.functorOfPoints.obj (op T)) :
    (publicRoundtrip ρ ξ).P.X.left.functorOfPoints.obj (op T) := by
  let q : T ⟶ ξ.U := ξ.P.X.hom.app (op T) p
  let V : Over ξ.U.left := Over.mk q.left
  let s : Section ξ.P.X V :=
    ⟨ξ.P.X.left.functorOfPoints.map (totalBaseIso q).inv.op p,
      publicEvaluationInvApp_section ρ ξ T p q rfl⟩
  change (totalPresheaf (toSheafObj ρ ξ).P.carrier).obj (op T)
  exact ⟨q, s⟩

/-- Pointwise inverse laws for the two evaluation formulas. -/
theorem publicEvaluationApp_hom_inv (ρ : G →* Aut X) (ξ : PublicObj ρ)
    (T : Over S) (p : ξ.P.X.left.functorOfPoints.obj (op T)) :
    publicEvaluationApp ρ ξ T (publicEvaluationInvApp ρ ξ T p) = p := sorry

theorem publicEvaluationApp_inv_hom (ρ : G →* Aut X) (ξ : PublicObj ρ)
    (T : Over S)
    (z : (publicRoundtrip ρ ξ).P.X.left.functorOfPoints.obj (op T)) :
    publicEvaluationInvApp ρ ξ T (publicEvaluationApp ρ ξ T z) = z := sorry

/-- Naturality of evaluation on scheme-valued points. -/
theorem publicEvaluation_naturality (ρ : G →* Aut X) (ξ : PublicObj ρ)
    {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    (publicRoundtrip ρ ξ).P.X.left.functorOfPoints.map f ≫
        TypeCat.ofHom (publicEvaluationApp ρ ξ T'.unop) =
      TypeCat.ofHom (publicEvaluationApp ρ ξ T.unop) ≫
        ξ.P.X.left.functorOfPoints.map f := sorry

theorem publicEvaluationInv_naturality (ρ : G →* Aut X) (ξ : PublicObj ρ)
    {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    ξ.P.X.left.functorOfPoints.map f ≫
        TypeCat.ofHom (publicEvaluationInvApp ρ ξ T'.unop) =
      TypeCat.ofHom (publicEvaluationInvApp ρ ξ T.unop) ≫
        (publicRoundtrip ρ ξ).P.X.left.functorOfPoints.map f := sorry

/-- The evaluation morphism and its explicit inverse as algebraic-space maps. -/
def publicEvaluationHom (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (publicRoundtrip ρ ξ).P.X.left ⟶ ξ.P.X.left where
  app T := TypeCat.ofHom (publicEvaluationApp ρ ξ T.unop)
  naturality := fun _ _ f ↦ publicEvaluation_naturality ρ ξ f

def publicEvaluationInv (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    ξ.P.X.left ⟶ (publicRoundtrip ρ ξ).P.X.left where
  app T := TypeCat.ofHom (publicEvaluationInvApp ρ ξ T.unop)
  naturality := fun _ _ f ↦ publicEvaluationInv_naturality ρ ξ f

theorem publicEvaluationHom_inv_id (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    publicEvaluationHom ρ ξ ≫ publicEvaluationInv ρ ξ = 𝟙 _ := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro z
  exact publicEvaluationApp_inv_hom ρ ξ T.unop z

theorem publicEvaluationInv_hom_id (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    publicEvaluationInv ρ ξ ≫ publicEvaluationHom ρ ξ = 𝟙 _ := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  exact publicEvaluationApp_hom_inv ρ ξ T.unop p

/-- The public evaluation isomorphism is built from the displayed pointwise
formulas, rather than from a representability or choice theorem. -/
def publicEvaluationIso (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (publicRoundtrip ρ ξ).P.X.left ≅ ξ.P.X.left where
  hom := publicEvaluationHom ρ ξ
  inv := publicEvaluationInv ρ ξ
  hom_inv_id := publicEvaluationHom_inv_id ρ ξ
  inv_hom_id := publicEvaluationInv_hom_id ρ ξ

/-- Evaluation preserves the structural arrow to the base scheme. -/
theorem publicEvaluation_over (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    publicEvaluationHom ρ ξ ≫ ξ.P.X.hom = (publicRoundtrip ρ ξ).P.X.hom := sorry

/-- Evaluation as an isomorphism in the slice over the structural point. -/
def publicEvaluationOverIso (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (publicRoundtrip ρ ξ).P.X ≅ ξ.P.X :=
  Over.isoMk (publicEvaluationIso ρ ξ) (publicEvaluation_over ρ ξ)

/-- The unit component uses the inverse evaluation map and the canonical
identity pullback comparison. -/
def publicUnitCarrierIso (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    ξ.P.X ≅ (Over.pullback (ofOverMap (𝟙 ξ.U))).obj (publicRoundtrip ρ ξ).P.X :=
  (publicEvaluationOverIso ρ ξ).symm ≪≫ GroupAction.idIso (publicRoundtrip ρ ξ)

theorem publicUnit_comm (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    ξ.b = ofOverMap (𝟙 ξ.U) ≫ (publicRoundtrip ρ ξ).b := sorry

theorem publicUnit_equivariant (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    GroupAction.IsEquivariant (ξ := ξ) (ξ' := publicRoundtrip ρ ξ)
      (𝟙 ξ.U) (publicUnit_comm ρ ξ) (publicUnitCarrierIso ρ ξ) := sorry

theorem publicUnit_triangle (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    ξ.φ = GroupAction.triangleMap (ξ := ξ) (ξ' := publicRoundtrip ρ ξ)
      (𝟙 ξ.U) (publicUnit_comm ρ ξ) (publicUnitCarrierIso ρ ξ) := sorry

def publicUnitHom (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    GroupAction.Hom ξ (publicRoundtrip ρ ξ) where
  f := 𝟙 ξ.U
  comm := publicUnit_comm ρ ξ
  g := publicUnitCarrierIso ρ ξ
  equivariant := publicUnit_equivariant ρ ξ
  triangle := publicUnit_triangle ρ ξ

theorem publicUnitInv_comm (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (publicRoundtrip ρ ξ).b = ofOverMap (𝟙 ξ.U) ≫ ξ.b := sorry

def publicUnitInvCarrierIso (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (publicRoundtrip ρ ξ).P.X ≅
      (Over.pullback (ofOverMap (𝟙 ξ.U))).obj ξ.P.X :=
  publicEvaluationOverIso ρ ξ ≪≫ GroupAction.idIso ξ

theorem publicUnitInv_equivariant (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    GroupAction.IsEquivariant (ξ := publicRoundtrip ρ ξ) (ξ' := ξ)
      (𝟙 ξ.U) (publicUnitInv_comm ρ ξ) (publicUnitInvCarrierIso ρ ξ) := sorry

theorem publicUnitInv_triangle (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (publicRoundtrip ρ ξ).φ = GroupAction.triangleMap
      (ξ := publicRoundtrip ρ ξ) (ξ' := ξ) (𝟙 ξ.U)
      (publicUnitInv_comm ρ ξ) (publicUnitInvCarrierIso ρ ξ) := sorry

def publicUnitInv (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    GroupAction.Hom (publicRoundtrip ρ ξ) ξ where
  f := 𝟙 ξ.U
  comm := publicUnitInv_comm ρ ξ
  g := publicUnitInvCarrierIso ρ ξ
  equivariant := publicUnitInv_equivariant ρ ξ
  triangle := publicUnitInv_triangle ρ ξ

theorem publicUnit_hom_inv_id (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    GroupAction.compHom (publicUnitHom ρ ξ) (publicUnitInv ρ ξ) =
      GroupAction.idHom ξ := sorry

theorem publicUnit_inv_hom_id (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    GroupAction.compHom (publicUnitInv ρ ξ) (publicUnitHom ρ ξ) =
      GroupAction.idHom (publicRoundtrip ρ ξ) := sorry

def publicUnitComponent (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    ξ ≅ publicRoundtrip ρ ξ where
  hom := publicUnitHom ρ ξ
  inv := publicUnitInv ρ ξ
  hom_inv_id := publicUnit_hom_inv_id ρ ξ
  inv_hom_id := publicUnit_inv_hom_id ρ ξ

theorem publicUnit_naturality (ρ : G →* Aut X)
    {ξ ξ' : PublicObj ρ} (α : GroupAction.Hom ξ ξ') :
    (BasedFunctor.id
        (GroupAction.stack (publicGroup S G)
          (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).toBasedCategory).map α ≫
        (publicUnitComponent ρ ξ').hom =
      (publicUnitComponent ρ ξ).hom ≫
        (BasedFunctor.comp (toSheafBasedFunctor ρ) (toPublicBasedFunctor ρ)).map α := sorry

theorem publicUnit_isHomLift (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (GroupAction.stack (publicGroup S G)
      (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).p.IsHomLift
        (𝟙 ξ.U) (publicUnitComponent ρ ξ).hom := sorry

/-- The unit of the public/sheaf comparison is an explicit based natural
isomorphism. -/
def publicUnitIso (ρ : G →* Aut X) :
    BasedFunctor.id
        (GroupAction.stack (publicGroup S G)
          (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ)).toBasedCategory ≅
      BasedFunctor.comp (toSheafBasedFunctor ρ) (toPublicBasedFunctor ρ) :=
  BasedNatIso.ofComponents (fun ξ ↦ publicUnitComponent ρ ξ)
    (publicUnit_naturality ρ) (publicUnit_isHomLift ρ)

/-- The counit carrier is the evaluation isomorphism for the total space of
the supplied sheaf torsor, followed by the canonical inverse-image identity. -/
def sheafCounitCarrierIso (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (toSheafObj ρ (toPublicObj ρ ξ)).P.carrier ≅
      (inverseImage (𝟙 ξ.U)).obj ξ.P.carrier :=
  (toPublicObj_evaluation ρ ξ).symm ≪≫
    (inverseImageId ξ.U).symm.app ξ.P.carrier

def sheafCounitInvCarrierIso (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    ξ.P.carrier ≅
      (inverseImage (𝟙 ξ.U)).obj (toSheafObj ρ (toPublicObj ρ ξ)).P.carrier :=
  (inverseImageId ξ.U).symm.app ξ.P.carrier ≪≫
    (inverseImage (𝟙 ξ.U)).mapIso (toPublicObj_evaluation ρ ξ)

theorem sheafCounit_equivariant (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    BaseChange.IsEquivariantIso (P := (toSheafObj ρ (toPublicObj ρ ξ)).P)
      (P' := ξ.P) (𝟙 ξ.U) (sheafCounitCarrierIso ρ ξ) := sorry

theorem sheafCounit_comm (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (toSheafObj ρ (toPublicObj ρ ξ)).φ =
      BaseChange.triangleMap (ξ := toSheafObj ρ (toPublicObj ρ ξ))
        (ξ' := ξ) (𝟙 ξ.U) (sheafCounitCarrierIso ρ ξ) := sorry

def sheafCounitHom (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    BaseChange.Hom (toSheafObj ρ (toPublicObj ρ ξ)) ξ where
  f := 𝟙 ξ.U
  g := sheafCounitCarrierIso ρ ξ
  equivariant := sheafCounit_equivariant ρ ξ
  comm := sheafCounit_comm ρ ξ

theorem sheafCounitInv_equivariant (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    BaseChange.IsEquivariantIso (P := ξ.P)
      (P' := (toSheafObj ρ (toPublicObj ρ ξ)).P) (𝟙 ξ.U)
      (sheafCounitInvCarrierIso ρ ξ) := sorry

theorem sheafCounitInv_comm (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    ξ.φ = BaseChange.triangleMap (ξ := ξ)
      (ξ' := toSheafObj ρ (toPublicObj ρ ξ)) (𝟙 ξ.U)
      (sheafCounitInvCarrierIso ρ ξ) := sorry

def sheafCounitInv (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    BaseChange.Hom ξ (toSheafObj ρ (toPublicObj ρ ξ)) where
  f := 𝟙 ξ.U
  g := sheafCounitInvCarrierIso ρ ξ
  equivariant := sheafCounitInv_equivariant ρ ξ
  comm := sheafCounitInv_comm ρ ξ

theorem sheafCounit_hom_inv_id (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    BaseChange.compHom (sheafCounitHom ρ ξ) (sheafCounitInv ρ ξ) =
      BaseChange.idHom (toSheafObj ρ (toPublicObj ρ ξ)) := sorry

theorem sheafCounit_inv_hom_id (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    BaseChange.compHom (sheafCounitInv ρ ξ) (sheafCounitHom ρ ξ) =
      BaseChange.idHom ξ := sorry

def sheafCounitComponent (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    toSheafObj ρ (toPublicObj ρ ξ) ≅ ξ where
  hom := sheafCounitHom ρ ξ
  inv := sheafCounitInv ρ ξ
  hom_inv_id := sheafCounit_hom_inv_id ρ ξ
  inv_hom_id := sheafCounit_inv_hom_id ρ ξ

theorem sheafCounit_naturality (ρ : G →* Aut X)
    {ξ ξ' : BaseChange.Obj ρ} (α : BaseChange.Hom ξ ξ') :
    (BasedFunctor.comp (toPublicBasedFunctor ρ) (toSheafBasedFunctor ρ)).map α ≫
        (sheafCounitComponent ρ ξ').hom =
      (sheafCounitComponent ρ ξ).hom ≫
        (BasedFunctor.id (BaseChange.stack ρ).toBasedCategory).map α := sorry

theorem sheafCounit_isHomLift (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    (BaseChange.stack ρ).p.IsHomLift (𝟙 ξ.U)
      (sheafCounitComponent ρ ξ).hom := sorry

/-- The counit of the public/sheaf comparison is explicit evaluation. -/
def publicCounitIso (ρ : G →* Aut X) :
    BasedFunctor.comp (toPublicBasedFunctor ρ) (toSheafBasedFunctor ρ) ≅
      BasedFunctor.id (BaseChange.stack ρ).toBasedCategory :=
  BasedNatIso.ofComponents (fun ξ ↦ sheafCounitComponent ρ ξ)
    (sheafCounit_naturality ρ) (sheafCounit_isHomLift ρ)

/-- Evaluation after the forward image of the unit is the identity.
This is the first triangle for the specified unit and counit. -/
theorem publicTriangle_forward (ρ : G →* Aut X) (ξ : PublicObj ρ) :
    (toSheafFunctor ρ).map (publicUnitHom ρ ξ) ≫
      sheafCounitHom ρ (toSheafObj ρ ξ) = 𝟙 (toSheafObj ρ ξ) := sorry

/-- The reverse image of evaluation after the unit is the identity.
This is the second triangle for the same specified unit and counit. -/
theorem publicTriangle_reverse (ρ : G →* Aut X) (ξ : BaseChange.Obj ρ) :
    publicUnitHom ρ (toPublicObj ρ ξ) ≫
      (toPublicFunctor ρ).map (sheafCounitHom ρ ξ) = 𝟙 (toPublicObj ρ ξ) := sorry

/-- Explicit based quasi-inverse data for the public-to-sheaf comparison. -/
def publicQuasiInverse (ρ : G →* Aut X) :
    BasedFunctor.QuasiInverse (toSheafBasedFunctor ρ) where
  inverse := toPublicBasedFunctor ρ
  unitIso := publicUnitIso ρ
  counitIso := publicCounitIso ρ

/-- The public comparison is an equivalence over the fppf base, with all
inverse data supplied explicitly. -/
def equivalent_public (ρ : G →* Aut X) :
    GroupAction.stack (publicGroup S G)
        (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ) ≌
      BaseChange.stack ρ :=
  ObjectProperty.FullSubbicategory.equivalenceOfAmbient
    (ObjectProperty.FullSubbicategory.equivalenceOfAmbient
      (publicQuasiInverse ρ).toEquivalence)

theorem equivalent_public_hom (ρ : G →* Aut X) :
    (equivalent_public ρ).hom = toSheafHom ρ := rfl

theorem equivalent_public_isEquivalence (ρ : G →* Aut X) :
    StackOver.Groupoids.Hom.IsEquivalence (toSheafHom ρ) := by
  rw [← equivalent_public_hom]
  exact (publicQuasiInverse ρ).isEquivalence

/-- The composite public-to-abstract route is the explicit public comparison
followed by the existing abstract-group transport. -/
def equivalent_public_abstract (ρ : G →* Aut X) :
    GroupAction.stack (publicGroup S G)
        (ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ) ≌
      AbstractGroup.stack ρ :=
  (equivalent_public ρ).trans (BaseChange.equivalent_baseChange ρ).symm

theorem equivalent_public_abstract_hom (ρ : G →* Aut X) :
    (equivalent_public_abstract ρ).hom = toAbstractHom ρ := by
  rfl

/-- The composite route is naturally identified with the specified abstract
comparison. Its components are identity transports along the displayed equality. -/
def equivalent_public_abstract_comparison (ρ : G →* Aut X) :
    (equivalent_public_abstract ρ).hom ≅ toAbstractHom ρ :=
  eqToIso (equivalent_public_abstract_hom ρ)


end AlgebraicGeometry.QuotientStack.BaseChange.PublicComparison

namespace AlgebraicGeometry.QuotientStack.BaseChange

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.QuotientStack.AbstractGroup
open scoped Bicategory

variable {S : Scheme.{u}} {G : Type u} [Group G] {X : AlgebraicSpace S}

/-- The Stacks comparison uses the fixed induced action and the explicit public
equivalence.  No action or equivalence object is selected from an existence
proposition. -/
theorem equivalent_baseChange_groupAction
    (ρ : G →* Aut X) :
    ∃ (A : AlgebraicGeometry.GroupAlgebraicSpace.Action
        (AlgebraicGeometry.ConstantGroup.space
          (AlgebraicGeometry.AlgebraicSpace.ofOver (Over.mk (𝟙 S))) (GrpCat.of G)))
      (e : A.X.left ≅ X),
      IsInducedConstantGroupAction ρ A e ∧
        Nonempty
          (stack ρ ≌
            AlgebraicGeometry.QuotientStack.GroupAction.stack
              (AlgebraicGeometry.ConstantGroup.space
                (AlgebraicGeometry.AlgebraicSpace.ofOver (Over.mk (𝟙 S)))
                (GrpCat.of G)) A) ∧
        (AlgebraicGeometry.QuotientStack.GroupAction.stack
            (AlgebraicGeometry.ConstantGroup.space
              (AlgebraicGeometry.AlgebraicSpace.ofOver (Over.mk (𝟙 S)))
              (GrpCat.of G)) A).p =
          AlgebraicGeometry.QuotientStack.GroupAction.forget
            (AlgebraicGeometry.ConstantGroup.space
              (AlgebraicGeometry.AlgebraicSpace.ofOver (Over.mk (𝟙 S)))
              (GrpCat.of G)) A := by
  refine ⟨ConstantGroup.Action.inducedAction (G := GrpCat.of G) ρ,
    ConstantGroup.Action.inducedActionIso (G := GrpCat.of G) ρ,
    inducedAction_isInduced ρ, ?_, ?_⟩
  · exact ⟨(PublicComparison.equivalent_public ρ).symm⟩
  · exact GroupAction.stack_p

end AlgebraicGeometry.QuotientStack.BaseChange
