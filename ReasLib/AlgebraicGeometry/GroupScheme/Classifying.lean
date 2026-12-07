module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.GroupScheme
public import ReasLib.AlgebraicGeometry.GroupScheme.RepresentableTorsor
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Basic
public import ReasLib.CategoryTheory.Sites.Torsor.Basic

/-!
# Classifying stack of fppf torsors under a group scheme

The classifying stack of a group scheme `G` over `S` is the category fibred in
groupoids of fppf `G`-torsors, with projection to `(Sch/S)_fppf`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupScheme
namespace Classifying

variable {S : Scheme.{u}}

/-- Restriction of an fppf sheaf of types from `(Sch/S)_fppf` to `(Sch/U)_fppf`. -/
def restrict (U : Over S) :
    Sheaf (Scheme.fppfTopology.over S) (Type u) ⥤
      Sheaf (Scheme.fppfTopology.over U.left) (Type u) :=
  (Over.map U.hom).sheafPushforwardContinuous (Type u)
    (Scheme.fppfTopology.over U.left) (Scheme.fppfTopology.over S)

/-- Inverse image of an fppf sheaf of types along a morphism in `Over S`. -/
def inverseImage {U U' : Over S} (f : U ⟶ U') :
    Sheaf (Scheme.fppfTopology.over U'.left) (Type u) ⥤
      Sheaf (Scheme.fppfTopology.over U.left) (Type u) :=
  (Over.map f.left).sheafPushforwardContinuous (Type u)
    (Scheme.fppfTopology.over U.left) (Scheme.fppfTopology.over U'.left)

/-- Inverse image along an identity morphism of `Over S` is the identity functor. -/
def inverseImageId (U : Over S) :
    inverseImage (𝟙 U) ≅ 𝟭 (Sheaf (Scheme.fppfTopology.over U.left) (Type u)) :=
  Functor.sheafPushforwardContinuousId' (Over.mapId U.left) (Type u)
    (Scheme.fppfTopology.over U.left)

/-- Inverse image is contravariant for composition in `Over S`. -/
def inverseImageComp {U U' U'' : Over S} (f : U ⟶ U') (g : U' ⟶ U'') :
    inverseImage g ⋙ inverseImage f ≅ inverseImage (f ≫ g) :=
  Functor.sheafPushforwardContinuousComp' (Over.mapComp f.left g.left).symm (Type u)
    (Scheme.fppfTopology.over U.left) (Scheme.fppfTopology.over U'.left)
    (Scheme.fppfTopology.over U''.left)

/-- Morphisms into the base-changed group scheme over `U` correspond to
morphisms into `G` over `S`. -/
def groupHomEquiv (G : GroupScheme S) (U : Over S) (V : Over U.left) :
    (V ⟶ ((Over.pullback U.hom).mapGrp.obj G).X) ≃ ((Over.map U.hom).obj V ⟶ G.X) :=
  ((Over.mapPullbackAdj U.hom).homEquiv V G.X).symm

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.Limits CartesianMonoidalCategory in
open scoped CategoryTheory.MonObj in
/-- Sections of the represented fppf group sheaf of `G_U` are multiplicatively
equivalent to morphisms into `G` over `S`. -/
def groupSectionsMulEquiv (G : GroupScheme S) (U : Over S) (V : Over U.left) :
    (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).1.obj (op V) ≃*
      (yonedaGrp.obj G).obj (op ((Over.map U.hom).obj V)) where
  toEquiv := groupHomEquiv G U V
  map_mul' := by
    intro a b
    change groupHomEquiv G U V (a * b) = groupHomEquiv G U V a * groupHomEquiv G U V b
    have he (a : V ⟶ ((Over.pullback U.hom).mapGrp.obj G).X) :
        (groupHomEquiv G U V a).left = a.left ≫ pullback.fst G.X.hom U.hom := rfl
    apply Over.OverMorphism.ext
    rw [he]
    simp only [Hom.mul_def, Over.comp_left, Over.lift_left, he]
    change ((lift a b).left ≫
        ((Functor.LaxMonoidal.μ (Over.pullback U.hom) G.X G.X) ≫
          (Over.pullback U.hom).map μ[G.X]).left) ≫ pullback.fst G.X.hom U.hom = _
    simp only [Over.comp_left, Over.pullback_map_left, Category.assoc,
      pullback.lift_fst]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · have h := congrArg (fun k ↦ (lift a b).left ≫ k)
          (Over.μ_pullback_left_fst_fst (f := U.hom) G.X G.X)
      have h' := congrArg Over.Hom.left (lift_fst a b)
      simp only [Over.comp_left, Over.fst_left] at h'
      simp only [← Category.assoc] at h
      erw [h'] at h
      simpa only [Category.assoc, Over.lift_left, pullback.lift_fst] using h
    · have h := congrArg (fun k ↦ (lift a b).left ≫ k)
          (Over.μ_pullback_left_fst_snd (f := U.hom) G.X G.X)
      have h' := congrArg Over.Hom.left (lift_snd a b)
      simp only [Over.comp_left, Over.snd_left] at h'
      simp only [← Category.assoc] at h
      erw [h'] at h
      simpa only [Category.assoc, Over.lift_left, pullback.lift_snd] using h

/-- Composing `V → U → S` or `V → U → U' → S` yields the same object of `Over S`. -/
def baseOverIso {U U' : Over S} (f : U ⟶ U') (V : Over U.left) :
    (Over.map U.hom).obj V ≅ (Over.map U'.hom).obj ((Over.map f.left).obj V) :=
  Over.isoMk (Iso.refl _)
    ((Category.id_comp _).trans
      ((Category.assoc V.hom f.left U'.hom).trans
        (congrArg (fun t => V.hom ≫ t) (Over.w f))))

/-- Group sections of `G_U` and of `G_{U'}` agree after inverse image along `f`. -/
def groupMulEquiv (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U') (V : Over U.left) :
    (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).1.obj (op V) ≃*
      (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)).1.obj
        (op ((Over.map f.left).obj V)) :=
  (groupSectionsMulEquiv G U V).trans <|
    (Iso.groupIsoToMulEquiv ((yonedaGrp.obj G).mapIso (baseOverIso f V).symm.op)).trans
      (groupSectionsMulEquiv G U' ((Over.map f.left).obj V)).symm

/-- Adjunction identifies restriction of represented group sections with precomposition. -/
theorem groupSectionsMulEquiv_naturality (G : GroupScheme S) (U : Over S)
    {V W : Over U.left} (a : W ⟶ V)
    (γ : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    groupSectionsMulEquiv G U W
        ((representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map a.op γ) =
      (yonedaGrp.obj G).map ((Over.map U.hom).map a).op (groupSectionsMulEquiv G U V γ) :=
  (Over.mapPullbackAdj U.hom).homEquiv_naturality_left_symm a γ

set_option backward.isDefEq.respectTransparency false in
/-- The identity base comparison is restriction along the canonical slice isomorphism. -/
theorem groupMulEquiv_id (G : GroupScheme S) (U : Over S) (V : Over U.left)
    (γ : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    groupMulEquiv G (𝟙 U) V γ =
      (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map
        ((Over.mapId U.left).hom.app V).op γ := by
  apply (groupSectionsMulEquiv G U ((Over.map (𝟙 U.left)).obj V)).injective
  simp only [groupMulEquiv, MulEquiv.trans_apply, Over.id_left,
    MulEquiv.apply_symm_apply, groupSectionsMulEquiv_naturality]
  change (yonedaGrp.obj G).map (baseOverIso (𝟙 U) V).inv.op _ =
    (yonedaGrp.obj G).map ((Over.map U.hom).map ((Over.mapId U.left).hom.app V)).op _
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The base comparison retains the projection to the original group scheme. -/
theorem groupMulEquiv_fst (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (V : Over U.left)
    (γ : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    (groupMulEquiv G f V γ).left ≫ CategoryTheory.Limits.pullback.fst G.X.hom U'.hom =
      γ.left ≫ CategoryTheory.Limits.pullback.fst G.X.hom U.hom := by
  have h : groupSectionsMulEquiv G U' ((Over.map f.left).obj V) (groupMulEquiv G f V γ) =
      (Iso.groupIsoToMulEquiv ((yonedaGrp.obj G).mapIso (baseOverIso f V).symm.op))
        (groupSectionsMulEquiv G U V γ) := by
    simp only [groupMulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  have h' := congrArg (fun a : (Over.map U'.hom).obj ((Over.map f.left).obj V) ⟶ G.X ↦ a.left) h
  change (groupMulEquiv G f V γ).left ≫ CategoryTheory.Limits.pullback.fst G.X.hom U'.hom =
    𝟙 V.left ≫ (γ.left ≫ CategoryTheory.Limits.pullback.fst G.X.hom U.hom) at h'
  simpa only [Category.id_comp] using h'

set_option backward.isDefEq.respectTransparency false in
/-- Successive base comparisons agree with the comparison for the composite. -/
theorem groupMulEquiv_comp (G : GroupScheme S) {U U' U'' : Over S} (f : U ⟶ U') (g : U' ⟶ U'')
    (V : Over U.left)
    (γ : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    (representableGroup .fppf ((Over.pullback U''.hom).mapGrp.obj G)).obj.map
        ((Over.mapComp f.left g.left).hom.app V).op
        (groupMulEquiv G g ((Over.map f.left).obj V) (groupMulEquiv G f V γ)) =
      groupMulEquiv G (f ≫ g) V γ := by
  let lhs := (representableGroup .fppf ((Over.pullback U''.hom).mapGrp.obj G)).obj.map
    ((Over.mapComp f.left g.left).hom.app V).op
    (groupMulEquiv G g ((Over.map f.left).obj V) (groupMulEquiv G f V γ))
  let rhs := groupMulEquiv G (f ≫ g) V γ
  change lhs = rhs
  apply Over.OverMorphism.ext
  apply CategoryTheory.Limits.pullback.hom_ext
  · change (𝟙 V.left ≫ (groupMulEquiv G g ((Over.map f.left).obj V)
      (groupMulEquiv G f V γ)).left) ≫ CategoryTheory.Limits.pullback.fst G.X.hom U''.hom =
      (groupMulEquiv G (f ≫ g) V γ).left ≫ CategoryTheory.Limits.pullback.fst G.X.hom U''.hom
    simp only [Category.id_comp, groupMulEquiv_fst]
  · exact (Over.w lhs).trans (Over.w rhs).symm

/-- An object of the classifying stack: a scheme over `S` with an fppf torsor
under the base change of `G`. -/
structure Obj (G : GroupScheme S) where
  /-- The underlying scheme over `S`. -/
  U : Over S
  /-- The fppf torsor under `G_U`. -/
  P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G))

/-- The group acting on an object over `U` is the base change of `G` along `U → S`. -/
theorem objGroup_eq_baseChange (G : GroupScheme S) (U : Over S) :
    (Over.pullback U.hom).mapGrp.obj G = baseChange G U.hom := sorry

/-- Assemble an object of the classifying stack from a scheme and an fppf torsor. -/
def ofTorsor {G : GroupScheme S} (U : Over S)
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G))) : Obj G where
  U := U
  P := P

/-- The constructor of `Obj` stores the supplied scheme and torsor. -/
theorem ofTorsor_spec {G : GroupScheme S} (U : Over S)
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G))) :
    (ofTorsor U P).U = U ∧ (ofTorsor U P).P = P := ⟨rfl, rfl⟩

/-- A carrier isomorphism over `f` is equivariant if it intertwines the
`G`-actions after identifying group sections along inverse image. -/
def IsEquivariant {G : GroupScheme S} {ξ ξ' : Obj G} (f : ξ.U ⟶ ξ'.U)
    (g : ξ.P.carrier ≅ (inverseImage f).obj ξ'.P.carrier) : Prop :=
  ∀ (V : Over ξ.U.left)
    (γ : (representableGroup .fppf ((Over.pullback ξ.U.hom).mapGrp.obj G)).1.obj (op V))
    (x : ξ.P.carrier.1.obj (op V)),
    g.hom.hom.app (op V) ((ξ.P.mulAction V).smul γ x) =
      (ξ'.P.mulAction ((Over.map f.left).obj V)).smul (groupMulEquiv G f V γ)
        (g.hom.hom.app (op V) x)

/-- A morphism of classifying-stack objects: a map of schemes over `S` and an
equivariant isomorphism of torsor carriers. -/
structure Hom {G : GroupScheme S} (ξ ξ' : Obj G) where
  /-- The underlying morphism of schemes over `S`. -/
  f : ξ.U ⟶ ξ'.U
  /-- The isomorphism of torsor carriers after inverse image. -/
  g : ξ.P.carrier ≅ (inverseImage f).obj ξ'.P.carrier
  /-- The isomorphism `g` is equivariant for the `G`-actions. -/
  equivariant : IsEquivariant f g

/-- Assemble a morphism from a scheme map and an equivariant carrier isomorphism. -/
def ofIso {G : GroupScheme S} {ξ ξ' : Obj G} (f : ξ.U ⟶ ξ'.U)
    (g : ξ.P.carrier ≅ (inverseImage f).obj ξ'.P.carrier) (h : IsEquivariant f g) :
    Hom ξ ξ' where
  f := f
  g := g
  equivariant := h

/-- The constructor of `Hom` stores the supplied scheme map, isomorphism, and
equivariance witness. -/
theorem ofIso_spec {G : GroupScheme S} {ξ ξ' : Obj G} (f : ξ.U ⟶ ξ'.U)
    (g : ξ.P.carrier ≅ (inverseImage f).obj ξ'.P.carrier) (h : IsEquivariant f g) :
    (ofIso f g h).f = f ∧ (ofIso f g h).g = g ∧ (ofIso f g h).equivariant = h := ⟨rfl, rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The identity comparison of torsor carriers is equivariant. -/
theorem id_equivariant {G : GroupScheme S} (ξ : Obj G) :
    IsEquivariant (𝟙 ξ.U) ((inverseImageId ξ.U).symm.app ξ.P.carrier) := by
  intro V γ x
  change ξ.P.carrier.obj.map ((Over.mapId ξ.U.left).hom.app V).op
      ((ξ.P.mulAction V).smul γ x) = _
  rw [ξ.P.act_naturality, ← groupMulEquiv_id]
  rfl

/-- Identity morphisms of the classifying stack. -/
def idHom {G : GroupScheme S} (ξ : Obj G) : Hom ξ ξ where
  f := 𝟙 ξ.U
  g := (inverseImageId ξ.U).symm.app ξ.P.carrier
  equivariant := id_equivariant ξ

/-- The composite isomorphism of torsor carriers along a composite of scheme maps. -/
def compIso {G : GroupScheme S} {ξ ξ' ξ'' : Obj G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    ξ.P.carrier ≅ (inverseImage (α.f ≫ β.f)).obj ξ''.P.carrier :=
  α.g ≪≫ (inverseImage α.f).mapIso β.g ≪≫
    (inverseImageComp α.f β.f).app ξ''.P.carrier

set_option backward.isDefEq.respectTransparency false in
/-- The composite isomorphism of torsor carriers is equivariant. -/
theorem comp_equivariant {G : GroupScheme S} {ξ ξ' ξ'' : Obj G}
    (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    IsEquivariant (α.f ≫ β.f) (compIso α β) := by
  intro V γ x
  change ξ''.P.carrier.obj.map ((Over.mapComp α.f.left β.f.left).hom.app V).op
      (β.g.hom.hom.app (op ((Over.map α.f.left).obj V))
        (α.g.hom.hom.app (op V) ((ξ.P.mulAction V).smul γ x))) = _
  rw [α.equivariant, β.equivariant, ξ''.P.act_naturality, groupMulEquiv_comp]
  rfl

/-- Composition of morphisms of the classifying stack. -/
def compHom {G : GroupScheme S} {ξ ξ' ξ'' : Obj G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    Hom ξ ξ'' where
  f := α.f ≫ β.f
  g := compIso α β
  equivariant := comp_equivariant α β

private theorem hom_ext {G : GroupScheme S} {ξ ξ' : Obj G} {α β : Hom ξ ξ'}
    (hf : α.f = β.f)
    (hg : ∀ (V : Over ξ.U.left)
      (i : (Over.map β.f.left).obj V ⟶ (Over.map α.f.left).obj V),
      i.left = 𝟙 V.left →
      ∀ x, α.g.inv.hom.app (op V) x =
        β.g.inv.hom.app (op V) (ξ'.P.carrier.obj.map i.op x)) : α = β := by
  cases α with | mk f g e =>
    cases β with | mk f' g' e' =>
      cases hf
      have hg' : g.symm = g'.symm := by
        apply Iso.ext
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext V
        apply ConcreteCategory.hom_ext
        intro x
        simpa using hg V.unop (𝟙 _) rfl x
      have h : g = g' := by
        simpa using congrArg Iso.symm hg'
      cases h
      rfl

/-- Left identity law for morphisms of the classifying stack. -/
theorem idHom_comp {G : GroupScheme S} {ξ ξ' : Obj G} (α : Hom ξ ξ') :
    compHom (idHom ξ) α = α := by
  apply hom_ext (α := compHom (idHom ξ) α) (β := α) (Category.id_comp α.f)
  intro V i hi x
  change ξ.P.carrier.obj.map ((Over.mapId ξ.U.left).inv.app V).op
      (α.g.inv.hom.app (op ((Over.map (𝟙 ξ.U.left)).obj V))
        (ξ'.P.carrier.obj.map ((Over.mapComp (𝟙 ξ.U.left) α.f.left).inv.app V).op x)) =
    α.g.inv.hom.app (op V) (ξ'.P.carrier.obj.map i.op x)
  rw [← NatTrans.naturality_apply]
  change α.g.inv.hom.app (op V)
      (ξ'.P.carrier.obj.map _ (ξ'.P.carrier.obj.map _ x)) = _
  rw [← Functor.map_comp_apply]
  congr 1
  apply ConcreteCategory.congr_hom
  apply ξ'.P.carrier.obj.congr_map
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  change (𝟙 V.left ≫ 𝟙 V.left) = i.left
  simpa using hi.symm

/-- Right identity law for morphisms of the classifying stack. -/
theorem compHom_id {G : GroupScheme S} {ξ ξ' : Obj G} (α : Hom ξ ξ') :
    compHom α (idHom ξ') = α := by
  apply hom_ext (α := compHom α (idHom ξ')) (β := α) (Category.comp_id α.f)
  intro V i hi x
  change (Over.map α.f.left).obj V ⟶ (Over.map (α.f.left ≫ 𝟙 ξ'.U.left)).obj V at i
  change ξ'.P.carrier.obj.obj (op ((Over.map (α.f.left ≫ 𝟙 ξ'.U.left)).obj V)) at x
  change α.g.inv.hom.app (op V)
      (ξ'.P.carrier.obj.map ((Over.mapId ξ'.U.left).inv.app
          ((Over.map α.f.left).obj V)).op
        (ξ'.P.carrier.obj.map ((Over.mapComp α.f.left (𝟙 ξ'.U.left)).inv.app V).op x)) =
    α.g.inv.hom.app (op V) (ξ'.P.carrier.obj.map i.op x)
  congr 1
  erw [← Functor.map_comp_apply]
  apply ConcreteCategory.congr_hom
  apply ξ'.P.carrier.obj.congr_map
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  change (𝟙 V.left ≫ 𝟙 V.left) = i.left
  simpa using hi.symm

/-- Associativity of composition of morphisms of the classifying stack. -/
theorem assocHom {G : GroupScheme S} {ξ₁ ξ₂ ξ₃ ξ₄ : Obj G}
    (α : Hom ξ₁ ξ₂) (β : Hom ξ₂ ξ₃) (γ : Hom ξ₃ ξ₄) :
    compHom (compHom α β) γ = compHom α (compHom β γ) := by
  apply hom_ext (α := compHom (compHom α β) γ)
    (β := compHom α (compHom β γ)) (Category.assoc α.f β.f γ.f)
  intro V i hi x
  change (Over.map (α.f.left ≫ (β.f.left ≫ γ.f.left))).obj V ⟶
    (Over.map ((α.f.left ≫ β.f.left) ≫ γ.f.left)).obj V at i
  change ξ₄.P.carrier.obj.obj
    (op ((Over.map ((α.f.left ≫ β.f.left) ≫ γ.f.left)).obj V)) at x
  change α.g.inv.hom.app (op V)
      (β.g.inv.hom.app (op ((Over.map α.f.left).obj V))
        (ξ₃.P.carrier.obj.map ((Over.mapComp α.f.left β.f.left).inv.app V).op
          (γ.g.inv.hom.app (op ((Over.map (α.f.left ≫ β.f.left)).obj V))
            (ξ₄.P.carrier.obj.map
              ((Over.mapComp (α.f.left ≫ β.f.left) γ.f.left).inv.app V).op x)))) =
    α.g.inv.hom.app (op V)
      (β.g.inv.hom.app (op ((Over.map α.f.left).obj V))
        (γ.g.inv.hom.app (op ((Over.map β.f.left).obj ((Over.map α.f.left).obj V)))
          (ξ₄.P.carrier.obj.map
            ((Over.mapComp β.f.left γ.f.left).inv.app ((Over.map α.f.left).obj V)).op
            (ξ₄.P.carrier.obj.map
              ((Over.mapComp α.f.left (β.f.left ≫ γ.f.left)).inv.app V).op
              (ξ₄.P.carrier.obj.map i.op x)))))
  rw [← NatTrans.naturality_apply]
  change α.g.inv.hom.app (op V)
      (β.g.inv.hom.app (op ((Over.map α.f.left).obj V))
        (γ.g.inv.hom.app _ (ξ₄.P.carrier.obj.map _ (ξ₄.P.carrier.obj.map _ x)))) = _
  congr 3
  erw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  apply ConcreteCategory.congr_hom
  apply ξ₄.P.carrier.obj.congr_map
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  change (𝟙 V.left ≫ 𝟙 V.left) = ((i.left ≫ 𝟙 V.left) ≫ 𝟙 V.left)
  simpa using hi.symm

/-- The category of objects of the classifying stack of `G`. -/
@[reducible]
def category (G : GroupScheme S) : Category (Obj G) where
  Hom ξ ξ' := Hom ξ ξ'
  id ξ := idHom ξ
  comp α β := compHom α β
  id_comp := idHom_comp
  comp_id := compHom_id
  assoc := assocHom

/-- The bundled category of schemes over `S` equipped with fppf `G`-torsors. -/
def cat (G : GroupScheme S) : Cat.{u + 1, u + 1} :=
  ⟨Obj G, category G⟩

/-- The forgetful functor sends identity morphisms to identity morphisms. -/
theorem forget_map_id {G : GroupScheme S} (ξ : Obj G) : (idHom ξ).f = 𝟙 ξ.U := rfl

/-- The forgetful functor preserves composition. -/
theorem forget_map_comp {G : GroupScheme S} {ξ ξ' ξ'' : Obj G}
    (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    (compHom α β).f = α.f ≫ β.f := rfl

/-- The forgetful functor from the classifying stack to `(Sch/S)_fppf`. -/
def forget (G : GroupScheme S) : cat G ⥤ Over S where
  obj ξ := ξ.U
  map α := α.f
  map_id := forget_map_id
  map_comp := forget_map_comp

/-- The forgetful functor sends `(U, P)` to `U`. -/
theorem forget_obj {G : GroupScheme S} (ξ : Obj G) : (forget G).obj ξ = ξ.U := rfl

/-- The forgetful functor sends a morphism `(f, g)` to `f`. -/
theorem forget_map {G : GroupScheme S} {ξ ξ' : Obj G} (α : Hom ξ ξ') :
    (forget G).map α = α.f := rfl

/-- The represented base-change identification commutes with restriction of sections. -/
theorem groupMulEquiv_naturality (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    {V W : Over U.left} (a : W ⟶ V)
    (γ : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    groupMulEquiv G f W
        ((representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map a.op γ) =
      (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)).obj.map
        ((Over.map f.left).map a).op (groupMulEquiv G f V γ) := by
  apply (groupSectionsMulEquiv G U' ((Over.map f.left).obj W)).injective
  simp only [groupMulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    groupSectionsMulEquiv_naturality]
  change (yonedaGrp.obj G).map (baseOverIso f W).inv.op
      ((yonedaGrp.obj G).map ((Over.map U.hom).map a).op
        (groupSectionsMulEquiv G U V γ)) =
    (yonedaGrp.obj G).map ((Over.map U'.hom).map ((Over.map f.left).map a)).op
      ((yonedaGrp.obj G).map (baseOverIso f V).inv.op (groupSectionsMulEquiv G U V γ))
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  apply ConcreteCategory.congr_hom
  apply (yonedaGrp.obj G).congr_map
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  change (𝟙 _ ≫ a.left) = (a.left ≫ 𝟙 _)
  simp


/-- The transported action on sections of the inverse-image carrier. -/
def pullbackSMul (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)))
    (V : Over U.left)
    (γ : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))
    (x : ((inverseImage f).obj P.carrier).obj.obj (op V)) :
    ((inverseImage f).obj P.carrier).obj.obj (op V) :=
  (P.mulAction ((Over.map f.left).obj V)).smul (groupMulEquiv G f V γ) x

/-- The transported action of the identity group section is the identity. -/
theorem pullback_one_smul (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)))
    (V : Over U.left) (x : ((inverseImage f).obj P.carrier).obj.obj (op V)) :
    pullbackSMul G f P V 1 x = x := by
  dsimp only [pullbackSMul]
  rw [map_one]
  exact (P.mulAction _).one_smul x

/-- The transported action respects multiplication of group sections. -/
theorem pullback_mul_smul (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)))
    (V : Over U.left)
    (γ δ : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))
    (x : ((inverseImage f).obj P.carrier).obj.obj (op V)) :
    pullbackSMul G f P V (γ * δ) x =
      pullbackSMul G f P V γ (pullbackSMul G f P V δ x) := by
  dsimp only [pullbackSMul]
  rw [map_mul]
  exact (P.mulAction _).mul_smul _ _ x

/-- The group action on the actual inverse-image carrier, transported through base change. -/
@[reducible]
def pullbackMulAction (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)))
    (V : Over U.left) :
    MulAction
      ((representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))
      (((inverseImage f).obj P.carrier).obj.obj (op V)) where
  smul := pullbackSMul G f P V
  one_smul := pullback_one_smul G f P V
  mul_smul := pullback_mul_smul G f P V

/-- Restriction is equivariant for the transported torsor action. -/
theorem pullback_act_naturality (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)))
    {V W : Over U.left} (a : W ⟶ V)
    (γ : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))
    (x : ((inverseImage f).obj P.carrier).obj.obj (op V)) :
    ((inverseImage f).obj P.carrier).obj.map a.op
        ((pullbackMulAction G f P V).smul γ x) =
      (pullbackMulAction G f P W).smul
        ((representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map a.op γ)
        (((inverseImage f).obj P.carrier).obj.map a.op x) := by
  change P.carrier.obj.map ((Over.map f.left).map a).op
      ((P.mulAction _).smul (groupMulEquiv G f V γ) x) = _
  rw [P.act_naturality]
  change (P.mulAction _).smul _ _ = (P.mulAction _).smul _ _
  rw [groupMulEquiv_naturality]
  rfl

/-- The inverse-image torsor action is pretransitive. -/
theorem pullback_isPretransitive (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)))
    (V : Over U.left) :
    @MulAction.IsPretransitive _ _ (pullbackMulAction G f P V).toSMul := by
  letI := pullbackMulAction G f P V
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := (P.isPretransitive ((Over.map f.left).obj V)).exists_smul_eq x y
  refine ⟨(groupMulEquiv G f V).symm γ, ?_⟩
  change (P.mulAction _).smul (groupMulEquiv G f V ((groupMulEquiv G f V).symm γ)) x = y
  rw [MulEquiv.apply_symm_apply]
  exact hγ

/-- The inverse-image torsor action is free. -/
theorem pullback_isCancelSMul (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)))
    (V : Over U.left) :
    @IsCancelSMul _ _ (pullbackMulAction G f P V).toSMul := by
  letI := pullbackMulAction G f P V
  refine { left_cancel' := ?_, right_cancel' := ?_ }
  · intro γ x y h
    exact (P.isCancelSMul ((Over.map f.left).obj V)).left_cancel' _ _ _ h
  · intro γ δ x h
    apply (groupMulEquiv G f V).injective
    exact (P.isCancelSMul ((Over.map f.left).obj V)).right_cancel' _ _ _ h

/-- Local sections of a torsor restrict to local sections of its inverse image. -/
theorem pullback_locallyNonempty (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)))
    (V : Over U.left) :
    ∃ R : Sieve V, R ∈ (Scheme.fppfTopology.over U.left) V ∧
      ∀ ⦃W : Over U.left⦄ (a : W ⟶ V), R a →
        Nonempty (((inverseImage f).obj P.carrier).obj.obj (op W)) := by
  obtain ⟨R, hR, h⟩ := P.locallyNonempty ((Over.map f.left).obj V)
  refine ⟨R.functorPullback (Over.map f.left),
    (Over.map f.left).cover_lift _ _ hR, ?_⟩
  intro W a ha
  exact h ((Over.map f.left).map a) ha

/-- Pullback in the actual torsor model. The carrier is restriction of the given sheaf;
its action uses the represented base-change equivalence, with no object selected by descent. -/
def pullbackTorsor (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G))) :
    Sheaf.Torsor (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)) where
  carrier := (inverseImage f).obj P.carrier
  mulAction := pullbackMulAction G f P
  act_naturality := pullback_act_naturality G f P
  isPretransitive := pullback_isPretransitive G f P
  isCancelSMul := pullback_isCancelSMul G f P
  locallyNonempty := pullback_locallyNonempty G f P

/-- Reindex an actual torsor object along a morphism of schemes over the base. -/
def pullbackObj {G : GroupScheme S} (ξ : Obj G) {U : Over S} (f : U ⟶ ξ.U) : Obj G :=
  ofTorsor U (pullbackTorsor G f ξ.P)

/-- The canonical arrow from the reindexed object uses the identity of restricted carriers. -/
def pullbackHom {G : GroupScheme S} (ξ : Obj G) {U : Over S} (f : U ⟶ ξ.U) :
    Hom (pullbackObj ξ f) ξ where
  f := f
  g := Iso.refl _
  equivariant := by intro V γ x; rfl

/-- Pullback retains the specified inverse-image sheaf. -/
@[simp]
theorem pullbackObj_carrier {G : GroupScheme S} (ξ : Obj G) {U : Over S} (f : U ⟶ ξ.U) :
    (pullbackObj ξ f).P.carrier = (inverseImage f).obj ξ.P.carrier := rfl

/-- The canonical pullback arrow lies over its specified base map. -/
@[simp]
theorem pullbackHom_f {G : GroupScheme S} (ξ : Obj G) {U : Over S} (f : U ⟶ ξ.U) :
    (pullbackHom ξ f).f = f := rfl

/-- The canonical trivial torsor in the actual torsor model, over the supplied base. -/
def trivialObj (G : GroupScheme S) (U : Over S) : Obj G :=
  ofTorsor U (Sheaf.Torsor.trivial
    (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)))

/-- The canonical trivial torsor lies over `U`. -/
@[simp]
theorem trivialObj_U (G : GroupScheme S) (U : Over S) : (trivialObj G U).U = U := rfl

/-- A group section on `U`, restricted to an object of its big site. -/
def sectionRestrict (G : GroupScheme S) (U : Over S)
    (γ : (yonedaGrp.obj G).obj (op U)) (V : Over U.left) :
    (yonedaGrp.obj G).obj (op ((Over.map U.hom).obj V)) :=
  (yonedaGrp.obj G).map (Over.homMk V.hom : (Over.map U.hom).obj V ⟶ U).op γ

/-- Restricting a group section to the big site commutes with further restriction. -/
theorem sectionRestrict_naturality (G : GroupScheme S) (U : Over S)
    (γ : (yonedaGrp.obj G).obj (op U)) {V W : Over U.left} (a : W ⟶ V) :
    (yonedaGrp.obj G).map ((Over.map U.hom).map a).op (sectionRestrict G U γ V) =
      sectionRestrict G U γ W := by
  dsimp only [sectionRestrict]
  rw [← Functor.map_comp_apply]
  apply ConcreteCategory.congr_hom
  apply (yonedaGrp.obj G).congr_map
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  exact Over.w a

/-- A quotient label, expressed as a section of the represented base-changed group. -/
def trivialGroupSection (G : GroupScheme S) (U : Over S)
    (γ : (yonedaGrp.obj G).obj (op U)) (V : Over U.left) :
    (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V) :=
  (groupSectionsMulEquiv G U V).symm (sectionRestrict G U γ V)

/-- The base-changed label commutes with restriction of sections. -/
theorem trivialGroupSection_naturality (G : GroupScheme S) (U : Over S)
    (γ : (yonedaGrp.obj G).obj (op U)) {V W : Over U.left} (a : W ⟶ V) :
    (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map a.op
        (trivialGroupSection G U γ V) = trivialGroupSection G U γ W := by
  apply (groupSectionsMulEquiv G U W).injective
  rw [groupSectionsMulEquiv_naturality]
  simp only [trivialGroupSection, MulEquiv.apply_symm_apply]
  exact sectionRestrict_naturality G U γ a

/-- On trivial left torsors a quotient arrow acts by right multiplication by its inverse.
Both directions are explicit: the inverse first reverses base change and then multiplies
on the right by the original section. -/
def trivialMapEquiv (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) (V : Over U.left) :
    (trivialObj G U).P.carrier.obj.obj (op V) ≃
      ((inverseImage f).obj (trivialObj G U').P.carrier).obj.obj (op V) :=
  ({ toFun := fun x ↦ x * (trivialGroupSection G U γ V)⁻¹
     invFun := fun x ↦ x * trivialGroupSection G U γ V
     left_inv := by intro x; simp [mul_assoc]
     right_inv := by intro x; simp [mul_assoc] } :
      (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V) ≃
        (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)).trans
    (groupMulEquiv G f V).toEquiv

/-- Right translation commutes with restriction of trivial torsor sections. -/
theorem trivialMapEquiv_naturality (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) {V W : Over U.left} (a : W ⟶ V)
    (x : (trivialObj G U).P.carrier.obj.obj (op V)) :
    trivialMapEquiv G f γ W ((trivialObj G U).P.carrier.obj.map a.op x) =
      ((inverseImage f).obj (trivialObj G U').P.carrier).obj.map a.op
        (trivialMapEquiv G f γ V x) := by
  let x' : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V) := x
  change groupMulEquiv G f W
      ((representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map a.op x' *
        (trivialGroupSection G U γ W)⁻¹) =
    (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)).obj.map
      ((Over.map f.left).map a).op
      (groupMulEquiv G f V (x' * (trivialGroupSection G U γ V)⁻¹))
  rw [← groupMulEquiv_naturality]
  congr 1
  rw [map_mul, map_inv, trivialGroupSection_naturality]

/-- The forward map on trivial torsors is right translation followed by base change. -/
theorem trivialMapEquiv_apply (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) (V : Over U.left)
    (x : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    trivialMapEquiv G f γ V x =
      groupMulEquiv G f V (x * (trivialGroupSection G U γ V)⁻¹) := rfl

/-- The section formula commutes with the regular left actions. -/
theorem trivialMapEquiv_mul (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) (V : Over U.left)
    (δ x : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    trivialMapEquiv G f γ V (((trivialObj G U).P.mulAction V).smul δ x) =
      ((trivialObj G U').P.mulAction ((Over.map f.left).obj V)).smul
        (groupMulEquiv G f V δ) (trivialMapEquiv G f γ V x) := by
  let H : GrpCat :=
    (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)
  let K : GrpCat := (representableGroup .fppf
    ((Over.pullback U'.hom).mapGrp.obj G)).obj.obj (op ((Over.map f.left).obj V))
  let δ' : H := δ
  let x' : H := x
  change trivialMapEquiv G f γ V (δ' * x') =
    @Mul.mul K inferInstance (groupMulEquiv G f V δ') (trivialMapEquiv G f γ V x')
  rw [trivialMapEquiv_apply, trivialMapEquiv_apply]
  exact (congrArg (groupMulEquiv G f V)
    (mul_assoc δ' x' (trivialGroupSection G U γ V)⁻¹)).trans
      ((groupMulEquiv G f V).map_mul' δ' (x' * (trivialGroupSection G U γ V)⁻¹))

/-- The carrier comparison for a quotient arrow between trivial torsors. -/
def trivialCarrierIso (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) :
    (trivialObj G U).P.carrier ≅ (inverseImage f).obj (trivialObj G U').P.carrier :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun V ↦ (trivialMapEquiv G f γ V.unop).toIso)
    (by
      intro V W a
      ext x
      exact trivialMapEquiv_naturality G f γ a.unop x))

/-- The forward carrier map is the specified right-translation formula. -/
@[simp]
theorem trivialCarrierIso_hom_app (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) (V : Over U.left)
    (x : (trivialObj G U).P.carrier.obj.obj (op V)) :
    (trivialCarrierIso G f γ).hom.hom.app (op V) x = trivialMapEquiv G f γ V x := rfl

/-- The inverse carrier map is explicitly the inverse of the same section equivalence. -/
@[simp]
theorem trivialCarrierIso_inv_app (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) (V : Over U.left)
    (x : ((inverseImage f).obj (trivialObj G U').P.carrier).obj.obj (op V)) :
    (trivialCarrierIso G f γ).inv.hom.app (op V) x = (trivialMapEquiv G f γ V).symm x := rfl

set_option maxHeartbeats 2000000 in
/-- Right translation intertwines the regular left actions. -/
theorem trivialCarrierIso_equivariant (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) :
    IsEquivariant (ξ := trivialObj G U) (ξ' := trivialObj G U')
      f (trivialCarrierIso G f γ) := by
  intro V δ x
  simp only [trivialCarrierIso_hom_app]
  exact trivialMapEquiv_mul G f γ V δ x

/-- The actual torsor morphism attached to a base map and a quotient group section. -/
def trivialHom (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) : Hom (trivialObj G U) (trivialObj G U') :=
  ofIso f (trivialCarrierIso G f γ) (trivialCarrierIso_equivariant G f γ)

/-- The underlying base map of a quotient arrow is retained. -/
@[simp]
theorem trivialHom_f (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) : (trivialHom G f γ).f = f := rfl

/-- Equivariant arrows between trivial left torsors act by right translation
by the inverse label, followed by the specified base-change equivalence. -/
@[simp]
theorem trivialHom_hom_app (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) (V : Over U.left)
    (x : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    (trivialHom G f γ).g.hom.hom.app (op V) x =
      groupMulEquiv G f V (x * (trivialGroupSection G U γ V)⁻¹) := rfl

/-- The inverse arrow reverses base change and multiplies on the right by the
original label. In particular, it does not use left translation. -/
@[simp]
theorem trivialHom_inv_app (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (γ : (yonedaGrp.obj G).obj (op U)) (V : Over U.left)
    (x : ((inverseImage f).obj (trivialObj G U').P.carrier).obj.obj (op V)) :
    (trivialHom G f γ).g.inv.hom.app (op V) x =
      (groupMulEquiv G f V).symm x * trivialGroupSection G U γ V := rfl

/-- Recover the quotient label of a map between trivial left torsors by evaluating
at the unit over `U`, reversing base change, and taking the group inverse.
The last precomposition removes `id_U ≫ (U → S)` from the slice object. -/
def trivialHomGroupSection (G : GroupScheme S) {U U' : Over S}
    (φ : Hom (trivialObj G U) (trivialObj G U')) :
    (yonedaGrp.obj G).obj (op U) :=
  let V : Over U.left := Over.mk (𝟙 U.left)
  let e : U ⟶ (Over.map U.hom).obj V := Over.homMk (𝟙 U.left) (by
    change 𝟙 U.left ≫ (𝟙 U.left ≫ U.hom) = U.hom
    simp only [Category.id_comp])
  (yonedaGrp.obj G).map e.op
    (groupSectionsMulEquiv G U V
      ((groupMulEquiv G φ.f V).symm (φ.g.hom.hom.app (op V)
        (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj
          (op V)))))⁻¹

set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] trivialObj ofTorsor Sheaf.Torsor.trivial

/-- Evaluation at the unit recovers the label used by right translation. -/
@[simp]
theorem trivialHomGroupSection_trivialHom (G : GroupScheme S)
    {U U' : Over S} (f : U ⟶ U') (γ : (yonedaGrp.obj G).obj (op U)) :
    trivialHomGroupSection G (trivialHom G f γ) = γ := by
  let V₀ : Over U.left := Over.mk (𝟙 U.left)
  let e : U ⟶ (Over.map U.hom).obj V₀ := Over.homMk (𝟙 U.left) (by
    change 𝟙 U.left ≫ (𝟙 U.left ≫ U.hom) = U.hom
    simp only [Category.id_comp])
  change ((yonedaGrp.obj G).map e.op
    (groupSectionsMulEquiv G U V₀
      ((groupMulEquiv G f V₀).symm (groupMulEquiv G f V₀
        (1 * (trivialGroupSection G U γ V₀)⁻¹)))))⁻¹ = γ
  simp only [one_mul, MulEquiv.symm_apply_apply, map_inv, inv_inv,
    trivialGroupSection, MulEquiv.apply_symm_apply]
  dsimp only [sectionRestrict]
  rw [← Functor.map_comp_apply]
  change (yonedaGrp.obj G).map _ γ = γ
  have h : e ≫ (Over.homMk V₀.hom : (Over.map U.hom).obj V₀ ⟶ U) = 𝟙 U := by
    apply Over.OverMorphism.ext
    change 𝟙 U.left ≫ 𝟙 U.left = 𝟙 U.left
    exact Category.id_comp _
  rw [← op_comp, h]
  exact ConcreteCategory.congr_hom ((yonedaGrp.obj G).map_id (op U)) γ



/-- Naturality determines the recovered label on every object of the big site. -/
theorem trivialHomGroupSection_restrict (G : GroupScheme S) {U U' : Over S}
    (φ : Hom (trivialObj G U) (trivialObj G U')) (V : Over U.left) :
    trivialGroupSection G U (trivialHomGroupSection G φ) V =
      ((groupMulEquiv G φ.f V).symm (φ.g.hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))))⁻¹ := by
  let V₀ : Over U.left := Over.mk (𝟙 U.left)
  let a : V ⟶ V₀ := Over.homMk V.hom (by
    change V.hom ≫ 𝟙 U.left = V.hom
    exact Category.comp_id _)
  let q := (groupMulEquiv G φ.f V₀).symm (φ.g.hom.hom.app (op V₀) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V₀)))
  have hn : φ.g.hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) =
      (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)).obj.map
        ((Over.map φ.f.left).map a).op (φ.g.hom.hom.app (op V₀) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V₀))) := by
    have h := ConcreteCategory.congr_hom (φ.g.hom.hom.naturality a.op) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V₀))
    change φ.g.hom.hom.app (op V)
      ((representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map a.op 1) =
      (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)).obj.map
        ((Over.map φ.f.left).map a).op
        (φ.g.hom.hom.app (op V₀)
          (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V₀))) at h
    simpa only [map_one] using h
  have hq : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map
      a.op q = (groupMulEquiv G φ.f V).symm (φ.g.hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))) := by
    apply (groupMulEquiv G φ.f V).injective
    rw [groupMulEquiv_naturality, MulEquiv.apply_symm_apply]
    simpa only [q, MulEquiv.apply_symm_apply] using hn.symm
  rw [← hq, ← map_inv]
  apply (groupSectionsMulEquiv G U V).injective
  rw [groupSectionsMulEquiv_naturality]
  simp only [trivialGroupSection, MulEquiv.apply_symm_apply]
  dsimp only [sectionRestrict, trivialHomGroupSection]
  simp only [map_inv]
  rw [← Functor.map_comp_apply]
  congr 1

/-- Every equivariant map of trivial torsors is the specified right translation
by the inverse of its recovered label, including its original base map. -/
theorem trivialHom_recover (G : GroupScheme S) {U U' : Over S}
    (φ : Hom (trivialObj G U) (trivialObj G U')) :
    trivialHom G φ.f (trivialHomGroupSection G φ) = φ := by
  have hg : (trivialHom G φ.f (trivialHomGroupSection G φ)).g = φ.g := by
    apply CategoryTheory.Iso.ext
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro x
    change trivialMapEquiv G φ.f (trivialHomGroupSection G φ) V.unop x =
      φ.g.hom.hom.app V x
    rw [trivialMapEquiv_apply]
    rw [trivialHomGroupSection_restrict, inv_inv, map_mul, MulEquiv.apply_symm_apply]
    have h := φ.equivariant V.unop x (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj V)
    let H : GrpCat :=
      (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj V
    let K : GrpCat :=
      (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)).obj.obj
        (op ((Over.map φ.f.left).obj V.unop))
    change φ.g.hom.hom.app V (@Mul.mul H inferInstance x (1 : H)) =
      @Mul.mul K inferInstance (groupMulEquiv G φ.f V.unop x)
        (φ.g.hom.hom.app V (1 : H)) at h
    have hx : @Mul.mul H inferInstance x (1 : H) = x := @mul_one H inferInstance x
    rw [hx] at h
    exact h.symm
  cases φ
  simp only [trivialHom, ofIso, Hom.mk.injEq] at hg ⊢
  exact ⟨True.intro, heq_of_eq hg⟩


/-- Group sections classify all equivariant arrows between the canonical
trivial torsors over a fixed base map. For the identity base map these are
precisely the trivial-torsor automorphisms; the inverse label convention is
recorded by `trivialHom_hom_app` and `trivialHom_inv_app`. -/
def trivialHomEquiv (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U') :
    (yonedaGrp.obj G).obj (op U) ≃
      {φ : Hom (trivialObj G U) (trivialObj G U') // φ.f = f} where
  toFun γ := ⟨trivialHom G f γ, rfl⟩
  invFun φ := trivialHomGroupSection G φ.1
  left_inv := trivialHomGroupSection_trivialHom G f
  right_inv φ := by
    apply Subtype.ext
    have h := trivialHom_recover G φ.1
    rw [φ.2] at h
    exact h

/-- Restrict a specified local section to a test scheme over its domain. -/
def localSectionRes {G : GroupScheme S} (ξ : Obj G) {U : Over S} (f : U ⟶ ξ.U)
    (s : ξ.P.Sections (Over.mk f.left)) (V : Over U.left) :
    ξ.P.Sections ((Over.map f.left).obj V) :=
  ξ.P.res (Over.homMk V.hom : (Over.map f.left).obj V ⟶ Over.mk f.left) s

/-- A specified section trivializes the pullback torsor. The inverse recovers
the unique scalar taking that section to the input; its bijectivity is proved
by the torsor's free and transitive action, rather than an effectivity axiom. -/
def localSectionEquiv {G : GroupScheme S} (ξ : Obj G) {U : Over S} (f : U ⟶ ξ.U)
    (s : ξ.P.Sections (Over.mk f.left)) (V : Over U.left) :
    (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V) ≃
      ξ.P.Sections ((Over.map f.left).obj V) :=
  (groupMulEquiv G f V).toEquiv.trans
    (Equiv.ofBijective (fun g ↦ (ξ.P.mulAction _).smul g (localSectionRes ξ f s V))
      (ξ.P.simplyTransitive _ (localSectionRes ξ f s V)))

/-- The forward local trivialization is translation of the supplied section. -/
@[simp]
theorem localSectionEquiv_apply {G : GroupScheme S} (ξ : Obj G) {U : Over S}
    (f : U ⟶ ξ.U) (s : ξ.P.Sections (Over.mk f.left)) (V : Over U.left)
    (g : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    localSectionEquiv ξ f s V g =
      (ξ.P.mulAction _).smul (groupMulEquiv G f V g) (localSectionRes ξ f s V) := rfl

/-- Trivialization by a section commutes with every restriction. -/
theorem localSectionEquiv_natural {G : GroupScheme S} (ξ : Obj G) {U : Over S}
    (f : U ⟶ ξ.U) (s : ξ.P.Sections (Over.mk f.left)) {V W : Over U.left}
    (a : W ⟶ V)
    (g : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    localSectionEquiv ξ f s W
        ((representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map a.op g) =
      ξ.P.res ((Over.map f.left).map a) (localSectionEquiv ξ f s V g) := by
  rw [localSectionEquiv_apply, localSectionEquiv_apply, ξ.P.res_smul,
    groupMulEquiv_naturality]
  congr 1
  dsimp only [localSectionRes, Sheaf.Torsor.res, Sheaf.PseudoTorsor.res]
  rw [← Functor.map_comp_apply]
  have hm : (Over.homMk W.hom : (Over.map f.left).obj W ⟶ Over.mk f.left) =
      (Over.map f.left).map a ≫
        (Over.homMk V.hom : (Over.map f.left).obj V ⟶ Over.mk f.left) := by
    apply Over.OverMorphism.ext
    exact (Over.w a).symm
  exact congrArg (fun k : (Over.map f.left).obj W ⟶ Over.mk f.left ↦
    ξ.P.carrier.obj.map k.op s) hm

/-- The actual carrier isomorphism attached to a supplied local section. -/
def localSectionCarrierIso {G : GroupScheme S} (ξ : Obj G) {U : Over S}
    (f : U ⟶ ξ.U) (s : ξ.P.Sections (Over.mk f.left)) :
    (trivialObj G U).P.carrier ≅ (inverseImage f).obj ξ.P.carrier :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun V ↦ (localSectionEquiv ξ f s V.unop).toIso)
    (by
      intro V W a
      ext g
      exact localSectionEquiv_natural ξ f s a.unop g))

/-- Translation of a section intertwines the regular and torsor left actions. -/
theorem localSectionCarrierIso_equivariant {G : GroupScheme S} (ξ : Obj G)
    {U : Over S} (f : U ⟶ ξ.U) (s : ξ.P.Sections (Over.mk f.left)) :
    IsEquivariant (ξ := trivialObj G U) (ξ' := ξ) f (localSectionCarrierIso ξ f s) := by
  intro V g h
  let H : GrpCat := (representableGroup .fppf
    ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)
  let g' : H := g
  let h' : H := h
  change (ξ.P.mulAction _).smul (groupMulEquiv G f V (g' * h')) _ =
    (ξ.P.mulAction _).smul (groupMulEquiv G f V g')
      ((ξ.P.mulAction _).smul (groupMulEquiv G f V h') _)
  rw [map_mul]
  exact (ξ.P.mulAction _).mul_smul _ _ _

/-- The specified local section gives an actual arrow from the trivial torsor. -/
def localSectionHom {G : GroupScheme S} (ξ : Obj G) {U : Over S}
    (f : U ⟶ ξ.U) (s : ξ.P.Sections (Over.mk f.left)) : Hom (trivialObj G U) ξ :=
  ofIso f (localSectionCarrierIso ξ f s) (localSectionCarrierIso_equivariant ξ f s)

@[simp]
theorem localSectionHom_f {G : GroupScheme S} (ξ : Obj G) {U : Over S}
    (f : U ⟶ ξ.U) (s : ξ.P.Sections (Over.mk f.left)) :
    (localSectionHom ξ f s).f = f := rfl

/-- All actual local sections, keeping the section as data in the cover index. -/
structure SectionChart {G : GroupScheme S} (ξ : Obj G) where
  base : Over S
  arrow : base ⟶ ξ.U
  section_ : ξ.P.Sections (Over.mk arrow.left)

/-- The carrier factor through an arbitrary torsor arrow uses its specified inverse. -/
def cartesianFactorIso {G : GroupScheme S} {x y z : Obj G}
    (α : Hom x z) (β : Hom y z) (f : x.U ⟶ y.U) (h : α.f = f ≫ β.f) :
    x.P.carrier ≅ (inverseImage f).obj y.P.carrier :=
  α.g ≪≫ eqToIso (congrArg (fun k ↦ (inverseImage k).obj z.P.carrier) h) ≪≫
    (inverseImageComp f β.f).symm.app z.P.carrier ≪≫
      (inverseImage f).mapIso β.g.symm

set_option backward.isDefEq.respectTransparency false in
/-- Factoring a composite base map preserves equivariance. -/
theorem cartesianFactorIso_equivariant {G : GroupScheme S} {x y z : Obj G}
    (α : Hom x z) (β : Hom y z) (f : x.U ⟶ y.U) (h : α.f = f ≫ β.f) :
    IsEquivariant f (cartesianFactorIso α β f h) := by
  rcases α with ⟨a, e, he⟩
  dsimp only at h
  subst a
  intro V γ t
  change β.g.inv.hom.app (op ((Over.map f.left).obj V))
      (z.P.carrier.obj.map ((Over.mapComp f.left β.f.left).inv.app V).op
        (e.hom.hom.app (op V) ((x.P.mulAction V).smul γ t))) = _
  rw [he, z.P.act_naturality]
  have hg :
      (representableGroup .fppf ((Over.pullback z.U.hom).mapGrp.obj G)).obj.map
          ((Over.mapComp f.left β.f.left).inv.app V).op
          (groupMulEquiv G (f ≫ β.f) V γ) =
        groupMulEquiv G β.f ((Over.map f.left).obj V) (groupMulEquiv G f V γ) := by
    rw [← groupMulEquiv_comp G f β.f V γ]
    simp only [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id_app, op_id]
    exact ConcreteCategory.congr_hom
      ((representableGroup .fppf ((Over.pullback z.U.hom).mapGrp.obj G)).obj.map_id _) _
  rw [hg]
  let b := (((sheafToPresheaf _ _).mapIso β.g).app
    (op ((Over.map f.left).obj V))).toEquiv
  let v := z.P.carrier.obj.map ((Over.mapComp f.left β.f.left).inv.app V).op
    (e.hom.hom.app (op V) t)
  change b.symm ((z.P.mulAction _).smul
      (groupMulEquiv G β.f ((Over.map f.left).obj V) (groupMulEquiv G f V γ)) v) =
    (y.P.mulAction _).smul (groupMulEquiv G f V γ) (b.symm v)
  apply b.injective
  rw [Equiv.apply_symm_apply]
  have hb := β.equivariant ((Over.map f.left).obj V) (groupMulEquiv G f V γ) (b.symm v)
  change b ((y.P.mulAction _).smul (groupMulEquiv G f V γ) (b.symm v)) =
    (z.P.mulAction _).smul
      (groupMulEquiv G β.f ((Over.map f.left).obj V) (groupMulEquiv G f V γ))
      (b (b.symm v)) at hb
  rw [Equiv.apply_symm_apply] at hb
  exact hb.symm

/-- The factor of a torsor arrow over a prescribed base factorization. -/
def cartesianFactor {G : GroupScheme S} {x y z : Obj G}
    (α : Hom x z) (β : Hom y z) (f : x.U ⟶ y.U) (h : α.f = f ≫ β.f) : Hom x y :=
  ofIso f (cartesianFactorIso α β f h) (cartesianFactorIso_equivariant α β f h)

/-- The explicit carrier factor composes to the original torsor arrow. -/
theorem cartesianFactor_fac {G : GroupScheme S} {x y z : Obj G}
    (α : Hom x z) (β : Hom y z) (f : x.U ⟶ y.U) (h : α.f = f ≫ β.f) :
    compHom (cartesianFactor α β f h) β = α := by
  rcases α with ⟨a, e, he⟩
  dsimp only at h
  subst a
  suffices e ≪≫ (inverseImageComp f β.f).symm.app z.P.carrier ≪≫
      (inverseImageComp f β.f).app z.P.carrier = e by
    simpa [compHom, cartesianFactor, ofIso, cartesianFactorIso, compIso,
      Functor.mapIso_symm, Iso.trans_assoc, Hom.mk.injEq] using this
  apply Iso.ext
  change e.hom ≫ ((inverseImageComp f β.f).inv.app z.P.carrier ≫
    (inverseImageComp f β.f).hom.app z.P.carrier) = e.hom
  rw [Iso.inv_hom_id_app, Category.comp_id]

/-- A torsor arrow cancels on the right among arrows over the same base map. -/
theorem compHom_right_cancel {G : GroupScheme S} {x y z : Obj G}
    (α α' : Hom x y) (β : Hom y z) (hf : α.f = α'.f)
    (hcomp : compHom α β = compHom α' β) : α = α' := by
  rcases α with ⟨a, e, he⟩
  rcases α' with ⟨a', e', he'⟩
  dsimp only at hf
  subst a'
  simp only [compHom, Hom.mk.injEq] at hcomp
  have hg : e.hom = e'.hom := by
    apply (cancel_mono ((inverseImage a).map β.g.hom ≫
      ((inverseImageComp a β.f).app z.P.carrier).hom)).mp
    simpa only [compIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using
      congrArg Iso.hom (eq_of_heq hcomp.2)
  have hee : e = e' := Iso.ext hg
  cases hee
  rfl

/-- Every torsor arrow satisfies the cartesian universal property, with an explicit factor. -/
theorem hom_isStronglyCartesian {G : GroupScheme S} {x y : Obj G} (α : Hom x y) :
    (forget G).IsStronglyCartesian α.f α := by
  refine { toIsHomLift := IsHomLift.of_fac (forget G) α.f α rfl rfl (by
    simp [forget]), universal_property' := ?_ }
  intro z f β hβ
  have h : β.f = f ≫ α.f :=
    (IsHomLift.eq_of_isHomLift (forget G) (f ≫ α.f) β).symm
  refine ⟨cartesianFactor β α f h, ⟨?_, cartesianFactor_fac β α f h⟩, ?_⟩
  · exact IsHomLift.of_fac (forget G) f _ rfl rfl (by
      simp [forget, cartesianFactor, ofIso])
  · intro φ hφ
    letI := hφ.1
    have hf : φ.f = f := (IsHomLift.eq_of_isHomLift (forget G) f φ).symm
    exact compHom_right_cancel φ (cartesianFactor β α f h) α hf
      (hφ.2.trans (cartesianFactor_fac β α f h).symm)

/-- The forgetful functor is fibered in groupoids. -/
instance instIsFiberedInGroupoids (G : GroupScheme S) :
    Functor.IsFibered.InGroupoids (forget G) where
  toIsFibered := Functor.IsFibered.of_exists_isStronglyCartesian (by
    intro x U f
    exact ⟨pullbackObj x f, pullbackHom x f, hom_isStronglyCartesian (pullbackHom x f)⟩)
  all_isCartesian α := by
    change (forget G).IsCartesian α.f α
    letI := hom_isStronglyCartesian α
    infer_instance

/-- The forgetful functor is a stack in groupoids on the big fppf site. -/
instance instIsStackInGroupoids (G : GroupScheme S) :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) (forget G) := sorry

/-- The stack in groupoids of fppf `G`-torsors over `(Sch/S)_fppf`. -/
def stack (G : GroupScheme S) : StackOver.Groupoids (Scheme.fppfTopology.over S) :=
  StackOver.Groupoids.ofProjection (Scheme.fppfTopology.over S) (forget G)

/-- The projection of `stack` is the forgetful functor to `(Sch/S)_fppf`. -/
theorem stack_p (G : GroupScheme S) : (stack G).p = forget G := rfl

end Classifying

/-- The classifying stack of fppf `G`-torsors, as a category fibred in groupoids
over `(Sch/S)_fppf`. -/
def classifyingStack {S : Scheme.{u}} (G : GroupScheme S) :
    FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S) :=
  FiberedCategoryOver.Groupoids.ofFunctor (Classifying.forget G)

/-- The projection of `classifyingStack G` is the forgetful functor on objects. -/
theorem classifyingStack_p {S : Scheme.{u}} (G : GroupScheme S) :
    (classifyingStack G).p = Classifying.forget G := rfl

end AlgebraicGeometry.GroupScheme
