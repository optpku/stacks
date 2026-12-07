module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.RelativeSheafComparison
public import ReasLib.AlgebraicGeometry.SheafTorsor.Relative.Stack
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Hom.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Basic

/-!
# The category and stack of relative sheaf torsors
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.SheafTorsors

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)

/-- An object of `𝒢/ℬ`-Torsors: a scheme `U` over `S`, a section of `ℬ` over `U`,
and a torsor under `U ×_{b,ℬ} 𝒢`. -/
structure Object (G : GroupAlgebraicSpace B) where
  /-- The underlying scheme over `S`. -/
  U : Over S
  /-- The section of `ℬ` over `U`. -/
  b : ofOver U ⟶ B
  /-- The sheaf torsor under `U ×_{b,ℬ} 𝒢`. -/
  P : Sheaf.Torsor (baseChangeGroupSheaf G b)

/-- View a specialized torsor through the general relative sheaf owner.
The base section is the Yoneda image of the geometric base morphism. -/
def Object.toRelative (ξ : Object G) :
    AlgebraicGeometry.SheafTorsorsOver.Obj
      (RelativeSheafComparison.relativeGroup G) where
  U := ξ.U
  b := RelativeSheafComparison.baseSectionEquiv ξ.U ξ.b
  P := RelativeSheafComparison.relativeTorsor G ξ.b ξ.P

@[simp]
theorem Object.toRelative_U (ξ : Object G) : (ξ.toRelative G).U = ξ.U := rfl

@[simp]
theorem Object.toRelative_b (ξ : Object G) :
    (ξ.toRelative G).b = yonedaEquiv ξ.b := rfl

@[simp]
theorem Object.toRelative_carrier (ξ : Object G) :
    (ξ.toRelative G).P.carrier = ξ.P.carrier := rfl

/-- Assemble an object of `𝒢/ℬ`-Torsors from a scheme, a section of `ℬ`, and a
sheaf torsor. -/
def ofTorsor (U : Over S) (b : ofOver U ⟶ B)
    (P : Sheaf.Torsor (baseChangeGroupSheaf G b)) : Object G where
  U := U
  b := b
  P := P

/-- The constructor of `Object` stores the supplied scheme, section, and torsor. -/
theorem ofTorsor_spec (U : Over S) (b : ofOver U ⟶ B)
    (P : Sheaf.Torsor (baseChangeGroupSheaf G b)) :
    (ofTorsor G U b P).U = U ∧ (ofTorsor G U b P).b = b ∧
      (ofTorsor G U b P).P = P :=
  ⟨rfl, rfl, rfl⟩

/-- A carrier isomorphism over `f` is equivariant if it intertwines the
`𝒢`-actions after identifying group sections along inverse image. -/
def IsEquivariant (ξ ξ' : Object G) (f : ξ.U ⟶ ξ'.U)
    (h : ξ.b = ofOverMap f ≫ ξ'.b)
    (g : (AlgebraicGeometry.SheafTorsors.inverseImage f).obj ξ'.P.carrier ≅ ξ.P.carrier) : Prop :=
  ∀ (V : Over ξ.U.left)
    (gp : FiberPoint G ξ.b V)
    (x : ((AlgebraicGeometry.SheafTorsors.inverseImage f).obj ξ'.P.carrier).obj.obj (op V)),
    g.hom.hom.app (op V)
        ((ξ'.P.mulAction ((Over.map f.left).obj V)).smul
          (groupMulEquiv G f ξ'.b V (FiberPoint.transport G h gp)) x) =
      (ξ.P.mulAction V).smul gp (g.hom.hom.app (op V) x)

/-- A morphism of `𝒢/ℬ`-Torsors: a map of schemes over `B` and an equivariant
isomorphism `f⁻¹ℱ' ≅ ℱ` of sheaf torsors. -/
structure Hom {G : GroupAlgebraicSpace B} (ξ ξ' : Object G) where
  /-- The underlying morphism of schemes over `S`. -/
  f : ξ.U ⟶ ξ'.U
  /-- The morphism `f` lies over `ℬ`. -/
  comm : ξ.b = ofOverMap f ≫ ξ'.b
  /-- The isomorphism `f⁻¹ℱ' ≅ ℱ` of torsor carriers. -/
  g : (AlgebraicGeometry.SheafTorsors.inverseImage f).obj ξ'.P.carrier ≅ ξ.P.carrier
  /-- The isomorphism `g` is equivariant for the group actions. -/
  equivariant : IsEquivariant G ξ ξ' f comm g

/-- Equivariance is preserved by the explicit comparison of fibre groups. -/
theorem Hom.toRelative_equivariant {ξ ξ' : Object G} (α : Hom ξ ξ') :
    AlgebraicGeometry.SheafTorsorsOver.IsEquivariant
      (RelativeSheafComparison.relativeGroup G) (ξ.toRelative G) (ξ'.toRelative G)
      α.f ((RelativeSheafComparison.baseSection_comm_iff α.f ξ.b ξ'.b).mp α.comm)
      α.g := by
  dsimp only [AlgebraicGeometry.SheafTorsorsOver.IsEquivariant, Object.toRelative,
    RelativeSheafComparison.relativeTorsor]
  intro V gp x
  change α.g.hom.hom.app (op V)
      ((ξ'.P.mulAction _).smul
        ((RelativeSheafComparison.fiberMulEquiv G ξ'.b _).symm
          (AlgebraicGeometry.SheafTorsorsOver.groupMulEquiv
            (RelativeSheafComparison.relativeGroup G) α.f
            (RelativeSheafComparison.baseSectionEquiv ξ'.U ξ'.b) V
            (AlgebraicGeometry.SheafTorsorsOver.FiberPoint.transport
              (RelativeSheafComparison.relativeGroup G) _ gp))) x) =
    (ξ.P.mulAction V).smul
      ((RelativeSheafComparison.fiberMulEquiv G ξ.b V).symm gp)
      (α.g.hom.hom.app (op V) x)
  rw [RelativeSheafComparison.fiberMulEquiv_symm_groupMulEquiv]
  exact α.equivariant V ((RelativeSheafComparison.fiberMulEquiv G ξ.b V).symm gp) x

/-- The comparison retains the scheme map and the actual carrier isomorphism. -/
def Hom.toRelative {ξ ξ' : Object G} (α : Hom ξ ξ') :
    AlgebraicGeometry.SheafTorsorsOver.Hom (ξ.toRelative G) (ξ'.toRelative G) where
  f := α.f
  comm := (RelativeSheafComparison.baseSection_comm_iff α.f ξ.b ξ'.b).mp α.comm
  g := α.g
  equivariant := α.toRelative_equivariant G

@[simp]
theorem Hom.toRelative_f {ξ ξ' : Object G} (α : Hom ξ ξ') :
    (α.toRelative G).f = α.f := rfl

@[simp]
theorem Hom.toRelative_g {ξ ξ' : Object G} (α : Hom ξ ξ') :
    (α.toRelative G).g = α.g := rfl

/-- Assemble a morphism from a scheme map and an equivariant carrier isomorphism. -/
def ofIso {ξ ξ' : Object G} (f : ξ.U ⟶ ξ'.U) (h : ξ.b = ofOverMap f ≫ ξ'.b)
    (g : (AlgebraicGeometry.SheafTorsors.inverseImage f).obj ξ'.P.carrier ≅ ξ.P.carrier)
    (hg : IsEquivariant G ξ ξ' f h g) : Hom ξ ξ' where
  f := f
  comm := h
  g := g
  equivariant := hg

/-- The constructor of `Hom` stores the supplied scheme map, over-`ℬ` equality,
isomorphism, and equivariance witness. -/
theorem ofIso_spec {ξ ξ' : Object G} (f : ξ.U ⟶ ξ'.U)
    (h : ξ.b = ofOverMap f ≫ ξ'.b)
    (g : (AlgebraicGeometry.SheafTorsors.inverseImage f).obj ξ'.P.carrier ≅ ξ.P.carrier)
    (hg : IsEquivariant G ξ ξ' f h g) :
    (ofIso G f h g hg).f = f ∧ (ofIso G f h g hg).comm = h ∧
      (ofIso G f h g hg).g = g ∧ (ofIso G f h g hg).equivariant = hg :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Identity of schemes over `S` is compatible with the section of `ℬ`. -/
theorem id_comm (ξ : Object G) : ξ.b = ofOverMap (𝟙 ξ.U) ≫ ξ.b := by
  rw [ofOverMap_id, Category.id_comp]

/-- The identity comparison of torsor carriers is equivariant. -/
theorem id_equivariant (ξ : Object G) :
    IsEquivariant G ξ ξ (𝟙 ξ.U) (id_comm G ξ)
      ((AlgebraicGeometry.SheafTorsors.inverseImageId ξ.U).app ξ.P.carrier) :=
  by
  intro V gp x
  change ξ.P.carrier.obj.map ((Over.mapId ξ.U.left).inv.app V).op
      ((ξ.P.mulAction _).smul _ x) =
    (ξ.P.mulAction V).smul gp
      (ξ.P.carrier.obj.map ((Over.mapId ξ.U.left).inv.app V).op x)
  rw [ξ.P.act_naturality]
  congr 1
  apply Subtype.ext
  change G.X.left.functorOfPoints.map _
      (G.X.left.functorOfPoints.map _ (FiberPoint.transport G _ gp).val) = gp.val
  rw [RelativeSheafComparison.geometric_transport_val, ← Functor.map_comp_apply]
  calc
    _ = G.X.left.functorOfPoints.map (𝟙 _) gp.val := by
      apply ConcreteCategory.congr_hom
      apply G.X.left.functorOfPoints.congr_map
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      change (𝟙 V.left ≫ 𝟙 V.left) = 𝟙 V.left
      simp
    _ = _ := by simp

/-- Identity morphisms of `𝒢/ℬ`-Torsors. -/
def idHom (ξ : Object G) : Hom ξ ξ where
  f := 𝟙 ξ.U
  comm := id_comm G ξ
  g := (AlgebraicGeometry.SheafTorsors.inverseImageId ξ.U).app ξ.P.carrier
  equivariant := id_equivariant G ξ

/-- The composite isomorphism of torsor carriers along a composite of scheme maps. -/
def compIso {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    (AlgebraicGeometry.SheafTorsors.inverseImage (α.f ≫ β.f)).obj ξ''.P.carrier ≅ ξ.P.carrier :=
  (AlgebraicGeometry.SheafTorsors.inverseImageComp α.f β.f).symm.app ξ''.P.carrier ≪≫
    (AlgebraicGeometry.SheafTorsors.inverseImage α.f).mapIso β.g ≪≫ α.g

/-- Compatibility of a composite morphism with the sections of `ℬ`. -/
theorem comp_comm {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    ξ.b = ofOverMap (α.f ≫ β.f) ≫ ξ''.b := by
  rw [ofOverMap_comp, Category.assoc, ← β.comm, ← α.comm]

private theorem hom_ext {ξ ξ' : Object G} {α β : Hom ξ ξ'} (hf : α.f = β.f)
    (hg : ∀ (V : Over ξ.U.left)
      (i : (Over.map β.f.left).obj V ⟶ (Over.map α.f.left).obj V),
      i.left = 𝟙 V.left →
      ∀ x, α.g.hom.hom.app (op V) x =
        β.g.hom.hom.app (op V) (ξ'.P.carrier.obj.map i.op x)) : α = β := by
  cases α with | mk f h g e =>
    cases β with | mk f' h' g' e' =>
      cases hf
      have hg' : g = g' := by
        apply Iso.ext
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext V
        apply ConcreteCategory.hom_ext
        intro x
        simpa using hg V.unop (𝟙 _) rfl x
      cases hg'
      rfl

/-- The composite isomorphism of torsor carriers is equivariant. -/
theorem comp_equivariant {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    IsEquivariant G ξ ξ'' (α.f ≫ β.f) (comp_comm G α β) (compIso G α β) := sorry

/-- Composition of morphisms of `𝒢/ℬ`-Torsors. -/
def compHom {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') : Hom ξ ξ'' where
  f := α.f ≫ β.f
  comm := comp_comm G α β
  g := compIso G α β
  equivariant := comp_equivariant G α β

/-- Left identity law for morphisms of `𝒢/ℬ`-Torsors. -/
theorem idHom_comp {ξ ξ' : Object G} (α : Hom ξ ξ') : compHom G (idHom G ξ) α = α := by
  apply hom_ext G (α := compHom G (idHom G ξ) α) (β := α) (Category.id_comp α.f)
  intro V i hi x
  change ξ.P.carrier.obj.map ((Over.mapId ξ.U.left).inv.app V).op
      (α.g.hom.hom.app (op ((Over.map (𝟙 ξ.U.left)).obj V))
        (ξ'.P.carrier.obj.map ((Over.mapComp (𝟙 ξ.U.left) α.f.left).inv.app V).op x)) =
    α.g.hom.hom.app (op V) (ξ'.P.carrier.obj.map i.op x)
  rw [← NatTrans.naturality_apply]
  change α.g.hom.hom.app (op V)
      (ξ'.P.carrier.obj.map _ (ξ'.P.carrier.obj.map _ x)) = _
  rw [← Functor.map_comp_apply]
  congr 1
  apply ConcreteCategory.congr_hom
  apply ξ'.P.carrier.obj.congr_map
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  change (𝟙 V.left ≫ 𝟙 V.left) = i.left
  simpa using hi.symm

/-- Right identity law for morphisms of `𝒢/ℬ`-Torsors. -/
theorem compHom_id {ξ ξ' : Object G} (α : Hom ξ ξ') : compHom G α (idHom G ξ') = α := by
  apply hom_ext G (α := compHom G α (idHom G ξ')) (β := α) (Category.comp_id α.f)
  intro V i hi x
  change (Over.map α.f.left).obj V ⟶ (Over.map (α.f.left ≫ 𝟙 ξ'.U.left)).obj V at i
  change ξ'.P.carrier.obj.obj (op ((Over.map (α.f.left ≫ 𝟙 ξ'.U.left)).obj V)) at x
  change α.g.hom.hom.app (op V)
      (ξ'.P.carrier.obj.map ((Over.mapId ξ'.U.left).inv.app
          ((Over.map α.f.left).obj V)).op
        (ξ'.P.carrier.obj.map ((Over.mapComp α.f.left (𝟙 ξ'.U.left)).inv.app V).op x)) =
    α.g.hom.hom.app (op V) (ξ'.P.carrier.obj.map i.op x)
  congr 1
  erw [← Functor.map_comp_apply]
  apply ConcreteCategory.congr_hom
  apply ξ'.P.carrier.obj.congr_map
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  change (𝟙 V.left ≫ 𝟙 V.left) = i.left
  simpa using hi.symm

/-- Associativity of composition of morphisms of `𝒢/ℬ`-Torsors. -/
theorem assocHom {ξ₁ ξ₂ ξ₃ ξ₄ : Object G} (α : Hom ξ₁ ξ₂) (β : Hom ξ₂ ξ₃) (c : Hom ξ₃ ξ₄) :
    compHom G (compHom G α β) c = compHom G α (compHom G β c) := by
  apply hom_ext G (α := compHom G (compHom G α β) c)
    (β := compHom G α (compHom G β c)) (Category.assoc α.f β.f c.f)
  intro V i hi x
  change (Over.map (α.f.left ≫ (β.f.left ≫ c.f.left))).obj V ⟶
    (Over.map ((α.f.left ≫ β.f.left) ≫ c.f.left)).obj V at i
  change ξ₄.P.carrier.obj.obj
    (op ((Over.map ((α.f.left ≫ β.f.left) ≫ c.f.left)).obj V)) at x
  change α.g.hom.hom.app (op V)
      (β.g.hom.hom.app (op ((Over.map α.f.left).obj V))
        (ξ₃.P.carrier.obj.map ((Over.mapComp α.f.left β.f.left).inv.app V).op
          (c.g.hom.hom.app (op ((Over.map (α.f.left ≫ β.f.left)).obj V))
            (ξ₄.P.carrier.obj.map
              ((Over.mapComp (α.f.left ≫ β.f.left) c.f.left).inv.app V).op x)))) =
    α.g.hom.hom.app (op V)
      (β.g.hom.hom.app (op ((Over.map α.f.left).obj V))
        (c.g.hom.hom.app (op ((Over.map β.f.left).obj ((Over.map α.f.left).obj V)))
          (ξ₄.P.carrier.obj.map
            ((Over.mapComp β.f.left c.f.left).inv.app ((Over.map α.f.left).obj V)).op
            (ξ₄.P.carrier.obj.map
              ((Over.mapComp α.f.left (β.f.left ≫ c.f.left)).inv.app V).op
              (ξ₄.P.carrier.obj.map i.op x)))))
  rw [← NatTrans.naturality_apply]
  change α.g.hom.hom.app (op V)
      (β.g.hom.hom.app (op ((Over.map α.f.left).obj V))
        (c.g.hom.hom.app _ (ξ₄.P.carrier.obj.map _ (ξ₄.P.carrier.obj.map _ x)))) = _
  congr 3
  erw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  apply ConcreteCategory.congr_hom
  apply ξ₄.P.carrier.obj.congr_map
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  change (𝟙 V.left ≫ 𝟙 V.left) = ((i.left ≫ 𝟙 V.left) ≫ 𝟙 V.left)
  simpa using hi.symm

/-- The category of objects of `𝒢/ℬ`-Torsors. -/
@[reducible]
def category (G : GroupAlgebraicSpace B) : Category (Object G) where
  Hom ξ ξ' := Hom ξ ξ'
  id ξ := idHom G ξ
  comp α β := compHom G α β
  id_comp := idHom_comp G
  comp_id := compHom_id G
  assoc := assocHom G

/-- The bundled category of relative torsor triples. -/
def cat (G : GroupAlgebraicSpace B) : Cat :=
  ⟨Object G, category G⟩

/-- The objects of the bundled category of relative torsors. -/
abbrev Obj (G : GroupAlgebraicSpace B) : Type (u + 1) := cat G

/-- The forgetful functor sends identity morphisms to identity morphisms. -/
theorem forget_map_id (ξ : Obj G) : (idHom G ξ).f = 𝟙 ξ.U := rfl

/-- The forgetful functor preserves composition. -/
theorem forget_map_comp {ξ ξ' ξ'' : Obj G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    (compHom G α β).f = α.f ≫ β.f := rfl

/-- The forgetful functor from `𝒢/ℬ`-Torsors to `(Sch/S)_fppf`. -/
def forget (G : GroupAlgebraicSpace B) : Obj G ⥤ Over S where
  obj ξ := ξ.U
  map α := α.f
  map_id := forget_map_id G
  map_comp := forget_map_comp G

/-- The forgetful functor sends `(U, b, P)` to `U`. -/
theorem forget_obj (ξ : Obj G) : (forget G).obj ξ = ξ.U := rfl

/-- The forgetful functor sends a morphism `(f, g)` to `f`. -/
theorem forget_map {ξ ξ' : Obj G} (α : Hom ξ ξ') : (forget G).map α = α.f := rfl

/-- The geometric presentation maps to the general relative torsor category.
Both the base projection and the carrier maps are retained componentwise. -/
def toRelativeFunctor : Obj G ⥤
    AlgebraicGeometry.SheafTorsorsOver.cat (RelativeSheafComparison.relativeGroup G) where
  obj ξ := ξ.toRelative G
  map α := α.toRelative G
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Strict commutation with the projection to schemes. -/
theorem toRelativeFunctor_forget :
    toRelativeFunctor G ⋙ AlgebraicGeometry.SheafTorsorsOver.forget
      (RelativeSheafComparison.relativeGroup G) = forget G := rfl

/-- The forgetful functor is fibered in groupoids. -/
instance instIsFiberedInGroupoids : Functor.IsFibered.InGroupoids (forget G) := sorry

/-- The forgetful functor is a stack in groupoids on the big fppf site. -/
instance instIsStackInGroupoids :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) (forget G) := sorry

/-- The stack in groupoids of `𝒢/ℬ`-torsors over `(Sch/S)_fppf`. -/
def stack (G : GroupAlgebraicSpace B) : StackOver.Groupoids (Scheme.fppfTopology.over S) :=
  StackOver.Groupoids.ofProjection (Scheme.fppfTopology.over S) (forget G)

/-- The projection of `stack` is the forgetful functor to `(Sch/S)_fppf`. -/
theorem stack_p : (stack G).p = forget G := rfl

/-- Comparison with the general relative torsor stack over the same base site. -/
def toRelativeBasedFunctor :
    (stack G).toBasedCategory ⥤ᵇ
      (AlgebraicGeometry.SheafTorsorsOver.stack
        (RelativeSheafComparison.relativeGroup G)).toBasedCategory where
  toFunctor := toRelativeFunctor G
  w := toRelativeFunctor_forget G

/-- The stack comparison with explicit object and morphism components above. -/
def toRelativeHom : stack G ⟶
    AlgebraicGeometry.SheafTorsorsOver.stack (RelativeSheafComparison.relativeGroup G) :=
  StackOver.Groupoids.Hom.lift
    (FiberedCategoryOver.Groupoids.ofBasedFunctor (toRelativeBasedFunctor G))

end AlgebraicGeometry.GroupAlgebraicSpace.SheafTorsors
