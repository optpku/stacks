module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bar category homology

This leaf owns the explicit composable-arrow bar construction and its functorial maps.  It is
independent of projective resolutions and derived categories; the comparison with derived-colimit
homology lives in `CategoryHomology.Computation`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v u' v' u'' v'' w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace CategoryHomology

section Basic

variable [UnivLE.{max u v, w}]

/-- The map from the terminal object of the image chain to the terminal object of a chain. -/
@[stacks 08PG "terminal map of composable-arrow chains"]
abbrev terminalMap (C : Type u) [Category.{v} C] {Δ Δ' : SimplexCategoryᵒᵖ}
    (f : Δ ⟶ Δ') (x : ComposableArrows C Δ.unop.len) :
    ((nerve C).map f x).right ⟶ x.right :=
  x.map (homOfLE (Fin.le_last _))

/-- The terminal map of an identity simplex morphism is the identity. -/
@[stacks 08PG "terminal map identity law"]
theorem terminalMap_id {Δ : SimplexCategoryᵒᵖ}
    (x : ComposableArrows C Δ.unop.len) :
    terminalMap C (𝟙 Δ) x = 𝟙 x.right := by
  exact x.map_id _

/-- Terminal maps compose along morphisms of simplices. -/
@[stacks 08PG "terminal map composition law"]
theorem terminalMap_comp {Δ₀ Δ₁ Δ₂ : SimplexCategoryᵒᵖ}
    (f : Δ₀ ⟶ Δ₁) (g : Δ₁ ⟶ Δ₂) (x : ComposableArrows C Δ₀.unop.len) :
    terminalMap C (f ≫ g) x =
      terminalMap C g ((nerve C).map f x) ≫ terminalMap C f x := by
  change x.map _ = x.map _ ≫ x.map _
  rw [← x.map_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- Example 21.39.2: the source-facing simplicial abelian group whose `n`-th term is the
coproduct of `ℱ(Uₙ)` over composable chains in `C`. -/
@[stacks 08PG "category homology bar simplicial object"]
noncomputable def simplicialObject
    (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    SimplicialObject AddCommGrpCat.{w} where
  obj Δ := ∐ fun x : ComposableArrows C Δ.unop.len ↦ ℱ.obj (op x.right)
  map := fun {Δ Δ'} f ↦
    Limits.Sigma.desc fun x : ComposableArrows C Δ.unop.len ↦
      ℱ.map (terminalMap C f x).op ≫
        Sigma.ι
          (fun y : ComposableArrows C Δ'.unop.len ↦ ℱ.obj (op y.right))
          ((nerve C).map f x)
  map_id := by
    intro Δ
    apply Sigma.hom_ext (f := fun x : ComposableArrows C Δ.unop.len ↦ ℱ.obj (op x.right))
    intro x
    rw [Sigma.ι_desc, terminalMap_id]
    change ℱ.map (𝟙 (op x.right)) ≫
        Sigma.ι (fun y : ComposableArrows C Δ.unop.len ↦ ℱ.obj (op y.right)) x =
      Sigma.ι (fun y : ComposableArrows C Δ.unop.len ↦ ℱ.obj (op y.right)) x
    rw [ℱ.map_id, Category.id_comp]
  map_comp := by
    intro Δ₀ Δ₁ Δ₂ f g
    apply Sigma.hom_ext (f := fun x : ComposableArrows C Δ₀.unop.len ↦ ℱ.obj (op x.right))
    intro x
    rw [Sigma.ι_desc, ← Category.assoc, Sigma.ι_desc, Category.assoc, Sigma.ι_desc,
      terminalMap_comp, op_comp, ℱ.map_comp, Category.assoc]
    rfl

/-- Example 21.39.2: the explicit bar chain complex obtained from the alternating-face-map
functor. -/
@[stacks 08PG "category homology bar complex"]
noncomputable abbrev complex
    (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    ChainComplex AddCommGrpCat.{w} ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{w}).obj
    (simplicialObject ℱ)

end Basic

section Functoriality

variable {C' : Type u'} [Category.{v'} C']
variable [UnivLE.{max u v, w}] [UnivLE.{max u' v', w}]

/-- The image of a composable chain under a functor. -/
abbrev mappedChain (u : C' ⥤ C)
    {Δ : SimplexCategoryᵒᵖ} (x : ComposableArrows C' Δ.unop.len) :
    ComposableArrows C Δ.unop.len :=
  (u.mapComposableArrows Δ.unop.len).obj x

/-- A functor commutes with the simplicial nerve action on composable chains. -/
@[stacks 08PH "mapped composable chain naturality"]
theorem mappedChain_map (u : C' ⥤ C)
    {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ')
    (x : ComposableArrows C' Δ.unop.len) :
    mappedChain u ((nerve C').map f x) =
      (nerve C).map f (mappedChain u x) := by
  rfl

/-- Functors preserve the terminal-arrow map of a composable chain. -/
@[stacks 08PH "mapped terminal map naturality"]
theorem mappedTerminalMap (u : C' ⥤ C)
    {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ')
    (x : ComposableArrows C' Δ.unop.len) :
    terminalMap C f (mappedChain u x) = u.map (terminalMap C' f x) := by
  rfl

/-- The component of the simplicial map induced by `u` and a coefficient morphism `t`. -/
abbrev simplicialMapApp (u : C' ⥤ C)
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) (Δ : SimplexCategoryᵒᵖ) :
    (simplicialObject (C := C') ℱ').obj Δ ⟶
      (simplicialObject (C := C) ℱ).obj Δ :=
  Sigma.map' (fun x : ComposableArrows C' Δ.unop.len ↦ mappedChain u x)
    (fun x ↦ t.app (Opposite.op x.right))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the bar-simplicial map induced by `u` and `t`. -/
@[stacks 08PH "category homology simplicial map naturality"]
theorem simplicialMap_naturality (u : C' ⥤ C)
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    (simplicialObject (C := C') ℱ').map f ≫ simplicialMapApp u t Δ' =
      simplicialMapApp u t Δ ≫ (simplicialObject (C := C) ℱ).map f := by
  apply Sigma.hom_ext (f := fun x : ComposableArrows C' Δ.unop.len ↦ ℱ'.obj (op x.right))
  intro x
  dsimp [simplicialObject, simplicialMapApp]
  simp only [Category.assoc, Sigma.ι_desc, Sigma.ι_desc_assoc,
    Sigma.ι_comp_map', Sigma.ι_comp_map'_assoc]
  rw [t.naturality_assoc]
  rfl

/-- The simplicial map on bar constructions induced by `u` and `t`. -/
@[stacks 08PH "category homology simplicial map"]
noncomputable def simplicialMap (u : C' ⥤ C)
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) :
    simplicialObject (C := C') ℱ' ⟶ simplicialObject (C := C) ℱ where
  app := simplicialMapApp u t
  naturality := fun {_ _} f ↦ simplicialMap_naturality u t f

set_option backward.isDefEq.respectTransparency false in
/-- Composition already holds on the explicit simplicial bar maps. -/
theorem simplicialMap_comp
    {C'' : Type u''} [Category.{v''} C''] [UnivLE.{max u'' v'', w}]
    (u : C' ⥤ C) (v : C'' ⥤ C')
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ'' : C''ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) (s : ℱ'' ⟶ v.op ⋙ ℱ') :
    simplicialMap (v ⋙ u)
        (s ≫ ((Functor.whiskeringLeft C''ᵒᵖ C'ᵒᵖ AddCommGrpCat.{w}).obj v.op).map t) =
      simplicialMap v s ≫ simplicialMap u t := by
  apply NatTrans.ext
  funext Δ
  change simplicialMapApp (v ⋙ u) _ Δ = simplicialMapApp v s Δ ≫ simplicialMapApp u t Δ
  dsimp only [simplicialMapApp]
  exact (Sigma.map'_comp_map'
    (f := fun x : ComposableArrows C'' Δ.unop.len ↦ ℱ''.obj (op x.right))
    (g := fun x : ComposableArrows C' Δ.unop.len ↦ ℱ'.obj (op x.right))
    (h := fun x : ComposableArrows C Δ.unop.len ↦ ℱ.obj (op x.right))
    (fun x : ComposableArrows C'' Δ.unop.len ↦ mappedChain v x)
    (fun x : ComposableArrows C' Δ.unop.len ↦ mappedChain u x)
    (fun x ↦ s.app (op x.right)) (fun x ↦ t.app (op x.right))).symm

/-- Example 21.39.3: the explicit bar-complex map induced by `u` and `t`. -/
@[stacks 08PH "category homology bar complex map"]
abbrev complexMap (u : C' ⥤ C)
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) :
      complex (C := C') ℱ' ⟶ complex (C := C) ℱ :=
  (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{w}).map
    (simplicialMap u t)

/-- Example 21.39.3: the homology map induced by the explicit bar construction. -/
@[stacks 08PH "category homology bar complex homology map"]
noncomputable abbrev homologyMap (u : C' ⥤ C)
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) (n : ℕ) :
    (complex (C := C') ℱ').homology n ⟶ (complex (C := C) ℱ).homology n :=
  HomologicalComplex.homologyMap (complexMap u t) n

end Functoriality

section CoefficientLaws

variable [UnivLE.{max u v, w}]

/-- Identity indexing and coefficient maps induce the identity simplicial bar map. -/
theorem simplicialMap_id (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    simplicialMap (C := C) (C' := C) (𝟭 C) (𝟙 ℱ) =
      𝟙 (simplicialObject (C := C) ℱ) := by
  apply NatTrans.ext
  funext Δ
  change Sigma.map' id (fun x : ComposableArrows C Δ.unop.len ↦
    𝟙 (ℱ.obj (op x.right))) = 𝟙 _
  exact Sigma.map'_id_id

set_option backward.isDefEq.respectTransparency false in
/-- The simplicial bar map is additive in the coefficient morphism. -/
theorem simplicialMap_add {ℱ ℱ' : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (t s : ℱ ⟶ ℱ') :
    simplicialMap (C := C) (C' := C) (𝟭 C) (t + s) =
      simplicialMap (C := C) (C' := C) (𝟭 C) t +
        simplicialMap (C := C) (C' := C) (𝟭 C) s := by
  apply NatTrans.ext
  funext Δ
  apply Sigma.hom_ext (f := fun x : ComposableArrows C Δ.unop.len ↦ ℱ.obj (op x.right))
  intro x
  simp only [simplicialMap, simplicialMapApp, NatTrans.app_add, Preadditive.comp_add,
    Sigma.ι_comp_map', Preadditive.add_comp]

end CoefficientLaws

namespace Bar

section Basic

variable [UnivLE.{max u v, w}]

/-- The homology object of the explicit bar complex, without derived-functor hypotheses. -/
@[stacks 08PG "bar category homology object"]
noncomputable abbrev homology (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    AddCommGrpCat.{w} :=
  (complex ℱ).homology n

end Basic

namespace IsoPrism

open Simplicial SSet
private abbrev interval : SSet.{0} := SSet.stdSimplex.obj ⦋1⦌
variable {C' : Type u'} [Category.{v'} C']
variable {u v : C' ⥤ C} (α : u ≅ v)

private def vertex (X : C') : Fin 2 → C :=
  fun i ↦ if i = 0 then u.obj X else v.obj X

private def vertexIso (X : C') : (i : Fin 2) → u.obj X ≅ vertex (u := u) (v := v) X i :=
  fun i ↦ match i with
  | ⟨0, _⟩ => Iso.refl _
  | ⟨1, _⟩ => α.app X

/-- Transport the vertices and conjugate the arrows according to a simplex of `Δ[1]`. -/
private def chain {Δ : SimplexCategoryᵒᵖ} (x : ComposableArrows C' Δ.unop.len)
    (b : interval.obj Δ) : ComposableArrows C Δ.unop.len where
  obj i := vertex (u := u) (v := v) (x.obj i) ((stdSimplex.asOrderHom.{0} b) i)
  map {i j} f := (vertexIso α (x.obj i) ((stdSimplex.asOrderHom.{0} b) i)).inv ≫
    u.map (x.map f) ≫ (vertexIso α (x.obj j) ((stdSimplex.asOrderHom.{0} b) j)).hom
  map_id i := by simp
  map_comp f g := by simp

private theorem label_eq_const {Δ : SimplexCategoryᵒᵖ} (b : interval.obj Δ)
    (k : Fin 2) (hb : ∀ i, (stdSimplex.asOrderHom.{0} b) i = k) :
    b = stdSimplex.objMk.{0} (OrderHom.const _ k) := by
  apply stdSimplex.objEquiv.{0}.injective
  apply SimplexCategory.Hom.ext
  exact OrderHom.ext _ _ (funext hb)

private theorem chain_zero {Δ : SimplexCategoryᵒᵖ}
    (x : ComposableArrows C' Δ.unop.len) (b : interval.obj Δ)
    (hb : ∀ i, (stdSimplex.asOrderHom.{0} b) i = 0) : chain α x b = mappedChain u x := by
  obtain rfl := label_eq_const b 0 hb
  refine Functor.ext (h_obj := fun i ↦ rfl) (h_map := ?_)
  intro i j f
  rfl

private theorem chain_one {Δ : SimplexCategoryᵒᵖ}
    (x : ComposableArrows C' Δ.unop.len) (b : interval.obj Δ)
    (hb : ∀ i, (stdSimplex.asOrderHom.{0} b) i = 1) : chain α x b = mappedChain v x := by
  obtain rfl := label_eq_const b 1 hb
  refine Functor.ext (h_obj := fun i ↦ rfl) (h_map := ?_)
  intro i j f
  change α.inv.app (x.obj i) ≫ u.map (x.map f) ≫ α.hom.app (x.obj j) =
    𝟙 _ ≫ v.map (x.map f) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  rw [α.hom.naturality, α.inv_hom_id_app_assoc]

variable [UnivLE.{max u v, w}] [UnivLE.{max u' v', w}]
variable {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}} {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
variable (t : ℱ' ⟶ u.op ⋙ ℱ)

/-- The coefficient at the final vertex is transported by the inverse component of `α`. -/
private def app {Δ : SimplexCategoryᵒᵖ} (b : interval.obj Δ) :
    (simplicialObject ℱ').obj Δ ⟶ (simplicialObject ℱ).obj Δ :=
  Sigma.desc fun x : ComposableArrows C' Δ.unop.len ↦
    t.app (op x.right) ≫
    ℱ.map (vertexIso α x.right ((stdSimplex.asOrderHom.{0} b) (Fin.last _))).inv.op ≫
    Sigma.ι (fun y : ComposableArrows C Δ.unop.len ↦ ℱ.obj (op y.right)) (chain α x b)

set_option backward.isDefEq.respectTransparency false in
private theorem naturality {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ')
    (b : interval.obj Δ) :
    app α t b ≫ (simplicialObject ℱ).map f =
      (simplicialObject ℱ').map f ≫ app α t (interval.map f b) := by
  apply Sigma.hom_ext (f := fun x : ComposableArrows C' Δ.unop.len ↦ ℱ'.obj (op x.right))
  intro x
  dsimp [app, simplicialObject]
  simp only [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc]
  rw [t.naturality_assoc]
  dsimp [terminalMap, chain]
  simp only [ℱ.map_comp, Category.assoc]
  rw [← ℱ.map_comp_assoc, ← op_comp]
  erw [Iso.hom_inv_id]
  simp only [op_id]
  erw [ℱ.map_id, Category.id_comp]

omit [UnivLE.{max u' v', w}] in
private theorem map_eqToHom_ι {Δ : SimplexCategoryᵒᵖ}
    {x y : ComposableArrows C Δ.unop.len} (h : x = y) :
    ℱ.map (eqToHom (congrArg ComposableArrows.right h)).op ≫
      Sigma.ι (fun z : ComposableArrows C Δ.unop.len ↦ ℱ.obj (op z.right)) x =
      Sigma.ι (fun z : ComposableArrows C Δ.unop.len ↦ ℱ.obj (op z.right)) y := by
  subst y
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem app_zero {Δ : SimplexCategoryᵒᵖ} (b : interval.obj Δ)
    (hb : ∀ i, (stdSimplex.asOrderHom.{0} b) i = 0) : app α t b = (simplicialMap u t).app Δ := by
  apply Sigma.hom_ext (f := fun x : ComposableArrows C' Δ.unop.len ↦ ℱ'.obj (op x.right))
  intro x
  obtain rfl := label_eq_const b 0 hb
  have hx := chain_zero α x (stdSimplex.objMk.{0} (OrderHom.const _ 0)) (fun _ ↦ rfl)
  have hv : (vertexIso α x.right 0).inv =
      eqToHom (congrArg ComposableArrows.right hx) := by rfl
  simp only [app, simplicialMap, simplicialMapApp, Sigma.ι_desc, Sigma.ι_comp_map']
  erw [hv]
  exact congrArg (t.app (op x.right) ≫ ·) (map_eqToHom_ι (ℱ := ℱ) hx)

set_option backward.isDefEq.respectTransparency false in
private theorem app_one {Δ : SimplexCategoryᵒᵖ} (b : interval.obj Δ)
    (hb : ∀ i, (stdSimplex.asOrderHom.{0} b) i = 1) (t' : ℱ' ⟶ v.op ⋙ ℱ)
    (h : t' ≫ (Functor.isoWhiskerRight (NatIso.op α) ℱ).hom = t) :
    app α t b = (simplicialMap v t').app Δ := by
  subst t
  apply Sigma.hom_ext (f := fun x : ComposableArrows C' Δ.unop.len ↦ ℱ'.obj (op x.right))
  intro x
  obtain rfl := label_eq_const b 1 hb
  have hx := chain_one α x (stdSimplex.objMk.{0} (OrderHom.const _ 1)) (fun _ ↦ rfl)
  have hv : (vertexIso α x.right 1).inv ≫
      α.hom.app x.right = eqToHom (congrArg ComposableArrows.right hx) := by
    exact α.inv_hom_id_app x.right
  simp only [app, simplicialMap, simplicialMapApp, Sigma.ι_desc, Sigma.ι_comp_map',
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app]
  change (t'.app (op x.right) ≫ ℱ.map (α.hom.app x.right).op) ≫
    ℱ.map (vertexIso α x.right 1).inv.op ≫
    Sigma.ι (fun y : ComposableArrows C Δ.unop.len ↦ ℱ.obj (op y.right))
      (chain α x (stdSimplex.objMk.{0} (OrderHom.const _ 1))) = _
  erw [Category.assoc, ← ℱ.map_comp_assoc, ← op_comp, hv]
  exact congrArg (t'.app (op x.right) ≫ ·) (map_eqToHom_ι (ℱ := ℱ) hx)

private theorem naturality_δ {n : ℕ} (i : Fin (n + 2)) (b : interval.obj (op ⦋n + 1⦌)) :
    app α t b ≫ (simplicialObject ℱ).δ i =
      (simplicialObject ℱ').δ i ≫ app α t (interval.δ i b) :=
  naturality α t (SimplexCategory.δ i).op b

private theorem naturality_σ {n : ℕ} (i : Fin (n + 1)) (b : interval.obj (op ⦋n⦌)) :
    app α t b ≫ (simplicialObject ℱ).σ i =
      (simplicialObject ℱ').σ i ≫ app α t (interval.σ i b) :=
  naturality α t (SimplexCategory.σ i).op b

set_option backward.isDefEq.respectTransparency false in
/-- The prism maps are degeneracies followed by vertex transport across `Δ[1]`. -/
private def homotopy (t' : ℱ' ⟶ v.op ⋙ ℱ)
    (h : t' ≫ (Functor.isoWhiskerRight (NatIso.op α) ℱ).hom = t) :
    SimplicialObject.Homotopy (simplicialMap u t) (simplicialMap v t') where
  h i := (simplicialObject ℱ').σ i ≫ app α t (stdSimplex.objMk₁.{0} i.castSucc.succ)
  h_zero_comp_δ_zero n := by
    erw [Category.assoc, naturality_δ, ← Category.assoc,
      (simplicialObject ℱ').δ_comp_σ_self (i := 0), Category.id_comp]
    apply app_one α t _ _ t' h
    intro k
    change stdSimplex.objMk₁.{0} ((0 : Fin (n + 1)).castSucc.succ)
      ((0 : Fin (n + 2)).succAbove k) = 1
    apply stdSimplex.objMk₁_of_le_castSucc.{0}
    rw [Fin.succAbove_zero]
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
    omega
  h_last_comp_δ_last n := by
    erw [Category.assoc, naturality_δ, ← Category.assoc,
      (simplicialObject ℱ').δ_comp_σ_succ (i := Fin.last n), Category.id_comp]
    apply app_zero α t
    intro k
    change stdSimplex.objMk₁.{0} (Fin.last n).castSucc.succ
      ((Fin.last (n + 1)).succAbove k) = 0
    apply stdSimplex.objMk₁_of_castSucc_lt.{0}
    rw [Fin.succAbove_last]
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
    omega
  h_succ_comp_δ_castSucc_of_lt {n} i j hij := by
    have hij' : i.val ≤ j.val := hij
    erw [Category.assoc, naturality_δ, ← Category.assoc,
      (simplicialObject ℱ').δ_comp_σ_of_le hij, Category.assoc]
    apply congrArg ((simplicialObject ℱ').δ i ≫ (simplicialObject ℱ').σ j ≫ app α t ·)
    erw [stdSimplex.δ_objMk₁_of_lt.{0} _ _ (by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      omega),
      Fin.pred_succ, Fin.castSucc_succ]
  h_succ_comp_δ_castSucc_succ {n} j := by
    erw [Category.assoc, naturality_δ, Category.assoc, naturality_δ,
      ← Category.assoc, ← Category.assoc,
      (simplicialObject ℱ').δ_comp_σ_self (i := j.succ),
      (simplicialObject ℱ').δ_comp_σ_succ (i := j.castSucc),
      Category.id_comp, Category.id_comp]
    apply congrArg (app α t)
    erw [stdSimplex.δ_objMk₁_of_lt.{0} _ _ (by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      omega),
      stdSimplex.δ_objMk₁_of_le.{0} _ _ (by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        omega)]
    congr 1
  h_castSucc_comp_δ_succ_of_lt {n} i j hji := by
    have hji' : j.val < i.val := hji
    erw [Category.assoc, naturality_δ, ← Category.assoc,
      (simplicialObject ℱ').δ_comp_σ_of_gt hji, Category.assoc]
    apply congrArg ((simplicialObject ℱ').δ i ≫ (simplicialObject ℱ').σ j ≫ app α t ·)
    erw [stdSimplex.δ_objMk₁_of_le.{0} _ _ (by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      omega)]
    rfl
  h_comp_σ_castSucc_of_le {n} i j hij := by
    have hij' : i.val ≤ j.val := hij
    erw [Category.assoc, naturality_σ, ← Category.assoc,
      (simplicialObject ℱ').σ_comp_σ hij, Category.assoc]
    apply congrArg ((simplicialObject ℱ').σ i ≫ (simplicialObject ℱ').σ j.succ ≫ app α t ·)
    erw [stdSimplex.σ_objMk₁_of_lt.{0} _ _ (by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      omega)]
    erw [Fin.castSucc_succ]
  h_comp_σ_succ_of_lt {n} i j hji := by
    have hji' : j.val ≤ i.val := hji
    erw [Category.assoc, naturality_σ, ← Category.assoc,
      ← (simplicialObject ℱ').σ_comp_σ hji, Category.assoc]
    apply congrArg ((simplicialObject ℱ').σ i ≫ (simplicialObject ℱ').σ j.castSucc ≫ app α t ·)
    erw [stdSimplex.σ_objMk₁_of_le.{0} _ _ (by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      omega)]
    erw [Fin.castSucc_succ]

end IsoPrism

section Functoriality

variable {C' : Type u'} [Category.{v'} C']
variable [UnivLE.{max u v, w}] [UnivLE.{max u' v', w}]

/-- The map on bar homology induced by a functor and a coefficient morphism. -/
@[stacks 08PH "bar category homology map"]
noncomputable abbrev map (u : C' ⥤ C)
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) (n : ℕ) :
    homology (C := C') ℱ' n ⟶ homology (C := C) ℱ n :=
  homologyMap u t n

/-- Bar homology is invariant under replacing the indexing functor by an isomorphic one. -/
@[stacks 08PH "bar category homology natural-isomorphism invariance"]
theorem map_eq_of_iso (u v : C' ⥤ C) (α : u ≅ v)
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) (t' : ℱ' ⟶ v.op ⋙ ℱ)
    (h : t' ≫ (Functor.isoWhiskerRight (NatIso.op α) ℱ).hom = t)
    (n : ℕ) :
    map u t n = map v t' n := by
  exact (IsoPrism.homotopy α t t' h).map_homology_eq n

/-- Canonical transport of a bar-homology map along an isomorphism of indexing functors. -/
@[stacks 08PH "bar category homology map transport"]
theorem map_iso (u v : C' ⥤ C) (α : u ≅ v)
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) (n : ℕ) :
    map u t n = map v (t ≫ (Functor.isoWhiskerRight (NatIso.op α) ℱ).inv) n := by
  apply map_eq_of_iso u v α
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Functoriality

section Laws

variable [UnivLE.{max u v, w}]

/-- Bar homology maps preserve identity functors and coefficient maps. -/
@[simp, stacks 08PH "bar category homology identity map"]
theorem map_id (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    map (C := C) (C' := C) (𝟭 C) (𝟙 ℱ) n = 𝟙 (homology (C := C) ℱ n) := by
  simp only [map, homologyMap, complexMap, simplicialMap_id, Functor.map_id,
    HomologicalComplex.homologyMap_id]

variable {C' : Type u'} [Category.{v'} C']
variable {C'' : Type u''} [Category.{v''} C'']
variable [UnivLE.{max u' v', w}] [UnivLE.{max u'' v'', w}]

/-- Bar homology maps compose without projective-preservation assumptions. -/
@[simp, stacks 08PH "bar category homology composition map"]
theorem map_comp (u : C' ⥤ C) (v : C'' ⥤ C')
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ'' : C''ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) (s : ℱ'' ⟶ v.op ⋙ ℱ') (n : ℕ) :
    map (C := C) (C' := C'') (v ⋙ u)
        (s ≫ ((Functor.whiskeringLeft C''ᵒᵖ C'ᵒᵖ AddCommGrpCat.{w}).obj v.op).map t) n =
      map (C := C') (C' := C'') v s n ≫ map (C := C) (C' := C') u t n := by
  simp only [map, homologyMap, complexMap, simplicialMap_comp, Functor.map_comp,
    HomologicalComplex.homologyMap_comp]

end Laws

section Coefficients

variable [UnivLE.{max u v, w}]

/-- The degree-`n` bar-homology functor in the coefficient presheaf. -/
@[stacks 08PG "bar category homology coefficient functor"]
noncomputable def coefficientFunctor (n : ℕ) :
    (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w} where
  obj ℱ := homology (C := C) ℱ n
  map t := map (C := C) (C' := C) (𝟭 C) t n
  map_id ℱ := map_id ℱ n
  map_comp t s := map_comp (𝟭 C) (𝟭 C) s t n

/-- Bar homology is additive in the coefficient presheaf. -/
@[stacks 08PG "additivity of bar category homology"]
instance coefficientFunctor.additive (n : ℕ) :
    (coefficientFunctor (C := C) n).Additive := by
  constructor
  intro ℱ ℱ' t s
  dsimp [coefficientFunctor, map, homologyMap, complexMap]
  rw [simplicialMap_add (C := C), Functor.map_add, HomologicalComplex.homologyMap_add]
  rfl

/-- Evaluation of the bar category-homology coefficient functor on an object. -/
@[simp, stacks 08PG "bar category homology coefficient functor object formula"]
theorem coefficientFunctor_obj (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    (coefficientFunctor (C := C) n).obj ℱ = homology (C := C) ℱ n := rfl

/-- Evaluation of the bar category-homology coefficient functor on a morphism. -/
@[simp, stacks 08PG "bar category homology coefficient functor map formula"]
theorem coefficientFunctor_map
    {ℱ ℱ' : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (t : ℱ ⟶ ℱ') (n : ℕ) :
    (coefficientFunctor (C := C) n).map t =
      map (C := C) (C' := C) (𝟭 C) t n := rfl

end Coefficients

end Bar

end CategoryHomology

end CategoryTheory
