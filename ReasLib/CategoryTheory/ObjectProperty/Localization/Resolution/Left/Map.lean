module

public import ReasLib.CategoryTheory.ObjectProperty.Localization.Resolution.Left
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps of Left Resolutions by an Object Property

This file specializes maps of localizer-morphism left resolutions to models in a full
subcategory.  The model morphism stays bundled, while `Map.hom` exposes its ambient image.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ObjectProperty.LeftResolution

variable {D : Type u} [Category.{v} D]
  {P : ObjectProperty D} {S : MorphismProperty D}

/-- A map between property-indexed left resolutions over a morphism of target objects. -/
@[stacks 0GSL "map of property-indexed left resolutions"]
abbrev Map {X Y : D} (f : X ⟶ Y)
    (R : LeftResolution P S X) (R' : LeftResolution P S Y) :=
  LocalizerMorphism.LeftResolution.Map f R R'

namespace Map

variable {X Y Z T : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ T}
  {R : LeftResolution P S X} {R' : LeftResolution P S Y}
  {R'' : LeftResolution P S Z} {R''' : LeftResolution P S T}

/-- Construct a map of property-indexed left resolutions from a morphism of bundled models and
its comparison square. -/
def mk (modelHom : R.model ⟶ R'.model)
    (comparison_naturality :
      P.ι.map modelHom ≫ R'.comparison = R.comparison ≫ f) : Map f R R' :=
  LocalizerMorphism.LeftResolution.Map.mk modelHom comparison_naturality

/-- The bundled model morphism underlying a map of property-indexed left resolutions. -/
abbrev modelHom (m : Map f R R') : R.model ⟶ R'.model :=
  LocalizerMorphism.LeftResolution.Map.modelHom m

/-- The ambient morphism underlying a map of property-indexed left resolutions. -/
abbrev hom (m : Map f R R') : R.object ⟶ R'.object :=
  LocalizerMorphism.LeftResolution.Map.hom m

/-- The constructor for maps of property-indexed left resolutions retains its bundled model
morphism. -/
@[simp]
theorem mk_modelHom (modelHom : R.model ⟶ R'.model)
    (comparison_naturality :
      P.ι.map modelHom ≫ R'.comparison = R.comparison ≫ f) :
    (mk modelHom comparison_naturality).modelHom = modelHom := rfl

/-- The ambient morphism of a constructed map is the image of its bundled model morphism. -/
@[simp]
theorem mk_hom (modelHom : R.model ⟶ R'.model)
    (comparison_naturality :
      P.ι.map modelHom ≫ R'.comparison = R.comparison ≫ f) :
    (mk modelHom comparison_naturality).hom = P.ι.map modelHom := rfl

/-- Maps of property-indexed left resolutions are determined by their bundled model
morphisms. -/
@[ext]
theorem ext {m n : Map f R R'} (h : m.modelHom = n.modelHom) : m = n := by
  cases m
  cases n
  cases h
  rfl

/-- A map of property-indexed left resolutions commutes with the comparisons in the ambient
category. -/
@[reassoc]
theorem comparison_naturality (m : Map f R R') :
    m.hom ≫ R'.comparison = R.comparison ≫ f := LocalizerMorphism.LeftResolution.Map.comparison_naturality m

/-- The identity map of a property-indexed left resolution. -/
abbrev id (R : LeftResolution P S X) : Map (𝟙 X) R R :=
  LocalizerMorphism.LeftResolution.Map.id R

/-- The identity map has identity bundled model morphism. -/
@[simp]
theorem id_modelHom (R : LeftResolution P S X) :
    (id R).modelHom = 𝟙 R.model := rfl

/-- The identity map has identity ambient morphism. -/
@[simp]
theorem id_hom (R : LeftResolution P S X) :
    (id R).hom = 𝟙 R.object := by
  change P.ι.map (𝟙 R.model) = 𝟙 R.object
  exact P.ι.map_id _

/-- Compose maps of property-indexed left resolutions. -/
abbrev comp (m : Map f R R') (n : Map g R' R'') : Map (f ≫ g) R R'' :=
  LocalizerMorphism.LeftResolution.Map.comp m n

/-- Composition of maps composes their bundled model morphisms. -/
@[simp]
theorem comp_modelHom (m : Map f R R') (n : Map g R' R'') :
    (comp m n).modelHom = m.modelHom ≫ n.modelHom := rfl

/-- Composition of maps composes their ambient morphisms. -/
@[simp]
theorem comp_hom (m : Map f R R') (n : Map g R' R'') :
    (comp m n).hom = m.hom ≫ n.hom := by
  change P.ι.map (m.modelHom ≫ n.modelHom) = P.ι.map m.modelHom ≫ P.ι.map n.modelHom
  exact P.ι.map_comp _ _

/-- Reindex a map of property-indexed left resolutions along an equality of target maps. -/
abbrev reindex {f' : X ⟶ Y} (e : f = f') (m : Map f R R') : Map f' R R' :=
  LocalizerMorphism.LeftResolution.Map.reindex e m

/-- Reindexing a map retains its bundled model morphism. -/
@[simp]
theorem reindex_modelHom {f' : X ⟶ Y} (e : f = f') (m : Map f R R') :
    (reindex e m).modelHom = m.modelHom := rfl

/-- Reindexing a map retains its ambient morphism. -/
@[simp]
theorem reindex_hom {f' : X ⟶ Y} (e : f = f') (m : Map f R R') :
    (reindex e m).hom = m.hom := rfl

/-- Reindexing along reflexivity leaves a property-indexed left-resolution map unchanged. -/
@[simp]
theorem reindex_rfl (m : Map f R R') : reindex rfl m = m := by
  apply ext
  rfl

/-- Successive reindexings of a property-indexed left-resolution map combine by transitivity. -/
@[simp]
theorem reindex_trans {f' f'' : X ⟶ Y} (e : f = f') (e' : f' = f'')
    (m : Map f R R') :
    reindex e' (reindex e m) = reindex (e.trans e') m := by
  apply ext
  rfl

/-- Reindexing a property-indexed left-resolution map along an equality and its inverse recovers
the original map. -/
@[simp]
theorem reindex_symm {f' : X ⟶ Y} (e : f = f') (m : Map f R R') :
    reindex e.symm (reindex e m) = m := by
  apply ext
  rfl

/-- Reindexing the left target morphism of a composite property-indexed left-resolution map
agrees with reindexing its left factor first. -/
@[simp]
theorem reindex_comp_left {f' : X ⟶ Y} (e : f = f')
    (m : Map f R R') (n : Map g R' R'') :
    reindex (congrArg (fun k : X ⟶ Y => k ≫ g) e) (comp m n) =
      comp (reindex e m) n := by
  apply ext
  rfl

/-- Reindexing the right target morphism of a composite property-indexed left-resolution map
agrees with reindexing its right factor first. -/
@[simp]
theorem reindex_comp_right {g' : Y ⟶ Z} (e : g = g')
    (m : Map f R R') (n : Map g R' R'') :
    reindex (congrArg (fun k : Y ⟶ Z => f ≫ k) e) (comp m n) =
      comp m (reindex e n) := by
  apply ext
  rfl

/-- Reindexing both target morphisms of a composite property-indexed left-resolution map
commutes with composition. -/
@[simp]
theorem reindex_comp {f' : X ⟶ Y} {g' : Y ⟶ Z}
    (e : f = f') (e' : g = g') (m : Map f R R') (n : Map g R' R'') :
    reindex (congrArg₂ (fun (a : X ⟶ Y) (b : Y ⟶ Z) => a ≫ b) e e')
        (comp m n) =
      comp (reindex e m) (reindex e' n) := by
  apply ext
  rfl

/-- Regard a morphism in one left-resolution fiber as a map over the identity. -/
abbrev ofHom {R R' : LeftResolution P S X} (m : R ⟶ R') : Map (𝟙 X) R R' :=
  LocalizerMorphism.LeftResolution.Map.ofHom m

/-- `ofHom` retains the bundled model morphism of a property-indexed left-resolution
morphism. -/
@[simp]
theorem ofHom_modelHom {R R' : LeftResolution P S X} (m : R ⟶ R') :
    (ofHom m).modelHom = LeftResolution.modelHom m := rfl

/-- `ofHom` retains the ambient morphism of a property-indexed left-resolution morphism. -/
@[simp]
theorem ofHom_hom {R R' : LeftResolution P S X} (m : R ⟶ R') :
    (ofHom m).hom = LeftResolution.hom m := rfl

/-- `ofHom` sends the identity morphism in a property-indexed left-resolution fiber to the
identity resolution map. -/
@[simp]
theorem ofHom_id (R : LeftResolution P S X) : ofHom (𝟙 R) = id R := by
  apply ext
  rfl

/-- `ofHom` sends composition in a property-indexed left-resolution fiber to composition of
resolution maps, reindexed over the identity. -/
@[simp]
theorem ofHom_comp {R R' R'' : LeftResolution P S X} (m : R ⟶ R') (n : R' ⟶ R'') :
    reindex (Category.id_comp (𝟙 X)) (comp (ofHom m) (ofHom n)) =
      ofHom (m ≫ n) := by
  apply ext
  rfl

/-- Regard a map over the identity as a morphism in one left-resolution fiber. -/
abbrev toHom {R R' : LeftResolution P S X} (m : Map (𝟙 X) R R') : R ⟶ R' :=
  LocalizerMorphism.LeftResolution.Map.toHom m

/-- `toHom` retains the bundled model morphism of a property-indexed left-resolution map. -/
@[simp]
theorem toHom_modelHom {R R' : LeftResolution P S X} (m : Map (𝟙 X) R R') :
    LeftResolution.modelHom (toHom m) = m.modelHom := rfl

/-- `toHom` retains the ambient morphism of a property-indexed left-resolution map. -/
@[simp]
theorem toHom_hom {R R' : LeftResolution P S X} (m : Map (𝟙 X) R R') :
    LeftResolution.hom (toHom m) = m.hom := rfl

/-- `toHom` sends the identity property-indexed left-resolution map to the identity morphism in
its fiber. -/
@[simp]
theorem toHom_id (R : LeftResolution P S X) : toHom (id R) = 𝟙 R := by
  apply LocalizerMorphism.LeftResolution.hom_ext
  rfl

/-- `toHom` sends reindexed composition of property-indexed left-resolution maps over an identity
to composition in the resolution fiber. -/
@[simp]
theorem toHom_comp {R R' R'' : LeftResolution P S X}
    (m : Map (𝟙 X) R R') (n : Map (𝟙 X) R' R'') :
    toHom (reindex (Category.id_comp (𝟙 X)) (comp m n)) = toHom m ≫ toHom n := by
  apply LocalizerMorphism.LeftResolution.hom_ext
  rfl

/-- Passing a property-indexed left-resolution morphism through `ofHom` and `toHom` returns the
original morphism. -/
@[simp]
theorem toHom_ofHom {R R' : LeftResolution P S X} (m : R ⟶ R') :
    toHom (ofHom m) = m := by
  apply LocalizerMorphism.LeftResolution.hom_ext
  rfl

/-- Passing a property-indexed left-resolution map over an identity through `toHom` and `ofHom`
returns the original map. -/
@[simp]
theorem ofHom_toHom {R R' : LeftResolution P S X} (m : Map (𝟙 X) R R') :
    ofHom (toHom m) = m := by
  apply ext
  rfl

/-- Morphisms in one left-resolution fiber are equivalent to maps over the identity. -/
abbrev homEquiv {R R' : LeftResolution P S X} : (R ⟶ R') ≃ Map (𝟙 X) R R' :=
  LocalizerMorphism.LeftResolution.Map.homEquiv

/-- The left identity law for composition of property-indexed left-resolution maps. -/
@[simp]
theorem id_comp (m : Map f R R') :
    reindex (Category.id_comp f) (comp (id R) m) = m := by
  apply ext
  exact Category.id_comp m.modelHom

/-- The right identity law for composition of property-indexed left-resolution maps. -/
@[simp]
theorem comp_id (m : Map f R R') :
    reindex (Category.comp_id f) (comp m (id R')) = m := by
  apply ext
  exact Category.comp_id m.modelHom

/-- Associativity of property-indexed left-resolution map composition after reindexing the target
morphism. -/
theorem assoc (m : Map f R R') (n : Map g R' R'') (k : Map h R'' R''') :
    reindex (Category.assoc f g h) (comp (comp m n) k) = comp m (comp n k) := by
  apply ext
  exact Category.assoc m.modelHom n.modelHom k.modelHom

end Map

end CategoryTheory.ObjectProperty.LeftResolution
