module

public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Identity
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiberwise isomorphism-class presheaves

This leaf constructs the choice-independent presheaf of isomorphism classes in
the fibers of an arbitrary fibred category.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace Functor

variable {S : Type uS} [Category.{vS} S]

namespace fiberIsoClassPresheaf

/-- Reindexing with the specified cleavage preserves fibre isomorphisms.
This proposition is used only to descend its object formula to the quotient. -/
theorem reindexObj_isIsomorphic (p : S ⥤ C) (χ : p.Cleavage)
    {U V : Cᵒᵖ} (f : U ⟶ V) {x y : p.Fiber U.unop}
    (h : IsIsomorphic x y) :
    IsIsomorphic (χ.reindexObj f.unop x) (χ.reindexObj f.unop y) := by
  rcases h with ⟨e⟩
  exact ⟨(χ.reindex f.unop).mapIso e⟩

/-- Restriction retains the supplied cartesian lift objects directly. In
particular, it does not choose objects from a fibredness certificate. -/
def restrictionOfCleavage (p : S ⥤ C) (χ : p.Cleavage)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    isomorphismClasses.obj (Cat.of (p.Fiber U.unop)) ⟶
      isomorphismClasses.obj (Cat.of (p.Fiber V.unop)) :=
  TypeCat.ofHom <| Quotient.map (χ.reindexObj f.unop)
    (fun _ _ h ↦ reindexObj_isIsomorphic p χ f h)

/-- Identity lift comparisons imply the identity law on classes. -/
@[simp]
theorem restrictionOfCleavage_id (p : S ⥤ C) (χ : p.Cleavage) (U : Cᵒᵖ) :
    restrictionOfCleavage p χ (𝟙 U) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact Quotient.sound ⟨(Cleavage.Reindex.idIsoApp χ (unop U) x).symm⟩

/-- Composition lift comparisons imply functoriality on classes. -/
@[simp]
theorem restrictionOfCleavage_comp (p : S ⥤ C) (χ : p.Cleavage)
    {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    restrictionOfCleavage p χ (f ≫ g) =
      restrictionOfCleavage p χ f ≫ restrictionOfCleavage p χ g := by
  apply ConcreteCategory.hom_ext
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact Quotient.sound ⟨Cleavage.Reindex.compIsoApp χ f.unop g.unop x⟩

/-- The common fibre-class presheaf construction from specified cleavage data. -/
def ofCleavage (p : S ⥤ C) (χ : p.Cleavage) : Cᵒᵖ ⥤ Type uS where
  obj U := isomorphismClasses.obj (Cat.of (p.Fiber U.unop))
  map f := restrictionOfCleavage p χ f
  map_id := restrictionOfCleavage_id p χ
  map_comp := restrictionOfCleavage_comp p χ

/-- A represented class restricts to the class of the specified pullback object. -/
@[simp]
theorem ofCleavage_map_mk (p : S ⥤ C) (χ : p.Cleavage)
    {U V : Cᵒᵖ} (f : U ⟶ V) (x : p.Fiber U.unop) :
    (ofCleavage p χ).map f (Quotient.mk'' x) =
      Quotient.mk'' (χ.reindexObj f.unop x) := rfl

/-- The default restriction specializes the same construction to the default cleavage. -/
noncomputable def restriction
    (p : S ⥤ C) [p.IsFibered] {U V : Cᵒᵖ} (f : U ⟶ V) :
    isomorphismClasses.obj (Cat.of (p.Fiber (unop U))) ⟶
      isomorphismClasses.obj (Cat.of (p.Fiber (unop V))) :=
  restrictionOfCleavage p (Cleavage.ofIsFibered p) f

/-- Pullback along an identity acts trivially on fiberwise isomorphism classes. -/
@[simp]
theorem restriction.id
    (p : S ⥤ C) [p.IsFibered] (U : Cᵒᵖ) :
    restriction p (𝟙 U) = 𝟙 _ :=
  restrictionOfCleavage_id p (Cleavage.ofIsFibered p) U

/-- Pullback on fiberwise isomorphism classes is contravariantly functorial in the base map. -/
@[simp]
theorem restriction.comp
    (p : S ⥤ C) [p.IsFibered] {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    restriction p (f ≫ g) = restriction p f ≫ restriction p g :=
  restrictionOfCleavage_comp p (Cleavage.ofIsFibered p) f g

end fiberIsoClassPresheaf

/-- The presheaf sending `U` to the set of isomorphism classes of objects in the fiber
`p.Fiber U`, with restriction induced by cartesian pullback. Although its construction uses the
default cleavage, any cleavage gives the same restriction on the quotient; see
`fiberIsoClassPresheaf.map_mk`.
-/
noncomputable def fiberIsoClassPresheaf
    (p : S ⥤ C) [p.IsFibered] : Cᵒᵖ ⥤ Type uS :=
  fiberIsoClassPresheaf.ofCleavage p (Cleavage.ofIsFibered p)

attribute [stacks 0045 "fiberwise isomorphism-class presheaf"] fiberIsoClassPresheaf
attribute [stacks 0432 "fiberwise isomorphism-class presheaf"] fiberIsoClassPresheaf
/- The default entrance retains the existing complete cartesian-lift choice.
Applications with actual lifts use the same `ofCleavage` construction directly;
its restriction data are quotient images of those specified lift objects. -/

namespace fiberIsoClassPresheaf

/-- The value at `U` is the type of isomorphism classes in the standard fiber over `unop U`. -/
@[simp]
theorem obj
    (p : S ⥤ C) [p.IsFibered] (U : Cᵒᵖ) :
    (fiberIsoClassPresheaf p).obj U =
      isomorphismClasses.obj (Cat.of (p.Fiber (unop U))) := rfl

/-- Restriction of a represented fiberwise isomorphism class may be computed using any cleavage.

This is the choice-independence specification for `fiberIsoClassPresheaf`: different cartesian
lift choices yield isomorphic reindexed fiber objects, hence the same quotient class. -/
theorem map_mk
    (p : S ⥤ C) [p.IsFibered] (χ : p.Cleavage)
    {U V : Cᵒᵖ} (f : U ⟶ V) (x : p.Fiber (unop U)) :
    (fiberIsoClassPresheaf p).map f (Quotient.mk'' x) =
      Quotient.mk'' ((f.unop)⁎[χ] x) := by
  exact Quotient.sound ⟨Cleavage.Reindex.uniqueIsoApp (Cleavage.ofIsFibered p) χ f.unop x⟩

/-- A cartesian total morphism identifies the class of its codomain, reindexed along its
projected base map, with the class of its domain. For an arbitrary fibred category this equation
is asserted along cartesian arrows; for a category fibred in groupoids it gives naturality of the
tautological section along every total morphism. -/
theorem tautologicalSection.naturality
    (p : S ⥤ C) [p.IsFibered] {a b : Sᵒᵖ} (f : a ⟶ b)
    [p.IsCartesian (p.map f.unop) f.unop] :
    (fiberIsoClassPresheaf p).map (p.map f.unop).op
        (Quotient.mk'' ⟨a.unop, rfl⟩) =
      Quotient.mk'' ⟨b.unop, rfl⟩ := by
  rw [map_mk p (Cleavage.ofIsFibered p)]
  let χ := Cleavage.ofIsFibered p
  letI := Cleavage.verticalFactor.isIso_of_isStronglyCartesian χ f.unop
  exact Quotient.sound ⟨(asIso (χ.verticalFactor f.unop)).symm⟩

/-- The tautological section for a category fibred in groupoids, with the fiberwise
isomorphism-class presheaf pulled back to the total category. At a total object it records that
object's class in its own standard fiber. All total arrows are cartesian, so these classes form
a section. -/
@[stacks 0045 "tautological fiberwise isomorphism-class section"]
noncomputable def tautologicalSection
  (p : S ⥤ C) [IsFibered.InGroupoids p] :
    (p.op ⋙ fiberIsoClassPresheaf p).sections :=
  ⟨fun a => Quotient.mk'' ⟨a.unop, rfl⟩,
    fun f => tautologicalSection.naturality p f⟩

/-- The tautological section evaluates to the class of the displayed total object. -/
@[simp]
theorem tautologicalSection.apply
    (p : S ⥤ C) [IsFibered.InGroupoids p] (a : Sᵒᵖ) :
    (tautologicalSection p).1 a = Quotient.mk'' ⟨a.unop, rfl⟩ := rfl

end fiberIsoClassPresheaf

end Functor

end CategoryTheory
