module

public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison.Minus
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded

@[expose] public section

open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.Bounded.CohomologyIn.Comparison

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
variable (P : ObjectProperty A) [IsWeakSerreClass P]
variable [HasDerivedCategory.{w} P.FullSubcategory]

/-- The exact full inclusion preserves and reflects lower cohomological bounds. -/
theorem isGE_map_iff (X : DerivedCategory P.FullSubcategory) (n : ℤ) :
    (P.ι.mapDerivedCategory.obj X).IsGE n ↔ X.IsGE n := by
  let K := DerivedCategory.Q.objPreimage X
  let e : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have h (i : ℤ) :
      IsZero ((DerivedCategory.homologyFunctor A i).obj
        (P.ι.mapDerivedCategory.obj X)) ↔
      IsZero ((DerivedCategory.homologyFunctor P.FullSubcategory i).obj X) := by
    let eA := (DerivedCategory.homologyFunctor A i).mapIso
        ((P.ι.mapDerivedCategory.mapIso e).symm ≪≫ P.ι.mapDerivedCategoryFactors.app K) ≪≫
      (DerivedCategory.homologyFunctorFactors A i).app _ ≪≫
      (K.sc i).mapHomologyIso P.ι
    let eP := (DerivedCategory.homologyFunctor P.FullSubcategory i).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactors P.FullSubcategory i).app K
    rw [eA.isZero_iff, eP.isZero_iff]
    constructor
    · intro hz
      change IsZero (P.ι.obj (K.homology i)) at hz
      change IsZero (K.homology i)
      rw [IsZero.iff_id_eq_zero]
      apply P.ι.map_injective
      simpa only [Functor.map_id, Functor.map_zero] using hz.eq_of_src
        (𝟙 (P.ι.obj (K.homology i))) 0
    · exact P.ι.map_isZero
  simp only [DerivedCategory.isGE_iff, h]

namespace Ambient

/-- The derived functor of a weak Serre inclusion preserves bounded objects. -/
theorem obj_mem (X : DerivedCategory.Bounded P.FullSubcategory) :
    (t.bounded : ObjectProperty (DerivedCategory A))
      ((DerivedCategory.Bounded.ι ⋙ P.ι.mapDerivedCategory).obj X) := by
  obtain ⟨a, ha⟩ := X.property.1
  exact ⟨⟨a, (isGE_map_iff P X.obj a).mpr ha⟩,
    DerivedCategory.Minus.CohomologyIn.Comparison.Ambient.obj_mem P
      ⟨X.obj, X.property.2⟩⟩

/-- The restriction of the derived weak Serre inclusion to bounded derived categories. -/
noncomputable abbrev functor :
    DerivedCategory.Bounded P.FullSubcategory ⥤ DerivedCategory.Bounded A :=
  (t.bounded : ObjectProperty (DerivedCategory A)).lift
    (DerivedCategory.Bounded.ι ⋙ P.ι.mapDerivedCategory) (obj_mem P)

/-- Forgetting boundedness recovers the derived inclusion on bounded objects. -/
noncomputable def compιIso :
    functor P ⋙ DerivedCategory.Bounded.ι ≅
      DerivedCategory.Bounded.ι ⋙ P.ι.mapDerivedCategory :=
  (t.bounded : ObjectProperty (DerivedCategory A)).liftCompιIso
    (DerivedCategory.Bounded.ι ⋙ P.ι.mapDerivedCategory) (obj_mem P)

namespace functor

/-- The underlying object of the bounded ambient restriction is the derived image under the
weak Serre inclusion. -/
@[simp]
theorem obj_obj (X : DerivedCategory.Bounded P.FullSubcategory) :
    ((functor P).obj X).obj = P.ι.mapDerivedCategory.obj X.obj := rfl

/-- The underlying morphism of the bounded ambient restriction is the derived map under the
weak Serre inclusion. -/
@[simp]
theorem map_hom {X Y : DerivedCategory.Bounded P.FullSubcategory} (f : X ⟶ Y) :
    ((functor P).map f).hom = P.ι.mapDerivedCategory.map f.hom := rfl

end functor

end Ambient

/-- The bounded derived functor of a weak Serre inclusion has cohomology in the ambient object
property. -/
theorem obj_mem (X : DerivedCategory.Bounded P.FullSubcategory) :
    DerivedCategory.Bounded.cohomologyIn P ((Ambient.functor P).obj X) :=
  DerivedCategory.CohomologyIn.Comparison.obj_mem P X.obj

/-- The canonical bounded comparison from the derived category of a weak Serre full subcategory
to the bounded ambient category with cohomology in that property. -/
noncomputable abbrev functor :
    DerivedCategory.Bounded P.FullSubcategory ⥤
      DerivedCategory.Bounded.CohomologyIn P :=
  (DerivedCategory.Bounded.cohomologyIn P).lift
    (Ambient.functor P) (obj_mem P)

/-- Forgetting the cohomology condition recovers the bounded derived functor of the inclusion. -/
noncomputable def compιIso :
    functor P ⋙ (DerivedCategory.Bounded.cohomologyIn P).ι ≅
      Ambient.functor P :=
  (DerivedCategory.Bounded.cohomologyIn P).liftCompιIso
    (Ambient.functor P) (obj_mem P)

namespace functor

/-- Forgetting the cohomology condition on a bounded comparison object recovers the ambient
bounded restriction. -/
@[simp]
theorem obj_obj (X : DerivedCategory.Bounded P.FullSubcategory) :
    ((functor P).obj X).obj = (Ambient.functor P).obj X := rfl

/-- Forgetting the cohomology condition on a bounded comparison map recovers the ambient bounded
restriction. -/
@[simp]
theorem map_hom {X Y : DerivedCategory.Bounded P.FullSubcategory} (f : X ⟶ Y) :
    ((functor P).map f).hom = (Ambient.functor P).map f := rfl

end functor

section Equivalence

variable [P.IsSerreClass]

/-- Fullness restricts from the bounded-above comparison. -/
theorem ambient_full [P.HasEpiLift] : (Ambient.functor P).Full where
  map_surjective {X Y} f := by
    let X' : DerivedCategory.Minus P.FullSubcategory := ⟨X.obj, X.property.2⟩
    let Y' : DerivedCategory.Minus P.FullSubcategory := ⟨Y.obj, Y.property.2⟩
    letI : (DerivedCategory.Minus.CohomologyIn.Comparison.Ambient.functor P).Full :=
      Functor.Full.of_iso (DerivedCategory.Minus.CohomologyIn.Comparison.compιIso P)
    obtain ⟨g, hg⟩ := (DerivedCategory.Minus.CohomologyIn.Comparison.Ambient.functor P).map_surjective (X := X') (Y := Y')
        ((t.minus : ObjectProperty (DerivedCategory A)).homMk f.hom)
    refine ⟨(t.bounded : ObjectProperty (DerivedCategory P.FullSubcategory)).homMk g.hom, ?_⟩
    ext
    exact congrArg (fun k => k.hom) hg

/-- Faithfulness restricts from the bounded-above comparison. -/
theorem ambient_faithful [P.HasEpiLift] : (Ambient.functor P).Faithful where
  map_injective {X Y} f g h := by
    let X' : DerivedCategory.Minus P.FullSubcategory := ⟨X.obj, X.property.2⟩
    let Y' : DerivedCategory.Minus P.FullSubcategory := ⟨Y.obj, Y.property.2⟩
    letI : (DerivedCategory.Minus.CohomologyIn.Comparison.Ambient.functor P).Faithful :=
      Functor.Faithful.of_iso (DerivedCategory.Minus.CohomologyIn.Comparison.compιIso P)
    have hh : (DerivedCategory.Minus.CohomologyIn.Comparison.Ambient.functor P).map
        ((t.minus : ObjectProperty (DerivedCategory P.FullSubcategory)).homMk
          (X := X') (Y := Y') f.hom) =
      (DerivedCategory.Minus.CohomologyIn.Comparison.Ambient.functor P).map
        ((t.minus : ObjectProperty (DerivedCategory P.FullSubcategory)).homMk g.hom) := by
      ext
      exact congrArg (fun k => k.hom) h
    have hh' := (DerivedCategory.Minus.CohomologyIn.Comparison.Ambient.functor P).map_injective hh
    ext
    exact congrArg (fun k => k.hom) hh'

/-- A bounded-above preimage has a lower bound reflected by the inclusion.
Good truncation inside the Serre subcategory then supplies a bounded complex. -/
theorem essSurj_of_serre [P.HasEpiLift] : (functor P).EssSurj where
  mem_essImage X := by
    let X' : DerivedCategory.Minus.CohomologyIn P :=
      ⟨⟨X.obj.obj, X.obj.property.2⟩, X.property⟩
    obtain ⟨Y, ⟨e⟩⟩ :=
      (inferInstance :
        (DerivedCategory.Minus.CohomologyIn.Comparison.functor P).EssSurj).mem_essImage X'
    let eA : P.ι.mapDerivedCategory.obj Y.obj ≅ X.obj.obj :=
      (DerivedCategory.Minus.CohomologyIn.ambient P).mapIso e
    obtain ⟨a, ha⟩ := X.obj.property.1
    letI := ha
    haveI : Y.obj.IsGE a := (isGE_map_iff P Y.obj a).mp
      (t.isGE_of_iso eA.symm a)
    obtain ⟨b, hb⟩ := Y.property
    letI := hb
    obtain ⟨K, hKa, hKb, ⟨eK⟩⟩ :=
      DerivedCategory.exists_iso_Q_obj_of_isGE_of_isLE Y.obj a b
    letI := hKa
    letI := hKb
    let Z : DerivedCategory.Bounded P.FullSubcategory :=
      ⟨DerivedCategory.Q.obj K, ⟨⟨a, inferInstance⟩, ⟨b, inferInstance⟩⟩⟩
    refine ⟨Z, ⟨(DerivedCategory.Bounded.cohomologyIn P).isoMk
      ((t.bounded : ObjectProperty (DerivedCategory A)).isoMk ?_)⟩⟩
    exact P.ι.mapDerivedCategory.mapIso eK.symm ≪≫ eA

/-- The bounded comparison is an equivalence for a Serre class satisfying the
 epi-lift condition, by restriction of the bounded-above comparison and good truncation. -/
theorem isEquivalence_of_serre [P.HasEpiLift] :
    Functor.IsEquivalence (functor P) := by
  letI := ambient_full P
  letI := ambient_faithful P
  letI : (functor P).Full := Functor.Full.of_comp_faithful_iso (compιIso P)
  letI : (functor P).Faithful := Functor.Faithful.of_comp_iso (compιIso P)
  letI := essSurj_of_serre P
  exact {}

instance isEquivalence [P.HasEpiLift] :
    Functor.IsEquivalence (functor P) := isEquivalence_of_serre P

end Equivalence

end CategoryTheory.DerivedCategory.Bounded.CohomologyIn.Comparison
