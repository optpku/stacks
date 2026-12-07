module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.LocalProperties
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Lift
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Pseudofunctor

/-!
# Factorization API for locally induced bicategories

The canonical inclusions and strict lifts form strict factorizations after
forgetting their proof-valued hom-property witnesses.  This leaf packages those
factorizations and the local fully-faithful facts needed to transport `2`-cell
arguments without unfolding strict pseudofunctor structures.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u u' w' v' u''

namespace Bicategory

variable {B : Type u'}

namespace LocallyInducedBicategory

variable {C : Type u} [Bicategory.{w, v} C] {F : B → C}
  {Q : HomProperty F} [Q.IsMultiplicative]

/-- Pseudofunctors with the same underlying action and comparison isomorphisms agree. -/
private theorem factorization_ext {D : Type*} [Bicategory D] {E : Type*} [Bicategory E]
    {G H : Pseudofunctor D E} (h : G.toPrelaxFunctor = H.toPrelaxFunctor)
    (hId : HEq G.mapId H.mapId) (hComp : HEq (@G.mapComp) (@H.mapComp)) : G = H := by
  cases G
  cases H
  cases h
  cases hId
  cases hComp
  rfl

private theorem factorization_eqToHom_hom {X Y : LocallyInducedBicategory C F Q}
    {f g : X ⟶ Y} (h : f = g) :
    (eqToHom h).hom = eqToHom (congrArg (fun k : X ⟶ Y ↦ k.obj) h) := by
  cases h
  rfl

private theorem factorization_induced_eqToHom_hom {X Y : InducedBicategory C F}
    {f g : X ⟶ Y} (h : f = g) :
    (eqToHom h).hom = eqToHom (congrArg (fun k : X ⟶ Y ↦ k.hom) h) := by
  cases h
  rfl

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

section Inclusion

/-- The canonical inclusion into the induced bicategory is locally full. -/
instance ι.mapFunctor.full (X Y : LocallyInducedBicategory C F Q) :
    ((ι C F Q).mapFunctor X Y).Full where
  map_surjective η := ⟨mkHom₂ η.hom, rfl⟩

/-- The canonical inclusion into the induced bicategory is locally faithful. -/
instance ι.mapFunctor.faithful (X Y : LocallyInducedBicategory C F Q) :
    ((ι C F Q).mapFunctor X Y).Faithful where
  map_injective := by
    intro f g η θ h
    apply ObjectProperty.hom_ext
    exact congrArg InducedBicategory.Hom₂.hom h

/-- The canonical inclusion into the induced bicategory is locally fully faithful. -/
@[stacks 0040 "local full faithfulness of the canonical inclusion"]
instance ι.isLocallyFullyFaithful :
    (ι C F Q).toPseudofunctor.IsLocallyFullyFaithful where
  mapFunctor_full := ι.mapFunctor.full
  mapFunctor_faithful := ι.mapFunctor.faithful

end Inclusion

section Lift

variable {A : Type u''} [Bicategory.{w', v'} A]

/-- Forgetting the hom-property witnesses from a strict lift recovers the original strict
pseudofunctor as a pseudofunctor. -/
@[stacks 0040 "strict locally induced lift factorization"]
theorem lift.comp_ι (G : StrictPseudofunctor A (InducedBicategory C F))
    (map_mem : ∀ {X Y : A} (f : X ⟶ Y),
      Q (G.obj X) (G.obj Y) (G.map f).hom) :
    (lift G map_mem).toPseudofunctor.comp
        (ι C F Q).toPseudofunctor =
      G.toPseudofunctor := by
  apply factorization_ext
  · rfl
  · apply heq_of_eq
    funext X
    apply CategoryTheory.Iso.ext
    apply InducedBicategory.hom₂_ext
    simp [Pseudofunctor.comp, liftPseudofunctor, ι, ιOfLE, lift,
      StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mk',
      factorization_eqToHom_hom, factorization_induced_eqToHom_hom,
      isoMk, InducedBicategory.Iso.toAmbient, InducedBicategory.Hom.category]
  · apply heq_of_eq
    funext X Y Z f g
    apply CategoryTheory.Iso.ext
    apply InducedBicategory.hom₂_ext
    simp [Pseudofunctor.comp, liftPseudofunctor, ι, ιOfLE, lift,
      StrictPseudofunctor.mapComp_eq_eqToIso, StrictPseudofunctor.mk',
      factorization_eqToHom_hom, factorization_induced_eqToHom_hom,
      isoMk, InducedBicategory.Iso.toAmbient, InducedBicategory.Hom.category]

/-- Forgetting the hom-property witnesses from a pseudofunctor lift recovers
the original pseudofunctor. -/
@[stacks 0040 "locally induced pseudofunctor lift factorization"]
theorem liftPseudofunctor.comp_ι
    (G : Pseudofunctor A (InducedBicategory C F))
    (map_mem : ∀ {X Y : A} (f : X ⟶ Y),
      Q (G.obj X) (G.obj Y) (G.map f).hom) :
    (liftPseudofunctor G map_mem).comp (ι C F Q).toPseudofunctor = G := by
  apply factorization_ext
  · rfl
  · apply heq_of_eq
    funext X
    apply CategoryTheory.Iso.ext
    apply InducedBicategory.hom₂_ext
    simp [Pseudofunctor.comp, liftPseudofunctor, ι, ιOfLE, lift,
      StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mk',
      factorization_eqToHom_hom, factorization_induced_eqToHom_hom,
      isoMk, InducedBicategory.Iso.toAmbient, InducedBicategory.Hom.category]
  · apply heq_of_eq
    funext X Y Z f g
    apply CategoryTheory.Iso.ext
    apply InducedBicategory.hom₂_ext
    simp [Pseudofunctor.comp, liftPseudofunctor, ι, ιOfLE, lift,
      StrictPseudofunctor.mapComp_eq_eqToIso, StrictPseudofunctor.mk',
      factorization_eqToHom_hom, factorization_induced_eqToHom_hom,
      isoMk, InducedBicategory.Iso.toAmbient, InducedBicategory.Hom.category]

end Lift

section PropertyInclusion

variable {R : HomProperty F} [R.IsMultiplicative]

/-- An inclusion induced by `Q ≤ R` is locally full. -/
instance ιOfLE.mapFunctor.full
    (h : Q ≤ R) (X Y : LocallyInducedBicategory C F Q) :
    ((ιOfLE h).mapFunctor X Y).Full where
  map_surjective η := ⟨mkHom₂ η.hom, rfl⟩

/-- An inclusion induced by `Q ≤ R` is locally faithful. -/
instance ιOfLE.mapFunctor.faithful
    (h : Q ≤ R) (X Y : LocallyInducedBicategory C F Q) :
    ((ιOfLE h).mapFunctor X Y).Faithful where
  map_injective := by
    intro f g η θ hEq
    apply ObjectProperty.hom_ext
    exact congrArg (fun x : (ιOfLE h).map f ⟶ (ιOfLE h).map g ↦ x.hom) hEq

/-- An inclusion induced by `Q ≤ R` is locally fully faithful. -/
@[stacks 0040 "local full faithfulness of a hom-property inclusion"]
instance ιOfLE.isLocallyFullyFaithful (h : Q ≤ R) :
    (ιOfLE h).toPseudofunctor.IsLocallyFullyFaithful where
  mapFunctor_full := ιOfLE.mapFunctor.full h
  mapFunctor_faithful := ιOfLE.mapFunctor.faithful h

/-- Inclusion through `R` and then into the ambient induced bicategory equals the direct
inclusion through `Q`. -/
theorem ιOfLE.comp_ι (h : Q ≤ R) :
    (ιOfLE h).toPseudofunctor.comp
        (ι C F R).toPseudofunctor =
      (ι C F Q).toPseudofunctor := by
  apply factorization_ext
  · rfl
  · apply heq_of_eq
    funext X
    apply CategoryTheory.Iso.ext
    apply InducedBicategory.hom₂_ext
    simp [Pseudofunctor.comp, liftPseudofunctor, ι, ιOfLE, lift,
      StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mk',
      factorization_eqToHom_hom, factorization_induced_eqToHom_hom,
      isoMk, InducedBicategory.Iso.toAmbient, InducedBicategory.Hom.category]
  · apply heq_of_eq
    funext X Y Z f g
    apply CategoryTheory.Iso.ext
    apply InducedBicategory.hom₂_ext
    simp [Pseudofunctor.comp, liftPseudofunctor, ι, ιOfLE, lift,
      StrictPseudofunctor.mapComp_eq_eqToIso, StrictPseudofunctor.mk',
      factorization_eqToHom_hom, factorization_induced_eqToHom_hom,
      isoMk, InducedBicategory.Iso.toAmbient, InducedBicategory.Hom.category]

/-- Inclusion along a reflexive hom-property implication is the identity pseudofunctor. -/
theorem ιOfLE.eq_id (h : Q ≤ Q) :
    (ιOfLE h).toPseudofunctor =
      (StrictPseudofunctor.id (LocallyInducedBicategory C F Q)).toPseudofunctor := by
  rfl

variable {S : HomProperty F} [S.IsMultiplicative]

/-- Successive inclusions along hom-property implications agree with their composite implication. -/
theorem ιOfLE.comp (hQR : Q ≤ R) (hRS : R ≤ S) :
    (ιOfLE hQR).toPseudofunctor.comp (ιOfLE hRS).toPseudofunctor =
      (ιOfLE (hQR.trans hRS)).toPseudofunctor := by
  apply factorization_ext
  · rfl
  · apply heq_of_eq
    funext X
    apply CategoryTheory.Iso.ext
    apply ObjectProperty.hom_ext
    simp [Pseudofunctor.comp, liftPseudofunctor, ι, ιOfLE, lift,
      StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mk',
      factorization_eqToHom_hom, factorization_induced_eqToHom_hom,
      isoMk, InducedBicategory.Iso.toAmbient, InducedBicategory.Hom.category]
  · apply heq_of_eq
    funext X Y Z f g
    apply CategoryTheory.Iso.ext
    apply ObjectProperty.hom_ext
    simp [Pseudofunctor.comp, liftPseudofunctor, ι, ιOfLE, lift,
      StrictPseudofunctor.mapComp_eq_eqToIso, StrictPseudofunctor.mk',
      factorization_eqToHom_hom, factorization_induced_eqToHom_hom,
      isoMk, InducedBicategory.Iso.toAmbient, InducedBicategory.Hom.category]

end PropertyInclusion

section Forget

/-- The canonical inclusion into the ambient bicategory is locally full. -/
instance forget.mapFunctor.full (X Y : LocallyInducedBicategory C F Q) :
    ((forget C F Q).mapFunctor X Y).Full where
  map_surjective η := ⟨mkHom₂ η, rfl⟩
/- Proof strategy: identify the hom functor with the full-subcategory inclusion
`(Q X Y).ι`, then use `(Q X Y).fullyFaithfulι.full`. -/

/-- The canonical inclusion into the ambient bicategory is locally faithful. -/
instance forget.mapFunctor.faithful (X Y : LocallyInducedBicategory C F Q) :
    ((forget C F Q).mapFunctor X Y).Faithful where
  map_injective := by
    intro f g η θ h
    apply ObjectProperty.hom_ext
    exact h
/- Proof strategy: identify the hom functor with `(Q X Y).ι`, then use
`(Q X Y).fullyFaithfulι.faithful`. -/

/-- Ambient forgetting from a locally induced bicategory is locally fully
faithful. -/
@[stacks 0040 "local full faithfulness of ambient forgetting"]
instance forget.isLocallyFullyFaithful :
    (forget C F Q : StrictPseudofunctor
      (LocallyInducedBicategory C F Q) C).toPseudofunctor.IsLocallyFullyFaithful where
  mapFunctor_full := forget.mapFunctor.full
  mapFunctor_faithful := forget.mapFunctor.faithful
/- Proof strategy: supply `forget.mapFunctor.full X Y` and
`forget.mapFunctor.faithful X Y` at each pair of objects. -/

/-- The ambient forgetful pseudofunctor factors through the induced-bicategory inclusion. -/
theorem forget.eq_ι_comp :
    (forget C F Q).toPseudofunctor =
      (ι C F Q).toPseudofunctor.comp
        (InducedBicategory.forget (C := C) (F := F)).toPseudofunctor := rfl

variable {R : HomProperty F} [R.IsMultiplicative]

/-- Forgetting after a hom-property inclusion agrees with forgetting directly. -/
theorem ιOfLE.comp_forget (h : Q ≤ R) :
    (ιOfLE h).toPseudofunctor.comp
        (forget C F R).toPseudofunctor =
      (forget C F Q).toPseudofunctor := by
  apply factorization_ext
  · rfl
  · apply heq_of_eq
    funext X
    apply CategoryTheory.Iso.ext
    simp [Pseudofunctor.comp, liftPseudofunctor, ι, ιOfLE, lift,
      StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mk',
      factorization_eqToHom_hom, factorization_induced_eqToHom_hom,
      isoMk, InducedBicategory.Iso.toAmbient, InducedBicategory.Hom.category]
  · apply heq_of_eq
    funext X Y Z f g
    apply CategoryTheory.Iso.ext
    simp [Pseudofunctor.comp, liftPseudofunctor, ι, ιOfLE, lift,
      StrictPseudofunctor.mapComp_eq_eqToIso, StrictPseudofunctor.mk',
      factorization_eqToHom_hom, factorization_induced_eqToHom_hom,
      isoMk, InducedBicategory.Iso.toAmbient, InducedBicategory.Hom.category]

end Forget

end LocallyInducedBicategory

end Bicategory

end CategoryTheory
