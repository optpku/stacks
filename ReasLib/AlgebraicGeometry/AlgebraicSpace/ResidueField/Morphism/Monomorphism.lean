module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor

/-!
# Residue fields under monomorphisms of algebraic spaces

A monomorphism between decent algebraic spaces induces isomorphisms on residue fields.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

set_option backward.isDefEq.respectTransparency false in
/-- The residue-field map induced by a monomorphism of decent algebraic spaces is
an isomorphism. -/
instance isIso_residueFieldMap_of_mono {S : Scheme.{u}} {Y X : AlgebraicSpace S}
    [IsDecent Y] [IsDecent X] (i : Y ⟶ X) [Mono i] (y : Points Y) :
    IsIso (residueFieldMap i y) := by
  classical
  obtain ⟨φ⟩ := exists_residuePointFactor i y
  let j := Over.homMk φ.schemeHom φ.fac_structure
  letI : (ofOverFunctor S).Faithful :=
    { map_injective := fun h ↦ yoneda.map_injective h }
  letI : Mono (FieldValuedPoint.residuePoint y).hom :=
    (FieldValuedPoint.residuePoint_spec y).2.1
  letI : Mono ((FieldValuedPoint.residuePoint y).map i).hom :=
    inferInstanceAs (Mono (Y.fromSpecResidueField y ≫ i))
  haveI : Mono ((ofOverFunctor S).map j) := mono_of_mono_fac φ.fac_hom
  haveI : Mono j := (ofOverFunctor S).mono_of_mono_map inferInstance
  haveI : Mono φ.schemeHom := inferInstanceAs (Mono j.left)
  haveI : Inhabited ((FieldValuedPoint.residuePoint y).map i).overObj.left :=
    inferInstanceAs (Inhabited (Spec (.of (FieldValuedPoint.residuePoint y).K)))
  haveI : Subsingleton ((FieldValuedPoint.residuePoint y).map i).overObj.left :=
    inferInstanceAs (Subsingleton (Spec (.of (FieldValuedPoint.residuePoint y).K)))
  haveI : CompactSpace ((FieldValuedPoint.residuePoint y).map i).overObj.left :=
    inferInstance
  haveI : Subsingleton (FieldValuedPoint.residuePoint (Points.map i y)).overObj.left :=
    inferInstanceAs
      (Subsingleton (Spec (.of (FieldValuedPoint.residuePoint (Points.map i y)).K)))
  haveI : AlgebraicGeometry.IsIntegral
      (FieldValuedPoint.residuePoint (Points.map i y)).overObj.left :=
    inferInstanceAs
      (AlgebraicGeometry.IsIntegral
        (Spec (.of (FieldValuedPoint.residuePoint (Points.map i y)).K)))
  haveI : AlgebraicGeometry.Surjective φ.schemeHom :=
    ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  haveI : AlgebraicGeometry.Flat φ.schemeHom := inferInstance
  haveI : AlgebraicGeometry.QuasiCompact φ.schemeHom := inferInstance
  haveI : IsIso φ.schemeHom :=
    AlgebraicGeometry.Flat.isIso_of_surjective_of_mono φ.schemeHom
  rw [residueFieldMap_spec i y φ]
  infer_instance

end AlgebraicGeometry.AlgebraicSpace.Hom
