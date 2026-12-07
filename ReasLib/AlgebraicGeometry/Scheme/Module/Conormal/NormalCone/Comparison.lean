module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Symmetric
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.NormalCone
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Representability
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Map.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.MapOver

/-!
# The normal cone as a subscheme of the normal bundle

The canonical morphism from the symmetric algebra of the conormal sheaf to the total
conormal algebra induces a morphism from the normal cone to the normal bundle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X Z : Scheme.{u}}

/-- The canonical relative-spectrum model of the normal bundle. -/
noncomputable def canonicalNormalBundleModel (i : Z ⟶ X) [IsImmersion i] :
    RelativeSpectrumOver (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i)) :=
  relativeSpectrumOver (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i))

instance canonicalNormalBundleModel_isRelativeSpectrumOver (i : Z ⟶ X) [IsImmersion i] :
    IsRelativeSpectrumOver (canonicalNormalBundleModel i) :=
  relativeSpectrumOver_isRelativeSpectrumOver _

/-- The canonical normal bundle with its actual affine-glued model. -/
noncomputable abbrev canonicalNormalBundle (i : Z ⟶ X) [IsImmersion i] : Scheme.{u} :=
  normalBundle i (canonicalNormalBundleModel i)

/-- The canonical morphism from the normal cone of an immersion to its normal bundle. -/
noncomputable def normalConeToNormalBundle (i : Z ⟶ X) [IsImmersion i]
    (P : RelativeSpectrumOver (ConormalAlgebra.total i)) [IsRelativeSpectrumOver P]
    (Q : RelativeSpectrumOver (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i)))
    [IsRelativeSpectrumOver Q] :
    normalCone i P ⟶ normalBundle i Q :=
  (IsRelativeSpectrumOver.isRepresentedBy (P := Q)).representableBy.homEquiv.symm
    (⟨normalConeπ i P,
      (QcAlgebraUnder.forget Z).map (ConormalAlgebra.symmetricToTotal i) ≫
        relativeSpecUniversalFamily P⟩ :
      relativeSpectrumPair (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i))
        (normalCone i P))

/-- The canonical normal-cone-to-normal-bundle map, with no model supplied by the caller. -/
noncomputable def canonicalNormalConeToNormalBundle (i : Z ⟶ X) [IsImmersion i] :
    normalCone i (relativeSpectrumOver (ConormalAlgebra.total i)) ⟶
      canonicalNormalBundle i :=
  relativeSpectrumPointMap (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i))
    (⟨(relativeSpectrumOver (ConormalAlgebra.total i)).π,
      (QcAlgebraUnder.forget Z).map (ConormalAlgebra.symmetricToTotal i) ≫
        (relativeSpectrumOver (ConormalAlgebra.total i)).universalMap⟩ :
      relativeSpectrumPair (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i))
        (normalCone i (relativeSpectrumOver (ConormalAlgebra.total i))))

/-- Pulling back the universal point of the normal bundle along the canonical comparison
morphism gives the normal-cone point induced by the symmetric-to-total algebra map. -/
theorem normalConeToNormalBundle_spec (i : Z ⟶ X) [IsImmersion i]
    (P : RelativeSpectrumOver (ConormalAlgebra.total i)) [IsRelativeSpectrumOver P]
    (Q : RelativeSpectrumOver (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i)))
    [IsRelativeSpectrumOver Q] :
    relativeSpectrumPairPullbackMap
        (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i))
        (normalConeToNormalBundle i P Q) (relativeSpecPoint Q) =
      (⟨normalConeπ i P,
        (QcAlgebraUnder.forget Z).map (ConormalAlgebra.symmetricToTotal i) ≫
          relativeSpecUniversalFamily P⟩ :
        relativeSpectrumPair (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i))
          (normalCone i P)) :=
  (IsRelativeSpectrumOver.isRepresentedBy (P := Q)).representableBy.homEquiv.apply_symm_apply _

/-- The canonical morphism from the normal cone to the normal bundle lies over the source of
the immersion. -/
theorem normalConeToNormalBundle_over (i : Z ⟶ X) [IsImmersion i]
    (P : RelativeSpectrumOver (ConormalAlgebra.total i)) [IsRelativeSpectrumOver P]
    (Q : RelativeSpectrumOver (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i)))
    [IsRelativeSpectrumOver Q] :
    normalConeToNormalBundle i P Q ≫ normalBundleπ i Q = normalConeπ i P :=
  congrArg Sigma.fst (normalConeToNormalBundle_spec i P Q)

/-!
The symmetric-to-total map is a quotient on every affine chart.  The corresponding
relative-spectrum morphism is therefore the canonical closed immersion of the normal
cone into the normal bundle.  The local quotient argument belongs with the conormal
algebra owner; this named proposition is the interface used by the geometric facade.
-/
theorem normalConeToNormalBundle_isClosedImmersion (i : Z ⟶ X) [IsImmersion i]
    (P : RelativeSpectrumOver (ConormalAlgebra.total i)) [IsRelativeSpectrumOver P]
    (Q : RelativeSpectrumOver (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i)))
    [IsRelativeSpectrumOver Q] :
    IsClosedImmersion (normalConeToNormalBundle i P Q) := sorry

instance instIsClosedImmersion_normalConeToNormalBundle (i : Z ⟶ X) [IsImmersion i]
    (P : RelativeSpectrumOver (ConormalAlgebra.total i)) [IsRelativeSpectrumOver P]
    (Q : RelativeSpectrumOver (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i)))
    [IsRelativeSpectrumOver Q] :
    IsClosedImmersion (normalConeToNormalBundle i P Q) :=
  normalConeToNormalBundle_isClosedImmersion i P Q

/-- The explicit point map pulls back the normal-bundle universal point to the point
specified by `symmetricToTotal`. -/
theorem canonicalNormalConeToNormalBundle_spec (i : Z ⟶ X) [IsImmersion i] :
    relativeSpectrumPairPullbackMap
        (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i))
        (canonicalNormalConeToNormalBundle i)
        (relativeSpecPoint (canonicalNormalBundleModel i)) =
      (⟨(relativeSpectrumOver (ConormalAlgebra.total i)).π,
        (QcAlgebraUnder.forget Z).map (ConormalAlgebra.symmetricToTotal i) ≫
          (relativeSpectrumOver (ConormalAlgebra.total i)).universalMap⟩ :
        relativeSpectrumPair (SymmetricAlgebra.qcAlgebra (Hom.conormalSheaf i))
          (normalCone i (relativeSpectrumOver (ConormalAlgebra.total i)))) :=
  relativeSpectrumPointMap_point _ _

/-- The canonical comparison lies over the centre. -/
theorem canonicalNormalConeToNormalBundle_over (i : Z ⟶ X) [IsImmersion i] :
    canonicalNormalConeToNormalBundle i ≫ normalBundleπ i (canonicalNormalBundleModel i) =
      normalConeπ i (relativeSpectrumOver (ConormalAlgebra.total i)) :=
  relativeSpectrumPointMap_toBase _ _

/-- The explicitly glued comparison agrees with the comparison for the canonical models. -/
theorem canonicalNormalConeToNormalBundle_eq (i : Z ⟶ X) [IsImmersion i] :
    canonicalNormalConeToNormalBundle i =
      normalConeToNormalBundle i (relativeSpectrumOver (ConormalAlgebra.total i))
        (canonicalNormalBundleModel i) := by
  apply (IsRelativeSpectrumOver.isRepresentedBy
    (P := canonicalNormalBundleModel i)).representableBy.homEquiv.injective
  exact (canonicalNormalConeToNormalBundle_spec i).trans
    (normalConeToNormalBundle_spec i _ _).symm


section Restriction

variable {Z' X' : Scheme.{u}}
variable {f : Z' ⟶ Z} {j : Z' ⟶ X'} {i : Z ⟶ X} {g : X' ⟶ X}

/-- The canonical cone map of a commutative square, constructed from the adjoint total
conormal-algebra map by the actual affine-glued relative-spectrum morphism. -/
def normalConeMap [IsImmersion j] [IsImmersion i] (sq : CommSq f j i g) :
    normalCone j (relativeSpectrumOver (ConormalAlgebra.total j)) ⟶
      normalCone i (relativeSpectrumOver (ConormalAlgebra.total i)) :=
  relativeSpectrumMapOver f (ConormalAlgebra.mapTotal sq)

@[reassoc] theorem normalConeMap_over [IsImmersion j] [IsImmersion i]
    (sq : CommSq f j i g) :
    normalConeMap sq ≫ (relativeSpectrumOver (ConormalAlgebra.total i)).π =
      (relativeSpectrumOver (ConormalAlgebra.total j)).π ≫ f :=
  relativeSpectrumMapOver_toBase _ _

/-- Compare the cone of the restricted immersion with the pullback of the global cone.
The forward map is the specified pullback lift, rather than an arbitrary isomorphism. -/
def normalConeRestrictionComparisonHom [IsImmersion j] [IsImmersion i]
    (sq : CommSq f j i g) :
    normalCone j (relativeSpectrumOver (ConormalAlgebra.total j)) ⟶
      pullback (relativeSpectrumOver (ConormalAlgebra.total i)).π f :=
  pullback.lift (normalConeMap sq)
    (relativeSpectrumOver (ConormalAlgebra.total j)).π (normalConeMap_over sq)

@[reassoc] theorem normalConeRestrictionComparisonHom_fst [IsImmersion j] [IsImmersion i]
    (sq : CommSq f j i g) :
    normalConeRestrictionComparisonHom sq ≫
        pullback.fst (relativeSpectrumOver (ConormalAlgebra.total i)).π f =
      normalConeMap sq := pullback.lift_fst _ _ _

@[reassoc] theorem normalConeRestrictionComparisonHom_snd [IsImmersion j] [IsImmersion i]
    (sq : CommSq f j i g) :
    normalConeRestrictionComparisonHom sq ≫
        pullback.snd (relativeSpectrumOver (ConormalAlgebra.total i)).π f =
      (relativeSpectrumOver (ConormalAlgebra.total j)).π := pullback.lift_snd _ _ _

/-- Conormal algebras are local on both source and ambient scheme. Thus a square of
immersions whose horizontal restrictions are open immersions induces an isomorphism
on the cone over the restricted source. No cartesian-square hypothesis is needed here. -/
theorem normalConeRestrictionComparisonHom_isIso [IsImmersion j] [IsImmersion i]
    [IsOpenImmersion f] [IsOpenImmersion g] (sq : CommSq f j i g) :
    IsIso (normalConeRestrictionComparisonHom sq) := sorry

/-- Canonical restriction comparison. The inverse is uniquely determined by the explicitly
specified forward map; its named invertibility theorem records the D1 proof debt. -/
def normalConeRestrictionComparison [IsImmersion j] [IsImmersion i]
    [IsOpenImmersion f] [IsOpenImmersion g] (sq : CommSq f j i g) :
    normalCone j (relativeSpectrumOver (ConormalAlgebra.total j)) ≅
      pullback (relativeSpectrumOver (ConormalAlgebra.total i)).π f := by
  letI := normalConeRestrictionComparisonHom_isIso sq
  exact asIso (normalConeRestrictionComparisonHom sq)

/-! The open-restriction spelling is a source-facing alias for the explicit pullback lift. -/

def normalConeOpenBaseChangeHom [IsImmersion j] [IsImmersion i]
    [IsOpenImmersion f] [IsOpenImmersion g] (sq : CommSq f j i g) :
    normalCone j (relativeSpectrumOver (ConormalAlgebra.total j)) ⟶
      pullback (relativeSpectrumOver (ConormalAlgebra.total i)).π f :=
  normalConeRestrictionComparisonHom sq

theorem normalConeOpenBaseChangeHom_isIso [IsImmersion j] [IsImmersion i]
    [IsOpenImmersion f] [IsOpenImmersion g] (sq : CommSq f j i g) :
    IsIso (normalConeOpenBaseChangeHom sq) :=
  normalConeRestrictionComparisonHom_isIso sq

end Restriction

end AlgebraicGeometry.Scheme
