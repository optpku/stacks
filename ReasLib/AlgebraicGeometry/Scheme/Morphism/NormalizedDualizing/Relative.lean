module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeOver
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Uniqueness
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex

/-! Relative normalization of dualizing complexes along finite-type morphisms. -/

/-- Actual normalization data for a fixed object. Unlike `RelativeTo`, this retains the
cover, local functors, and local normalization isomorphisms. The only additional condition
identifies the underlying object; no comparison morphism is an input. -/
abbrev RelativeData {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
    (ωX : RingedSpace.ModuleDerived X.toRingedSpace) :=
  Σ cover : FiniteSeparatedOpenCover f,
    Σ duality : ExceptionalInverseImageSetup f cover,
      { K : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality //
        K.complex = ωX }

namespace RelativeData

variable {S X : Scheme.{u}} [IsNoetherian S] {f : X ⟶ S} [FiniteType f]
  [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
  {HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
  [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
  {HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)}
  {ωS : RingedSpace.ModuleDerived S.toRingedSpace} {hωS : ωS.IsDualizingComplex HS}
  {ωX : RingedSpace.ModuleDerived X.toRingedSpace}

/-- The finite separated cover in supplied normalization data. -/
abbrev cover (N : RelativeData f HS HX ωS hωS ωX) := N.1

/-- The local functors and overlap transitions in supplied normalization data. -/
abbrev duality (N : RelativeData f HS HX ωS hωS ωX) := N.2.1

/-- The existing canonical owner of the local normalization isomorphisms. -/
abbrev onCover (N : RelativeData f HS HX ωS hωS ωX) := N.2.2.val

/-- The supplied package has the prescribed underlying object. -/
theorem complex_eq (N : RelativeData f HS HX ωS hωS ωX) : N.onCover.complex = ωX :=
  N.2.2.property

/-- The supplied local normalization, on the prescribed underlying complex. Both maps
come from the actual normalization package; transporting the object equality does not
select a comparison from the propositional predicate `RelativeTo`. -/
noncomputable def normalizationIso (N : RelativeData f HS HX ωS hωS ωX)
    (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).obj
        ωX ≅ (N.duality.exceptionalPullback i).obj ωS :=
  (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
    (N.cover.opens i)).mapIso (eqToIso N.complex_eq).symm ≪≫
      N.onCover.normalizationIso i

/-- Forward local normalization is transport to the supplied complex followed by its
specified normalization map. -/
@[simp]
theorem normalizationIso_hom (N : RelativeData f HS HX ωS hωS ωX)
    (i : N.cover.index) :
    (N.normalizationIso i).hom =
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
        (eqToHom N.complex_eq.symm) ≫ (N.onCover.normalizationIso i).hom := rfl

/-- Reverse local normalization uses the supplied inverse map and the forward object
transport, without invoking an invertibility theorem. -/
@[simp]
theorem normalizationIso_inv (N : RelativeData f HS HX ωS hωS ωX)
    (i : N.cover.index) :
    (N.normalizationIso i).inv =
      (N.onCover.normalizationIso i).inv ≫
        (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
          (eqToHom N.complex_eq) := rfl

/-- The explicit local forward and reverse maps cancel. -/
theorem normalization_hom_inv_id (N : RelativeData f HS HX ωS hωS ωX)
    (i : N.cover.index) :
    ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
        (eqToHom N.complex_eq.symm) ≫ (N.onCover.normalizationIso i).hom) ≫
      ((N.onCover.normalizationIso i).inv ≫
        (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
          (eqToHom N.complex_eq)) = 𝟙 _ :=
  (N.normalizationIso i).hom_inv_id

/-- The explicit local reverse and forward maps cancel. -/
theorem normalization_inv_hom_id (N : RelativeData f HS HX ωS hωS ωX)
    (i : N.cover.index) :
    ((N.onCover.normalizationIso i).inv ≫
        (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
          (eqToHom N.complex_eq)) ≫
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
        (eqToHom N.complex_eq.symm) ≫ (N.onCover.normalizationIso i).hom) = 𝟙 _ :=
  (N.normalizationIso i).inv_hom_id

/-- Retain a given normalization package as actual data, without any choice from existence. -/
def ofOnCover {cover : FiniteSeparatedOpenCover f}
    {duality : ExceptionalInverseImageSetup f cover}
    (K : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality) :
    RelativeData f HS HX ωS hωS K.complex := ⟨cover, duality, K, rfl⟩

/-- Packaging an on-cover normalization preserves each specified local isomorphism. -/
@[simp]
theorem ofOnCover_normalizationIso {cover : FiniteSeparatedOpenCover f}
    {duality : ExceptionalInverseImageSetup f cover}
    (K : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality)
    (i : cover.index) :
    ((ofOnCover K).normalizationIso i) = K.normalizationIso i := by
  apply Iso.ext
  simp [normalizationIso, ofOnCover, complex_eq]


section Separated

variable [IsSeparated f]

/-- A separated finite-type morphism, in the existing separated slice over its target. -/
@[reducible] def separatedObject : FiniteTypeSeparatedOver S :=
  ⟨Over.mk f, by change IsSeparated f; infer_instance,
    by change FiniteType f; infer_instance⟩

variable (N : RelativeData f HS HX ωS hωS ωX) (E : UpperShriekAssignment S)

/-- The old upper shriek of the actual bounded-below base lift in the normalization data. -/
abbrev upperShriekObject : RingedSpace.ModuleDerived X.toRingedSpace :=
  ((E.map (FiniteTypeSeparatedOver.toBase (separatedObject (f := f)))).obj
    N.onCover.basePlus).obj.obj

/-- The old upper-shriek object has specified local normalizations. Source restriction
uses the same proper ambient; the second comparison uses a common dense refinement
of the two compactifications. The last arrow is the supplied geometric identification. -/
noncomputable def upperShriekNormalizationIso (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).obj
        (N.upperShriekObject E) ≅ (N.duality.exceptionalPullback i).obj ωS := by
  let V := separatedObject (f := f)
  let U := FiniteSeparatedOpenCover.openObject f (N.cover.opens i) (N.cover.isSeparated i)
  let g := FiniteTypeSeparatedOver.toBase U
  let p := FiniteTypeSeparatedOver.toBase V
  let j : U ⟶ V := ObjectProperty.homMk (Over.homMk (N.cover.opens i).ι (by rfl))
  letI : IsOpenImmersion j.hom.left := by
    change IsOpenImmersion (N.cover.opens i).ι
    infer_instance
  have hj : j ≫ p = g := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    rfl
  let e := eqToIso (congrArg E.map hj.symm) ≪≫
    FiniteSeparatedOpenCover.upperShriekSourceRestrictionIso E j p
  let F := N.onCover.upperShriek
  let c : E.map g ≅ F.map g :=
    eqToIso (E.map_spec g) ≪≫
      FiniteSeparatedOpenCover.upperShriekComparisonIso g (F.comparisonSystem g)
        (E.compactification g) (F.compactification g)
        ((E.comparisonSystem g).model (E.compactification g))
        ((F.comparisonSystem g).model (F.compactification g)) ≪≫
      eqToIso (F.map_spec g).symm
  let ambient := DerivedCategory.Plus.CohomologyIn.ambient
    (RingedSpace.quasiCoherentModuleProperty (N.cover.opens i : Scheme.{u}).toRingedSpace)
  exact ((ambient.mapIso (e.app N.onCover.basePlus)) ≪≫
      (FiniteSeparatedOpenCover.openPullbackAmbientIso (N.cover.opens i)).app
        ((E.map p).obj N.onCover.basePlus)).symm ≪≫
    ambient.mapIso (c.app N.onCover.basePlus) ≪≫
      (N.onCover.localUpperShriekIso i).symm

/-- Canonical compactification comparisons identify the overlap of the displayed local
normalizations with the prescribed transition. This is a property of fixed maps. -/
theorem upperShriekNormalization_overlap
    (hE : ∀ {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V),
      (E.comparisonSystem g).IsCanonical) (i j : N.cover.index) :
    (NormalizedDualizingComplexOnCover.restrictNormalizationIso
        (N.upperShriekObject E) inf_le_left (N.upperShriekNormalizationIso E i)).symm ≪≫
      NormalizedDualizingComplexOnCover.restrictNormalizationIso
        (N.upperShriekObject E) inf_le_right (N.upperShriekNormalizationIso E j) =
      (N.duality.overlapTransition i j).app ωS := sorry

/-- Produce actual normalization data for old upper shriek, retaining the existing cover
and local functors. No global comparison is an input and no object is selected. -/
noncomputable def upperShriekOnCover
    (hE : ∀ {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V),
      (E.comparisonSystem g).IsCanonical) :
    NormalizedDualizingComplexOnCover f HS HX ωS hωS N.cover N.duality :=
  { N.onCover with
    complex := N.upperShriekObject E
    normalizationIso := N.upperShriekNormalizationIso E
    overlapCompatibility := N.upperShriekNormalization_overlap E hE }

/-- The producer has exactly the requested underlying upper-shriek object. -/
noncomputable def upperShriekData
    (hE : ∀ {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V),
      (E.comparisonSystem g).IsCanonical) :
    RelativeData f HS HX ωS hωS (N.upperShriekObject E) :=
  ofOnCover (N.upperShriekOnCover E hE)

/-- For a general separated finite-type morphism, descend the specified normalization
comparison from old upper shriek to the given normalized complex. -/
noncomputable def upperShriekComparison
    (hE : ∀ {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V),
      (E.comparisonSystem g).IsCanonical) : N.upperShriekObject E ⟶ ωX :=
  NormalizedDualizingComplexOnCover.comparisonHom (N.upperShriekOnCover E hE)
    N.onCover ≫ eqToHom N.complex_eq

/-- The inverse is also descended from the reverse local normalization maps. -/
noncomputable def upperShriekComparisonIso
    (hE : ∀ {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V),
      (E.comparisonSystem g).IsCanonical) : N.upperShriekObject E ≅ ωX :=
  NormalizedDualizingComplexOnCover.comparisonIso (N.upperShriekOnCover E hE)
    N.onCover ≪≫ eqToIso N.complex_eq

/-- The comparison is the forward morphism of the explicit comparison isomorphism. -/
@[simp] theorem upperShriekComparisonIso_hom
    (hE : ∀ {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V),
      (E.comparisonSystem g).IsCanonical) :
    (N.upperShriekComparisonIso E hE).hom = N.upperShriekComparison E hE := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction computes to forward upper-shriek normalization followed by reverse target
normalization, including the prescribed underlying-object transport. -/
theorem upperShriekComparison_restrict
    (hE : ∀ {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V),
      (E.comparisonSystem g).IsCanonical) (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
        (N.upperShriekComparison E hE) =
      (N.upperShriekNormalizationIso E i).hom ≫ (N.onCover.normalizationIso i).inv ≫
        (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
          (eqToHom N.complex_eq) := by
  rw [upperShriekComparison, Functor.map_comp]
  simpa only [upperShriekOnCover, Category.assoc] using congrArg
    (fun q ↦ q ≫ (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
      (N.cover.opens i)).map (eqToHom N.complex_eq))
    (NormalizedDualizingComplexOnCover.comparisonHom_restrict
      (N.upperShriekOnCover E hE) N.onCover i)

set_option backward.isDefEq.respectTransparency false in
/-- Every local normalization square for the general separated comparison commutes. -/
theorem upperShriekComparison_normalization
    (hE : ∀ {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V),
      (E.comparisonSystem g).IsCanonical) (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
        (N.upperShriekComparison E hE) ≫ (N.normalizationIso i).hom =
      (N.upperShriekNormalizationIso E i).hom := by
  rw [upperShriekComparison_restrict]
  simp [normalizationIso, Category.assoc]


/-- Compare a specified compactification model with the normalization's geometric owner.
The common dense refinement fixes both maps. -/
noncomputable def compactificationModelIso
    (P : Compactification.Of S (Over.mk f))
    (A : DerivedQCoh.PlusRightAdjoint (Compactification.Of.ambientMorphism P)) :
    Compactification.Of.upperShriek
        (FiniteTypeSeparatedOver.toBase (separatedObject (f := f))) P A.plus ≅
      N.onCover.upperShriek.map
        (FiniteTypeSeparatedOver.toBase (separatedObject (f := f))) :=
  let g := FiniteTypeSeparatedOver.toBase (separatedObject (f := f))
  let F := N.onCover.upperShriek
  FiniteSeparatedOpenCover.upperShriekComparisonIso g (F.comparisonSystem g)
    P (F.compactification g) A ((F.comparisonSystem g).model (F.compactification g)) ≪≫
      eqToIso (F.map_spec g).symm

/-- Actual normalization of any specified compactification model. This also supports
upper-shriek assignments in a slice over a different ambient base: only the underlying
compactification and its right-adjoint model enter the construction. -/
noncomputable def compactificationData
    (P : Compactification.Of S (Over.mk f))
    (A : DerivedQCoh.PlusRightAdjoint (Compactification.Of.ambientMorphism P)) :
    RelativeData f HS HX ωS hωS
      (((Compactification.Of.upperShriek
        (FiniteTypeSeparatedOver.toBase (separatedObject (f := f))) P A.plus).obj
          N.onCover.basePlus).obj.obj) :=
  ofOnCover ((N.upperShriekOnCover N.onCover.upperShriek
    N.onCover.comparison_isCanonical).precompose _
      ((DerivedCategory.Plus.CohomologyIn.ambient
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).mapIso
          ((N.compactificationModelIso P A).app N.onCover.basePlus)))

end Separated

end RelativeData

/-- A fixed complex `ωX` is normalized relative to `ωS` along `f` when it is the complex of a
chosen finite-cover normalization package anchored to one geometric upper-shriek
assignment and its canonical refinement comparisons, and the tensor underlying `HX`
is identified with the canonical K-flat derived tensor. This identification is a property,
not a choice of tensor data from an existence proof. -/
def RelativeTo {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
    [MX : MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
    (ωX : RingedSpace.ModuleDerived X.toRingedSpace) : Prop :=
  ∃ cover : FiniteSeparatedOpenCover f,
    ∃ duality : ExceptionalInverseImageSetup f cover,
      ∃ K : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality,
        K.complex = ωX ∧
          ∃ (h₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace)
            (h₁ : @RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace h₀)
            (h₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace),
            MX = @RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace h₀ h₁ h₂

/-- The fixed-complex predicate is equivalent to finite-cover normalization data with the
prescribed complex and an identification of the canonical derived tensor. -/
theorem relativeTo_iff_exists_onCover {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
    [MX : MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
    (ωX : RingedSpace.ModuleDerived X.toRingedSpace) :
    RelativeTo f HS HX ωS hωS ωX ↔
      ∃ cover : FiniteSeparatedOpenCover f,
        ∃ duality : ExceptionalInverseImageSetup f cover,
          ∃ K : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality,
            K.complex = ωX ∧
              ∃ (h₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace)
                (h₁ : @RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace h₀)
                (h₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace),
                MX = @RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace h₀ h₁ h₂ :=
  Iff.rfl

namespace RelativeData

/-- Actual normalization data and an identification of the tensor prove relative
normalization. This direction forgets data and never chooses a package from an existential
proof. -/
theorem relativeTo {S X : Scheme.{u}} [IsNoetherian S]
    {f : X ⟶ S} [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    {HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
    [MX : MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    {HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)}
    {ωS : RingedSpace.ModuleDerived S.toRingedSpace} {hωS : ωS.IsDualizingComplex HS}
    {ωX : RingedSpace.ModuleDerived X.toRingedSpace}
    (N : RelativeData f HS HX ωS hωS ωX)
    (hCanonicalTensor :
      ∃ (h₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace)
        (h₁ : @RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace h₀)
        (h₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace),
        MX = @RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace h₀ h₁ h₂) :
    RelativeTo f HS HX ωS hωS ωX :=
  ⟨N.cover, N.duality, N.onCover, N.complex_eq, hCanonicalTensor⟩

end RelativeData

namespace RelativeTo

open RingedSpace.ModuleDerived

/-- Chosen finite-cover normalization data gives relative normalization when the tensor
is identified with the canonical derived tensor. -/
theorem ofOnCover {S X : Scheme.{u}} [IsNoetherian S]
    {f : X ⟶ S} [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    {HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
    [MX : MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    {HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)}
    {ωS : RingedSpace.ModuleDerived S.toRingedSpace} {hωS : ωS.IsDualizingComplex HS}
    {cover : FiniteSeparatedOpenCover f} {duality : ExceptionalInverseImageSetup f cover}
    (K : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality)
    (hCanonicalTensor :
      ∃ (h₀ : KFlat.HomotopyTensorDescends X.toRingedSpace)
        (h₁ : @KFlat.TensorDescends X.toRingedSpace h₀)
        (h₂ : KFlat.IsLocalization X.toRingedSpace),
        MX = @monoidalCategory X.toRingedSpace h₀ h₁ h₂) :
    RelativeTo f HS HX ωS hωS K.complex := ⟨cover, duality, K, rfl, hCanonicalTensor⟩

/-- Relative normalization uses the canonical K-flat derived tensor. This extracts only a
property; it does not select tensor or localization data from the existential proof. -/
theorem canonicalTensor {S X : Scheme.{u}} [IsNoetherian S]
    {f : X ⟶ S} [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    {HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
    [MX : MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    {HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)}
    {ωS : RingedSpace.ModuleDerived S.toRingedSpace} {hωS : ωS.IsDualizingComplex HS}
    {ωX : RingedSpace.ModuleDerived X.toRingedSpace}
    (hωX : RelativeTo f HS HX ωS hωS ωX) :
    ∃ (h₀ : KFlat.HomotopyTensorDescends X.toRingedSpace)
      (h₁ : @KFlat.TensorDescends X.toRingedSpace h₀)
      (h₂ : KFlat.IsLocalization X.toRingedSpace),
      MX = @monoidalCategory X.toRingedSpace h₀ h₁ h₂ := by
  obtain ⟨cover, duality, K, hK, hCanonicalTensor⟩ := hωX
  exact hCanonicalTensor

/-- A complex normalized relative to a dualizing complex is itself dualizing. -/
theorem isDualizing {S X : Scheme.{u}} [IsNoetherian S]
    {f : X ⟶ S} [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    {HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    {HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)}
    {ωS : RingedSpace.ModuleDerived S.toRingedSpace} {hωS : ωS.IsDualizingComplex HS}
    {ωX : RingedSpace.ModuleDerived X.toRingedSpace}
    (hωX : RelativeTo f HS HX ωS hωS ωX) :
    ωX.IsDualizingComplex HX := sorry

/-- Normalization is transitive along a morphism in the finite-type slice over a Noetherian base. -/
theorem trans {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeOver S} (f : X ⟶ Y) :
    let X' : Scheme := X.obj.left
    let Y' : Scheme := Y.obj.left
    let f' : X' ⟶ Y' := f.hom.left
    ∀ [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
      (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
      [MonoidalCategory (RingedSpace.ModuleDerived X'.toRingedSpace)]
      (HX : MonoidalClosed (RingedSpace.ModuleDerived X'.toRingedSpace))
      [MonoidalCategory (RingedSpace.ModuleDerived Y'.toRingedSpace)]
      (HY : MonoidalClosed (RingedSpace.ModuleDerived Y'.toRingedSpace))
      (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
      (ωX : RingedSpace.ModuleDerived X'.toRingedSpace)
      (ωY : RingedSpace.ModuleDerived Y'.toRingedSpace)
      (hX : @RelativeTo _ _ _ X.obj.hom
        (FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX)
      (hY : @RelativeTo _ _ _ Y.obj.hom
        (FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY),
      @RelativeTo _ _ _ f' (FiniteTypeOver.instFiniteTypeHom f) _ HY _ HX ωY
        (@RelativeTo.isDualizing _ _ _ Y.obj.hom (FiniteTypeOver.instFiniteType Y)
          _ HS _ HY ωS hωS ωY hY : ωY.IsDualizingComplex HY) ωX := sorry

/-- Relative normalization transfers normalized dualizing stalks between closed points of a
finite-type morphism over a Noetherian scheme. -/
theorem stalk_isNormalizedDualizingComplex_of_closedPoint
    {S : Scheme.{u}} [IsNoetherian S] (X : Scheme.FiniteTypeOver S)
    (x : X.obj.left) (s : S) (hx : x ∈ closedPoints X.obj.left)
    (hs : s ∈ closedPoints S) (hxs : X.obj.hom x = s)
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
    [MonoidalCategory (RingedSpace.ModuleDerived X.obj.left.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.obj.left.toRingedSpace))
    [MonoidalCategory (DerivedCategory (ModuleCat (S.presheaf.stalk s)))]
    (Hs : MonoidalClosed (DerivedCategory (ModuleCat (S.presheaf.stalk s))))
    [MonoidalCategory (DerivedCategory (ModuleCat (X.obj.left.presheaf.stalk x)))]
    (Hx : MonoidalClosed (DerivedCategory (ModuleCat (X.obj.left.presheaf.stalk x))))
    (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
    (ωX : RingedSpace.ModuleDerived X.obj.left.toRingedSpace)
    (hωX : @RelativeTo _ _ _ X.obj.hom (FiniteTypeOver.instFiniteType X)
      _ HS _ HX ωS hωS ωX)
    (hωS_s : (Stalk.obj ωS s).IsNormalizedDualizingComplex Hs) :
    (Stalk.obj ωX x).IsNormalizedDualizingComplex Hx := sorry

end RelativeTo

end AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex
