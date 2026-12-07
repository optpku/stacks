module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.ChosenPresentation
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Quotient.Fppf

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

/-- The relative Picard functor is the concrete fppf `plus-plus` sheafification
of `T ↦ Pic(T ×ₛ X)`. Use the same model and unit as the group-valued
sheafification and the degree subfunctors. The abstract chosen left adjoint
`presheafToSheaf` is only canonically isomorphic to this model. -/
noncomputable def functor {S : Scheme.{u}} (X : Over S) :
    Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  (plusPlusSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).obj (presheaf X)

/-- The underlying presheaf of the relative Picard functor is the fppf sheafification of
`presheaf X`. -/
theorem functor_val {S : Scheme.{u}} (X : Over S) :
    (functor X).obj = (Scheme.fppfTopology.over S).sheafify (presheaf X) := rfl

/-- Canonical identification with the fppf sheafification of quotient classes. -/
def functorQuotientFppfIso {S : Scheme.{u}} (X : Over S) :
    (functor X).obj ≅ (quotientFppfFunctor X).obj :=
  quotientFppfComparisonIso X

/-- The natural map from quotient classes to the existing Picard sheaf. -/
def quotientToFunctor {S : Scheme.{u}} (X : Over S) :
    quotientPresheaf X ⋙ forget AddCommGrpCat ⟶ (functor X).obj :=
  quotientToRawFppf X

/-- The quotient comparison factors precisely the existing sheafification unit. -/
theorem toQuotientPresheaf_quotientToFunctor {S : Scheme.{u}} (X : Over S) :
    toQuotientPresheaf X ≫ quotientToFunctor X =
      (Scheme.fppfTopology.over S).toSheafify (presheaf X) :=
  toQuotientPresheaf_quotientToRawFppf X

/-- The quotient comparison commutes with pullback on every test scheme. -/
theorem quotientToFunctor_naturality {S : Scheme.{u}} (X : Over S)
    {T U : (Over S)ᵒᵖ} (g : T ⟶ U) :
    (quotientPresheaf X ⋙ forget AddCommGrpCat).map g ≫
        (quotientToFunctor X).app U =
      (quotientToFunctor X).app T ≫ (functor X).obj.map g :=
  (quotientToFunctor X).naturality g

/-- A raw representative maps to its original image under the sheafification unit. -/
theorem quotientToFunctor_app_mk {S : Scheme.{u}} (X : Over S)
    (T : (Over S)ᵒᵖ) (L : (T.unop ⊗ X).left.PicardGroup) :
    (quotientToFunctor X).app T (QuotientAddGroup.mk L) =
      ((Scheme.fppfTopology.over S).toSheafify (presheaf X)).app T L := by
  exact congrArg (fun η ↦ η.app T L) (toQuotientPresheaf_quotientToFunctor X)

/-- A chosen `S`-scheme representing the relative Picard functor. -/
noncomputable def scheme {S : Scheme.{u}} (X : Over S)
    [(functor X).obj.IsRepresentable] : Over S :=
  (functor X).obj.reprX

/-- The chosen relative Picard scheme represents the relative Picard functor. -/
noncomputable def schemeRepresentation {S : Scheme.{u}} (X : Over S)
    [(functor X).obj.IsRepresentable] :
    (functor X).obj.RepresentableBy (scheme X) :=
  (functor X).obj.representableBy

namespace Chosen

variable (𝒞 : ChosenBigFppfSite.{u, u + 1}) {S : 𝒞.carrier}

/-- The actual inclusion of the chosen slice into all schemes over its base. -/
abbrev toOver : Over S ⥤ Over (𝒞.toScheme.obj S) :=
  Over.post 𝒞.toScheme

/-- Restriction of the shared Picard presheaf; both classes and pullback maps
are inherited from the full-site model. -/
def presheaf (X : Over S) : (Over S)ᵒᵖ ⥤ Type (u + 1) :=
  (toOver 𝒞).op ⋙ RelativePicard.presheaf ((toOver 𝒞).obj X)

/-- Evaluation uses the ambient scheme pullback, with no choice of a Picard model. -/
theorem presheaf_obj (X T : Over S) :
    (presheaf 𝒞 X).obj (op T) =
      (((toOver 𝒞).obj T) ⊗ ((toOver 𝒞).obj X)).left.PicardGroup := rfl

/-- Pullback in the chosen presheaf is precisely ambient Picard pullback. -/
theorem presheaf_map (X : Over S) {T U : Over S} (g : U ⟶ T) :
    (presheaf 𝒞 X).map g.op =
      TypeCat.ofHom (Scheme.Hom.picardPullback (((toOver 𝒞).map g ▷
        (toOver 𝒞).obj X).left)) := rfl

/-- Tag 0B9L on the chosen fppf slice, using the concrete plus-plus model. -/
def functor (X : Over S) :
    Sheaf (ChosenBigFppfSite.bigTopology 𝒞 S) (Type (u + 1)) :=
  (plusPlusSheaf _ _).obj (presheaf 𝒞 X)

/-- The canonical map used in Tags 0B9M and 0B9N. -/
def toSheafify (X : Over S) : presheaf 𝒞 X ⟶ (functor 𝒞 X).obj :=
  (ChosenBigFppfSite.bigTopology 𝒞 S).toSheafify (presheaf 𝒞 X)

/-- The distinguished trivial class in the chosen Picard sheaf. -/
def basepoint (X T : Over S) : (functor 𝒞 X).obj.obj (op T) :=
  (toSheafify 𝒞 X).app (op T)
    (0 : (((toOver 𝒞).obj T) ⊗ ((toOver 𝒞).obj X)).left.PicardGroup)

/-- Cover preservation follows from the actual chosen covering families. -/
theorem toScheme_coverPreserving :
    CoverPreserving 𝒞.toGrothendieck Scheme.fppfTopology 𝒞.toScheme := by
  constructor
  intro U R hR
  obtain ⟨A, hA, hAR⟩ := hR
  obtain ⟨𝒰, h𝒰⟩ := 𝒞.spec.covering_exists_cover hA
  have hcover : Sieve.generate (Presieve.ofArrows 𝒰.X 𝒰.f) ∈
      Scheme.fppfTopology (𝒞.toScheme.obj U) :=
    Precoverage.generate_mem_toGrothendieck 𝒰.mem₀
  rw [← h𝒰] at hcover
  apply Scheme.fppfTopology.superset_covering _ hcover
  apply (Sieve.generate_le_iff _ _).mpr
  exact le_trans (Presieve.map_monotone hAR)
    (Presieve.map_le_functorPushforward _ _)

/-- Restriction is continuous because chosen covers cover in schemes and the
scheme functor preserves pullbacks. -/
theorem toOver_isContinuous :
    (toOver 𝒞 (S := S)).IsContinuous (ChosenBigFppfSite.bigTopology 𝒞 S)
      (Scheme.fppfTopology.over (𝒞.toScheme.obj S)) := by
  letI : HasPullbacks 𝒞.carrier := 𝒞.hasPullbacks
  letI : PreservesLimitsOfShape WalkingCospan 𝒞.toScheme :=
    𝒞.spec.toScheme_preservesPullbacks
  letI : PreservesLimitsOfShape WalkingCospan (toOver 𝒞 (S := S)) := {
    preservesLimit := fun {K} ↦ by
      haveI : PreservesLimit K (toOver 𝒞 ⋙ Over.forget (𝒞.toScheme.obj S)) := by
        change PreservesLimit K (Over.post 𝒞.toScheme ⋙ Over.forget _)
        rw [Over.post_forget_eq_forget_comp]
        infer_instance
      exact preservesLimit_of_reflects_of_preserves _ (Over.forget _) }
  letI : Functor.PreservesOneHypercovers.{u + 1} (toOver 𝒞 (S := S))
      (ChosenBigFppfSite.bigTopology 𝒞 S)
      (Scheme.fppfTopology.over (𝒞.toScheme.obj S)) :=
    Functor.PreservesOneHypercovers.of_coverPreserving
      ((toScheme_coverPreserving 𝒞).overPost S)
  infer_instance

/-- Ambient covers have chosen covering refinements. This cover-lifting law,
rather than a claim that every scheme belongs to the chosen site, supplies
cocontinuity. -/
theorem toScheme_isCocontinuous :
    𝒞.toScheme.IsCocontinuous 𝒞.toGrothendieck Scheme.fppfTopology := by
  constructor
  intro U R hR
  letI : ((@Flat ⊓ @LocallyOfFinitePresentation) :
      MorphismProperty Scheme.{u}).IsMultiplicative := {
    id_mem := fun _ ↦ ⟨inferInstance, inferInstance⟩
    comp_mem := fun f g hf hg ↦ by
      letI := hf.1
      letI := hf.2
      letI := hg.1
      letI := hg.2
      exact ⟨inferInstance, inferInstance⟩ }
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hR
  obtain ⟨𝒱, h𝒱, ⟨φ⟩⟩ := 𝒞.spec.covering_exists_refinement 𝒰
  refine ⟨𝒱.toPresieve, h𝒱, ?_⟩
  rintro Y g ⟨i⟩
  change R (𝒞.toScheme.map (𝒱.obj i).hom)
  have hw : (φ.φ i).left ≫ 𝒰.f (φ.f i) =
      𝒞.toScheme.map (𝒱.obj i).hom := (φ.φ i).w
  exact hw ▸ R.downward_closed (h𝒰 _ _ ⟨φ.f i⟩) (φ.φ i).left

/-- The same refinement law holds in the slice over the chosen base. -/
theorem toOver_isCocontinuous :
    (toOver 𝒞 (S := S)).IsCocontinuous (ChosenBigFppfSite.bigTopology 𝒞 S)
      (Scheme.fppfTopology.over (𝒞.toScheme.obj S)) := by
  letI := toScheme_isCocontinuous 𝒞
  change (Over.post (X := S) 𝒞.toScheme).IsCocontinuous
    (𝒞.toGrothendieck.over S) (Scheme.fppfTopology.over _)
  infer_instance

attribute [local instance] toOver_isContinuous toOver_isCocontinuous

/-- Comparison with the shared full-site model, using the proved cover
preservation and covering-refinement laws of the chosen presentation.
The isomorphism comes from the two proved sheafification adjunctions. -/
def restrictionIso (X : Over S) :
    (functor 𝒞 X).obj ≅
      (toOver 𝒞).op ⋙ (RelativePicard.functor ((toOver 𝒞).obj X)).obj := by
  let adj₁ := (toOver 𝒞 (S := S)).op.ranAdjunction (Type (u + 1))
  let adj₂ := plusPlusAdjunction (ChosenBigFppfSite.bigTopology 𝒞 S) (Type (u + 1))
  let adj₃ := plusPlusAdjunction (Scheme.fppfTopology.over (𝒞.toScheme.obj S))
    (Type (u + 1))
  let adj₄ := (toOver 𝒞 (S := S)).sheafAdjunctionCocontinuous (Type (u + 1))
    (ChosenBigFppfSite.bigTopology 𝒞 S)
    (Scheme.fppfTopology.over (𝒞.toScheme.obj S))
  exact (sheafToPresheaf _ _).mapIso
    (((adj₁.comp adj₂).leftAdjointUniq (adj₃.comp adj₄)).app
      (RelativePicard.presheaf ((toOver 𝒞).obj X)))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison sends every presheaf section to its full-site image. -/
theorem toSheafify_restrictionIso_hom (X : Over S) :
    toSheafify 𝒞 X ≫ (restrictionIso 𝒞 X).hom =
      Functor.whiskerLeft (toOver 𝒞).op
        ((Scheme.fppfTopology.over (𝒞.toScheme.obj S)).toSheafify
          (RelativePicard.presheaf ((toOver 𝒞).obj X))) := by
  let adj₁ := (toOver 𝒞 (S := S)).op.ranAdjunction (Type (u + 1))
  let adj₂ := plusPlusAdjunction (ChosenBigFppfSite.bigTopology 𝒞 S) (Type (u + 1))
  let adj₃ := plusPlusAdjunction (Scheme.fppfTopology.over (𝒞.toScheme.obj S))
    (Type (u + 1))
  let adj₄ := (toOver 𝒞 (S := S)).sheafAdjunctionCocontinuous (Type (u + 1))
    (ChosenBigFppfSite.bigTopology 𝒞 S)
    (Scheme.fppfTopology.over (𝒞.toScheme.obj S))
  let P := RelativePicard.presheaf ((toOver 𝒞).obj X)
  change adj₂.unit.app ((toOver 𝒞).op ⋙ P) ≫
    (sheafToPresheaf _ _).map (((adj₁.comp adj₂).leftAdjointUniq
      (adj₃.comp adj₄)).hom.app P) = Functor.whiskerLeft _ (adj₃.unit.app P)
  apply (adj₁.homEquiv _ _).injective
  have eq := (adj₁.comp adj₂).unit_leftAdjointUniq_hom_app (adj₃.comp adj₄) P
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app, Functor.comp_map,
    Category.assoc] at eq
  erw [adj₁.homEquiv_unit, Functor.map_comp, eq]
  erw [adj₁.homEquiv_unit]
  have hu := (toOver 𝒞).sheafAdjunctionCocontinuous_unit_app_hom (Type (u + 1))
    (ChosenBigFppfSite.bigTopology 𝒞 S)
    (Scheme.fppfTopology.over (𝒞.toScheme.obj S))
    ((plusPlusSheaf _ _).obj P)
  exact (congrArg (fun η ↦ adj₃.unit.app P ≫ η) hu).trans
    (adj₁.unit.naturality (adj₃.unit.app P))

/-- In particular the comparison preserves the trivial Picard class. -/
theorem restrictionIso_hom_basepoint (X T : Over S) :
    (restrictionIso 𝒞 X).hom.app (op T) (basepoint 𝒞 X T) =
      ((Scheme.fppfTopology.over (𝒞.toScheme.obj S)).toSheafify
        (RelativePicard.presheaf ((toOver 𝒞).obj X))).app
          (op ((toOver 𝒞).obj T))
            (0 : (((toOver 𝒞).obj T) ⊗ ((toOver 𝒞).obj X)).left.PicardGroup) := by
  exact congrArg (fun η ↦ η.app (op T)
    (0 : (((toOver 𝒞).obj T) ⊗ ((toOver 𝒞).obj X)).left.PicardGroup))
      (toSheafify_restrictionIso_hom 𝒞 X)

/-- The inverse comparison preserves all sections in the image of the unit. -/
theorem toSheafify_restrictionIso_inv (X : Over S) :
    Functor.whiskerLeft (toOver 𝒞).op
        ((Scheme.fppfTopology.over (𝒞.toScheme.obj S)).toSheafify
          (RelativePicard.presheaf ((toOver 𝒞).obj X))) ≫
      (restrictionIso 𝒞 X).inv = toSheafify 𝒞 X := by
  erw [← toSheafify_restrictionIso_hom 𝒞 X, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Pullback compatibility on every chosen morphism is the naturality of
this same comparison, rather than a separately selected bijection. -/
theorem restrictionIso_hom_naturality (X : Over S) {T U : Over S} (g : U ⟶ T) :
    (functor 𝒞 X).obj.map g.op ≫ (restrictionIso 𝒞 X).hom.app (op U) =
      (restrictionIso 𝒞 X).hom.app (op T) ≫
        (RelativePicard.functor ((toOver 𝒞).obj X)).obj.map
          ((toOver 𝒞).map g).op :=
  (restrictionIso 𝒞 X).hom.naturality g.op

end Chosen

end AlgebraicGeometry.RelativePicard
