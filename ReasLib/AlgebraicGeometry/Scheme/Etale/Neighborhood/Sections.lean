module

public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale.AtPrime
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary

/-- The functor sending an elementary étale neighborhood to its underlying scheme. -/
def toScheme (S : Scheme.{u}) (s : S) : Elementary S s ⥤ Scheme.{u} :=
  ObjectProperty.ι (fun U : EtaleNeighborhood S s ↦ U.IsElementary) ⋙
    CategoryOfElements.π
      (Etale.forget S ⋙ FunctorToTypes.fromOverFunctor Scheme.forget s) ⋙
    Etale.forget S ⋙ Over.forget S

/-- The object action of `toScheme` forgets to the scheme underlying an elementary étale
neighborhood. -/
@[simp]
theorem toScheme_obj (S : Scheme.{u}) (s : S) (U : Elementary S s) :
    (toScheme S s).obj U = U.obj.toEtale.left := rfl

/-- The morphism action of `toScheme` forgets to the underlying scheme morphism. -/
@[simp]
theorem toScheme_map (S : Scheme.{u}) (s : S) {U V : Elementary S s} (f : U ⟶ V) :
    (toScheme S s).map f =
      (EtaleNeighborhood.Hom.toEtaleHom f.hom).left := rfl

/-- The filtered diagram of global-section rings of elementary étale neighborhoods, with
hom universes and section rings lifted to a common universe. -/
def sections (S : Scheme.{u}) (s : S) :
    ULiftHom.{u + 1} ((Elementary S s)ᵒᵖ) ⥤ CommRingCat.{u + 1} :=
  ULiftHom.down ⋙ (toScheme S s).op ⋙ Scheme.Γ ⋙
    CommRingCat.universeLift.{u, u + 1}

/-- At an elementary étale neighborhood `U`, the sections diagram is the universe lift of
`Γ(U.obj.toEtale.left, ⊤)`. -/
theorem sections_obj (S : Scheme.{u}) (s : S) (U : Elementary S s) :
    (sections S s).obj (ULiftHom.objUp (Opposite.op U)) =
      (CommRingCat.universeLift.{u, u + 1}).obj
        (Scheme.Γ.obj (Opposite.op U.obj.toEtale.left)) := rfl

/-- A pointed map `U ⟶ V` induces the contravariant restriction map from the section ring
of `V` to that of `U`. -/
theorem sections_map (S : Scheme.{u}) (s : S) {U V : Elementary S s} (f : U ⟶ V) :
    (sections S s).map (ULiftHom.up.map f.op) =
      (CommRingCat.universeLift.{u, u + 1}).map
        (Scheme.Γ.map (EtaleNeighborhood.Hom.toEtaleHom f.hom).left.op) := rfl

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The residue-field map of a pointed scheme morphism, with the target point
fixed explicitly. Only transport along the specified point equation is used. -/
def pointedResidueMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (h : f x = y) : Y.residueField y ⟶ X.residueField x :=
  (Y.residueFieldCongr h.symm).hom ≫ f.residueFieldMap x

/-- Pointed residue maps respect composition, including the point transports. -/
theorem pointedResidueMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) (y : Y) (z : Z) (h : f x = y) (k : g y = z) :
    pointedResidueMap (f ≫ g) x z ((congrArg g h).trans k) =
      pointedResidueMap g y z k ≫ pointedResidueMap f x y h := by
  subst y
  subst z
  simp [pointedResidueMap, residueFieldMap_comp]

/-- Pointed residue maps are independent of proofs of the point equation
and respect equality of the specified morphisms. -/
theorem pointedResidueMap_congr {X Y : Scheme.{u}} (f g : X ⟶ Y) (e : f = g)
    (x : X) (y : Y) (hf : f x = y) (hg : g x = y) :
    pointedResidueMap f x y hf = pointedResidueMap g x y hg := by
  subst g
  rfl

/-- Global evaluation commutes with the pointed residue-field map. -/
theorem pointedResidueMap_evaluation {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (h : f x = y) :
    Y.Γevaluation y ≫ pointedResidueMap f x y h = f.appTop ≫ X.Γevaluation x := by
  subst y
  simpa [pointedResidueMap] using Γevaluation_naturality f x

variable {S : Scheme.{u}} {s : S}

/-- The elementary neighbourhood given by the identity of the ambient scheme. -/
def identityNeighborhood (S : Scheme.{u}) (s : S) : Elementary S s :=
  Elementary.of (EtaleNeighborhood.of (Scheme.Etale.mk (𝟙 S)) s (by simp))
    (by change IsIso (Scheme.Hom.residueFieldMap (𝟙 S : S ⟶ S) s)
        infer_instance)

/-- The canonical residue-field isomorphism of an elementary neighbourhood.
Its forward map is the actual map induced by the structure morphism. -/
def residueIso (U : Elementary S s) :
    S.residueField s ≅ U.obj.toEtale.left.residueField U.obj.point := by
  letI : IsIso (U.obj.toEtale.hom.residueFieldMap U.obj.point) := U.property
  exact S.residueFieldCongr U.obj.map_point.symm ≪≫
    @asIso CommRingCat _ _ _ (U.obj.toEtale.hom.residueFieldMap U.obj.point) U.property

/-- Evaluation of sections at the selected point, in the base residue field.
The map factors through the actual germ, then residue, then the unique inverse
of the structural residue-field map. -/
def residuePoint (U : Elementary S s) :
    Γ(U.obj.toEtale.left, ⊤) ⟶ S.residueField s :=
  U.obj.toEtale.left.Γevaluation U.obj.point ≫ (residueIso U).inv

/-- The residue point agrees with the base evaluation on structural sections. -/
theorem residuePoint_structure (U : Elementary S s) :
    U.obj.toEtale.hom.appTop ≫ residuePoint U = S.Γevaluation s := by
  have h := pointedResidueMap_evaluation U.obj.toEtale.hom U.obj.point s U.obj.map_point
  change S.Γevaluation s ≫ (residueIso U).hom =
    U.obj.toEtale.hom.appTop ≫ U.obj.toEtale.left.Γevaluation U.obj.point at h
  unfold residuePoint
  calc
    _ = (U.obj.toEtale.hom.appTop ≫ U.obj.toEtale.left.Γevaluation U.obj.point) ≫
        (residueIso U).inv := (Category.assoc _ _ _).symm
    _ = (S.Γevaluation s ≫ (residueIso U).hom) ≫ (residueIso U).inv :=
      congrArg (fun g => g ≫ (residueIso U).inv) h.symm
    _ = _ := by simp

/-- The structural residue maps commute with a neighbourhood transition. -/
theorem residueIso_transition {U V : Elementary S s} (f : U ⟶ V) :
    (residueIso U).hom = (residueIso V).hom ≫
      pointedResidueMap (EtaleNeighborhood.Hom.toEtaleHom f.hom).left U.obj.point V.obj.point
        (EtaleNeighborhood.Hom.map_point f.hom) := by
  have h := pointedResidueMap_comp (EtaleNeighborhood.Hom.toEtaleHom f.hom).left V.obj.toEtale.hom
    U.obj.point V.obj.point s (EtaleNeighborhood.Hom.map_point f.hom) V.obj.map_point
  have hw : (EtaleNeighborhood.Hom.toEtaleHom f.hom).left ≫ V.obj.toEtale.hom = U.obj.toEtale.hom :=
    (EtaleNeighborhood.Hom.toEtaleHom f.hom).w
  change pointedResidueMap U.obj.toEtale.hom U.obj.point s U.obj.map_point =
    pointedResidueMap V.obj.toEtale.hom V.obj.point s V.obj.map_point ≫ _
  exact (pointedResidueMap_congr _ _ hw U.obj.point s
    ((congrArg V.obj.toEtale.hom (EtaleNeighborhood.Hom.map_point f.hom)).trans
      V.obj.map_point) U.obj.map_point).symm.trans h

/-- Evaluation in the base residue field is contravariantly natural.
This applies in particular to affine shrinking and to coordinate isomorphisms. -/
theorem residuePoint_naturality {U V : Elementary S s} (f : U ⟶ V) :
    (EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop ≫ residuePoint U = residuePoint V := by
  apply (cancel_mono (residueIso U).hom).1
  simp only [residuePoint, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [residueIso_transition f]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (pointedResidueMap_evaluation (EtaleNeighborhood.Hom.toEtaleHom f.hom).left U.obj.point V.obj.point
    (EtaleNeighborhood.Hom.map_point f.hom)).symm

/-- The prime of sections selected by the actual residue point. -/
abbrev sectionPrime (U : Elementary S s) : Ideal Γ(U.obj.toEtale.left, ⊤) :=
  RingHom.ker (residuePoint U).hom

instance sectionPrime_isPrime (U : Elementary S s) : (sectionPrime U).IsPrime :=
  RingHom.ker_isPrime _

/-- The selected prime contracts under every neighbourhood transition. -/
theorem sectionPrime_comap {U V : Elementary S s} (f : U ⟶ V) :
    sectionPrime V = Ideal.comap (EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop.hom (sectionPrime U) := by
  ext a
  change residuePoint V a = 0 ↔ residuePoint U ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) = 0
  rw [← residuePoint_naturality f]
  rfl

/-- The prime-localized transition, with its contraction fixed by evaluation. -/
def sectionLocalizationMap {U V : Elementary S s} (f : U ⟶ V) :
    Localization.AtPrime (sectionPrime V) →+* Localization.AtPrime (sectionPrime U) :=
  Localization.localRingHom (sectionPrime V) (sectionPrime U)
    (EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop.hom (sectionPrime_comap f)

/-- Localized transitions act on sections by the actual pullback. -/
theorem sectionLocalizationMap_algebraMap {U V : Elementary S s} (f : U ⟶ V)
    (a : Γ(V.obj.toEtale.left, ⊤)) :
    sectionLocalizationMap f (algebraMap _ (Localization.AtPrime (sectionPrime V)) a) =
      algebraMap _ (Localization.AtPrime (sectionPrime U)) ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) :=
  Localization.localRingHom_to_map _ _ _ _ a

/-- A section away from the selected prime has an invertible actual germ. -/
theorem germ_isUnit (U : Elementary S s) (a : (sectionPrime U).primeCompl) :
    IsUnit (U.obj.toEtale.left.presheaf.germ ⊤ U.obj.point trivial a) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  intro hz
  apply a.property
  change (residuePoint U) a = 0
  change (residueIso U).inv (IsLocalRing.residue _
    (U.obj.toEtale.left.presheaf.germ ⊤ U.obj.point trivial a)) = 0
  rw [hz]
  exact map_zero _

/-- The canonical map from the selected prime localization to the stalk.
It is induced by the actual germ, without choosing an isomorphism. -/
def localizedGerm (U : Elementary S s) :
    Localization.AtPrime (sectionPrime U) →+* U.obj.toEtale.left.presheaf.stalk U.obj.point :=
  IsLocalization.lift (germ_isUnit U)

/-- The localized germ sends a section to its actual germ. -/
theorem localizedGerm_algebraMap (U : Elementary S s) (a : Γ(U.obj.toEtale.left, ⊤)) :
    localizedGerm U (algebraMap _ (Localization.AtPrime (sectionPrime U)) a) =
      U.obj.toEtale.left.presheaf.germ ⊤ U.obj.point trivial a :=
  IsLocalization.lift_eq _ _

/-- Point transport followed by the actual stalk map of a pointed morphism. -/
def pointedStalkMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (h : f x = y) : Y.presheaf.stalk y ⟶ X.presheaf.stalk x :=
  (Y.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ f.stalkMap x

/-- The actual germs commute with a pointed pullback. -/
theorem pointedStalkMap_germ {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (h : f x = y) :
    Y.presheaf.germ ⊤ y trivial ≫ pointedStalkMap f x y h =
      f.appTop ≫ X.presheaf.germ ⊤ x trivial := by
  subst y
  simpa [pointedStalkMap] using f.germ_stalkMap ⊤ x trivial

/-- The maps from prime localizations to actual stalks commute with every
neighbourhood transition, hence also with affine shrinking and isomorphisms. -/
theorem localizedGerm_naturality {U V : Elementary S s} (f : U ⟶ V) :
    (localizedGerm U).comp (sectionLocalizationMap f) =
      (pointedStalkMap (EtaleNeighborhood.Hom.toEtaleHom f.hom).left U.obj.point V.obj.point
        (EtaleNeighborhood.Hom.map_point f.hom)).hom.comp (localizedGerm V) := by
  apply IsLocalization.ringHom_ext (sectionPrime V).primeCompl
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, sectionLocalizationMap_algebraMap,
    localizedGerm_algebraMap]
  exact (congrArg (fun g => g a) (pointedStalkMap_germ (EtaleNeighborhood.Hom.toEtaleHom f.hom).left
    U.obj.point V.obj.point (EtaleNeighborhood.Hom.map_point f.hom))).symm

/-! The map above is the fixed actual-germ map.  On an affine neighbourhood it is
the canonical localization isomorphism; the statement is kept as a named
proposition so downstream constructions never manufacture an inverse. -/

/-- On an affine neighbourhood the prime selected by residue evaluation is
exactly the prime corresponding to its selected scheme point. -/
theorem sectionPrime_eq_affinePrimeIdeal (U : Elementary S s)
    [IsAffine U.obj.toEtale.left] :
    sectionPrime U =
      ((isAffineOpen_top U.obj.toEtale.left).primeIdealOf ⟨U.obj.point, trivial⟩).asIdeal := by
  rw [(isAffineOpen_top U.obj.toEtale.left).primeIdealOf_eq_map_closedPoint]
  ext a
  change (residueIso U).inv
      (IsLocalRing.residue _ (U.obj.toEtale.left.presheaf.germ ⊤ U.obj.point trivial a)) = 0 ↔
    U.obj.toEtale.left.presheaf.germ ⊤ U.obj.point trivial a ∈ IsLocalRing.maximalIdeal _
  rw [← IsLocalRing.residue_eq_zero_iff]
  constructor
  · intro h
    apply (residueIso U).commRingCatIsoToRingEquiv.symm.injective
    exact h.trans (map_zero _).symm
  · intro h
    rw [h]
    exact map_zero _

/-- For affine neighbourhoods the actual localized germ is bijective, by
uniqueness of localization. This concerns the specified map, not an arbitrary
isomorphism between its source and target. -/
theorem localizedGerm_bijective (U : Elementary S s)
    [IsAffine U.obj.toEtale.left] : Function.Bijective (localizedGerm U) := by
  letI := U.obj.toEtale.left.presheaf.algebra_section_stalk
    (⟨U.obj.point, trivial⟩ : (⊤ : U.obj.toEtale.left.Opens))
  letI : IsLocalization (sectionPrime U).primeCompl
      (U.obj.toEtale.left.presheaf.stalk U.obj.point) := by
    simpa only [sectionPrime_eq_affinePrimeIdeal U] using
      (isAffineOpen_top U.obj.toEtale.left).isLocalization_stalk ⟨U.obj.point, trivial⟩
  let e := IsLocalization.algEquiv (sectionPrime U).primeCompl
    (Localization.AtPrime (sectionPrime U))
    (U.obj.toEtale.left.presheaf.stalk U.obj.point)
  have he : localizedGerm U = e.toRingHom := by
    apply IsLocalization.ringHom_ext (sectionPrime U).primeCompl
    ext a
    exact (localizedGerm_algebraMap U a).trans (e.commutes a).symm
  rw [he]
  exact e.bijective

/-- The specified localized germ is an isomorphism on an affine neighbourhood. -/
theorem localizedGerm_isIso [IsAffine U.obj.toEtale.left] :
    IsIso (CommRingCat.ofHom (localizedGerm U)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (localizedGerm_bijective U)


noncomputable def localizedGermIso [IsAffine U.obj.toEtale.left] :
    CommRingCat.of (Localization.AtPrime (sectionPrime U)) ≅
      CommRingCat.of (U.obj.toEtale.left.presheaf.stalk U.obj.point) := by
  letI := localizedGerm_isIso (U := U)
  exact asIso (CommRingCat.ofHom (localizedGerm U))

@[simp]
theorem localizedGermIso_hom [IsAffine U.obj.toEtale.left] :
    (localizedGermIso (U := U)).hom = CommRingCat.ofHom (localizedGerm U) := rfl

/-- Scalar structures at the coordinate boundary are named, never global. -/
abbrev sectionsAlgebra (U : Elementary S s) :
    Algebra Γ(S, ⊤) Γ(U.obj.toEtale.left, ⊤) :=
  U.obj.toEtale.hom.appTop.hom.toAlgebra

/-- The base residue field as an algebra of global sections. -/
abbrev residueAlgebra (S : Scheme.{u}) (s : S) : Algebra Γ(S, ⊤) (S.residueField s) :=
  (S.Γevaluation s).hom.toAlgebra

/-- An affine elementary neighbourhood gives an etale algebra over the
actual base residue field, pointed by its actual germ and structural residue map.
This interface does not choose affine coordinates or a colimit isomorphism. -/
def affinePointedObject [IsAffine S] (U : Elementary S s) [IsAffine U.obj.toEtale.left] :
    letI := residueAlgebra S s
    CommAlgCat.Over.Etale.category Γ(S, ⊤) (S.residueField s) := by
  letI := residueAlgebra S s
  letI := sectionsAlgebra U
  letI : Etale U.obj.toEtale.hom := U.obj.toEtale.prop
  refine ⟨Over.mk (CommAlgCat.ofHom
    { toRingHom := (residuePoint U).hom
      commutes' := fun r => congrArg (fun f => f r) (residuePoint_structure U) }), ?_⟩
  change RingHom.Etale U.obj.toEtale.hom.appTop.hom
  simpa only [Scheme.Hom.appLE_eq_app] using
    U.obj.toEtale.hom.etale_appLE (U := ⊤) (isAffineOpen_top S)
      (V := U.obj.toEtale.hom ⁻¹ᵁ ⊤) (isAffineOpen_top U.obj.toEtale.left) le_rfl

/-- A pointed morphism of affine neighbourhoods gives the contravariant
morphism of pointed etale algebras; its underlying map is pullback on sections. -/
def affinePointedMap [IsAffine S] {U V : Elementary S s}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V) :
    letI := residueAlgebra S s
    affinePointedObject V ⟶ affinePointedObject U := by
  letI := residueAlgebra S s
  letI := sectionsAlgebra U
  letI := sectionsAlgebra V
  refine ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom
    { toRingHom := (EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop.hom
      commutes' := ?_ }) ?_)
  · intro r
    have h := congrArg (fun g : U.obj.toEtale.left ⟶ S => g.appTop r) (EtaleNeighborhood.Hom.toEtaleHom f.hom).w
    exact h
  · apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    exact congrArg (fun g => g a) (residuePoint_naturality f)

/-- The coordinate transition is exactly the scheme pullback on global sections. -/
theorem affinePointedMap_apply [IsAffine S] {U V : Elementary S s}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V)
    (a : Γ(V.obj.toEtale.left, ⊤)) :
    (affinePointedMap f).hom.left.hom a = (EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a := rfl

/-- The canonical prime coordinate of a point in the ring of global sections. -/
def affineBasePoint (S : Scheme.{u}) (s : S) : PrimeSpectrum Γ(S, ⊤) := S.toSpecΓ s

/-- The canonical localization-to-stalk map for an affine base.  It is the
composite of the inverse of the standard `Spec` stalk comparison with the
stalk map of `toSpecΓ`; no coordinate is chosen. -/
noncomputable def affineLocalizationToStalk (S : Scheme.{u}) [IsAffine S] (s : S) :
    CommRingCat.of (Localization.AtPrime (affineBasePoint S s).asIdeal) ⟶
      S.presheaf.stalk s :=
  (Spec.stalkIso (CommRingCat.of (Γ(S, ⊤))) (affineBasePoint S s)).inv ≫
    S.toSpecΓ.stalkMap s

instance affineLocalizationToStalk_isIso (S : Scheme.{u}) [IsAffine S] (s : S) :
    IsIso (affineLocalizationToStalk S s) := by
  dsimp [affineLocalizationToStalk]
  infer_instance

/-- The fixed affine localization comparison is a local ring homomorphism. -/
instance affineLocalizationToStalk_isLocalHom (S : Scheme.{u}) [IsAffine S] (s : S) :
    IsLocalHom (affineLocalizationToStalk S s).hom :=
  IsLocalHom.of_surjective _
    (ConcreteCategory.bijective_of_isIso (affineLocalizationToStalk S s)).surjective

noncomputable def affineLocalizationStalkIso (S : Scheme.{u}) [IsAffine S] (s : S) :
    CommRingCat.of (Localization.AtPrime (affineBasePoint S s).asIdeal) ≅
      S.presheaf.stalk s :=
  asIso (affineLocalizationToStalk S s)

@[simp]
theorem affineLocalizationToStalk_algebraMap (S : Scheme.{u}) [IsAffine S] (s : S)
    (r : Γ(S, ⊤)) :
    (affineLocalizationToStalk S s).hom
        (algebraMap Γ(S, ⊤) (Localization.AtPrime (affineBasePoint S s).asIdeal) r) =
      S.presheaf.germ ⊤ s trivial r := by
  let R : CommRingCat := Γ(S, ⊤)
  let x : PrimeSpectrum R := affineBasePoint S s
  have hg := congrArg (fun g => g r)
    (Spec.algebraMap_stalkIso_inv (R := R) (x := x))
  have hn := congrArg (fun g => g ((Scheme.ΓSpecIso R).inv r))
    (S.toSpecΓ.germ_stalkMap ⊤ s trivial)
  calc
    _ = S.toSpecΓ.stalkMap s
        ((Spec.stalkIso R x).inv
          (algebraMap Γ(S, ⊤) (Localization.AtPrime x.asIdeal) r)) := rfl
    _ = S.toSpecΓ.stalkMap s
        ((Spec R).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso R).inv r)) :=
      congrArg (fun z => S.toSpecΓ.stalkMap s z) hg
    _ = S.presheaf.germ ⊤ s trivial
        (S.toSpecΓ.appTop ((Scheme.ΓSpecIso R).inv r)) := hn
    _ = _ := by simp [Scheme.toSpecΓ_appTop, R]

/-- The canonical localized coordinate map attached to an affine morphism.
The contraction equation is explicit, so no prime or coordinate is selected. -/
def affineCoordinateLocalizationMap
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y)
    (hp : (affineBasePoint Y y).asIdeal =
      Ideal.comap f.appTop.hom (affineBasePoint X x).asIdeal) :
    Localization.AtPrime (affineBasePoint Y y).asIdeal →+*
      Localization.AtPrime (affineBasePoint X x).asIdeal :=
  Localization.localRingHom _ _ f.appTop.hom hp

/-- The affine localization-to-stalk comparison is natural for a fixed
contraction equation.  This is the coordinate-change bridge used when an
affine base neighbourhood is replaced by a smaller one. -/
theorem affineLocalizationToStalk_naturality
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y)
    (hp : (affineBasePoint Y y).asIdeal =
      Ideal.comap f.appTop.hom (affineBasePoint X x).asIdeal) :
    (affineLocalizationToStalk X x).hom.comp
        (affineCoordinateLocalizationMap f x y h hp) =
      (pointedStalkMap f x y h).hom.comp
        (affineLocalizationToStalk Y y).hom := by
  apply IsLocalization.ringHom_ext (affineBasePoint Y y).asIdeal.primeCompl
  ext a
  simp only [RingHom.comp_apply, affineCoordinateLocalizationMap,
    Localization.localRingHom_to_map]
  calc
    _ = X.presheaf.germ ⊤ x trivial (f.appTop a) :=
      affineLocalizationToStalk_algebraMap X x _
    _ = pointedStalkMap f x y h (Y.presheaf.germ ⊤ y trivial a) :=
      (congrArg (fun g => g a) (pointedStalkMap_germ f x y h)).symm
    _ = _ := congrArg (fun z => pointedStalkMap f x y h z)
      (affineLocalizationToStalk_algebraMap Y y a).symm

/-- The canonical residue coordinate is induced by `toSpecΓ`, followed by the
standard spectrum residue-field identification. No arbitrary coordinates occur. -/
def affineResidueIso (S : Scheme.{u}) [IsAffine S] (s : S) :
    S.residueField s ≅ CommRingCat.of (affineBasePoint S s).asIdeal.ResidueField :=
  (asIso (S.toSpecΓ.residueFieldMap s)).symm ≪≫
    AlgebraicGeometry.Scheme.Spec.residueFieldIso Γ(S, ⊤) (S.toSpecΓ s)

/-- The residue coordinate carries actual global evaluation to the canonical
map into the residue field of the coordinate prime. -/
theorem affineResidueIso_evaluation (S : Scheme.{u}) [IsAffine S] (s : S) :
    S.Γevaluation s ≫ (affineResidueIso S s).hom =
      CommRingCat.ofHom (algebraMap Γ(S, ⊤) (affineBasePoint S s).asIdeal.ResidueField) := by
  apply (cancel_mono (affineResidueIso S s).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change S.Γevaluation s = _ ≫
    (AlgebraicGeometry.Scheme.Spec.residueFieldIso Γ(S, ⊤) (S.toSpecΓ s)).inv ≫
      S.toSpecΓ.residueFieldMap s
  rw [← Category.assoc]
  change S.Γevaluation s =
    (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (S.toSpecΓ s).asIdeal.ResidueField) ≫
      (AlgebraicGeometry.Scheme.Spec.residueFieldIso Γ(S, ⊤) (S.toSpecΓ s)).inv) ≫ _
  rw [AlgebraicGeometry.Scheme.Spec.algebraMap_residueFieldIso_inv]
  change S.Γevaluation s =
    ((Scheme.ΓSpecIso Γ(S, ⊤)).inv ≫
      (Spec Γ(S, ⊤)).Γevaluation (S.toSpecΓ s)) ≫ S.toSpecΓ.residueFieldMap s
  rw [Category.assoc, Γevaluation_naturality, Scheme.toSpecΓ_appTop]
  simp

/-- The residue coordinate and the localization-to-stalk comparison are
inverse coordinate changes. Both are fixed by the actual section germs. -/
theorem affineResidueIso_toStalk (S : Scheme.{u}) [IsAffine S] (s : S)
    (a : S.residueField s) :
    IsLocalRing.ResidueField.map (affineLocalizationToStalk S s).hom
      ((affineResidueIso S s).hom a) = a := by
  have hraw : (affineResidueIso S s).hom.hom.comp
      ((IsLocalRing.residue (S.presheaf.stalk s)).comp (affineLocalizationToStalk S s).hom) =
      IsLocalRing.residue (Localization.AtPrime (affineBasePoint S s).asIdeal) := by
    apply IsLocalization.ringHom_ext (affineBasePoint S s).asIdeal.primeCompl
    ext r
    change (affineResidueIso S s).hom
      (IsLocalRing.residue (S.presheaf.stalk s)
        (affineLocalizationToStalk S s
          (algebraMap Γ(S, ⊤) (Localization.AtPrime (affineBasePoint S s).asIdeal) r))) = _
    rw [affineLocalizationToStalk_algebraMap]
    exact congrArg (fun q => q r) (affineResidueIso_evaluation S s)
  have hinv (z : IsLocalRing.ResidueField
      (Localization.AtPrime (affineBasePoint S s).asIdeal)) :
      (affineResidueIso S s).hom
        (IsLocalRing.ResidueField.map (affineLocalizationToStalk S s).hom z) = z := by
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective z
    rw [IsLocalRing.ResidueField.map_residue]
    exact RingHom.congr_fun hraw w
  apply (affineResidueIso S s).commRingCatIsoToRingEquiv.injective
  exact hinv ((affineResidueIso S s).hom a)

/-- The prime-indexed pointed-etale object of an affine elementary neighbourhood. -/
def affinePrimePointedObject [IsAffine S] (U : Elementary S s)
    [IsAffine U.obj.toEtale.left] :
    CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal := by
  letI := sectionsAlgebra U
  letI : Etale U.obj.toEtale.hom := U.obj.toEtale.prop
  refine ⟨Over.mk (CommAlgCat.ofHom
    { toRingHom := ((residuePoint U) ≫ (affineResidueIso S s).hom).hom
      commutes' := ?_ }), ?_⟩
  · intro r
    have h : U.obj.toEtale.hom.appTop ≫ residuePoint U ≫ (affineResidueIso S s).hom =
        CommRingCat.ofHom (algebraMap Γ(S, ⊤) (affineBasePoint S s).asIdeal.ResidueField) := by
      rw [← Category.assoc, residuePoint_structure]
      exact affineResidueIso_evaluation S s
    exact congrArg (fun g => g r) h
  · change RingHom.Etale U.obj.toEtale.hom.appTop.hom
    simpa only [Scheme.Hom.appLE_eq_app] using
      U.obj.toEtale.hom.etale_appLE (U := ⊤) (isAffineOpen_top S)
        (V := U.obj.toEtale.hom ⁻¹ᵁ ⊤) (isAffineOpen_top U.obj.toEtale.left) le_rfl

/-- The coordinate object selects exactly the prime defined by the actual germ. -/
theorem affinePrimePointedObject_kernel [IsAffine S] (U : Elementary S s)
    [IsAffine U.obj.toEtale.left] :
    CommAlgCat.Over.Target.kernel (affinePrimePointedObject U).obj = sectionPrime U := by
  ext a
  change (affineResidueIso S s).hom (residuePoint U a) = 0 ↔ residuePoint U a = 0
  constructor
  · intro h
    have h' := congrArg (affineResidueIso S s).inv h
    simpa using h'
  · intro h
    rw [h]
    exact map_zero _

/-- Prime-coordinate transitions are the actual pullbacks on sections. -/
def affinePrimePointedMap [IsAffine S] {U V : Elementary S s}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V) :
    affinePrimePointedObject V ⟶ affinePrimePointedObject U := by
  letI := sectionsAlgebra U
  letI := sectionsAlgebra V
  refine ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom
    { toRingHom := (EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop.hom
      commutes' := fun r => congrArg (fun g : U.obj.toEtale.left ⟶ S => g.appTop r)
        (EtaleNeighborhood.Hom.toEtaleHom f.hom).w }) ?_)
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  exact congrArg (fun g => (affineResidueIso S s).hom (g a)) (residuePoint_naturality f)

/-- The selected residue point in prime coordinates is evaluation of the actual germ. -/
theorem affinePrimePointedObject_residuePoint [IsAffine S] (U : Elementary S s)
    [IsAffine U.obj.toEtale.left] (a : Γ(U.obj.toEtale.left, ⊤)) :
    CommAlgCat.Over.Target.map (affinePrimePointedObject U).obj a =
      (affineResidueIso S s).hom (residuePoint U a) := rfl

/-- Prime-coordinate transitions compute as scheme pullback on each section. -/
theorem affinePrimePointedMap_apply [IsAffine S] {U V : Elementary S s}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V)
    (a : Γ(V.obj.toEtale.left, ⊤)) :
    (affinePrimePointedMap f).hom.left.hom a =
      (EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a := rfl

/-- The residue-field map of a spectrum morphism in the standard `Spec–Γ`
coordinates is the canonical map of prime residue fields. -/
theorem specResidueFieldMap_coordinates {R T : CommRingCat.{u}} (f : R ⟶ T) (x : Spec T) :
    (Scheme.Spec.residueFieldIso R (Spec.map f x)).inv ≫
        (Spec.map f).residueFieldMap x ≫ (Scheme.Spec.residueFieldIso T x).hom =
      CommRingCat.ofHom (Ideal.ResidueField.map (Spec.map f x).asIdeal x.asIdeal f.hom rfl) := by
  have h : CommRingCat.ofHom (algebraMap R (Spec.map f x).asIdeal.ResidueField) ≫
        (Scheme.Spec.residueFieldIso R (Spec.map f x)).inv ≫
          (Spec.map f).residueFieldMap x ≫ (Scheme.Spec.residueFieldIso T x).hom =
      f ≫ CommRingCat.ofHom (algebraMap T x.asIdeal.ResidueField) := by
    calc
      _ = (Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation (Spec.map f x) ≫
          (Spec.map f).residueFieldMap x ≫ (Scheme.Spec.residueFieldIso T x).hom := by
        rw [Scheme.Spec.algebraMap_residueFieldIso_inv_assoc]
        rfl
      _ = (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫
          (Spec T).Γevaluation x ≫ (Scheme.Spec.residueFieldIso T x).hom := by
        rw [Scheme.Γevaluation_naturality_assoc]
      _ = f ≫ (Scheme.ΓSpecIso T).inv ≫
          (Spec T).Γevaluation x ≫ (Scheme.Spec.residueFieldIso T x).hom := by
        rw [Scheme.ΓSpecIso_inv_naturality_assoc]
      _ = _ := by
        change f ≫ (Scheme.ΓSpecIso T).inv ≫
          (Spec T).presheaf.germ ⊤ x trivial ≫ (Spec T).residue x ≫
            (Scheme.Spec.residueFieldIso T x).hom = _
        rw [← Scheme.Spec.algebraMap_residueFieldIso_inv_assoc]
        simp
  apply CommRingCat.hom_ext
  apply Ideal.ResidueField.ringHom_ext
  ext r
  exact (congrArg (fun k : R ⟶ CommRingCat.of x.asIdeal.ResidueField => k r) h).trans
    (Ideal.ResidueField.map_algebraMap _ _ _ _ r).symm

/-- Bijectivity of the canonical prime residue-field map makes the actual
residue-field map of the spectrum morphism invertible. -/
theorem specResidueFieldMap_isIso_of_bijective {R T : CommRingCat.{u}}
    (f : R ⟶ T) (x : Spec T)
    (hb : Function.Bijective
      (Ideal.ResidueField.map (Spec.map f x).asIdeal x.asIdeal f.hom rfl)) :
    IsIso ((Spec.map f).residueFieldMap x) := by
  letI : IsIso (CommRingCat.ofHom
      (Ideal.ResidueField.map (Spec.map f x).asIdeal x.asIdeal f.hom rfl)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have hc : IsIso ((Scheme.Spec.residueFieldIso R (Spec.map f x)).inv ≫
      (Spec.map f).residueFieldMap x ≫ (Scheme.Spec.residueFieldIso T x).hom) :=
    (specResidueFieldMap_coordinates f x).symm ▸
      (inferInstance : IsIso (CommRingCat.ofHom
        (Ideal.ResidueField.map (Spec.map f x).asIdeal x.asIdeal f.hom rfl)))
  have hr : IsIso ((Spec.map f).residueFieldMap x ≫
      (Scheme.Spec.residueFieldIso T x).hom) :=
    (isIso_comp_left_iff (Scheme.Spec.residueFieldIso R (Spec.map f x)).inv _).mp hc
  exact (isIso_comp_right_iff _ _).mp hr

/-- The spectrum of a specified pointed algebra maps to the actual affine
base through its canonical `Spec–Γ` coordinates. -/
def primePointedSpecHom [IsAffine S]
    (A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal) :
    Spec (CommRingCat.of A.obj.left) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) A.obj.left)) ≫ S.isoSpec.inv

/-- The kernel point of the specified augmentation lies above the specified
point of the actual base scheme. -/
theorem primePointedSpecHom_point [IsAffine S]
    (A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal) :
    primePointedSpecHom A
      (CommAlgCat.Over.Etale.selectedPoint (affineBasePoint S s) A) = s := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) A.obj.left))
      (CommAlgCat.Over.Etale.selectedPoint (affineBasePoint S s) A) =
        affineBasePoint S s := by
    apply PrimeSpectrum.ext
    exact (CommAlgCat.Over.Etale.selectedPoint_over (affineBasePoint S s) A).symm
  rw [primePointedSpecHom, Scheme.Hom.comp_apply, h]
  change S.isoSpec.inv (S.isoSpec.hom s) = s
  rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

instance primePointedSpecHom_etale [IsAffine S]
    (A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal) :
    Etale (primePointedSpecHom A) := by
  letI : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) A.obj.left))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr A.property
  unfold primePointedSpecHom
  infer_instance

/-- The specified spectrum neighbourhood has the same residue field as its
base, by the canonical residue-field comparison. -/
theorem primePointedSpecHom_elementary [IsAffine S]
    (A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal) :
    IsIso ((primePointedSpecHom A).residueFieldMap
      (CommAlgCat.Over.Etale.selectedPoint (affineBasePoint S s) A)) := by
  let f : CommRingCat.of Γ(S, ⊤) ⟶ CommRingCat.of A.obj.left :=
    CommRingCat.ofHom (algebraMap Γ(S, ⊤) A.obj.left)
  let x : Spec (CommRingCat.of A.obj.left) :=
    CommAlgCat.Over.Etale.selectedPoint (affineBasePoint S s) A
  have hx : Spec.map f x = affineBasePoint S s := by
    apply PrimeSpectrum.ext
    exact (CommAlgCat.Over.Etale.selectedPoint_over (affineBasePoint S s) A).symm
  have hb : Function.Bijective
      (Ideal.ResidueField.map (Spec.map f x).asIdeal x.asIdeal f.hom rfl) := by
    have transport (y : PrimeSpectrum Γ(S, ⊤)) (hy : y = affineBasePoint S s)
        (hf : y.asIdeal = Ideal.comap f.hom x.asIdeal) :
        Function.Bijective (Ideal.ResidueField.map y.asIdeal x.asIdeal f.hom hf) := by
      subst y
      exact CommAlgCat.Over.Etale.selectedPoint_residueField_bijective
        (affineBasePoint S s) A
    exact transport _ hx rfl
  letI : IsIso ((Spec.map f).residueFieldMap x) :=
    specResidueFieldMap_isIso_of_bijective f x hb
  change IsIso ((Spec.map f ≫ S.isoSpec.inv).residueFieldMap x)
  rw [Scheme.residueFieldMap_comp (Spec.map f) S.isoSpec.inv x]
  infer_instance

/-- The elementary neighbourhood attached to a specified pointed algebra.
Its scheme is that algebra's spectrum and its point is the augmentation kernel. -/
def primePointedSpec [IsAffine S]
    (A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal) :
    Elementary S s :=
  Elementary.of (EtaleNeighborhood.of (Scheme.Etale.mk (primePointedSpecHom A))
    (CommAlgCat.Over.Etale.selectedPoint (affineBasePoint S s) A)
    (primePointedSpecHom_point A)) (primePointedSpecHom_elementary A)

instance primePointedSpec_isAffine [IsAffine S]
    (A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal) :
    IsAffine (primePointedSpec A).obj.toEtale.left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of A.obj.left)))

/-- A pointed algebra arrow induces the contravariant, specified spectrum map. -/
def primePointedSpecMap
    {A C : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal}
    (f : A ⟶ C) : Spec (CommRingCat.of C.obj.left) ⟶ Spec (CommRingCat.of A.obj.left) :=
  Spec.map (CommRingCat.ofHom f.hom.left.hom.toRingHom)

/-- The spectrum arrow respects the actual affine base coordinates. -/
theorem primePointedSpecMap_over [IsAffine S]
    {A C : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal}
    (f : A ⟶ C) :
    primePointedSpecMap f ≫ primePointedSpecHom A = primePointedSpecHom C := by
  unfold primePointedSpecMap primePointedSpecHom
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext r
  exact f.hom.left.hom.commutes r

/-- The spectrum arrow preserves the selected kernel points. -/
theorem primePointedSpecMap_point
    {A C : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal}
    (f : A ⟶ C) :
    primePointedSpecMap f
        (CommAlgCat.Over.Etale.selectedPoint (affineBasePoint S s) C) =
      CommAlgCat.Over.Etale.selectedPoint (affineBasePoint S s) A := by
  apply PrimeSpectrum.ext
  exact (CommAlgCat.Over.Target.kernel_comap f.hom).symm

/-- The specified spectrum arrow as a pointed elementary-neighbourhood arrow. -/
def primePointedSpecNeighborhoodMap [IsAffine S]
    {A C : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal}
    (f : A ⟶ C) : primePointedSpec C ⟶ primePointedSpec A :=
  ObjectProperty.homMk (EtaleNeighborhood.Hom.of
    (MorphismProperty.Over.homMk (primePointedSpecMap f) (primePointedSpecMap_over f))
    (primePointedSpecMap_point f))

/-- The actual affine coordinate inverse induces the standard inverse
`Γ(Spec Γ(S)) ≅ Γ(S)` on global sections. -/
theorem isoSpec_inv_appTop (X : Scheme.{u}) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  apply (cancel_mono (Scheme.ΓSpecIso Γ(X, ⊤)).hom).1
  rw [← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop]
  simp [Scheme.toSpecΓ_isoSpec_inv, Scheme.toSpecΓ_appTop]

/-- The standard section map commutes with the actual affine base coordinates. -/
theorem specSections_structure (X : Scheme.{u}) [IsAffine X]
    {T : CommRingCat.{u}} (f : CommRingCat.of Γ(X, ⊤) ⟶ T) :
    f ≫ (Scheme.ΓSpecIso T).inv = (Spec.map f ≫ X.isoSpec.inv).appTop := by
  rw [Scheme.Hom.comp_appTop, isoSpec_inv_appTop X]
  exact Scheme.ΓSpecIso_inv_naturality f

/-- Evaluation of the standard spectrum-section map is the canonical map to
its prime residue field in the standard residue coordinates. -/
@[reassoc]
theorem specSections_evaluation {T : CommRingCat.{u}} (x : Spec T) :
    (Scheme.ΓSpecIso T).inv ≫ (Spec T).Γevaluation x =
      CommRingCat.ofHom (algebraMap T x.asIdeal.ResidueField) ≫
        (Scheme.Spec.residueFieldIso T x).inv :=
  (Scheme.Spec.algebraMap_residueFieldIso_inv (R := T) (x := x)).symm

/-- The standard spectrum-section map preserves the specified augmentation. -/
theorem primePointedSpecSections_augmentation [IsAffine S]
    (A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal) :
    (Scheme.ΓSpecIso (CommRingCat.of A.obj.left)).inv ≫
        residuePoint (primePointedSpec A) ≫ (affineResidueIso S s).hom =
      CommRingCat.ofHom A.obj.hom.hom.toRingHom := by
  let U := primePointedSpec A
  let q := CommAlgCat.Over.Etale.selectedPoint (affineBasePoint S s) A
  have hs : CommRingCat.ofHom (algebraMap Γ(S, ⊤) A.obj.left) ≫
      (Scheme.ΓSpecIso (CommRingCat.of A.obj.left)).inv = (primePointedSpecHom A).appTop :=
    specSections_structure S (CommRingCat.ofHom (algebraMap Γ(S, ⊤) A.obj.left))
  let g : A.obj.left →ₐ[Γ(S, ⊤)] (affineBasePoint S s).asIdeal.ResidueField :=
    { toRingHom := ((Scheme.ΓSpecIso (CommRingCat.of A.obj.left)).inv ≫
        residuePoint U ≫ (affineResidueIso S s).hom).hom
      commutes' := by
        intro r
        have h : CommRingCat.ofHom (algebraMap Γ(S, ⊤) A.obj.left) ≫
            (Scheme.ΓSpecIso (CommRingCat.of A.obj.left)).inv ≫
              residuePoint U ≫ (affineResidueIso S s).hom =
            CommRingCat.ofHom (algebraMap Γ(S, ⊤) (affineBasePoint S s).asIdeal.ResidueField) := by
          rw [← Category.assoc _ _ (residuePoint U ≫ (affineResidueIso S s).hom), hs]
          change U.obj.toEtale.hom.appTop ≫ residuePoint U ≫ _ = _
          rw [← Category.assoc, residuePoint_structure]
          exact affineResidueIso_evaluation S s
        exact congrArg (fun k => k r) h }
  let e : CommRingCat.of q.asIdeal.ResidueField ≅
      CommRingCat.of (affineBasePoint S s).asIdeal.ResidueField :=
    (Scheme.Spec.residueFieldIso (CommRingCat.of A.obj.left) q).symm ≪≫
      (residueIso U).symm ≪≫ affineResidueIso S s
  have he : g.toRingHom = e.hom.hom.comp
      (algebraMap A.obj.left q.asIdeal.ResidueField) := by
    apply congrArg CommRingCat.Hom.hom
    change (Scheme.ΓSpecIso (CommRingCat.of A.obj.left)).inv ≫
        ((Spec (CommRingCat.of A.obj.left)).presheaf.germ ⊤ q trivial ≫
          (Spec (CommRingCat.of A.obj.left)).residue q) ≫
          (residueIso U).inv ≫ (affineResidueIso S s).hom =
      CommRingCat.ofHom (algebraMap A.obj.left q.asIdeal.ResidueField) ≫ e.hom
    simp only [Category.assoc]
    exact specSections_evaluation_assoc (T := CommRingCat.of A.obj.left) q
      ((residueIso U).inv ≫ (affineResidueIso S s).hom)
  have hk : RingHom.ker g.toRingHom = q.asIdeal := by
    rw [he, RingHom.ker_comp_of_injective _ e.commRingCatIsoToRingEquiv.injective,
      Ideal.ker_algebraMap_residueField]
  exact congrArg (fun k : A.obj.left →ₐ[Γ(S, ⊤)] (affineBasePoint S s).asIdeal.ResidueField =>
    CommRingCat.ofHom k.toRingHom) (CommAlgCat.Over.Etale.pointMap_ext (affineBasePoint S s) A g hk)

/-- The standard `Spec–Γ` comparison as an arrow of pointed etale algebras. -/
def primePointedSpecSectionsMap [IsAffine S]
    (A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal) :
    A ⟶ affinePrimePointedObject (primePointedSpec A) := by
  letI := sectionsAlgebra (primePointedSpec A)
  refine ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom
    { toRingHom := (Scheme.ΓSpecIso (CommRingCat.of A.obj.left)).inv.hom
      commutes' := fun r => congrArg (fun k => k r)
        (specSections_structure S
          (CommRingCat.ofHom (algebraMap Γ(S, ⊤) A.obj.left))) }) ?_)
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  exact congrArg (fun k => k a) (primePointedSpecSections_augmentation A)

/-- The `Spec–Γ` transpose satisfies the standard section triangle. -/
theorem specSections_transpose_triangle (X : Scheme.{u})
    {T : CommRingCat.{u}} (f : T ⟶ CommRingCat.of Γ(X, ⊤)) :
    (Scheme.ΓSpecIso T).inv ≫ (X.toSpecΓ ≫ Spec.map f).appTop = f := by
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop X,
    ← Scheme.ΓSpecIso_inv_naturality_assoc f]
  simp

/-- The prime selected by residue evaluation is the actual global-coordinate point. -/
theorem sectionPrime_eq_coordinatePoint (U : Elementary S s) :
    sectionPrime U = (affineBasePoint U.obj.toEtale.left U.obj.point).asIdeal := by
  unfold affineBasePoint
  rw [Scheme.toSpecΓ_apply]
  ext a
  change (residueIso U).inv
      (IsLocalRing.residue _ (U.obj.toEtale.left.presheaf.germ ⊤ U.obj.point trivial a)) = 0 ↔
    U.obj.toEtale.left.presheaf.germ ⊤ U.obj.point trivial a ∈ IsLocalRing.maximalIdeal _
  rw [← IsLocalRing.residue_eq_zero_iff]
  constructor
  · intro h
    apply (residueIso U).commRingCatIsoToRingEquiv.symm.injective
    exact h.trans (map_zero _).symm
  · intro h
    rw [h]
    exact map_zero _

/-- The actual transpose of a pointed algebra arrow under the `Spec–Γ` comparison. -/
def primePointedSpecLiftHom [IsAffine S] (U : Elementary S s)
    [IsAffine U.obj.toEtale.left]
    {A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal}
    (f : A ⟶ affinePrimePointedObject U) :
    U.obj.toEtale.left ⟶ Spec (CommRingCat.of A.obj.left) :=
  U.obj.toEtale.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f.hom.left.hom.toRingHom)

/-- The transpose respects the prescribed affine base. -/
theorem primePointedSpecLiftHom_over [IsAffine S] (U : Elementary S s)
    [IsAffine U.obj.toEtale.left]
    {A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal}
    (f : A ⟶ affinePrimePointedObject U) :
    primePointedSpecLiftHom U f ≫ primePointedSpecHom A = U.obj.toEtale.hom := by
  have h : CommRingCat.ofHom (algebraMap Γ(S, ⊤) A.obj.left) ≫
      CommRingCat.ofHom f.hom.left.hom.toRingHom = U.obj.toEtale.hom.appTop := by
    ext r
    exact f.hom.left.hom.commutes r
  unfold primePointedSpecLiftHom primePointedSpecHom
  simp only [Category.assoc]
  rw [← Spec.map_comp_assoc, h, ← Scheme.toSpecΓ_naturality_assoc]
  simp

/-- The transpose preserves the augmentation-kernel point. -/
theorem primePointedSpecLiftHom_point [IsAffine S] (U : Elementary S s)
    [IsAffine U.obj.toEtale.left]
    {A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal}
    (f : A ⟶ affinePrimePointedObject U) :
    primePointedSpecLiftHom U f U.obj.point =
      CommAlgCat.Over.Etale.selectedPoint (affineBasePoint S s) A := by
  apply PrimeSpectrum.ext
  have h := CommAlgCat.Over.Target.kernel_comap f.hom
  rw [affinePrimePointedObject_kernel, sectionPrime_eq_coordinatePoint] at h
  exact h.symm

/-- The triangle equation uses the standard spectrum-section map. -/
theorem primePointedSpecLiftHom_triangle [IsAffine S] (U : Elementary S s)
    [IsAffine U.obj.toEtale.left]
    {A : CommAlgCat.Over.Etale.AtPrime.category (affineBasePoint S s).asIdeal}
    (f : A ⟶ affinePrimePointedObject U) :
    (Scheme.ΓSpecIso (CommRingCat.of A.obj.left)).inv ≫
      (primePointedSpecLiftHom U f).appTop = CommRingCat.ofHom f.hom.left.hom.toRingHom := by
  exact specSections_transpose_triangle U.obj.toEtale.left
    (CommRingCat.ofHom f.hom.left.hom.toRingHom)

/-! ### Actual affine open bases in an arbitrary scheme

The base of these interfaces is the open subscheme itself. In particular none
of them requires the ambient scheme to be affine. A pointed open immersion
also allows shrinking the base, or replacing its coordinates by an isomorphic
scheme, before passing to the ambient neighbourhood category.
-/

/-- Extend an elementary neighbourhood along an actual pointed open immersion.
The structure morphism is composition, rather than a chosen affine model. -/
def alongOpenImmersion {T : Scheme.{u}} {t : T} (j : T ⟶ S)
    [IsOpenImmersion j] (h : j t = s) (U : Elementary T t) : Elementary S s := by
  letI : Etale U.obj.toEtale.hom := U.obj.toEtale.prop
  refine Elementary.of (EtaleNeighborhood.of
    (Scheme.Etale.mk (U.obj.toEtale.hom ≫ j)) U.obj.point ?_) ?_
  · exact (congrArg j U.obj.map_point).trans h
  · change IsIso ((U.obj.toEtale.hom ≫ j).residueFieldMap U.obj.point)
    rw [Scheme.residueFieldMap_comp]
    letI : IsIso (U.obj.toEtale.hom.residueFieldMap U.obj.point) := U.property
    infer_instance

/-- Extension along an open immersion preserves the underlying affine scheme. -/
instance alongOpenImmersion_isAffine {T : Scheme.{u}} {t : T} (j : T ⟶ S)
    [IsOpenImmersion j] (h : j t = s) (U : Elementary T t)
    [IsAffine U.obj.toEtale.left] :
    IsAffine (alongOpenImmersion j h U).obj.toEtale.left := by
  change IsAffine U.obj.toEtale.left
  infer_instance

/-- Extend a pointed transition along the same open immersion. -/
def alongOpenImmersionMap {T : Scheme.{u}} {t : T} (j : T ⟶ S)
    [IsOpenImmersion j] (h : j t = s) {U V : Elementary T t} (f : U ⟶ V) :
    alongOpenImmersion j h U ⟶ alongOpenImmersion j h V := by
  refine ObjectProperty.homMk (EtaleNeighborhood.Hom.of
    (MorphismProperty.Over.homMk (EtaleNeighborhood.Hom.toEtaleHom f.hom).left ?_) ?_)
  · change (EtaleNeighborhood.Hom.toEtaleHom f.hom).left ≫
      (V.obj.toEtale.hom ≫ j) = U.obj.toEtale.hom ≫ j
    rw [← Category.assoc]
    exact congrArg (fun g : U.obj.toEtale.left ⟶ T => g ≫ j)
      (EtaleNeighborhood.Hom.toEtaleHom f.hom).w
  · exact EtaleNeighborhood.Hom.map_point f.hom

/-- A transition from a smaller base to an ambient neighbourhood. The supplied
map is the actual scheme map, with its structural square and selected point
specified. This includes shrinking an affine base and changing coordinates. -/
def alongOpenImmersionTransition {T : Scheme.{u}} {t : T} (j : T ⟶ S)
    [IsOpenImmersion j] (h : j t = s) (U : Elementary T t) (V : Elementary S s)
    (f : U.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (w : f ≫ V.obj.toEtale.hom = U.obj.toEtale.hom ≫ j)
    (hp : f U.obj.point = V.obj.point) : alongOpenImmersion j h U ⟶ V :=
  ObjectProperty.homMk (EtaleNeighborhood.Hom.of (MorphismProperty.Over.homMk f w) hp)

/-- The transition across bases acts on sections by the given scheme map. -/
theorem alongOpenImmersionTransition_appTop {T : Scheme.{u}} {t : T}
    (j : T ⟶ S) [IsOpenImmersion j] (h : j t = s)
    (U : Elementary T t) (V : Elementary S s)
    (f : U.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (w : f ≫ V.obj.toEtale.hom = U.obj.toEtale.hom ≫ j)
    (hp : f U.obj.point = V.obj.point) :
    (EtaleNeighborhood.Hom.toEtaleHom
      (alongOpenImmersionTransition j h U V f w hp).hom).left.appTop = f.appTop := rfl

/-- Shrink an actual affine base using the restriction morphism fixed by
inclusion of opens. No lift, affine model, or isomorphism is supplied. -/
abbrev affineOpenShrink (O P : S.affineOpens) (e : P.1 ≤ O.1)
    (hs : s ∈ P.1) (U : Elementary P.1.toScheme ⟨s, hs⟩) :
    Elementary O.1.toScheme ⟨s, e hs⟩ :=
  alongOpenImmersion (S.homOfLE e) (S.homOfLE_apply' e s hs) U

/-- The coordinate prime contracts along the actual section pullback. -/
theorem affineBasePoint_comap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (h : f x = y) :
    (affineBasePoint Y y).asIdeal =
      Ideal.comap f.appTop.hom (affineBasePoint X x).asIdeal := by
  subst y
  have he := congrArg (fun g : X ⟶ Spec Γ(Y, ⊤) => g x)
    (Scheme.toSpecΓ_naturality f)
  exact congrArg PrimeSpectrum.asIdeal he

/-- The localization transition for shrinking an actual affine base. Its
prime contraction follows from naturality, rather than being input data. -/
def affineOpenRestrictionLocalization (O P : S.affineOpens) (e : P.1 ≤ O.1)
    (hs : s ∈ P.1) :
    Localization.AtPrime (affineBasePoint O.1.toScheme ⟨s, e hs⟩).asIdeal →+*
      Localization.AtPrime (affineBasePoint P.1.toScheme ⟨s, hs⟩).asIdeal :=
  affineCoordinateLocalizationMap (S.homOfLE e) ⟨s, hs⟩ ⟨s, e hs⟩
    (S.homOfLE_apply' e s hs)
    (affineBasePoint_comap (S.homOfLE e) _ _ (S.homOfLE_apply' e s hs))

/-- An elementary neighbourhood over an actual affine open neighbourhood of
`s`, regarded as an elementary neighbourhood of the original scheme. -/
abbrev affineOpenNeighborhood (O : S.affineOpens) (hs : s ∈ O.1)
    (U : Elementary O.1.toScheme ⟨s, hs⟩) : Elementary S s :=
  alongOpenImmersion O.1.ι rfl U

/-- Pointed-etale coordinates over an actual affine open base. -/
abbrev affineOpenPointedObject (O : S.affineOpens) (hs : s ∈ O.1)
    (U : Elementary O.1.toScheme ⟨s, hs⟩) [IsAffine U.obj.toEtale.left] :=
  affinePointedObject U

/-- Prime coordinates over an actual affine open base. -/
abbrev affineOpenPrimePointedObject (O : S.affineOpens) (hs : s ∈ O.1)
    (U : Elementary O.1.toScheme ⟨s, hs⟩) [IsAffine U.obj.toEtale.left] :=
  affinePrimePointedObject U

/-- A transition over the chosen affine open acts by actual section pullback. -/
abbrev affineOpenPrimePointedMap (O : S.affineOpens) (hs : s ∈ O.1)
    {U V : Elementary O.1.toScheme ⟨s, hs⟩}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V) :=
  affinePrimePointedMap f

/-- The fixed localization comparison followed by the canonical open-subscheme
stalk comparison. Its target is the stalk of the arbitrary ambient scheme. -/
def affineOpenLocalizationToStalk (O : S.affineOpens) (hs : s ∈ O.1) :
    CommRingCat.of (Localization.AtPrime
      (affineBasePoint O.1.toScheme ⟨s, hs⟩).asIdeal) ⟶ S.presheaf.stalk s :=
  affineLocalizationToStalk O.1.toScheme ⟨s, hs⟩ ≫ (O.1.stalkIso ⟨s, hs⟩).hom

/-- Invertibility here uses only the existing, proved affine comparison and
open restriction isomorphisms. -/
instance affineOpenLocalizationToStalk_isIso (O : S.affineOpens) (hs : s ∈ O.1) :
    IsIso (affineOpenLocalizationToStalk O hs) := by
  unfold affineOpenLocalizationToStalk
  infer_instance

/-- A section is sent to its actual germ, transported from the open subscheme. -/
theorem affineOpenLocalizationToStalk_algebraMap (O : S.affineOpens)
    (hs : s ∈ O.1) (a : Γ(O.1.toScheme, ⊤)) :
    affineOpenLocalizationToStalk O hs
      (algebraMap _ (Localization.AtPrime
        (affineBasePoint O.1.toScheme ⟨s, hs⟩).asIdeal) a) =
      (O.1.stalkIso ⟨s, hs⟩).hom
        (O.1.toScheme.presheaf.germ ⊤ ⟨s, hs⟩ trivial a) := by
  change (O.1.stalkIso ⟨s, hs⟩).hom
    (affineLocalizationToStalk O.1.toScheme ⟨s, hs⟩
      (algebraMap _ (Localization.AtPrime
        (affineBasePoint O.1.toScheme ⟨s, hs⟩).asIdeal) a)) = _
  rw [affineLocalizationToStalk_algebraMap]

/-! ### Affine charts with a common ambient stalk

An open elementary neighbourhood can serve as an affine chart. Keeping all
such charts as indices avoids choosing a representative affine neighbourhood.
-/

/-- The pointed stalk map of an open chart is the actual open-immersion map. -/
abbrev chartStalkMap (B : Elementary S s) :
    S.presheaf.stalk s ⟶ B.obj.toEtale.left.presheaf.stalk B.obj.point :=
  pointedStalkMap B.obj.toEtale.hom B.obj.point s B.obj.map_point

instance chartStalkMap_isIso (B : Elementary S s)
    [IsOpenImmersion B.obj.toEtale.hom] : IsIso (chartStalkMap B) := by
  unfold chartStalkMap pointedStalkMap
  infer_instance

/-- The inverse of the canonical open-chart stalk map is local. -/
instance chartStalkMap_inv_isLocalHom (B : Elementary S s)
    [IsOpenImmersion B.obj.toEtale.hom] : IsLocalHom (inv (chartStalkMap B)).hom :=
  IsLocalHom.of_surjective _
    (ConcreteCategory.bijective_of_isIso (inv (chartStalkMap B))).surjective

/-- Sections of an open chart map to the ambient stalk by their actual germs.
Only the proved open-immersion stalk isomorphism is inverted. -/
def chartGerm (B : Elementary S s) [IsOpenImmersion B.obj.toEtale.hom] :
    Γ(B.obj.toEtale.left, ⊤) ⟶ S.presheaf.stalk s :=
  B.obj.toEtale.left.presheaf.germ ⊤ B.obj.point trivial ≫ inv (chartStalkMap B)

/-- Pointed stalk maps commute with residue maps, including point transport. -/
theorem pointedStalkMap_residue {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (h : f x = y) :
    Y.residue y ≫ pointedResidueMap f x y h =
      pointedStalkMap f x y h ≫ X.residue x := by
  subst y
  simpa [pointedStalkMap, pointedResidueMap] using residue_residueFieldMap f x

/-- Inverting the actual chart stalk map induces the inverse of its actual
residue map, including transport of the selected point. -/
theorem chartStalkMap_inv_residue (B : Elementary S s)
    [IsOpenImmersion B.obj.toEtale.hom] (z : B.obj.toEtale.left.residueField B.obj.point) :
    IsLocalRing.ResidueField.map (inv (chartStalkMap B)).hom z = (residueIso B).inv z := by
  have h := pointedStalkMap_residue B.obj.toEtale.hom B.obj.point s B.obj.map_point
  change S.residue s ≫ (residueIso B).hom =
    chartStalkMap B ≫ B.obj.toEtale.left.residue B.obj.point at h
  have hi : inv (chartStalkMap B) ≫ S.residue s =
      B.obj.toEtale.left.residue B.obj.point ≫ (residueIso B).inv := by
    apply (cancel_mono (residueIso B).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h]
    simp
  obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective
    (R := B.obj.toEtale.left.presheaf.stalk B.obj.point) z
  rw [IsLocalRing.ResidueField.map_residue]
  exact congrArg (fun q => q w) hi

/-- Evaluation of a chart germ is the previously constructed residue point. -/
theorem chartGerm_residue (B : Elementary S s)
    [IsOpenImmersion B.obj.toEtale.hom] :
    chartGerm B ≫ S.residue s = residuePoint B := by
  apply (cancel_mono (residueIso B).hom).1
  have h := pointedStalkMap_residue B.obj.toEtale.hom B.obj.point s B.obj.map_point
  change S.residue s ≫ (residueIso B).hom = chartStalkMap B ≫ _ at h
  simp only [chartGerm, residuePoint, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  simp
  rfl

/-- Structural sections have the same germ in every open chart. -/
theorem chartGerm_structure (B : Elementary S s)
    [IsOpenImmersion B.obj.toEtale.hom] :
    B.obj.toEtale.hom.appTop ≫ chartGerm B = S.presheaf.germ ⊤ s trivial := by
  have h := pointedStalkMap_germ B.obj.toEtale.hom B.obj.point s B.obj.map_point
  change S.presheaf.germ ⊤ s trivial ≫ chartStalkMap B =
    B.obj.toEtale.hom.appTop ≫ B.obj.toEtale.left.presheaf.germ ⊤ B.obj.point trivial at h
  simp only [chartGerm, ← Category.assoc]
  rw [← h]
  simp

/-- Pointed stalk maps respect composition. -/
theorem pointedStalkMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) (y : Y) (z : Z) (h : f x = y) (k : g y = z) :
    pointedStalkMap (f ≫ g) x z ((congrArg g h).trans k) =
      pointedStalkMap g y z k ≫ pointedStalkMap f x y h := by
  subst y
  subst z
  simp [pointedStalkMap, Scheme.Hom.stalkMap_comp]

/-- Pointed stalk maps do not depend on the proof of the point equation. -/
theorem pointedStalkMap_congr {X Y : Scheme.{u}} (f g : X ⟶ Y) (e : f = g)
    (x : X) (y : Y) (hf : f x = y) (hg : g x = y) :
    pointedStalkMap f x y hf = pointedStalkMap g x y hg := by
  subst g
  rfl

/-- The open-chart stalk maps commute with every pointed chart transition. -/
theorem chartStalkMap_transition {B C : Elementary S s} (f : B ⟶ C) :
    chartStalkMap B = chartStalkMap C ≫
      pointedStalkMap (EtaleNeighborhood.Hom.toEtaleHom f.hom).left B.obj.point C.obj.point
        (EtaleNeighborhood.Hom.map_point f.hom) := by
  have h := pointedStalkMap_comp (EtaleNeighborhood.Hom.toEtaleHom f.hom).left C.obj.toEtale.hom
    B.obj.point C.obj.point s (EtaleNeighborhood.Hom.map_point f.hom) C.obj.map_point
  have hw := (EtaleNeighborhood.Hom.toEtaleHom f.hom).w
  have hc := pointedStalkMap_congr _ _ hw B.obj.point s
    ((congrArg C.obj.toEtale.hom (EtaleNeighborhood.Hom.map_point f.hom)).trans
      C.obj.map_point) B.obj.map_point
  exact hc.symm.trans h

/-- Actual germs are natural when the open chart is shrunk or its coordinates
are replaced by an isomorphic chart. -/
theorem chartGerm_naturality {B C : Elementary S s}
    [IsOpenImmersion B.obj.toEtale.hom] [IsOpenImmersion C.obj.toEtale.hom]
    (f : B ⟶ C) :
    (EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop ≫ chartGerm B = chartGerm C := by
  apply (cancel_mono (chartStalkMap B)).1
  simp only [chartGerm, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [chartStalkMap_transition f]
  simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  exact (pointedStalkMap_germ (EtaleNeighborhood.Hom.toEtaleHom f.hom).left
    B.obj.point C.obj.point (EtaleNeighborhood.Hom.map_point f.hom)).symm

/-- The actual affine open, as a pointed open chart of the ambient scheme. -/
def affineOpenChart (O : S.affineOpens) (hs : s ∈ O.1) : Elementary S s :=
  Elementary.of (EtaleNeighborhood.of (Scheme.Etale.mk O.1.ι) ⟨s, hs⟩ rfl)
    (by change IsIso (O.1.ι.residueFieldMap ⟨s, hs⟩); infer_instance)

instance affineOpenChart_isAffine (O : S.affineOpens) (hs : s ∈ O.1) :
    IsAffine (affineOpenChart O hs).obj.toEtale.left := by
  change IsAffine O.1.toScheme
  infer_instance

instance affineOpenChart_isOpenImmersion (O : S.affineOpens) (hs : s ∈ O.1) :
    IsOpenImmersion (affineOpenChart O hs).obj.toEtale.hom := by
  change IsOpenImmersion O.1.ι
  infer_instance

/-- The map of chart indices induced by inclusion of affine opens. -/
def affineOpenChartRestriction (O P : S.affineOpens) (e : P.1 ≤ O.1)
    (hs : s ∈ P.1) : affineOpenChart P hs ⟶ affineOpenChart O (e hs) :=
  ObjectProperty.homMk (EtaleNeighborhood.Hom.of
    (MorphismProperty.Over.homMk (S.homOfLE e) (by
      change S.homOfLE e ≫ O.1.ι = P.1.ι
      simp))
    (S.homOfLE_apply' e s hs))

/-- The residue isomorphism of a composite neighbourhood is the composite of
its actual pointed residue maps. -/
theorem alongOpenImmersion_residueIso {T : Scheme.{u}} {t : T} (j : T ⟶ S)
    [IsOpenImmersion j] (h : j t = s) (U : Elementary T t) :
    (residueIso (alongOpenImmersion j h U)).hom =
      pointedResidueMap j t s h ≫ (residueIso U).hom := by
  change pointedResidueMap (U.obj.toEtale.hom ≫ j) U.obj.point s
      ((congrArg j U.obj.map_point).trans h) =
    pointedResidueMap j t s h ≫
      pointedResidueMap U.obj.toEtale.hom U.obj.point t U.obj.map_point
  exact pointedResidueMap_comp U.obj.toEtale.hom j U.obj.point t s U.obj.map_point h

/-- The ambient residue point of a stage is its chart residue point followed
by the unique inverse of the chart's structural residue isomorphism. -/
theorem chartResiduePoint (B : Elementary S s) [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) :
    residuePoint (alongOpenImmersion B.obj.toEtale.hom B.obj.map_point U) =
      residuePoint U ≫ (residueIso B).inv := by
  apply (cancel_mono
    (residueIso (alongOpenImmersion B.obj.toEtale.hom B.obj.map_point U)).hom).1
  calc
    _ = U.obj.toEtale.left.Γevaluation U.obj.point := by
      simp [residuePoint]
      rfl
    _ = _ := by
      rw [alongOpenImmersion_residueIso]
      change _ = (residuePoint U ≫ (residueIso B).inv) ≫
        ((residueIso B).hom ≫ (residueIso U).hom)
      simp [residuePoint]

/-- Etaleness of the section algebra on an affine elementary neighbourhood. -/
theorem affineSections_etale [IsAffine S] (U : Elementary S s)
    [IsAffine U.obj.toEtale.left] :
    letI := sectionsAlgebra U
    Algebra.Etale Γ(S, ⊤) Γ(U.obj.toEtale.left, ⊤) := by
  letI := sectionsAlgebra U
  letI : Etale U.obj.toEtale.hom := U.obj.toEtale.prop
  apply RingHom.etale_algebraMap.mp
  change RingHom.Etale U.obj.toEtale.hom.appTop.hom
  simpa only [Scheme.Hom.appLE_eq_app] using
    U.obj.toEtale.hom.etale_appLE (U := ⊤) (isAffineOpen_top S)
      (V := U.obj.toEtale.hom ⁻¹ᵁ ⊤) (isAffineOpen_top U.obj.toEtale.left) le_rfl

/-- A pointed square over a chart transition gives an actual transition of
ambient elementary neighbourhoods. -/
def chartNeighborhoodTransition {B C : Elementary S s} (f : B ⟶ C)
    [IsOpenImmersion B.obj.toEtale.hom] [IsOpenImmersion C.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point)
    (V : Elementary C.obj.toEtale.left C.obj.point)
    (g : U.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (w : g ≫ V.obj.toEtale.hom =
      U.obj.toEtale.hom ≫ (EtaleNeighborhood.Hom.toEtaleHom f.hom).left)
    (hp : g U.obj.point = V.obj.point) :
    alongOpenImmersion B.obj.toEtale.hom B.obj.map_point U ⟶
      alongOpenImmersion C.obj.toEtale.hom C.obj.map_point V := by
  refine ObjectProperty.homMk (EtaleNeighborhood.Hom.of
    (MorphismProperty.Over.homMk g ?_) hp)
  change g ≫ (V.obj.toEtale.hom ≫ C.obj.toEtale.hom) =
    U.obj.toEtale.hom ≫ B.obj.toEtale.hom
  have hw : (EtaleNeighborhood.Hom.toEtaleHom f.hom).left ≫ C.obj.toEtale.hom =
      B.obj.toEtale.hom := (EtaleNeighborhood.Hom.toEtaleHom f.hom).w
  rw [← Category.assoc, w, Category.assoc, hw]

/-- Cross-chart transitions act on sections by the specified scheme map. -/
theorem chartNeighborhoodTransition_appTop {B C : Elementary S s} (f : B ⟶ C)
    [IsOpenImmersion B.obj.toEtale.hom] [IsOpenImmersion C.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point)
    (V : Elementary C.obj.toEtale.left C.obj.point)
    (g : U.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (w : g ≫ V.obj.toEtale.hom =
      U.obj.toEtale.hom ≫ (EtaleNeighborhood.Hom.toEtaleHom f.hom).left)
    (hp : g U.obj.point = V.obj.point) :
    (EtaleNeighborhood.Hom.toEtaleHom
      (chartNeighborhoodTransition f U V g w hp).hom).left.appTop = g.appTop := rfl

/-- Restrict the source of a neighbourhood along an actual pointed open
immersion. This also implements replacement by isomorphic coordinates. -/
def restrictSource (U : Elementary S s) {Y : Scheme.{u}} (j : Y ⟶ U.obj.toEtale.left)
    [IsOpenImmersion j] (y : Y) (hy : j y = U.obj.point) : Elementary S s := by
  letI : Etale U.obj.toEtale.hom := U.obj.toEtale.prop
  refine Elementary.of (EtaleNeighborhood.of
    (Scheme.Etale.mk (j ≫ U.obj.toEtale.hom)) y
    ((congrArg U.obj.toEtale.hom hy).trans U.obj.map_point)) ?_
  change IsIso ((j ≫ U.obj.toEtale.hom).residueFieldMap y)
  rw [Scheme.residueFieldMap_comp]
  haveI hj : IsIso (U.obj.toEtale.hom.residueFieldMap (j y)) := by
    rw [hy]
    exact U.property
  infer_instance

/-- The source restriction has its actual open inclusion as transition. -/
def restrictSourceMap (U : Elementary S s) {Y : Scheme.{u}}
    (j : Y ⟶ U.obj.toEtale.left) [IsOpenImmersion j] (y : Y)
    (hy : j y = U.obj.point) : restrictSource U j y hy ⟶ U :=
  ObjectProperty.homMk (EtaleNeighborhood.Hom.of
    (MorphismProperty.Over.homMk j rfl) hy)

/-- Source restrictions act on sections by the actual open-immersion pullback. -/
theorem restrictSourceMap_appTop (U : Elementary S s) {Y : Scheme.{u}}
    (j : Y ⟶ U.obj.toEtale.left) [IsOpenImmersion j] (y : Y)
    (hy : j y = U.obj.point) :
    (EtaleNeighborhood.Hom.toEtaleHom (restrictSourceMap U j y hy).hom).left.appTop =
      j.appTop := rfl

/-- Shrinking to a specified affine open containing the selected point. -/
abbrev affineSourceShrink (U : Elementary S s) (O : U.obj.toEtale.left.affineOpens)
    (hu : U.obj.point ∈ O.1) : Elementary S s :=
  restrictSource U O.1.ι ⟨U.obj.point, hu⟩ rfl

instance affineSourceShrink_isAffine (U : Elementary S s)
    (O : U.obj.toEtale.left.affineOpens) (hu : U.obj.point ∈ O.1) :
    IsAffine (affineSourceShrink U O hu).obj.toEtale.left := by
  change IsAffine O.1.toScheme
  infer_instance

/-! ## Compatibility interfaces for an actual affine open of an arbitrary base

These wrappers retain the `S.Opens` interface while delegating the canonical
construction to the pointed open-immersion primitives above.
-/

namespace AffineOpen

variable {S : Scheme.{u}} {s : S} (W : S.Opens) [IsAffine W] (hs : s ∈ W)

/-- The specified point viewed in the actual open subscheme. -/
abbrev point : W := ⟨s, hs⟩

/-- The elementary neighbourhood over the ambient scheme, obtained by composing
with the actual open immersion. -/
abbrev ambient (U : Elementary W (point W hs)) : Elementary S s :=
  alongOpenImmersion W.ι rfl U

/-- An ambient elementary neighbourhood whose specified structure map factors
through `W` is an elementary neighbourhood of that actual open subscheme. -/
def ofFactorization (U : Elementary S s)
    (g : U.obj.toEtale.left ⟶ W) (hg : g ≫ W.ι = U.obj.toEtale.hom) :
    Elementary W (point W hs) := by
  letI : Etale (g ≫ W.ι) := hg.symm ▸ U.obj.toEtale.prop
  letI : Etale g := Etale.of_comp g W.ι
  refine Elementary.of (EtaleNeighborhood.of (Scheme.Etale.mk g) U.obj.point ?_) ?_
  · apply Subtype.ext
    change (g ≫ W.ι) U.obj.point = s
    rw [hg]
    exact U.obj.map_point
  · change IsIso (g.residueFieldMap U.obj.point)
    letI : IsIso (U.obj.toEtale.hom.residueFieldMap U.obj.point) := U.property
    have hcomp : IsIso ((g ≫ W.ι).residueFieldMap U.obj.point) := by
      rw [hg]
      infer_instance
    rw [Scheme.residueFieldMap_comp] at hcomp
    letI := hcomp
    exact IsIso.of_isIso_comp_left
      (W.ι.residueFieldMap (g U.obj.point)) (g.residueFieldMap U.obj.point)

/-- A transition between neighbourhoods in different affine opens. The supplied
map is a scheme map with the actual triangle and pointedness equations. -/
def ambientMap {W' : S.Opens} [IsAffine W'] {hs' : s ∈ W'}
    {U : Elementary W (point W hs)} {V : Elementary W' (point W' hs')}
    (f : U.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (hf : f ≫ V.obj.toEtale.hom ≫ W'.ι = U.obj.toEtale.hom ≫ W.ι)
    (hp : f U.obj.point = V.obj.point) : ambient W hs U ⟶ ambient W' hs' V :=
  ObjectProperty.homMk (EtaleNeighborhood.Hom.of
    ((Scheme.Etale.forgetFullyFaithful S).preimage (Over.homMk f hf)) hp)

/-- The coordinate transition across base opens is pullback on sections. -/
def sectionMap {W' : S.Opens} [IsAffine W'] {hs' : s ∈ W'}
    {U : Elementary W (point W hs)} {V : Elementary W' (point W' hs')}
    (f : U.obj.toEtale.left ⟶ V.obj.toEtale.left) :
    Γ(V.obj.toEtale.left, ⊤) →+* Γ(U.obj.toEtale.left, ⊤) := f.appTop.hom

/-- Actual germs give the prime-localized coordinate transition across opens. -/
def localizationMap {W' : S.Opens} [IsAffine W'] {hs' : s ∈ W'}
    {U : Elementary W (point W hs)} {V : Elementary W' (point W' hs')}
    (f : U.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (hf : f ≫ V.obj.toEtale.hom ≫ W'.ι = U.obj.toEtale.hom ≫ W.ι)
    (hp : f U.obj.point = V.obj.point) :
    Localization.AtPrime (sectionPrime (ambient W' hs' V)) →+*
      Localization.AtPrime (sectionPrime (ambient W hs U)) :=
  sectionLocalizationMap (ambientMap W hs f hf hp)

/-- The transition across opens agrees with the actual localized germs. -/
theorem localizationMap_germ {W' : S.Opens} [IsAffine W'] {hs' : s ∈ W'}
    {U : Elementary W (point W hs)} {V : Elementary W' (point W' hs')}
    (f : U.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (hf : f ≫ V.obj.toEtale.hom ≫ W'.ι = U.obj.toEtale.hom ≫ W.ι)
    (hp : f U.obj.point = V.obj.point) :
    (localizedGerm (ambient W hs U)).comp (localizationMap W hs f hf hp) =
      (pointedStalkMap f U.obj.point V.obj.point hp).hom.comp
        (localizedGerm (ambient W' hs' V)) :=
  localizedGerm_naturality (ambientMap W hs f hf hp)

/-- Pointed-etale coordinates over the section ring of the chosen affine open. -/
abbrev pointedObject (U : Elementary W (point W hs)) [IsAffine U.obj.toEtale.left] :=
  affinePointedObject U

/-- Prime-indexed coordinates use the prime of the specified point of `W`. -/
abbrev primePointedObject (U : Elementary W (point W hs))
    [IsAffine U.obj.toEtale.left] := affinePrimePointedObject U

/-- Within one affine base neighbourhood, transitions are actual pullbacks. -/
abbrev pointedMap {U V : Elementary W (point W hs)}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V) :=
  affinePointedMap f

/-- The prime-indexed version of the actual transition. -/
abbrev primePointedMap {U V : Elementary W (point W hs)}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V) :=
  affinePrimePointedMap f

/-- The fixed affine localization comparison followed by the inverse of the
actual restriction map on stalks. -/
def localizationToStalk :
    CommRingCat.of (Localization.AtPrime (affineBasePoint W (point W hs)).asIdeal) ⟶
      S.presheaf.stalk s :=
  affineLocalizationToStalk W (point W hs) ≫ inv (W.ι.stalkMap (point W hs))

instance localizationToStalk_isIso : IsIso (localizationToStalk W hs) := by
  dsimp [localizationToStalk]
  infer_instance

/-- A coordinate section maps to its actual germ in the ambient stalk. -/
theorem localizationToStalk_algebraMap (a : Γ(W, ⊤)) :
    localizationToStalk W hs
      (algebraMap Γ(W, ⊤)
        (Localization.AtPrime (affineBasePoint W (point W hs)).asIdeal) a) =
      inv (W.ι.stalkMap (point W hs))
        (W.toScheme.presheaf.germ ⊤ (point W hs) trivial a) := by
  change inv (W.ι.stalkMap (point W hs))
    (affineLocalizationToStalk W (point W hs)
      (algebraMap Γ(W, ⊤) _ a)) = _
  rw [affineLocalizationToStalk_algebraMap]

/-- Ambient structural sections map to their actual germs. -/
theorem localizationToStalk_restriction (a : Γ(S, ⊤)) :
    localizationToStalk W hs
      (algebraMap Γ(W, ⊤)
        (Localization.AtPrime (affineBasePoint W (point W hs)).asIdeal)
          (W.ι.appTop a)) = S.presheaf.germ ⊤ s trivial a := by
  rw [localizationToStalk_algebraMap]
  have h : S.presheaf.germ ⊤ s trivial ≫ W.ι.stalkMap (point W hs) =
      W.ι.appTop ≫ W.toScheme.presheaf.germ ⊤ (point W hs) trivial := by
    simpa [pointedStalkMap] using
      pointedStalkMap_germ W.ι (point W hs) s rfl
  have hh := congrArg (fun f => f ≫ inv (W.ι.stalkMap (point W hs))) h
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hh
  exact congrArg (fun f => f a) hh.symm

end AffineOpen

end

end AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary
