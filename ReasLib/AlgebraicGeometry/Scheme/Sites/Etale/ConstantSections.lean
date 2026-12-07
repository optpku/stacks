module

public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.Small

variable {R : CommRingCat} [hR : Fact (IsField R)] (V : (Spec R).Etale)

include hR
/-- An affine étale scheme over a field has a reduced Artinian coordinate ring. -/
theorem affineEtaleOverField_reduced_artinian (S : CommRingCat)
    (f : Spec S ⟶ Spec R) [Etale f] :
    _root_.IsReduced S ∧ IsArtinianRing S := by
  letI := hR.out.toField
  let φ : R ⟶ S := Spec.preimage f
  have hφ : φ.hom.Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    simpa [φ] using (inferInstance : Etale f)
  letI := φ.hom.toAlgebra
  letI : Algebra.Etale R S := hφ.toAlgebra
  letI : Module.Finite R S :=
    Algebra.FormallyUnramified.finite_of_free (R := R) (S := S)
  exact ⟨Algebra.FormallyUnramified.isReduced_of_field R S,
    isArtinian_of_tower R inferInstance⟩

variable [HasSheafify (Spec R).smallEtaleTopology AddCommGrpCat.{u}]

/-- A residue-field point of an étale scheme over a field is an open immersion. -/
theorem residuePoint_isOpenImmersion (point : V.left) :
    IsOpenImmersion (V.left.fromSpecResidueField point) := by
  have hlocal (i : V.left.affineCover.I₀) :=
    affineEtaleOverField_reduced_artinian
      (Γ(V.left.affineCover.X i, ⊤))
      ((V.left.affineCover.X i).isoSpec.inv ≫ V.left.affineCover.f i ≫ V.hom)
  haveI : IsReduced V.left := by
    apply (IsReduced.iff_of_openCover V.left V.left.affineCover).mpr
    intro i
    haveI : IsReduced (Spec Γ(V.left.affineCover.X i, ⊤)) :=
      (affine_isReduced_iff _).mpr (hlocal i).1
    exact isReduced_of_isOpenImmersion (V.left.affineCover.X i).isoSpec.hom
  haveI : IsLocallyArtinian V.left := by
    apply (isLocallyArtinian_iff_openCover V.left.affineCover).mpr
    intro i
    haveI : IsLocallyArtinian (Spec Γ(V.left.affineCover.X i, ⊤)) :=
      Scheme.isLocallyArtinianScheme_Spec.mpr (hlocal i).2
    exact IsLocallyArtinian.of_isImmersion (V.left.affineCover.X i).isoSpec.hom
  let U : V.left.Opens := ⟨{point}, isOpen_discrete _⟩
  let g := V.left.fromSpecResidueField point
  haveI : IsClosedImmersion g :=
    isClosed_singleton_iff_isClosedImmersion.mp (isClosed_discrete _)
  let l : Spec (V.left.residueField point) ⟶ U :=
    IsOpenImmersion.lift U.ι g (by
      simpa [g, Scheme.range_fromSpecResidueField, U] using
        (show ({point} : Set V.left) ⊆ {point} from Set.Subset.refl _))
  have hl : l ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion (l ≫ U.ι) := hl.symm ▸ inferInstance
  haveI : IsClosedImmersion l := IsClosedImmersion.of_comp l U.ι
  haveI : Surjective l := ⟨by
    intro x
    refine ⟨IsLocalRing.closedPoint (V.left.residueField point), ?_⟩
    apply Subtype.ext
    change U.ι (l (IsLocalRing.closedPoint (V.left.residueField point))) = x.val
    rw [← Scheme.Hom.comp_apply, hl]
    exact (Scheme.fromSpecResidueField_apply _ _).trans
      (Set.mem_singleton_iff.mp x.property).symm⟩
  haveI : IsIso l := isIso_of_isClosedImmersion_of_surjective l
  have hopen : IsOpenImmersion g :=
    (congrArg (fun f : Spec (V.left.residueField point) ⟶ V.left =>
      IsOpenImmersion f) hl).mp (inferInstance : IsOpenImmersion (l ≫ U.ι))
  exact hopen

/-- The étale object over `Spec K` represented by the residue field at `point`. -/
noncomputable def residuePointObject (point : V.left) : (Spec R).Etale :=
  -- Local instance justification (proof-local temporary data): expose this field-specific open immersion to compose its étale structure with V.hom.
  letI : IsOpenImmersion (V.left.fromSpecResidueField point) :=
    residuePoint_isOpenImmersion V point
  Etale.mk (V.left.fromSpecResidueField point ≫ V.hom)

/-- The canonical arrow from a residue-point object back to the original étale object. -/
noncomputable def residuePointInclusion (point : V.left) :
    residuePointObject V point ⟶ V :=
  MorphismProperty.Over.homMk (V.left.fromSpecResidueField point) (by
    dsimp [residuePointObject]
    rfl)

/-- The residue-point arrows form a covering family in the small étale topology. -/
theorem residuePointCover :
    Sieve.ofArrows (fun point : V.left => residuePointObject V point)
        (residuePointInclusion V) ∈
      (Spec R).smallEtaleTopology V := by
  rw [ofArrows_mem_smallEtaleTopology_iff]
  apply Set.eq_univ_of_forall
  intro point
  refine Set.mem_iUnion.mpr ⟨point, ?_⟩
  change point ∈ Set.range (V.left.fromSpecResidueField point)
  exact ⟨IsLocalRing.closedPoint (V.left.residueField point),
    Scheme.fromSpecResidueField_apply _ _⟩

/-- Evaluation of a function-valued section at a residue-point object. -/
private def pointValue (point : V.left) :
    AddCommGrpCat.of (V.left → ULift.{u} ℤ) ⟶
      ((constantSheaf (Spec R).smallEtaleTopology
          AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).1.obj
        (op (residuePointObject V point)) :=
  AddCommGrpCat.ofHom
      (Pi.evalAddMonoidHom (fun _ : V.left => ULift.{u} ℤ) point) ≫
    (toSheafify (Spec R).smallEtaleTopology
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app
      (op (residuePointObject V point))

/-- Evaluations at residue points agree on every overlap above the base object. -/
private theorem pointValuesCompatible :
    ∀ ⦃W : (Spec R).Etale⦄ ⦃p q : V.left⦄
      (a : W ⟶ residuePointObject V p) (b : W ⟶ residuePointObject V q),
      a ≫ residuePointInclusion V p = b ≫ residuePointInclusion V q →
        pointValue V p ≫
            ((constantSheaf (Spec R).smallEtaleTopology
                AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).1.map a.op =
          pointValue V q ≫
            ((constantSheaf (Spec R).smallEtaleTopology
                AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).1.map b.op := by
  intro W p q a b h
  let F := ((constantSheaf (Spec R).smallEtaleTopology
    AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))
  cases isEmpty_or_nonempty W.left with
  | inl hW =>
    letI := hW
    have hcover : Sieve.ofArrows (fun i : Empty => nomatch i)
        (fun i : Empty => nomatch i) ∈ (Spec R).smallEtaleTopology W := by
      rw [ofArrows_mem_smallEtaleTopology_iff]
      ext w
      exact isEmptyElim w
    apply F.property.hom_ext_ofArrows _ hcover
    intro i
    exact i.elim
  | inr hW =>
    obtain ⟨w⟩ := hW
    have hpq : p = q := by
      have h' := congrArg (fun g : W ⟶ V => g.left w) h
      change V.left.fromSpecResidueField p (a.left w) =
        V.left.fromSpecResidueField q (b.left w) at h'
      simpa only [Scheme.fromSpecResidueField_apply] using h'
    subst q
    dsimp only [pointValue]
    rw [Category.assoc, Category.assoc]
    congr 1
    exact ((toSheafify (Spec R).smallEtaleTopology
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).naturality a.op).symm.trans
        ((toSheafify (Spec R).smallEtaleTopology
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).naturality b.op)

/-- The constant-sheaf section with prescribed value at every geometric point. -/
@[no_expose]
noncomputable def pointwiseConstantSection :
    AddCommGrpCat.of (V.left → ULift.{u} ℤ) ⟶
      ((constantSheaf (Spec R).smallEtaleTopology
          AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).1.obj (op V) :=
  CategoryTheory.Presheaf.IsSheaf.amalgamateOfArrows
      ((constantSheaf (Spec R).smallEtaleTopology
          AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).property
      (residuePointInclusion V) (residuePointCover V)
      (pointValue V)
      (fun {W p q} a b h => pointValuesCompatible V a b h)

/-- Restriction of a pointwise constant section to a residue point is evaluation. -/
theorem pointwiseConstantSection_restrict (point : V.left)
    :
    pointwiseConstantSection V ≫
        ((constantSheaf (Spec R).smallEtaleTopology
            AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).1.map
          (residuePointInclusion V point).op =
      AddCommGrpCat.ofHom
          (Pi.evalAddMonoidHom (fun _ : V.left => ULift.{u} ℤ) point) ≫
        (toSheafify (Spec R).smallEtaleTopology
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app
            (op (residuePointObject V point)) := by
  exact CategoryTheory.Presheaf.IsSheaf.amalgamateOfArrows_map _ _ _ _ _ point

/-- The residue-field map induced by an arrow of étale objects. -/
noncomputable def residuePointMap {W : (Spec R).Etale} (f : V ⟶ W) (point : V.left) :
    residuePointObject V point ⟶ residuePointObject W (f.left point) :=
  MorphismProperty.Over.homMk (Spec.map (f.left.residueFieldMap point)) (by
    change Spec.map (f.left.residueFieldMap point) ≫
      (W.left.fromSpecResidueField (f.left point) ≫ W.hom) =
        V.left.fromSpecResidueField point ≫ V.hom
    rw [← Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Category.assoc, MorphismProperty.Over.w]
    rfl)

/-- The residue-field map commutes with the canonical inclusions. -/
@[reassoc]
theorem residuePointMap_inclusion {W : (Spec R).Etale} (f : V ⟶ W) (point : V.left) :
    residuePointMap V f point ≫ residuePointInclusion W (f.left point) =
      residuePointInclusion V point ≫ f := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map (f.left.residueFieldMap point) ≫
    W.left.fromSpecResidueField (f.left point) = V.left.fromSpecResidueField point ≫ f.left
  exact f.left.SpecMap_residueFieldMap_fromSpecResidueField point

/-- Pointwise constant sections are natural under pullback of étale objects. -/
theorem pointwiseConstantSection_naturality
    {W : (Spec R).Etale} (f : V ⟶ W)
    :
    pointwiseConstantSection W ≫
      ((constantSheaf (Spec R).smallEtaleTopology
            AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).1.map f.op =
      AddCommGrpCat.ofHom (AddMonoidHom.mk'
          (fun (values : W.left → ULift.{u} ℤ) (point : V.left) =>
            values (f.left point)) (by
              intro values₁ values₂
              rfl)) ≫
        pointwiseConstantSection V := by
  let F := ((constantSheaf (Spec R).smallEtaleTopology
    AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))
  let η : (Functor.const (Spec R).Etaleᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F.1 :=
    toSheafify (Spec R).smallEtaleTopology
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))
  change pointwiseConstantSection W ≫ F.1.map f.op = _
  apply F.property.hom_ext_ofArrows (residuePointInclusion V) (residuePointCover V)
  intro point
  rw [Category.assoc, ← F.1.map_comp, ← op_comp,
    ← residuePointMap_inclusion V f point, op_comp, F.1.map_comp,
    ← Category.assoc]
  change (pointwiseConstantSection W ≫ F.1.map
    (residuePointInclusion W (f.left point)).op) ≫
      F.1.map (residuePointMap V f point).op = _
  rw [pointwiseConstantSection_restrict, Category.assoc]
  change _ ≫ (η.app (op (residuePointObject W (f.left point))) ≫
    F.1.map (residuePointMap V f point).op) = _
  have hη : η.app (op (residuePointObject W (f.left point))) ≫
      F.1.map (residuePointMap V f point).op =
        η.app (op (residuePointObject V point)) := by
    have h := η.naturality (residuePointMap V f point).op
    change 𝟙 _ ≫ η.app (op (residuePointObject V point)) =
      η.app (op (residuePointObject W (f.left point))) ≫
        F.1.map (residuePointMap V f point).op at h
    set_option backward.isDefEq.respectTransparency false in
      simpa only [Category.id_comp] using h.symm
  have hr : pointwiseConstantSection V ≫
      F.1.map (residuePointInclusion V point).op =
        AddCommGrpCat.ofHom
          (Pi.evalAddMonoidHom (fun _ : V.left => ULift.{u} ℤ) point) ≫
            η.app (op (residuePointObject V point)) :=
    pointwiseConstantSection_restrict V point
  rw [hη, hr, ← Category.assoc]
  rfl

end AlgebraicGeometry.Scheme.Etale.Small
