module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallSheafify
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.CategoryTheory.Sites.MorphismOfSites.Exactness
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import Mathlib.CategoryTheory.Adjunction.Triple

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u v w₁ w₂

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

/-- Inverse image `π_S⁻¹` on abelian sheaves along identity-base étale relocalization.
The coefficient universe is independent of the universe of the scheme; in particular this
is the same sheaf pullback used in the fppf–étale comparison at coefficients `u + 1`.
The sheafification and Kan-extension hypotheses are retained at the chosen universe. -/
def etalePiInverseImage (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P] :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{v} ⥤
      Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v} :=
  Functor.sheafPullbackConstruction.sheafPullback
    (relocalizationFunctor (𝟙 S)) AddCommGrpCat.{v}
    S.smallEtaleTopology (S.overGrothendieckTopology @Etale)

/-- Direct image `π_{S,*}` on abelian sheaves along identity-base étale relocalization. -/
def etalePiPushforward (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}] :
    Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v} ⥤
      Sheaf S.smallEtaleTopology AddCommGrpCat.{v} :=
  (relocalizationFunctor (𝟙 S)).sheafPushforwardContinuous AddCommGrpCat.{v}
    S.smallEtaleTopology (S.overGrothendieckTopology @Etale)

/-- Inverse image `π_S⁻¹` preserves finite limits. -/
instance etalePiInverseImage_preservesFiniteLimits (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((relocalizationFunctor (𝟙 S)).op.lan :
        (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤
          ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{v}))] :
    PreservesFiniteLimits (etalePiInverseImage.{u, v} S) := by
  dsimp only [etalePiInverseImage, Functor.sheafPullbackConstruction.sheafPullback]
  infer_instance

/-- Inverse image `π_S⁻¹` preserves finite colimits. -/
instance etalePiInverseImage_preservesFiniteColimits (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((relocalizationFunctor (𝟙 S)).op.lan :
        (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤
          ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{v}))] :
    PreservesFiniteColimits (etalePiInverseImage.{u, v} S) := by
  letI := (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (relocalizationFunctor (𝟙 S)) AddCommGrpCat.{v}
    S.smallEtaleTopology (S.overGrothendieckTopology @Etale)).isLeftAdjoint
  exact inferInstanceAs (PreservesFiniteColimits
    (Functor.sheafPullbackConstruction.sheafPullback
      (relocalizationFunctor (𝟙 S)) AddCommGrpCat.{v}
      S.smallEtaleTopology (S.overGrothendieckTopology @Etale)))

/-- Direct image `π_{S,*}` preserves finite limits. -/
instance etalePiPushforward_preservesFiniteLimits (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}] :
    PreservesFiniteLimits (etalePiPushforward.{u, v} S) := by
  letI : PreservesFiniteLimits (etalePiPushforward.{u, v} S ⋙
      sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{v}) := by
    change PreservesFiniteLimits
      (sheafToPresheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v} ⋙
        (Functor.whiskeringLeft S.Etaleᵒᵖ (Over S)ᵒᵖ AddCommGrpCat.{v}).obj
          (relocalizationFunctor (𝟙 S)).op)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{v})

/-- Direct image `π_{S,*}` preserves finite colimits. -/
instance etalePiPushforward_preservesFiniteColimits (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}] :
    PreservesFiniteColimits (etalePiPushforward.{u, v} S) := sorry

/-- Inverse image `π_S⁻¹` is additive. -/
instance etalePiInverseImage_additive (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}]
    [Preadditive (Sheaf S.smallEtaleTopology AddCommGrpCat.{v})]
    [Preadditive (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v})]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P] :
    (etalePiInverseImage.{u, v} S).Additive := sorry

/-- Direct image `π_{S,*}` is additive. -/
instance etalePiPushforward_additive (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}]
    [Preadditive (Sheaf S.smallEtaleTopology AddCommGrpCat.{v})]
    [Preadditive (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v})] :
    (etalePiPushforward.{u, v} S).Additive := by
  exact Functor.additive_of_preserves_binary_products _

/-- Sheaf-level adjunction `π_S⁻¹ ⊣ π_{S,*}`. -/
def etalePiAdjunction (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P] :
    etalePiInverseImage.{u, v} S ⊣ etalePiPushforward.{u, v} S :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (relocalizationFunctor (𝟙 S)) AddCommGrpCat.{v}
    S.smallEtaleTopology (S.overGrothendieckTopology @Etale)

/-- The small-coefficient inverse image uses the specified affine Kan extension
and the explicit local sheafification. It does not select a left adjoint from
`HasSheafify` or `IsRightAdjoint`. -/
def etalePiInverseImage_affine (S : Scheme.{u}) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  SmallSheafify.smallToBigLeftAdjoint S

/-- Small-coefficient direct image is restriction to the small étale site. -/
def etalePiPushforward_affine (S : Scheme.{u}) :
    Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} ⥤
      Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  (relocalizationFunctor (𝟙 S)).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (S.overGrothendieckTopology @Etale)

/-- The specified small-coefficient inverse image is adjoint to restriction. -/
def etalePiAdjunction_affine (S : Scheme.{u}) :
    etalePiInverseImage_affine S ⊣ etalePiPushforward_affine S :=
  SmallSheafify.smallToBigAdjunction S

/- The identity-base relocalization has a canonical cocontinuous right adjoint.  Its
  counit is invertible because the relocalization functor is fully faithful; the
  adjunction triple then identifies this counit with the unit of the specified
  affine small-to-big adjunction. -/
theorem etalePiAdjunction_affine_unit_isIso (S : Scheme.{u})
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((etalePiAdjunction_affine S).unit.app F) := by
  letI : (Over.map (𝟙 S)).Full := Functor.Full.of_iso (Over.mapId S).symm
  letI : (Over.map (𝟙 S)).Faithful := Functor.Faithful.of_iso (Over.mapId S).symm
  letI : (AlgebraicGeometry.Scheme.Etale.forget S).Full :=
    (AlgebraicGeometry.Scheme.Etale.forgetFullyFaithful S).full
  letI : (AlgebraicGeometry.Scheme.Etale.forget S).Faithful :=
    (AlgebraicGeometry.Scheme.Etale.forgetFullyFaithful S).faithful
  let relocalizationIdIso : relocalizationFunctor (𝟙 S) ≅
      AlgebraicGeometry.Scheme.Etale.forget S :=
    Functor.isoWhiskerLeft (AlgebraicGeometry.Scheme.Etale.forget S)
        (Over.mapId S) ≪≫
      Functor.rightUnitor (AlgebraicGeometry.Scheme.Etale.forget S)
  letI : (relocalizationFunctor (𝟙 S)).Full :=
    Functor.Full.of_iso relocalizationIdIso.symm
  letI : (relocalizationFunctor (𝟙 S)).Faithful :=
    Functor.Faithful.of_iso relocalizationIdIso.symm
  let u := SmallSheafify.affineInclusion S
  letI : (AffineEtale.Spec S).Full := inferInstance
  letI : (AffineEtale.Spec S).Faithful := inferInstance
  letI : u.Full := by
    dsimp [u, SmallSheafify.affineInclusion]
    infer_instance
  letI : u.Faithful := by
    dsimp [u, SmallSheafify.affineInclusion]
    infer_instance
  letI : u.IsCocontinuous (AffineEtale.topology S)
      (S.overGrothendieckTopology @Etale) := by
    dsimp [u, SmallSheafify.affineInclusion]
    exact isCocontinuous_comp (AffineEtale.Spec S)
      (relocalizationFunctor (𝟙 S)) (AffineEtale.topology S)
      S.smallEtaleTopology
  letI (P : S.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
      u.op.HasPointwiseRightKanExtension P := by
    intro X
    letI : HasLimitsOfShape (StructuredArrow X u.op) AddCommGrpCat.{u} := by
      dsimp [u]
      apply hasLimitsOfShape_of_essentiallySmall
    change HasLimit (StructuredArrow.proj X u.op ⋙ P)
    infer_instance
  let adj := u.sheafAdjunctionCocontinuous AddCommGrpCat.{u}
    (AffineEtale.topology S) (S.overGrothendieckTopology @Etale)
  haveI : ∀ G, IsIso (adj.counit.app G) := by
    intro G
    apply (isIso_iff_of_reflects_iso _
      (sheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u})).mp
    change IsIso ((u.sheafAdjunctionCocontinuous AddCommGrpCat.{u}
      (AffineEtale.topology S) (S.overGrothendieckTopology @Etale)).counit.app G).hom
    rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom]
    haveI : IsIso (u.op.ranAdjunction AddCommGrpCat.{u}).counit :=
      Functor.reflective' u.op
    exact NatIso.isIso_app_of_isIso _ G.obj
  haveI : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  letI : ∀ P : S.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u},
      u.op.HasLeftKanExtension P :=
    SmallSheafify.affineInclusion_op_hasLeftKanExtension S
  let A := u.op.lanAdjunction AddCommGrpCat.{u}
  let B := SmallSheafify.adjunction (S := S)
  let C :
      (sheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u} ⋙
        u.op.lan ⋙ SmallSheafify.functor) ⊣
      (u.sheafPushforwardContinuous AddCommGrpCat.{u}
        (AffineEtale.topology S) (S.overGrothendieckTopology @Etale)) :=
    (A.comp B).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u})
      (Functor.FullyFaithful.id _)
      (Iso.refl _) (Iso.refl _)
  let triple : Adjunction.Triple
      (sheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u} ⋙
        u.op.lan ⋙ SmallSheafify.functor)
      (u.sheafPushforwardContinuous AddCommGrpCat.{u}
        (AffineEtale.topology S) (S.overGrothendieckTopology @Etale))
      (u.sheafPushforwardCocontinuous AddCommGrpCat.{u}
        (AffineEtale.topology S) (S.overGrothendieckTopology @Etale)) :=
    ⟨C, adj⟩
  haveI : IsIso C.unit :=
    triple.isIso_unit_iff_isIso_counit.mpr (show IsIso adj.counit from inferInstance)
  let C0 :
      (sheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u} ⋙
        (SmallSheafify.affineInclusion S).op.lan ⋙ SmallSheafify.functor) ⊣
      ((SmallSheafify.affineInclusion S).sheafPushforwardContinuous
        AddCommGrpCat.{u} (AffineEtale.topology S)
        (S.overGrothendieckTopology @Etale)) :=
    (((SmallSheafify.affineInclusion S).op.lanAdjunction AddCommGrpCat.{u}).comp
      SmallSheafify.adjunction).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u})
      (Functor.FullyFaithful.id _)
      (Iso.refl _) (Iso.refl _)
  haveI : IsIso C0.unit := by
    simpa [C0, C, A, B, u] using (inferInstance : IsIso C.unit)
  dsimp [etalePiAdjunction_affine, SmallSheafify.smallToBigAdjunction]
  simp only [Adjunction.ofNatIsoRight, NatTrans.comp_app, Functor.whiskerLeft_app,
    Adjunction.comp_unit_app]
  haveI : IsIso ((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).symm.toAdjunction.unit) :=
    Adjunction.unit_isIso_of_L_fully_faithful _
  haveI : IsIso (SmallSheafify.smallToBigRightIso S).hom :=
    (SmallSheafify.smallToBigRightIso S).isIso_hom
  haveI : IsIso ((SmallSheafify.smallToBigRightIso S).hom.app
      (((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).symm.functor ⋙
        sheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u} ⋙
        (SmallSheafify.affineInclusion S).op.lan ⋙ SmallSheafify.functor).obj F)) :=
    NatIso.hom_app_isIso (SmallSheafify.smallToBigRightIso S) _
  haveI : IsIso (C0.unit.app ((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).symm.functor.obj F)) :=
    (NatTrans.isIso_iff_isIso_app C0.unit).mp (inferInstance : IsIso C0.unit) _
  have h : IsIso
      (((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).symm.toAdjunction.unit.app F ≫
        (AffineEtale.sheafEquiv S AddCommGrpCat.{u}).symm.inverse.map
          (C0.unit.app ((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).symm.functor.obj F))) ≫
        (SmallSheafify.smallToBigRightIso S).hom.app
          (((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).symm.functor ⋙
            sheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u} ⋙
            (SmallSheafify.affineInclusion S).op.lan ⋙ SmallSheafify.functor).obj F)) := by
    apply IsIso.comp_isIso'
    · apply IsIso.comp_isIso'
      · infer_instance
      · exact ((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).symm.inverse.mapIso
          (asIso (C0.unit.app ((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).symm.functor.obj F)))).isIso_hom
    · exact NatIso.hom_app_isIso (SmallSheafify.smallToBigRightIso S) _
  convert h using 1 <;>
    simp [C0, SmallSheafify.smallToBigRightIso, etalePiInverseImage_affine,
      etalePiPushforward_affine, SmallSheafify.smallToBigLeftAdjoint,
      Functor.comp_obj, Functor.assoc, Category.assoc] <;> rfl


/-- Canonical comparison between the specified affine inverse image and the generic
inverse image whenever the latter has also been constructed. -/
noncomputable def etalePiInverseImage_affine_comparison (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P] :
    etalePiInverseImage_affine S ≅ etalePiInverseImage.{u, u} S :=
  Adjunction.leftAdjointUniq (etalePiAdjunction_affine S)
    (etalePiAdjunction.{u, u} S)

/-- The affine and generic sheaf-level units agree through the canonical comparison. -/
theorem etalePiAdjunction_affine_comparison_unit (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    (etalePiAdjunction_affine S).unit.app F ≫
        (etalePiPushforward_affine S).map
          ((etalePiInverseImage_affine_comparison S).hom.app F) =
      (etalePiAdjunction.{u, u} S).unit.app F :=
  Adjunction.unit_leftAdjointUniq_hom_app (etalePiAdjunction_affine S)
    (etalePiAdjunction.{u, u} S) F

/-- The specified affine inverse image is left exact without whole-small-site Lan hypotheses. -/
instance etalePiInverseImage_affine_preservesFiniteLimits (S : Scheme.{u}) :
    PreservesFiniteLimits (etalePiInverseImage_affine S) :=
  SmallSheafify.smallToBigLeftAdjoint_preservesFiniteLimits S

/-- Finite colimits are preserved by the specified affine adjunction. -/
instance etalePiInverseImage_affine_preservesFiniteColimits (S : Scheme.{u}) :
    PreservesFiniteColimits (etalePiInverseImage_affine S) :=
  SmallSheafify.smallToBigLeftAdjoint_preservesFiniteColimits S

/-- The specified affine inverse image is additive. -/
instance etalePiInverseImage_affine_additive (S : Scheme.{u})
    [Preadditive (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [Preadditive (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})] :
    (etalePiInverseImage_affine S).Additive := by
  exact Functor.additive_of_preserves_binary_products _

/-- Restriction preserves finite limits, by the specified affine adjunction. -/
instance etalePiPushforward_affine_preservesFiniteLimits (S : Scheme.{u}) :
    PreservesFiniteLimits (etalePiPushforward_affine S) := by
  letI : PreservesLimits (etalePiPushforward_affine S) :=
    (etalePiAdjunction_affine S).rightAdjoint_preservesLimits
  infer_instance

/-- Restriction is exact. The sheafification certificate is used only in this
Prop proof; it is never used to select the affine inverse-image data. -/
instance etalePiPushforward_affine_preservesFiniteColimits (S : Scheme.{u}) :
    PreservesFiniteColimits (etalePiPushforward_affine S) := by
  letI := SmallSheafify.hasSheafify (S := S)
  exact etalePiPushforward_preservesFiniteColimits S

/-- Additivity of restriction, also obtained from the specified affine adjunction. -/
instance etalePiPushforward_affine_additive (S : Scheme.{u})
    [Preadditive (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [Preadditive (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})] :
    (etalePiPushforward_affine S).Additive :=
  (etalePiAdjunction_affine S).right_adjoint_additive

/-- The exact affine small-to-big adjunction descends directly to the chosen derived
category model.  All exactness and additivity data come from the specified affine
adjunction above, so this interface has no sheafification or Kan-extension parameters. -/
noncomputable def etalePiDerivedAdjunction_affine (S : Scheme.{u})
    [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [Abelian (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₁} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂}
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})] :
    (etalePiInverseImage_affine S).mapDerivedCategory ⊣
      (etalePiPushforward_affine S).mapDerivedCategory :=
  Adjunction.mapDerivedCategory (etalePiAdjunction_affine S)

/-- The affine derived unit is invertible.  This is the named Prop obligation for the
canonical small-coefficient unit; its statement has only the scheme and derived-model
parameters. -/
theorem etalePiDerivedAdjunction_affine_unit_isIso (S : Scheme.{u})
    [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [Abelian (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₁} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂}
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
    (K : DerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})) :
    IsIso ((etalePiDerivedAdjunction_affine S).unit.app K) := by
  letI : Preadditive (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
    Abelian.toPreadditive
  letI : Preadditive (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) :=
    Abelian.toPreadditive
  letI : HasZeroMorphisms (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
    Preadditive.preadditiveHasZeroMorphisms
  letI : HasZeroMorphisms (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) :=
    Preadditive.preadditiveHasZeroMorphisms
  rw [← NatTrans.isIso_app_iff_of_iso (etalePiDerivedAdjunction_affine S).unit
    (DerivedCategory.Q.objObjPreimageIso K)]
  dsimp only [etalePiDerivedAdjunction_affine, Adjunction.mapDerivedCategory]
  rw [Adjunction.localization_unit_app]
  let P : CochainComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) ℤ :=
    DerivedCategory.Q.objPreimage K
  haveI : IsIso
      ((Adjunction.mapHomologicalComplexAdjunction (etalePiAdjunction_affine S)
        (ComplexShape.up ℤ)).unit.app P) := by
    haveI : ∀ n, IsIso
        (((Adjunction.mapHomologicalComplexAdjunction (etalePiAdjunction_affine S)
          (ComplexShape.up ℤ)).unit.app P).f n) := by
      intro n
      change IsIso (𝟙 (P.X n) ≫ (etalePiAdjunction_affine S).unit.app (P.X n))
      simpa using etalePiAdjunction_affine_unit_isIso S (P.X n)
    exact HomologicalComplex.Hom.isIso_of_components _
  change IsIso
    (DerivedCategory.Q.map
        ((Adjunction.mapHomologicalComplexAdjunction (etalePiAdjunction_affine S)
          (ComplexShape.up ℤ)).unit.app P) ≫ _)
  haveI : IsIso (DerivedCategory.Q.map
      ((Adjunction.mapHomologicalComplexAdjunction (etalePiAdjunction_affine S)
        (ComplexShape.up ℤ)).unit.app P)) := inferInstance
  apply IsIso.comp_isIso'
  · infer_instance
  · apply IsIso.comp_isIso'
    · exact NatIso.hom_app_isIso _ _
    · exact ((etalePiPushforward_affine S).mapDerivedCategory.mapIso
        ((CatCommSq.iso
          ((etalePiInverseImage_affine S).mapHomologicalComplex (ComplexShape.up ℤ))
          DerivedCategory.Q DerivedCategory.Q (etalePiInverseImage_affine S).mapDerivedCategory).app
            P)).isIso_hom

/-- Derived adjunction of the exact functors `π_S⁻¹` and `π_{S,*}` at the chosen
coefficient universe. -/
def etalePiDerivedAdjunction (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}]
    [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{v})]
    [Abelian (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v})]
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{v})]
    [HasDerivedCategory
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v})]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((relocalizationFunctor (𝟙 S)).op.lan :
        (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤
          ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{v}))] :=
  Adjunction.mapDerivedCategory (etalePiAdjunction.{u, v} S)

/-- Comparison of the affine derived adjunction with the generic one, when all generic
construction data are available. -/
noncomputable def etalePiDerivedAdjunction_affine_comparison (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}]
    [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [Abelian (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₁} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂}
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((relocalizationFunctor (𝟙 S)).op.lan :
        (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
          ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}))] :
    (etalePiInverseImage_affine S).mapDerivedCategory ≅
      (etalePiInverseImage.{u, u} S).mapDerivedCategory :=
  Adjunction.leftAdjointUniq (etalePiDerivedAdjunction_affine S)
    (etalePiDerivedAdjunction S)

/-- The affine and generic derived units agree under the canonical comparison. -/
theorem etalePiDerivedAdjunction_affine_comparison_unit (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}]
    [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [Abelian (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₁} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂}
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((relocalizationFunctor (𝟙 S)).op.lan :
        (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
          ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}))]
    (K : DerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})) :
    (etalePiDerivedAdjunction_affine S).unit.app K ≫
        (etalePiPushforward_affine S).mapDerivedCategory.map
          ((etalePiDerivedAdjunction_affine_comparison S).hom.app K) =
      (etalePiDerivedAdjunction S).unit.app K :=
  Adjunction.unit_leftAdjointUniq_hom_app (etalePiDerivedAdjunction_affine S)
    (etalePiDerivedAdjunction S) K


/-- The sheaf-level adjunction unit of `π_S⁻¹ ⊣ π_{S,*}` is an isomorphism. -/
theorem etalePiAdjunction_unit_isIso (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((etalePiAdjunction S).unit.app F) := sorry

/-- Sheaf-level composite `π_{S,*} ∘ π_S⁻¹` is the identity functor. -/
def etalePi_comp_inverseImage (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P] :
    etalePiInverseImage S ⋙ etalePiPushforward S ≅
      𝟭 (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
  by
    letI (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
        IsIso ((etalePiAdjunction S).unit.app F) := etalePiAdjunction_unit_isIso S F
    letI : IsIso (etalePiAdjunction S).unit :=
      NatIso.isIso_of_isIso_app (etalePiAdjunction S).unit
    exact (asIso (etalePiAdjunction S).unit).symm

/-- The unit of the derived small-to-big étale adjunction is an isomorphism at any
coefficient universe for which the sheafification and Kan-extension infrastructure exists. -/
theorem etalePiDerivedAdjunction_unit_isIso (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{v}]
    [HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v}]
    [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{v})]
    [Abelian (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v})]
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{v})]
    [HasDerivedCategory
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{v})]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((relocalizationFunctor (𝟙 S)).op.lan :
        (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{v}) ⥤
          ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{v}))]
    (K : DerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{v})) :
    IsIso ((etalePiDerivedAdjunction.{u, v} S).unit.app K) := sorry

/-- The derived unit at coefficients in `u + 1`, where big-site sheafification
is supplied by the existing infrastructure. This specialization uses the same
inverse image as the fppf–étale comparison. -/
theorem etalePiDerivedAdjunction_unit_isIso_large (S : Scheme.{u})
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})]
    [Abelian (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u + 1})]
    [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})]
    [HasDerivedCategory
      (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u + 1})]
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (relocalizationFunctor (𝟙 S)).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((relocalizationFunctor (𝟙 S)).op.lan :
        (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤
          ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}))]
    (K : DerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    IsIso ((etalePiDerivedAdjunction.{u, u + 1} S).unit.app K) :=
  etalePiDerivedAdjunction_unit_isIso S K

end AlgebraicGeometry.Scheme.Etale.SmallToBig
