module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose

/-!
# Small-to-big pro-étale comparison on abelian sheaves

The morphism of sites `π_S` induced by `ProEt.forget` has abelian inverse image
`π_S⁻¹`, direct image `π_{S,*} = i_S⁻¹`, and unbounded derived adjunction
`π_S⁻¹ ⊣ Rπ_{S,*}`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

section

variable (S : Scheme.{u})

/-- The small-to-big inclusion `ProEt.forget` is cocontinuous for the small and big
pro-étale topologies. -/
instance forget_isCocontinuous :
    (ProEt.forget S).IsCocontinuous (topology S) (proetaleTopology.over S) := by
  have h : topology S =
      (ProEt.forget S).restrictedTopology (proetaleTopology.over S) :=
    MorphismProperty.toGrothendieck_comap_forget_eq_restrictedTopology
      (S := S) proetalePrecoverage proetalePrecoverage_le_precoverage_weaklyEtale
  rw [h]
  infer_instance

/-- The small-to-big inclusion `ProEt.forget` is a morphism of sites from the big
pro-étale slice to the small pro-étale site. -/
instance forget_isMorphismOfSites :
    IsMorphismOfSites (topology S) (proetaleTopology.over S) (ProEt.forget S) :=
  inferInstance

variable [HasSheafify (topology S) AddCommGrpCat.{u + 1}]
variable [HasSheafify (proetaleTopology.over S) AddCommGrpCat.{u + 1}]
variable [∀ P : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1},
    (ProEt.forget S).op.HasLeftKanExtension P]

/-- Inverse image `π_S⁻¹` on abelian sheaves along the small-to-big pro-étale inclusion. -/
abbrev piInverseImage :
    Sheaf (topology S) AddCommGrpCat.{u + 1} ⥤
      Sheaf (proetaleTopology.over S) AddCommGrpCat.{u + 1} :=
  (ProEt.forget S).sheafPullback AddCommGrpCat.{u + 1}
    (topology S) (proetaleTopology.over S)

/-- Inverse image `π_S⁻¹` is sheaf pullback along `ProEt.forget`. -/
theorem piInverseImage_eq :
    piInverseImage S =
      (ProEt.forget S).sheafPullback AddCommGrpCat.{u + 1}
        (topology S) (proetaleTopology.over S) := rfl

/-- Direct image `π_{S,*}` on abelian sheaves, equal to restriction `i_S⁻¹` along the
small-to-big inclusion. -/
abbrev piPushforward :
    Sheaf (proetaleTopology.over S) AddCommGrpCat.{u + 1} ⥤
      Sheaf (topology S) AddCommGrpCat.{u + 1} :=
  (ProEt.forget S).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (topology S) (proetaleTopology.over S)

/-- Direct image `π_{S,*}` is continuous sheaf pushforward along `ProEt.forget`. -/
theorem piPushforward_eq :
    piPushforward S =
      (ProEt.forget S).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (topology S) (proetaleTopology.over S) := rfl

/-- Sheaf-level adjunction `π_S⁻¹ ⊣ π_{S,*}`. -/
def piAdjunction : piInverseImage S ⊣ piPushforward S :=
  (ProEt.forget S).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
    (topology S) (proetaleTopology.over S)

/-- The sheaf-level adjunction `π_S⁻¹ ⊣ π_{S,*}` is the continuous sheaf adjunction
along `ProEt.forget`. -/
theorem piAdjunction_eq :
    piAdjunction S =
      (ProEt.forget S).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
        (topology S) (proetaleTopology.over S) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Inverse image `π_S⁻¹` preserves finite limits. -/
instance piInverseImage_preservesFiniteLimits :
    PreservesFiniteLimits (piInverseImage S) := by
  -- Evaluate the Kan extension as a filtered colimit. The comma category has
  -- objects in `u + 1`, which fits the universe of the abelian groups.
  let G := (ProEt.forget S).op
  haveI : PreservesFiniteLimits
      (G.lan : (S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ _) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{u + 1}
    intro J _ _
    apply preservesLimitsOfShape_of_evaluation
      (G.lan : (S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ _) J
    intro X
    haveI : IsFiltered (CostructuredArrow G X) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence (ProEt.forget S) X.unop)
    let e : G.lan ⋙ (CategoryTheory.evaluation _ AddCommGrpCat.{u + 1}).obj X ≅
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{u + 1}).obj
          (CostructuredArrow.proj G X) ⋙ colim :=
      NatIso.ofComponents (fun P =>
        IsColimit.coconePointUniqueUpToIso
          (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit G P X)
          (colimit.isColimit _)) (fun {P Q} φ => by
        apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit G P X).hom_ext
        intro T
        have h₁ := fun (R : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) => IsColimit.comp_coconePointUniqueUpToIso_hom
          (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit G R X) (colimit.isColimit _) T
        have h₂ := congr_app (G.lanUnit.naturality φ) T.left
        dsimp at h₁ h₂ ⊢
        simp only [Category.assoc] at h₁ ⊢
        simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
        rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
          ι_colimMap, Functor.whiskerLeft_app]
        rfl)
    letI : PreservesFilteredColimitsOfSize.{u, u + 1}
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
      preservesFilteredColimitsOfSize_shrink.{u + 1, u + 1, u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u + 1})
    exact preservesLimitsOfShape_of_natIso e.symm
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits
    (ProEt.forget S) AddCommGrpCat.{u + 1} (topology S) (proetaleTopology.over S)

/-- Inverse image `π_S⁻¹` preserves finite colimits. -/
instance piInverseImage_preservesFiniteColimits :
    PreservesFiniteColimits (piInverseImage S) := by
  letI := (piAdjunction S).leftAdjoint_preservesColimits
  constructor
  intro J _ _
  infer_instance

/-- Direct image `π_{S,*}` is additive. -/
instance piPushforward_additive : (piPushforward S).Additive :=
  inferInstance

/-- Exact inverse image `π_S⁻¹` on abelian sheaves. -/
abbrev piExact :
    Sheaf (topology S) AddCommGrpCat.{u + 1} ⥤ₑ
      Sheaf (proetaleTopology.over S) AddCommGrpCat.{u + 1} :=
  ExactFunctor.of (piInverseImage S)

/-- Exact inverse image `π_S⁻¹` is the bundled exact functor of `piInverseImage`. -/
theorem piExact_eq :
    piExact S = ExactFunctor.of (piInverseImage S) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The sheaf-level adjunction unit of `π_S⁻¹ ⊣ π_{S,*}` is an isomorphism on every
abelian sheaf. This is the identity-composition `π_{S,*} ∘ π_S⁻¹ ≅ 𝟭`. -/
instance piAdjunction_unit_app_isIso
    (F : Sheaf (topology S) AddCommGrpCat.{u + 1}) :
    IsIso ((piAdjunction S).unit.app F) := by
  let G := ProEt.forget S
  let P := G.op.leftKanExtension F.obj
  haveI : IsIso (G.op.leftKanExtensionUnit F.obj) :=
    inferInstanceAs (IsIso (G.op.lanUnit.app F.obj))
  have hP : Presheaf.IsSheaf (topology S) (G.op ⋙ P) :=
    (Presheaf.isSheaf_of_iso_iff (asIso (G.op.leftKanExtensionUnit F.obj))).mp F.property
  haveI := isIso_toSheafify (topology S) hP
  have h := G.toSheafify_pullbackSheafificationCompatibility AddCommGrpCat.{u + 1}
    (topology S) (proetaleTopology.over S) P
  haveI : IsIso
      (((G.pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u + 1}
        (topology S) (proetaleTopology.over S)).hom.app P).hom) :=
    inferInstanceAs (IsIso ((sheafToPresheaf (topology S) AddCommGrpCat.{u + 1}).map
      ((G.pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u + 1}
        (topology S) (proetaleTopology.over S)).hom.app P)))
  haveI : IsIso (Functor.whiskerLeft G.op (toSheafify (proetaleTopology.over S) P)) := by
    rw [← h]
    infer_instance
  haveI : IsIso
      (((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G
        AddCommGrpCat.{u + 1} (topology S) (proetaleTopology.over S)).unit.app F).hom) := by
    rw [Functor.sheafPullbackConstruction.unit_app_hom]
    infer_instance
  have hunit := Functor.sheafPullbackConstruction.sheafPullbackIso_unit G
    AddCommGrpCat.{u + 1} (topology S) (proetaleTopology.over S) F
  haveI : IsIso (((piAdjunction S).unit.app F).hom) := by
    change IsIso (((Functor.sheafAdjunctionContinuous G AddCommGrpCat.{u + 1}
      (topology S) (proetaleTopology.over S)).unit.app F).hom)
    apply (isIso_comp_right_iff _
      (Functor.whiskerLeft G.op
        ((Functor.sheafPullbackConstruction.sheafPullbackIso G AddCommGrpCat.{u + 1}
          (topology S) (proetaleTopology.over S)).hom.app F).hom)).mp
    rw [hunit]
    infer_instance
  haveI : IsIso ((sheafToPresheaf (topology S) AddCommGrpCat.{u + 1}).map
      ((piAdjunction S).unit.app F)) := by
    change IsIso (((piAdjunction S).unit.app F).hom)
    infer_instance
  exact isIso_of_reflects_iso ((piAdjunction S).unit.app F)
    (sheafToPresheaf (topology S) AddCommGrpCat.{u + 1})

/-- The sheaf-level adjunction unit of `π_S⁻¹ ⊣ π_{S,*}` is an isomorphism. -/
instance piAdjunction_unit_isIso : IsIso (piAdjunction S).unit := by
  apply NatIso.isIso_of_isIso_app

/-- Unbounded derived adjunction `π_S⁻¹ ⊣ Rπ_{S,*}` on abelian pro-étale sheaves. -/
def piDerivedAdjunction :
    Adjunction.Derived.KInjective.left (piExact S) ⊣
      Adjunction.Derived.KInjective.right (piPushforward S) :=
  Adjunction.Derived.KInjective.adjunction (piExact S) (piPushforward S)
    (piAdjunction S)

/-- The unbounded derived adjunction is the K-injective derived adjunction of
`π_S⁻¹ ⊣ π_{S,*}`. -/
theorem piDerivedAdjunction_eq :
    piDerivedAdjunction S =
      Adjunction.Derived.KInjective.adjunction (piExact S) (piPushforward S)
        (piAdjunction S) := rfl

end

/-- For every scheme `S` and derived abelian sheaf `K` on its small pro-étale site,
the canonical unit `K ⟶ Rπ_{S,*}(π_S⁻¹ K)` is an isomorphism. -/
theorem piDerivedAdjunction_unit_isIso (S : Scheme.{u})
    (K : DerivedCategory (Sheaf (topology S) AddCommGrpCat.{u + 1})) :
    IsIso ((piDerivedAdjunction S).unit.app K) := sorry

end AlgebraicGeometry.Scheme.ProEt
