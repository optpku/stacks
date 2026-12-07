module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Sheafification.EtaleSlices
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Big
public import Mathlib.CategoryTheory.Sites.Equivalence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Sheafification.Sites
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.SheafEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Stability

/-!
# Sheafification on slices of standard scheme sites

This module supplies the sheafification properties needed for sheaves of modules on
slices of the standard big, small Zariski, and small étale sites of a scheme.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u c v

/-! Local finite-type charts contain the literal identity of each test scheme.
The proved section-size bound lowers the genuine upper plus construction; no
smallness of the entire big site is asserted. -/

open CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.GroupoidsOver.Sheafification



namespace AlgebraicGeometry.Scheme.Zariski.Big

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

section Slices
universe v'
variable (A : Type v) [Category.{v'} A]
variable [∀ X : Scheme.{u}, HasSheafify (_root_.Opens.grothendieckTopology X) A]

/-- A slice of the big site is the big site of the source, via the explicit
iterated-slice equivalence. This is not a small-Zariski slice. -/
noncomputable def overSheafification (S : Scheme.{u}) (U : Over S) :
    ((Over U)ᵒᵖ ⥤ A) ⥤ Sheaf (S.bigZariskiTopology.over U) A :=
  U.iteratedSliceEquiv.op.congrLeft.functor ⋙ sheafification A U.left ⋙
    (U.iteratedSliceEquiv.sheafCongr _ _ A).inverse

/-- Adjunction of the specified big-slice reflector. -/
noncomputable def overSheafificationAdjunction (S : Scheme.{u}) (U : Over S) :
    overSheafification A S U ⊣ sheafToPresheaf (S.bigZariskiTopology.over U) A :=
  ((U.iteratedSliceEquiv.op.congrLeft.toAdjunction.comp
    (sheafificationAdjunction A U.left)).comp
    (U.iteratedSliceEquiv.sheafCongr _ _ A).symm.toAdjunction).ofNatIsoRight
      (U.iteratedSliceEquiv.transportIsoSheafToPresheaf _ _ A)

/-- The specified unit on the actual big slice. -/
noncomputable abbrev overSheafificationUnit (S : Scheme.{u}) (U : Over S) :=
  (overSheafificationAdjunction A S U).unit

end Slices

/-- Sets admit original-universe weak sheafification on actual big slices. -/
instance over_typesHasWeakSheafify (S : Scheme.{u}) (U : Over S) :
    HasWeakSheafify (S.bigZariskiTopology.over U) (Type u) :=
  (overSheafificationAdjunction (Type u) S U).isRightAdjoint

/-- Abelian groups admit original-universe weak sheafification on actual big slices. -/
instance over_addCommGrpHasWeakSheafify (S : Scheme.{u}) (U : Over S) :
    HasWeakSheafify (S.bigZariskiTopology.over U) AddCommGrpCat.{u} :=
  (overSheafificationAdjunction AddCommGrpCat.{u} S U).isRightAdjoint

/-- The set-valued local-bijectivity criterion on actual big slices. -/
theorem over_typesWEqualsLocallyBijective (S : Scheme.{u}) (U : Over S) :
    (S.bigZariskiTopology.over U).WEqualsLocallyBijective (Type u) := by
  letI := typesWEqualsLocallyBijective U.left
  letI : (U.iteratedSliceEquiv.inverse.sheafPushforwardContinuous (Type u)
      U.left.bigZariskiTopology (S.bigZariskiTopology.over U)).EssSurj := by
    change (U.iteratedSliceEquiv.sheafCongr _ _ (Type u)).functor.EssSurj
    infer_instance
  exact .transport (S.bigZariskiTopology.over U) U.left.bigZariskiTopology
    U.iteratedSliceEquiv.inverse (Functor.IsDenseSubsite.coverPreserving _ _ _)

/-- The abelian-group local-bijectivity criterion on actual big slices. -/
theorem over_addCommGrpWEqualsLocallyBijective (S : Scheme.{u}) (U : Over S) :
    (S.bigZariskiTopology.over U).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  letI := addCommGrpWEqualsLocallyBijective U.left
  letI : (U.iteratedSliceEquiv.inverse.sheafPushforwardContinuous AddCommGrpCat.{u}
      U.left.bigZariskiTopology (S.bigZariskiTopology.over U)).EssSurj := by
    change (U.iteratedSliceEquiv.sheafCongr _ _ AddCommGrpCat.{u}).functor.EssSurj
    infer_instance
  exact .transport (S.bigZariskiTopology.over U) U.left.bigZariskiTopology
    U.iteratedSliceEquiv.inverse (Functor.IsDenseSubsite.coverPreserving _ _ _)

end AlgebraicGeometry.Scheme.Zariski.Big

namespace AlgebraicGeometry.Scheme.StandardBigSheafify

variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.IsMultiplicative]
  (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
  (S : Scheme.{u})

include hOpen hP

abbrev relativeTopology : GrothendieckTopology (RelativeFiniteType S) :=
  (relativeInclusion S).restrictedTopology ((Scheme.grothendieckTopology P).over S)

omit hOpen in
theorem relativeInclusion_locallyCoverDense :
    (relativeInclusion S).LocallyCoverDense ((Scheme.grothendieckTopology P).over S) :=
  Scheme.locallyCoverDense_of_le S hP

omit hOpen in
theorem relativeInclusion_isContinuous :
    (relativeInclusion S).IsContinuous (relativeTopology P S)
      ((Scheme.grothendieckTopology P).over S) := by
  letI := relativeInclusion_locallyCoverDense P hP S
  letI : PreservesFiniteLimits (relativeInclusion S) := by
    dsimp only [relativeInclusion]
    infer_instance
  letI := flat_of_preservesFiniteLimits (relativeInclusion S)
  exact Functor.isContinuous_iff_coverPreserving.mpr
    ((relativeInclusion S).coverPreserving_restrictedTopology _)

omit hOpen in
theorem relativeInclusion_isCocontinuous :
    (relativeInclusion S).IsCocontinuous (relativeTopology P S)
      ((Scheme.grothendieckTopology P).over S) := by
  letI := relativeInclusion_locallyCoverDense P hP S
  dsimp only [relativeTopology]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem affineFiniteInclusion_coverDense :
    (affineFiniteInclusion S).IsCoverDense (relativeTopology P S) where
  is_cover U := by
    apply Functor.mem_restrictedTopology_of_functorPushforward_mem
    apply (Scheme.mem_overGrothendieckTopology P _ _).mpr
    let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) U.left :=
      U.left.affineCover.changeProp (fun f => hOpen _ inferInstance)
    letI (i : 𝒰.I₀) : (𝒰.X i).Over S := ⟨𝒰.f i ≫ U.hom⟩
    let hOver : 𝒰.Over S := { over := fun i => inferInstance, isOver_map := fun i => ⟨rfl⟩ }
    refine ⟨𝒰, hOver, ?_⟩
    rintro V f ⟨i⟩
    letI : LocallyOfFiniteType U.hom := U.prop
    letI : LocallyOfFiniteType (𝒰.f i) := hP _ (𝒰.map_prop i)
    let A : AffineFiniteType S := Scheme.affineOverMk (𝒰.f i ≫ U.hom) inferInstance
    let g : (affineFiniteInclusion S).obj A ⟶ U :=
      MorphismProperty.Over.homMk (𝒰.f i) rfl trivial
    refine ⟨(affineFiniteInclusion S).obj A, g, 𝟙 _, ?_, ?_⟩
    · exact ⟨⟨A, 𝟙 _, g, Category.id_comp g⟩⟩
    · ext
      exact (Category.id_comp _).symm

theorem smallAffineFiniteInclusion_coverDense :
    (smallAffineFiniteInclusion S).IsCoverDense (relativeTopology P S) := by
  letI := affineFiniteInclusion_coverDense P hOpen hP S
  exact coverDense_precomp_equivalence (equivSmallModel (AffineFiniteType S)).symm
    (affineFiniteInclusion S) (relativeTopology P S)

theorem relativeBasisInclusion_coverDense :
    (relativeBasisInclusion S).IsCoverDense (relativeTopology P S) := by
  letI := smallAffineFiniteInclusion_coverDense P hOpen hP S
  exact pointedCoverDense _ _ _

abbrev localTopology : GrothendieckTopology (RelativeBasis S) :=
  (relativeBasisInclusion S).inducedTopology (relativeTopology P S)

omit hOpen in
theorem localInclusion_isContinuous :
    (smallLocalToOver S).IsContinuous (localTopology P S)
      ((Scheme.grothendieckTopology P).over S) := by
  letI := relativeInclusion_isContinuous P hP S
  exact Functor.isContinuous_comp _ _ _ (relativeTopology P S) _

theorem localInclusion_isCocontinuous :
    (smallLocalToOver S).IsCocontinuous (localTopology P S)
      ((Scheme.grothendieckTopology P).over S) := by
  letI := relativeBasisInclusion_coverDense P hOpen hP S
  letI := relativeInclusion_isCocontinuous P hP S
  exact isCocontinuous_comp _ _ _ (relativeTopology P S)

/-- The finite-type local model is applied at the displayed big-site object. -/
abbrev localToBig (X : Over S) : RelativeBasis X.left ⥤ Over S :=
  smallLocalToOver X.left ⋙ Over.map X.hom

omit hOpen in
theorem localToBig_isContinuous (X : Over S) :
    (localToBig S X).IsContinuous (localTopology P X.left)
      ((Scheme.grothendieckTopology P).over S) := by
  letI := localInclusion_isContinuous P hP X.left
  exact Functor.isContinuous_comp _ _ _ ((Scheme.grothendieckTopology P).over X.left) _

theorem localToBig_isCocontinuous (X : Over S) :
    (localToBig S X).IsCocontinuous (localTopology P X.left)
      ((Scheme.grothendieckTopology P).over S) := by
  letI := localInclusion_isCocontinuous P hOpen hP X.left
  exact isCocontinuous_comp _ _ _ ((Scheme.grothendieckTopology P).over X.left)

/-- The distinguished chart is the given object itself. -/
def localPointIso (X : Over S) :
    (localToBig S X).obj (none : RelativeBasis X.left) ≅ X :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ X.hom = 𝟙 _ ≫ X.hom
    rfl)

/-- Small local sections bound every section of the upper plus construction. -/
theorem upperSectionsSmall (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : (Over S)ᵒᵖ) :
    Small.{u} ((sheafify ((Scheme.grothendieckTopology P).over S)
      (F ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj X) := by
  letI := localToBig_isContinuous P hP S X.unop
  letI := localToBig_isCocontinuous P hOpen hP S X.unop
  letI := sectionSmall (localToBig S X.unop) (localTopology P X.unop.left)
    ((Scheme.grothendieckTopology P).over S) F (none : RelativeBasis X.unop.left)
  let i := (sheafify ((Scheme.grothendieckTopology P).over S)
    (F ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).mapIso (localPointIso S X.unop).op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso i.hom).1

set_option backward.isDefEq.respectTransparency false in
/-- The reflector has specified objects and morphisms, via the certified small
upper reflector and the additive shrink equivalences. -/
def reflector : ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
    Sheaf ((Scheme.grothendieckTopology P).over S) AddCommGrpCat.{u} :=
  Adjunction.leftAdjointOfEquiv
    (G := sheafToPresheaf ((Scheme.grothendieckTopology P).over S) AddCommGrpCat.{u})
    (lowerHomEquiv _ (upperSectionsSmall P hOpen hP S))
    (lowerHomEquiv_comp _ (upperSectionsSmall P hOpen hP S))

set_option backward.isDefEq.respectTransparency false in
/-- The adjunction is assembled from the given Hom equivalences, with both
functions already specified; it does not select a reflector from existence. -/
def adjunction : reflector P hOpen hP S ⊣
    sheafToPresheaf ((Scheme.grothendieckTopology P).over S) AddCommGrpCat.{u} :=
  Adjunction.adjunctionOfEquivLeft
    (G := sheafToPresheaf ((Scheme.grothendieckTopology P).over S) AddCommGrpCat.{u})
    (lowerHomEquiv _ (upperSectionsSmall P hOpen hP S))
    (lowerHomEquiv_comp _ (upperSectionsSmall P hOpen hP S))

set_option backward.isDefEq.respectTransparency false in
/-- Lifting the specified unit gives precisely the upper sheafification unit. -/
theorem liftedUnit_fac (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Functor.whiskerRight ((adjunction P hOpen hP S).unit.app F)
        AddCommGrpCat.uliftFunctor.{u + 1, u} ≫
      (lowerLiftIso _ (upperSectionsSmall P hOpen hP S) F).hom.hom =
        CategoryTheory.toSheafify ((Scheme.grothendieckTopology P).over S)
          (F ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  let U := AddCommGrpCat.uliftFunctor.{u + 1, u}
  let E := (Functor.FullyFaithful.ofFullyFaithful U).whiskeringRight (Over S)ᵒᵖ
  change E.homEquiv (E.homEquiv.symm _) ≫ _ = _
  rw [Equiv.apply_symm_apply]
  change (sheafificationAdjunction _ AddCommGrpCat.{u + 1}).homEquiv _ _
    ((lowerLiftIso _ (upperSectionsSmall P hOpen hP S) F).inv ≫
      (sheafCompose _ U).map (𝟙 _) ≫ 𝟙 _) ≫ _ = _
  simp only [Category.comp_id, Adjunction.homEquiv_unit]
  change (CategoryTheory.toSheafify ((Scheme.grothendieckTopology P).over S)
      (F ⋙ U) ≫ (sheafToPresheaf _ _).map
        (lowerLiftIso _ (upperSectionsSmall P hOpen hP S) F).inv) ≫
      (sheafToPresheaf _ _).map
        (lowerLiftIso _ (upperSectionsSmall P hOpen hP S) F).hom = _
  erw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

end AlgebraicGeometry.Scheme.StandardBigSheafify

namespace CategoryTheory.Presheaf

variable {C : Type c} [Category.{v} C] (J : GrothendieckTopology C)
  {F G : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (α : F ⟶ G)

lemma isLocallyInjective_of_addCommGrpUlift
    [IsLocallyInjective J (Functor.whiskerRight α AddCommGrpCat.uliftFunctor.{u + 1, u})] :
    IsLocallyInjective J α where
  equalizerSieve_mem {X} x y h := by
    have hh : (Functor.whiskerRight α AddCommGrpCat.uliftFunctor.{u + 1, u}).app X
        (ULift.up x) =
      (Functor.whiskerRight α AddCommGrpCat.uliftFunctor.{u + 1, u}).app X (ULift.up y) :=
      congrArg ULift.up h
    have hc := equalizerSieve_mem J
      (Functor.whiskerRight α AddCommGrpCat.uliftFunctor.{u + 1, u}) (ULift.up x) (ULift.up y) hh
    convert hc using 1
    ext Y f
    change (F.map f.op x = F.map f.op y) ↔
      (ULift.up (F.map f.op x) : ULift.{u + 1} _) = ULift.up (F.map f.op y)
    exact ⟨congrArg ULift.up, congrArg ULift.down⟩

lemma isLocallySurjective_of_addCommGrpUlift
    [IsLocallySurjective J (Functor.whiskerRight α AddCommGrpCat.uliftFunctor.{u + 1, u})] :
    IsLocallySurjective J α where
  imageSieve_mem {X} x := by
    have hc := imageSieve_mem J
      (Functor.whiskerRight α AddCommGrpCat.uliftFunctor.{u + 1, u}) (ULift.up x)
    apply J.superset_covering _ hc
    rintro Y f ⟨z, hz⟩
    exact ⟨z.down, congrArg ULift.down hz⟩

end CategoryTheory.Presheaf

namespace AlgebraicGeometry.Scheme.StandardBigSheafify

variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [P.IsMultiplicative]
  (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
  (S : Scheme.{u})

include hOpen hP

omit hOpen hP in
/-- In the site-sized coefficient universe, the native plus construction has a
locally bijective unit. The forgetful-functor comparison is the concrete plus
comparison, with its colimit and multiequalizer preservation fixed explicitly. -/
private theorem upperUnit_locallyBijective (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallyInjective ((Scheme.grothendieckTopology P).over S)
        (CategoryTheory.toSheafify ((Scheme.grothendieckTopology P).over S)
          (F ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})) ∧
      Presheaf.IsLocallySurjective ((Scheme.grothendieckTopology P).over S)
        (CategoryTheory.toSheafify ((Scheme.grothendieckTopology P).over S)
          (F ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})) := by
  let K := (Scheme.grothendieckTopology P).over S
  letI : K.PreservesSheafification (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    GrothendieckTopology.instPreservesSheafification K (CategoryTheory.forget AddCommGrpCat.{u + 1})
  exact ⟨inferInstance, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
theorem unit_locallyInjective (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallyInjective ((Scheme.grothendieckTopology P).over S)
      ((adjunction P hOpen hP S).unit.app F) := by
  let J := (Scheme.grothendieckTopology P).over S
  let e := lowerLiftIso J (upperSectionsSmall P hOpen hP S) F
  letI : Presheaf.IsLocallyInjective J
      (Functor.whiskerRight ((adjunction P hOpen hP S).unit.app F)
        AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
    apply (Presheaf.isLocallyInjective_comp_iff J _ e.hom.hom).mp
    erw [liftedUnit_fac P hOpen hP S F]
    exact (upperUnit_locallyBijective P S F).1
  exact Presheaf.isLocallyInjective_of_addCommGrpUlift J _

set_option backward.isDefEq.respectTransparency false in
theorem unit_locallySurjective (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallySurjective ((Scheme.grothendieckTopology P).over S)
      ((adjunction P hOpen hP S).unit.app F) := by
  let J := (Scheme.grothendieckTopology P).over S
  let e := lowerLiftIso J (upperSectionsSmall P hOpen hP S) F
  letI : Presheaf.IsLocallySurjective J
      (Functor.whiskerRight ((adjunction P hOpen hP S).unit.app F)
        AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
    apply (Presheaf.isLocallySurjective_comp_iff J _ e.hom.hom).mp
    erw [liftedUnit_fac P hOpen hP S F]
    exact (upperUnit_locallyBijective P S F).2
  exact Presheaf.isLocallySurjective_of_addCommGrpUlift J _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
theorem wEqualsLocallyBijective :
    ((Scheme.grothendieckTopology P).over S).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  let J := (Scheme.grothendieckTopology P).over S
  let adj := adjunction P hOpen hP S
  letI : HasWeakSheafify J AddCommGrpCat.{u} := adj.isRightAdjoint
  letI (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
      Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J F) := by
    change Presheaf.IsLocallyInjective J
      ((sheafificationAdjunction J AddCommGrpCat.{u}).unit.app F)
    rw [← Adjunction.unit_leftAdjointUniq_hom_app adj
      (sheafificationAdjunction J AddCommGrpCat.{u}) F]
    letI : Presheaf.IsLocallyInjective J (adj.unit.app F) :=
      unit_locallyInjective P hOpen hP S F
    let i := (adj.leftAdjointUniq (sheafificationAdjunction J AddCommGrpCat.{u})).app F
    letI : IsIso ((sheafToPresheaf J AddCommGrpCat.{u}).map i.hom) := inferInstance
    exact Presheaf.isLocallyInjective_comp J (adj.unit.app F)
      ((sheafToPresheaf J AddCommGrpCat.{u}).map i.hom)
  letI (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
      Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J F) := by
    change Presheaf.IsLocallySurjective J
      ((sheafificationAdjunction J AddCommGrpCat.{u}).unit.app F)
    rw [← Adjunction.unit_leftAdjointUniq_hom_app adj
      (sheafificationAdjunction J AddCommGrpCat.{u}) F]
    letI : Presheaf.IsLocallySurjective J (adj.unit.app F) :=
      unit_locallySurjective P hOpen hP S F
    let i := (adj.leftAdjointUniq (sheafificationAdjunction J AddCommGrpCat.{u})).app F
    letI : IsIso ((sheafToPresheaf J AddCommGrpCat.{u}).map i.hom) := inferInstance
    exact Presheaf.isLocallySurjective_comp J (adj.unit.app F)
      ((sheafToPresheaf J AddCommGrpCat.{u}).map i.hom)
  exact GrothendieckTopology.WEqualsLocallyBijective.mk' J AddCommGrpCat.{u}

end AlgebraicGeometry.Scheme.StandardBigSheafify

namespace AlgebraicGeometry.Scheme.StandardBigSheafify

private theorem open_le_finiteType : @IsOpenImmersion.{u} ≤ @LocallyOfFiniteType.{u} := by
  intro X Y f hf
  letI := hf
  infer_instance

private theorem open_le_etale : @IsOpenImmersion.{u} ≤ @Etale.{u} := by
  intro X Y f hf
  letI := hf
  infer_instance

private theorem open_le_smooth : @IsOpenImmersion.{u} ≤ @Smooth.{u} := by
  intro X Y f hf
  letI := hf
  infer_instance

private theorem open_le_fppf : @IsOpenImmersion.{u} ≤ fppfProperty.{u} := by
  intro X Y f hf
  letI := hf
  exact ⟨inferInstance, inferInstance⟩

private theorem etale_le_finiteType : @Etale.{u} ≤ @LocallyOfFiniteType.{u} := by
  intro X Y f hf
  letI := hf
  infer_instance

private theorem smooth_le_finiteType : @Smooth.{u} ≤ @LocallyOfFiniteType.{u} := by
  intro X Y f hf
  letI := hf
  infer_instance

private theorem fppf_le_finiteType :
    fppfProperty.{u} ≤ @LocallyOfFiniteType.{u} := by
  intro X Y f hf
  letI := hf.2
  infer_instance

private theorem open_le_syntomic : @IsOpenImmersion.{u} ≤ @Syntomic.{u} := by
  intro X Y f hf
  letI := hf
  exact Smooth.syntomic (inferInstance : Smooth f)

private theorem syntomic_le_finiteType :
    @Syntomic.{u} ≤ @LocallyOfFiniteType.{u} := by
  intro X Y f hf
  apply (Scheme.Hom.locallyOfFiniteType_iff_locallyOfType f).mpr
  refine ⟨fun x ↦ ?_⟩
  have hfp : LocallyOfFinitePresentation f := Syntomic.locallyOfFinitePresentation hf
  have htype : LocallyOfType RingHom.FinitePresentation f :=
    (Scheme.Hom.locallyOfFinitePresentation_iff_locallyOfType f).mp hfp
  obtain ⟨U, hx, V, e, h⟩ :=
    htype.property x
  exact ⟨U, hx, V, e, RingHom.FiniteType.of_finitePresentation h⟩

private instance smooth_multiplicative : MorphismProperty.IsMultiplicative (@Smooth.{u}) where
  id_mem _ := open_le_smooth _ inferInstance

instance (priority := 1100) zariski_hasWeakSheafify (S : Scheme.{u}) :
    HasWeakSheafify (Scheme.zariskiTopology.over S) AddCommGrpCat.{u} :=
  (adjunction _ le_rfl open_le_finiteType S).isRightAdjoint

instance (priority := 1100) etale_hasWeakSheafify (S : Scheme.{u}) :
    HasWeakSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u} :=
  (adjunction _ open_le_etale etale_le_finiteType S).isRightAdjoint

instance (priority := 1100) smooth_hasWeakSheafify (S : Scheme.{u}) :
    HasWeakSheafify ((Scheme.grothendieckTopology @Smooth).over S) AddCommGrpCat.{u} :=
  (adjunction _ open_le_smooth smooth_le_finiteType S).isRightAdjoint

instance (priority := 1100) fppf_hasWeakSheafify (S : Scheme.{u}) :
    HasWeakSheafify (Scheme.fppfTopology.over S) AddCommGrpCat.{u} :=
  (adjunction _ open_le_fppf fppf_le_finiteType S).isRightAdjoint

instance (priority := 1100) syntomic_hasWeakSheafify (S : Scheme.{u}) :
    HasWeakSheafify ((Scheme.grothendieckTopology @Syntomic).over S)
      AddCommGrpCat.{u} :=
  (adjunction _ open_le_syntomic syntomic_le_finiteType S).isRightAdjoint

instance (priority := 1100) zariski_wEqualsLocallyBijective (S : Scheme.{u}) :
    (Scheme.zariskiTopology.over S).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective _ le_rfl open_le_finiteType S

instance (priority := 1100) etale_wEqualsLocallyBijective (S : Scheme.{u}) :
    (Scheme.etaleTopology.over S).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective _ open_le_etale etale_le_finiteType S

instance (priority := 1100) smooth_wEqualsLocallyBijective (S : Scheme.{u}) :
    ((Scheme.grothendieckTopology @Smooth).over S).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective _ open_le_smooth smooth_le_finiteType S

instance (priority := 1100) fppf_wEqualsLocallyBijective (S : Scheme.{u}) :
    (Scheme.fppfTopology.over S).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective _ open_le_fppf fppf_le_finiteType S

instance (priority := 1100) syntomic_wEqualsLocallyBijective (S : Scheme.{u}) :
    ((Scheme.grothendieckTopology @Syntomic).over S).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  wEqualsLocallyBijective _ open_le_syntomic syntomic_le_finiteType S

end AlgebraicGeometry.Scheme.StandardBigSheafify

namespace AlgebraicGeometry.Scheme.Zariski.Small

/-- Use the given open-range inverse and its explicit adjunction when checking
flatness; this avoids searching for an adjoint to the whole range functor. -/
instance (priority := 1100) rangeInverse_representablyFlat (S : Scheme.{u}) :
    RepresentablyFlat (Scheme.smallZariskiOpenEquivalence S).inverse := by
  let e := Scheme.smallZariskiOpenEquivalence S
  letI : e.inverse.IsRightAdjoint := e.toAdjunction.isRightAdjoint
  exact RepresentablyFlat.of_isRightAdjoint e.inverse

end AlgebraicGeometry.Scheme.Zariski.Small

namespace AlgebraicGeometry.StandardTopology.Big

/-- The existing weak-sheafification obligation for the other standard big sites. -/
theorem nonZariski_over_hasWeakSheafify (τ : StandardTopology) (hτ : τ ≠ .zariski)
    (S : Scheme.{u}) : ∀ U : Over S,
      HasWeakSheafify ((τ.overTopology S).over U) AddCommGrpCat.{u} := sorry

/-- The Zariski branch uses the specified open-site construction; the other
standard topologies retain their separate, named proof obligation. -/
instance over_hasWeakSheafify (τ : StandardTopology) (S : Scheme.{u}) :
    ∀ U : Over S,
      HasWeakSheafify ((τ.overTopology S).over U) AddCommGrpCat.{u} := by
  classical
  by_cases hτ : τ = .zariski
  · subst τ
    exact Scheme.Zariski.Big.over_addCommGrpHasWeakSheafify S
  · exact nonZariski_over_hasWeakSheafify τ hτ S

/-- The existing local-bijectivity obligation for the other standard big sites. -/
theorem nonZariski_over_wEqualsLocallyBijective (τ : StandardTopology) (hτ : τ ≠ .zariski)
    (S : Scheme.{u}) : ∀ U : Over S,
      ((τ.overTopology S).over U).WEqualsLocallyBijective AddCommGrpCat.{u} := sorry

/-- The Zariski branch is transported along the actual big-slice equivalence. -/
instance over_wEqualsLocallyBijective (τ : StandardTopology) (S : Scheme.{u}) :
    ∀ U : Over S,
      ((τ.overTopology S).over U).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  classical
  by_cases hτ : τ = .zariski
  · subst τ
    exact Scheme.Zariski.Big.over_addCommGrpWEqualsLocallyBijective S
  · exact nonZariski_over_wEqualsLocallyBijective τ hτ S

/-- Ring-to-abelian-group sheaf composition exists on every slice of a standard
big scheme site. -/
instance over_hasSheafCompose_ring_addCommGrp (τ : StandardTopology) (S : Scheme.{u}) :
    ∀ U : Over S, ((τ.overTopology S).over U).HasSheafCompose
      (forget₂ RingCat.{u} AddCommGrpCat.{u}) :=
  sorry

end AlgebraicGeometry.StandardTopology.Big

namespace AlgebraicGeometry.Scheme.Zariski.Small

/-- Slicing the open-range small model preserves essential smallness. -/
instance overEssentiallySmall (S : Scheme.{u}) (U : S.smallZariskiSite) :
    EssentiallySmall.{u} (Over U) := by
  change EssentiallySmall.{u} (CostructuredArrow (𝟭 _) U)
  infer_instance

/-- The reflector on an open-immersion slice is transported from its small
model, whose size is supplied by the fully faithful open-range functor. -/
noncomputable def overSheafification (S : Scheme.{u}) (U : S.smallZariskiSite) :
    ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      Sheaf (S.smallZariskiTopology.over U) AddCommGrpCat.{u} :=
  smallSheafify (S.smallZariskiTopology.over U) AddCommGrpCat.{u}

/-- The specified slice reflector is left adjoint to inclusion of sheaves. -/
noncomputable def overSheafificationAdjunction (S : Scheme.{u}) (U : S.smallZariskiSite) :
    overSheafification S U ⊣
      sheafToPresheaf (S.smallZariskiTopology.over U) AddCommGrpCat.{u} :=
  smallSheafificationAdjunction _ _

/-- Abelian-group-valued weak sheafification exists on every slice of the small
Zariski site of a scheme. -/
instance over_hasWeakSheafify (S : Scheme.{u}) :
    ∀ U : S.smallZariskiSite,
      HasWeakSheafify (S.smallZariskiTopology.over U) AddCommGrpCat.{u} :=
  fun U => (overSheafificationAdjunction S U).isRightAdjoint

/-- On every slice of the small Zariski site, sheafification equivalences are exactly
the locally bijective morphisms. -/
instance over_wEqualsLocallyBijective (S : Scheme.{u}) :
    ∀ U : S.smallZariskiSite,
      (S.smallZariskiTopology.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  fun U => GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u}
    (S.smallZariskiTopology.over U)

end AlgebraicGeometry.Scheme.Zariski.Small

namespace AlgebraicGeometry.Scheme.Etale.Small

/-- Abelian-group-valued weak sheafification exists on every slice of the small
étale site of a scheme. -/
instance over_hasWeakSheafify (S : Scheme.{u}) :
    ∀ U : S.Etale,
      HasWeakSheafify (S.smallEtaleTopology.over U) AddCommGrpCat.{u} :=
  fun U => (overSheafificationAdjunction S U).isRightAdjoint

/-- On every slice of the small étale site, sheafification equivalences are exactly
the locally bijective morphisms. -/
instance over_wEqualsLocallyBijective (S : Scheme.{u}) :
    ∀ U : S.Etale,
      (S.smallEtaleTopology.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  overWEqualsLocallyBijective S

end AlgebraicGeometry.Scheme.Etale.Small
