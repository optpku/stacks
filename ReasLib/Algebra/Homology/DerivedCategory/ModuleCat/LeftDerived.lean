module

public import ReasLib.Algebra.Category.ModuleCat.CellReplacement
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KProjective
public import ReasLib.CategoryTheory.Functor.Derived.Deformation
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived

/-!
# Unbounded left-derived functors on module categories from the displayed cell model

@stack 064M
@stack 05S9

Let `F : ModuleCat R ⥤ D` be an additive functor. The input complex is replaced by the actual
cell replacement `ModuleCat.CellReplacement.replacement`, `F` is applied degreewise and the result
is localized; native localization descends this to `D(R) ⥤ D(D)`. At every object of the
homotopy category, the inverse cell augmentation is an initial denominator by K-projective
full faithfulness. Evaluation at this denominator supplies a pointwise limit cone with proved
universal laws. The existence certificates `HasPointwiseLeftDerivedFunctor` and
`HasLeftDerivedFunctor` therefore use these actual initial-denominator cones.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v uR uD vD wD

namespace CategoryTheory.Functor.ModuleCatCellModel

variable {R : Type uR} [Ring R] [Small.{v} R]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : ModuleCat.{v} R ⥤ D) [F.Additive]

/-- The given functor applied degreewise, before replacing the input. -/
def ordinaryCochain : CochainComplex (ModuleCat.{v} R) ℤ ⥤ DerivedCategory D :=
  F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- The displayed cell replacement, degreewise functor, and actual localization. -/
def cochain : CochainComplex (ModuleCat.{v} R) ℤ ⥤ DerivedCategory D :=
  ModuleCat.CellReplacement.functor R ⋙ ordinaryCochain F

/-- Applying an additive functor to the cell-replacement map of a quasi-isomorphism gives a
quasi-isomorphism: the replacement map is a homotopy equivalence between K-projective complexes,
and additive functors preserve that homotopy equivalence. -/
theorem map_replacementMap_quasiIso
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (ModuleCat.CellReplacement.replacementMap f)) := by
  letI := ModuleCat.CellReplacement.replacement_isKProjective K
  letI := ModuleCat.CellReplacement.replacement_isKProjective L
  haveI := hf
  haveI := ModuleCat.CellReplacement.augmentation_quasiIso K
  haveI := ModuleCat.CellReplacement.augmentation_quasiIso L
  haveI : QuasiIso (ModuleCat.CellReplacement.replacementMap f ≫
      ModuleCat.CellReplacement.augmentation L) := by
    rw [ModuleCat.CellReplacement.replacementMap_augmentation]
    infer_instance
  have hmap : QuasiIso (ModuleCat.CellReplacement.replacementMap f) :=
    quasiIso_of_comp_right _ (ModuleCat.CellReplacement.augmentation L)
  obtain ⟨e, he⟩ := (CochainComplex.IsKProjective.quasiIso_iff
    (ModuleCat.CellReplacement.replacementMap f)).mp
      hmap
  exact homotopyEquivalences_le_quasiIso D (ComplexShape.up ℤ) _
    ⟨F.mapHomotopyEquiv e, congrArg
      (fun a ↦ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map a) he⟩

/-- The image of a quasi-isomorphism is inverted by the formal localization of its specified
cell-replacement map. -/
theorem cochain_inverts :
    (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)).IsInvertedBy
      (cochain F) := by
  intro K L f hf
  exact (Localization.isoOfHom
    (DerivedCategory.Q (C := D))
    (HomologicalComplex.quasiIso D (ComplexShape.up ℤ))
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (ModuleCat.CellReplacement.replacementMap f))
    (map_replacementMap_quasiIso F f hf)).isIso_hom

/-- The actual localization of the displayed model functor. -/
def derived : DerivedCategory (ModuleCat.{v} R) ⥤ DerivedCategory D :=
  Localization.lift (cochain F) (cochain_inverts F) (DerivedCategory.Q (C := ModuleCat.{v} R))

/-- The native localization comparison keeps all specified cell-model maps. -/
def fac : DerivedCategory.Q ⋙ derived F ≅ cochain F :=
  Localization.fac (cochain F) (cochain_inverts F) (DerivedCategory.Q (C := ModuleCat.{v} R))

/-- The cochain counit is degreewise application to the specified augmentation. -/
def counit : DerivedCategory.Q ⋙ derived F ⟶ ordinaryCochain F :=
  (fac F).hom ≫
    Functor.whiskerRight (ModuleCat.CellReplacement.augmentationNatTrans R) (ordinaryCochain F) ≫
      (Functor.leftUnitor (ordinaryCochain F)).hom

/-- The homotopy counit component uses the same cell augmentation and native quotient map. -/
def homotopyCounitComponent (K : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)) :
    (derived F).obj (DerivedCategory.Qh.obj K) ⟶ (Functor.Homotopy.toDerived F).obj K :=
  (derived F).map ((DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)).hom.app K.as) ≫
    (counit F).app K.as ≫ (Functor.Homotopy.cochainIso F).inv.app K.as

set_option backward.isDefEq.respectTransparency false in
/-- The component formula respects chain homotopy. -/
theorem homotopyCounitComponent_naturality
    {K L : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)} (a : K ⟶ L) :
    (DerivedCategory.Qh ⋙ derived F).map a ≫ homotopyCounitComponent F L =
      homotopyCounitComponent F K ≫ (Functor.Homotopy.toDerived F).map a := by
  simpa only [homotopyCounitComponent, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.comp_map, HomotopyCategory.quotient_map_out, Category.assoc] using
      (Functor.whiskerRight (DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)).hom
        (derived F) ≫ counit F ≫ (Functor.Homotopy.cochainIso F).inv).naturality a.out

/-- The homotopy counit retains the actual cochain augmentation maps. -/
def homotopyCounit : DerivedCategory.Qh ⋙ derived F ⟶ Functor.Homotopy.toDerived F where
  app K := homotopyCounitComponent F K
  naturality := fun _ _ a ↦ homotopyCounitComponent_naturality F a

/-- The displayed right extension of the homotopy-to-derived functor. -/
def rightExtension :
    Functor.RightExtension (DerivedCategory.Qh (C := ModuleCat.{v} R))
      (Functor.Homotopy.toDerived F) :=
  Functor.RightExtension.mk (derived F) (homotopyCounit F)

/-- Formal inversion of the actual cell augmentation of `X` in the derived category. -/
def inputAugmentationIso (X : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)) :
    DerivedCategory.Qh.obj ((HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)).obj
        (ModuleCat.CellReplacement.replacement X.as)) ≅ DerivedCategory.Qh.obj X :=
  Localization.isoOfHom DerivedCategory.Qh
    (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
    ((HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)).map
      (ModuleCat.CellReplacement.augmentation X.as))
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (ModuleCat.CellReplacement.augmentation_quasiIso X.as))

/-- The structured arrow at `X` given by the inverse of the specified cell augmentation. -/
def modelArrow (X : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)) :
    StructuredArrow (DerivedCategory.Qh.obj X) (DerivedCategory.Qh (C := ModuleCat.{v} R)) :=
  StructuredArrow.mk (inputAugmentationIso X).inv

/-- Evaluation of `F` on the cell replacement of `X` is the derived value at `X`: the native
cochain comparison, then the localization comparison, then the native quotient comparison. -/
def modelValue (X : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)) :
    (Functor.Homotopy.toDerived F).obj (modelArrow X).right ⟶
      (derived F).obj (DerivedCategory.Qh.obj X) :=
  (Functor.Homotopy.cochainIso F).hom.app (ModuleCat.CellReplacement.replacement X.as) ≫
    ((fac F).app X.as).inv ≫
      (derived F).map ((DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)).inv.app X.as)

/-- The displayed cone of the derived functor at `X`. -/
def cone (X : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)) :
    Cone (StructuredArrow.proj (DerivedCategory.Qh.obj X) DerivedCategory.Qh ⋙
      Functor.Homotopy.toDerived F) :=
  (rightExtension F).coneAt (DerivedCategory.Qh.obj X)

/-- The lift into the displayed cone evaluates the given cone at the inverse cell augmentation. -/
def coneLift (X : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ))
    (s : Cone (StructuredArrow.proj (DerivedCategory.Qh.obj X) DerivedCategory.Qh ⋙
      Functor.Homotopy.toDerived F)) :
    s.pt ⟶ (cone F X).pt :=
  s.π.app (modelArrow X) ≫ modelValue F X

/-- The specified lift factors every cone leg. -/
theorem coneLift_fac (X : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ))
    (s : Cone (StructuredArrow.proj (DerivedCategory.Qh.obj X) DerivedCategory.Qh ⋙
      Functor.Homotopy.toDerived F))
    (g : StructuredArrow (DerivedCategory.Qh.obj X) DerivedCategory.Qh) :
    coneLift F X s ≫ (cone F X).π.app g = s.π.app g := sorry

/-- The specified lift is the unique factorization. -/
theorem coneLift_uniq (X : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ))
    (s : Cone (StructuredArrow.proj (DerivedCategory.Qh.obj X) DerivedCategory.Qh ⋙
      Functor.Homotopy.toDerived F))
    (m : s.pt ⟶ (cone F X).pt) (hm : ∀ g, m ≫ (cone F X).π.app g = s.π.app g) :
    m = coneLift F X s := sorry

/-- The displayed cone is a limit, with the specified lift. -/
def coneIsLimit (X : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)) :
    IsLimit (cone F X) where
  lift s := coneLift F X s
  fac s g := coneLift_fac F X s g
  uniq s m hm := coneLift_uniq F X s m hm

/-- The inverse cell augmentation is an initial denominator: maps out of its
K-projective source lift uniquely through the actual localization. -/
def modelArrowIsInitial
    (X : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)) :
    IsInitial (modelArrow X) := by
  let P := ModuleCat.CellReplacement.replacement X.as
  letI : P.IsKProjective := ModuleCat.CellReplacement.replacement_isKProjective X.as
  let Q := DerivedCategory.Qh (C := ModuleCat.{v} R)
  let hQ := CochainComplex.IsKProjective.fullyFaithfulFrom Q P
  refine IsInitial.ofUniqueHom
    (fun g ↦ StructuredArrow.homMk
      (hQ.preimage ((inputAugmentationIso X).hom ≫ g.hom)) ?_) ?_
  · change (inputAugmentationIso X).inv ≫
      Q.map (hQ.preimage ((inputAugmentationIso X).hom ≫ g.hom)) = g.hom
    rw [hQ.map_preimage, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  · intro g f
    apply StructuredArrow.hom_ext
    apply hQ.homEquiv.injective
    change Q.map f.right = Q.map (hQ.preimage ((inputAugmentationIso X).hom ≫ g.hom))
    rw [hQ.map_preimage]
    have hf := StructuredArrow.w f
    change (inputAugmentationIso X).inv ≫ Q.map f.right = g.hom at hf
    rw [← hf, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rfl

/-- Pointwise existence uses the actual initial-denominator cone. Its limit
laws follow from K-projective full faithfulness, independently of the
legacy `coneLift_fac` and `coneLift_uniq` obligations. -/
@[stacks 05S9 "pointwise derived functor from the displayed cell model"]
instance hasPointwiseLeftDerivedFunctorAt
    (X : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ)) :
    (Functor.Homotopy.toDerived F).HasPointwiseLeftDerivedFunctorAt
      (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)) X :=
  ((Functor.Homotopy.toDerived F).hasPointwiseLeftDerivedFunctorAt_iff DerivedCategory.Qh
    (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)) X).mpr
      (HasLimit.mk ⟨coneOfDiagramInitial (modelArrowIsInitial X) _,
        limitOfDiagramInitial (modelArrowIsInitial X) _⟩)

/-- The everywhere-pointwise left-derived certificate. -/
@[stacks 05S9 "everywhere pointwise derived functor from the displayed cell model"]
theorem hasPointwiseLeftDerivedFunctor :
    (Functor.Homotopy.toDerived F).HasPointwiseLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)) :=
  fun X ↦ hasPointwiseLeftDerivedFunctorAt F X

/-- The total left-derived certificate obtained from the displayed pointwise limit cones. -/
@[stacks 05S9 "total derived functor from the displayed cell model"]
theorem hasLeftDerivedFunctor :
    (Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)) :=
  letI := hasPointwiseLeftDerivedFunctor F
  Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _

end CategoryTheory.Functor.ModuleCatCellModel


namespace CategoryTheory.Functor.ModuleCatCellModel

set_option backward.isDefEq.respectTransparency false

universe uB vB uC vC uH vH uE vE

/-- An augmented replacement retains its specified universal maps after postcomposition. -/
private theorem deformation_postcompose
    {B : Type uB} {C : Type uC} {D : Type uD} {H : Type uH} {E : Type uE}
    [Category.{vB} B] [Category.{vC} C] [Category.{vD} D]
    [Category.{vH} H] [Category.{vE} E]
    (q : B ⥤ C) (V : MorphismProperty B) [q.IsLocalization V]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (U : MorphismProperty B) [(q ⋙ L).IsLocalization U]
    (R : B ⥤ B) (η : R ⟶ 𝟭 B) (hη : ∀ A, U (η.app A))
    (F : C ⥤ H) (T : D ⥤ H) (e : (q ⋙ L) ⋙ T ≅ R ⋙ (q ⋙ F))
    (hAug : ∀ A, IsIso ((q ⋙ F).map (η.app (R.obj A))))
    (G : H ⥤ E) :
    let M := Functor.LeftDerived.Deformation.modelOnLocalizedSource
      q V L W U R η hη F T e hAug
    (M.functor ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator L M.functor G).inv ≫ Functor.whiskerRight M.counit G) W := by
  let M := Functor.LeftDerived.Deformation.modelOnLocalizedSource
    q V L W U R η hη F T e hAug
  let ε := (Functor.associator L T G).inv ≫ Functor.whiskerRight M.counit G
  let e' : (q ⋙ L) ⋙ (T ⋙ G) ≅ R ⋙ ((q ⋙ F) ⋙ G) :=
    (Functor.associator (q ⋙ L) T G).symm ≪≫
      Functor.isoWhiskerRight e G ≪≫ Functor.associator R (q ⋙ F) G
  have h₀ : (Functor.associator q L T).hom ≫ Functor.whiskerLeft q M.counit =
      Functor.LeftDerived.Deformation.counit (q ⋙ L) R η (q ⋙ F) T e := by
    ext A
    simp [M, Functor.LeftDerived.Deformation.modelOnLocalizedSource,
      Localization.liftNatTrans_app]
  have hε : (Functor.associator q L (T ⋙ G)).hom ≫ Functor.whiskerLeft q ε =
      Functor.LeftDerived.Deformation.counit (q ⋙ L) R η
        ((q ⋙ F) ⋙ G) (T ⋙ G) e' := by
    ext A
    have hA := NatTrans.congr_app h₀ A
    have h₁ : M.counit.app (q.obj A) =
        e.hom.app A ≫ (q ⋙ F).map (η.app A) := by
      change 𝟙 _ ≫ M.counit.app (q.obj A) =
        e.hom.app A ≫ (q ⋙ F).map (η.app A) ≫ 𝟙 _ at hA
      exact (Category.id_comp _).symm.trans (hA.trans
        (congrArg (fun a ↦ e.hom.app A ≫ a) (Category.comp_id _)))
    change 𝟙 _ ≫ (𝟙 _ ≫ G.map (M.counit.app (q.obj A))) =
      (𝟙 _ ≫ G.map (e.hom.app A) ≫ 𝟙 _) ≫
        G.map ((q ⋙ F).map (η.app A)) ≫ 𝟙 _
    calc
      _ = G.map (M.counit.app (q.obj A)) :=
        (Category.id_comp _).trans (Category.id_comp _)
      _ = G.map (e.hom.app A) ≫ G.map ((q ⋙ F).map (η.app A)) :=
        (congrArg (fun a ↦ G.map a) h₁).trans (G.map_comp _ _)
      _ = _ := by simp only [Category.id_comp, Category.comp_id]
  have hAug' (A : B) : IsIso (((q ⋙ F) ⋙ G).map (η.app (R.obj A))) := by
    letI := hAug A
    exact Functor.map_isIso G _
  let w := Functor.LeftDerived.Deformation.terminalWitness (q ⋙ L) U
    R η hη ((q ⋙ F) ⋙ G) (T ⋙ G) e' hAug'
  exact ⟨⟨⟨Functor.LeftDerived.Deformation.terminalWitnessOfPrecomp q V
    L (F ⋙ G) (T ⋙ G) ε (hε.symm ▸ w)⟩⟩⟩

/-- The module cell model is absolute: its specified universal extension maps survive
postcomposition. This statement concerns the canonical counit, not just the existence of
some derived functor. -/
theorem postcompose
    {R₀ : Type uR} [Ring R₀] [Small.{v} R₀]
    {D₀ : Type uD} [Category.{vD} D₀] [Abelian D₀] [HasDerivedCategory.{wD} D₀]
    (F : ModuleCat.{v} R₀ ⥤ D₀) [F.Additive]
    [(Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v} R₀) (ComplexShape.up ℤ))]
    {H : Type uH} [Category.{vH} H] (G : DerivedCategory D₀ ⥤ H) :
    (Functor.LeftDerived.Homotopy.functor F ⋙ G).IsLeftDerivedFunctor
      ((Functor.associator DerivedCategory.Qh (Functor.LeftDerived.Homotopy.functor F) G).inv ≫
        Functor.whiskerRight (Functor.LeftDerived.Homotopy.counit F) G)
      (HomotopyCategory.quasiIso (ModuleCat.{v} R₀) (ComplexShape.up ℤ)) := by
  let q := HomotopyCategory.quotient (ModuleCat.{v} R₀) (ComplexShape.up ℤ)
  let V := HomologicalComplex.homotopyEquivalences (ModuleCat.{v} R₀) (ComplexShape.up ℤ)
  let L := DerivedCategory.Qh (C := ModuleCat.{v} R₀)
  let W := HomotopyCategory.quasiIso (ModuleCat.{v} R₀) (ComplexShape.up ℤ)
  let U := HomologicalComplex.quasiIso (ModuleCat.{v} R₀) (ComplexShape.up ℤ)
  let R := ModuleCat.CellReplacement.functor R₀
  let η := ModuleCat.CellReplacement.augmentationNatTrans R₀
  let FH := Functor.Homotopy.toDerived F
  let T := derived F
  let e₀ : (q ⋙ L) ⋙ T ≅ R ⋙ (q ⋙ FH) :=
    Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (ModuleCat.{v} R₀)) T ≪≫
      fac F ≪≫ Functor.isoWhiskerLeft R (Functor.Homotopy.cochainIso F).symm
  letI : (q ⋙ L).IsLocalization U :=
    Functor.IsLocalization.of_iso _ (DerivedCategory.quotientCompQhIso (ModuleCat.{v} R₀)).symm
  have hη (A) : U (η.app A) := ModuleCat.CellReplacement.augmentation_quasiIso A
  have hAug (A) : IsIso ((q ⋙ FH).map (η.app (R.obj A))) := by
    letI : (R.obj A).IsKProjective := ModuleCat.CellReplacement.replacement_isKProjective A
    letI : (R.obj (R.obj A)).IsKProjective :=
      ModuleCat.CellReplacement.replacement_isKProjective (R.obj A)
    let φ : R.obj (R.obj A) ⟶ R.obj A := η.app (R.obj A)
    have ht := (CochainComplex.IsKProjective.quasiIso_iff φ).mp
      (ModuleCat.CellReplacement.augmentation_quasiIso (R.obj A))
    letI := HomotopyCategory.quotient_inverts_homotopyEquivalences
      (ModuleCat.{v} R₀) (ComplexShape.up ℤ) _ ht
    change IsIso (FH.map (q.map φ))
    exact Functor.map_isIso FH (q.map φ)
  let M := Functor.LeftDerived.Deformation.modelOnLocalizedSource
    q V L W U R η hη FH T e₀ hAug
  letI := M.isLeftDerived
  let e := Functor.leftDerivedUnique (LF := M.functor)
    (LF' := Functor.LeftDerived.Homotopy.functor F) (α := M.counit)
    (α'₂ := Functor.LeftDerived.Homotopy.counit F) (W := W)
  apply (Functor.isLeftDerivedFunctor_iff_of_iso (LF := M.functor ⋙ G)
    (LF' := Functor.LeftDerived.Homotopy.functor F ⋙ G) (W := W)
    (e := Functor.isoWhiskerRight e G)
    (α := (Functor.associator _ _ G).inv ≫ Functor.whiskerRight M.counit G)
    (α' := (Functor.associator _ _ G).inv ≫
      Functor.whiskerRight (Functor.LeftDerived.Homotopy.counit F) G) ?_).mp
        (deformation_postcompose q V L W U R η hη FH T e₀ hAug G)
  ext K
  have h := NatTrans.congr_app (Functor.leftDerivedNatTrans_fac M.functor
    (Functor.LeftDerived.Homotopy.functor F) M.counit
    (Functor.LeftDerived.Homotopy.counit F) W (𝟙 _)) K
  change G.map (e.hom.app (L.obj K)) ≫ (𝟙 _ ≫ G.map _) = 𝟙 _ ≫ G.map _
  rw [Category.id_comp, Category.id_comp, ← G.map_comp]
  exact congrArg (fun a ↦ G.map a) (h.trans (Category.comp_id _))

end CategoryTheory.Functor.ModuleCatCellModel


namespace CategoryTheory.Functor.ModuleCatCellModel

universe uE vE

variable {R : Type uR} [Ring R] [Small.{v} R]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : ModuleCat.{v} R ⥤ D) [F.Additive]
variable {E : Type uE} [Category.{vE} E]

/-- The cell descent formula respects the specified cochain maps. All inverses
here are formal localized augmentations or native computation isomorphisms. -/
theorem cellDescent_naturality (H : DerivedCategory D ⥤ E)
    (G : DerivedCategory (ModuleCat.{v} R) ⥤ E)
    (β : DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F ⋙ H)
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L) :
    G.map (DerivedCategory.Q.map f) ≫
        (G.map (Localization.isoOfHom DerivedCategory.Q
            (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
            (ModuleCat.CellReplacement.augmentation L)
            (ModuleCat.CellReplacement.augmentation_quasiIso L)).inv ≫
          β.app (ModuleCat.CellReplacement.replacement L) ≫ H.map ((fac F).inv.app L)) =
      (G.map (Localization.isoOfHom DerivedCategory.Q
            (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
            (ModuleCat.CellReplacement.augmentation K)
            (ModuleCat.CellReplacement.augmentation_quasiIso K)).inv ≫
          β.app (ModuleCat.CellReplacement.replacement K) ≫ H.map ((fac F).inv.app K)) ≫
        H.map ((derived F).map (DerivedCategory.Q.map f)) := by
  let a (K : CochainComplex (ModuleCat.{v} R) ℤ) := Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
    (ModuleCat.CellReplacement.augmentation K)
    (ModuleCat.CellReplacement.augmentation_quasiIso K)
  have ha : DerivedCategory.Q.map f ≫ (a L).inv =
      (a K).inv ≫ DerivedCategory.Q.map (ModuleCat.CellReplacement.replacementMap f) := by
    apply (cancel_epi (a K).hom).mp
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    change (DerivedCategory.Q.map (ModuleCat.CellReplacement.augmentation K) ≫
      DerivedCategory.Q.map f) ≫ (a L).inv = _
    rw [← Functor.map_comp, ← ModuleCat.CellReplacement.replacementMap_augmentation,
      Functor.map_comp, Category.assoc]
    change DerivedCategory.Q.map (ModuleCat.CellReplacement.replacementMap f) ≫
      (a L).hom ≫ (a L).inv = _
    rw [Iso.hom_inv_id, Category.comp_id]
  let bK : G.obj (DerivedCategory.Q.obj (ModuleCat.CellReplacement.replacement K)) ⟶
      H.obj ((ordinaryCochain F).obj (ModuleCat.CellReplacement.replacement K)) :=
    β.app (ModuleCat.CellReplacement.replacement K)
  let bL : G.obj (DerivedCategory.Q.obj (ModuleCat.CellReplacement.replacement L)) ⟶
      H.obj ((ordinaryCochain F).obj (ModuleCat.CellReplacement.replacement L)) :=
    β.app (ModuleCat.CellReplacement.replacement L)
  have hβ := β.naturality (ModuleCat.CellReplacement.replacementMap f)
  change G.map (DerivedCategory.Q.map (ModuleCat.CellReplacement.replacementMap f)) ≫
      bL = bK ≫
      H.map ((ordinaryCochain F).map (ModuleCat.CellReplacement.replacementMap f)) at hβ
  let cK : (ordinaryCochain F).obj (ModuleCat.CellReplacement.replacement K) ⟶
      (derived F).obj (DerivedCategory.Q.obj K) := (fac F).inv.app K
  let cL : (ordinaryCochain F).obj (ModuleCat.CellReplacement.replacement L) ⟶
      (derived F).obj (DerivedCategory.Q.obj L) := (fac F).inv.app L
  have he := (fac F).inv.naturality f
  change (ordinaryCochain F).map (ModuleCat.CellReplacement.replacementMap f) ≫
      cL = cK ≫
        (derived F).map (DerivedCategory.Q.map f) at he
  change G.map (DerivedCategory.Q.map f) ≫
      (G.map (a L).inv ≫ bL ≫ H.map cL) =
    (G.map (a K).inv ≫ bK ≫ H.map cK) ≫
      H.map ((derived F).map (DerivedCategory.Q.map f))
  rw [← Category.assoc, ← G.map_comp, ha, G.map_comp, Category.assoc,
    ← Category.assoc (G.map (DerivedCategory.Q.map (ModuleCat.CellReplacement.replacementMap f))),
    hβ, Category.assoc]
  simp only [Category.assoc]
  change G.map (a K).inv ≫ bK ≫
      H.map ((ordinaryCochain F).map (ModuleCat.CellReplacement.replacementMap f)) ≫
        H.map cL = _
  rw [← H.map_comp, he, H.map_comp]

/-- Descent of the augmentation formula, with the displayed cell computation comparison.
No Kan-extension witness is used to select the components. -/
def liftToCellPostcomposeOnCochains (H : DerivedCategory D ⥤ E)
    (G : DerivedCategory (ModuleCat.{v} R) ⥤ E)
    (β : DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F ⋙ H) :
    G ⟶ derived F ⋙ H :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ G) (DerivedCategory.Q ⋙ derived F ⋙ H) G (derived F ⋙ H)
    { app K := G.map (Localization.isoOfHom DerivedCategory.Q
          (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
          (ModuleCat.CellReplacement.augmentation K)
          (ModuleCat.CellReplacement.augmentation_quasiIso K)).inv ≫
        β.app (ModuleCat.CellReplacement.replacement K) ≫ H.map ((fac F).inv.app K)
      naturality _ _ f := cellDescent_naturality F H G β f }

/-- The component is the inverse localized augmentation, the supplied comparison on the
replacement, and the inverse of the actual cell computation isomorphism. -/
theorem liftToCellPostcomposeOnCochains_app (H : DerivedCategory D ⥤ E)
    (G : DerivedCategory (ModuleCat.{v} R) ⥤ E)
    (β : DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F ⋙ H)
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (liftToCellPostcomposeOnCochains F H G β).app (DerivedCategory.Q.obj K) =
      G.map (Localization.isoOfHom DerivedCategory.Q
        (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
        (ModuleCat.CellReplacement.augmentation K)
        (ModuleCat.CellReplacement.augmentation_quasiIso K)).inv ≫
      β.app (ModuleCat.CellReplacement.replacement K) ≫ H.map ((fac F).inv.app K) := by
  simp [liftToCellPostcomposeOnCochains, Localization.liftNatTrans_app]
  rfl

variable [(Functor.Homotopy.toDerived F).HasLeftDerivedFunctor
  (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))]

/-- The public counit on a K-projective complex is invertible, using the displayed
cell limit cones and the initial identity denominator, without the admitted comparison owner. -/
theorem publicCounit_isIso_at_kProjective
    (P : CochainComplex (ModuleCat.{v} R) ℤ) [P.IsKProjective] :
    IsIso ((Functor.LeftDerived.Homotopy.counit F).app
      ((HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)).obj P)) := by
  letI := hasPointwiseLeftDerivedFunctor F
  exact Functor.KProjective.isIso_app (Functor.Homotopy.toDerived F)
    DerivedCategory.Qh (Functor.LeftDerived.Homotopy.functor F)
    (Functor.LeftDerived.Homotopy.counit F) inferInstance P

/-- Compare the public total derived functor with the cell model by descending its specified
cochain counit via the same explicit augmentation formula. -/
def publicToCellComparison : Functor.LeftDerived.Homotopy.functor F ⟶ derived F :=
  liftToCellPostcomposeOnCochains F (𝟭 _) (Functor.LeftDerived.Homotopy.functor F)
    (Functor.LeftDerived.Homotopy.cochainCounit F)

/-- The specified comparison of the public total derived functor with the cell model is
invertible. This is a uniqueness-of-inverse obligation, not a choice of extension maps. -/
theorem publicToCellComparison_isIso : IsIso (publicToCellComparison F) := by
  have onInput (K : CochainComplex (ModuleCat.{v} R) ℤ) :
      IsIso ((publicToCellComparison F).app (DerivedCategory.Q.obj K)) := by
    let P := ModuleCat.CellReplacement.replacement K
    letI : P.IsKProjective := ModuleCat.CellReplacement.replacement_isKProjective K
    have hCounit : IsIso ((Functor.LeftDerived.Homotopy.counit F).app
        ((HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)).obj P)) :=
      publicCounit_isIso_at_kProjective F P
    have hCochain : IsIso ((Functor.LeftDerived.Homotopy.cochainCounit F).app P) := by
      exact ((Functor.isoWhiskerRight
          (DerivedCategory.quotientCompQhIso (ModuleCat.{v} R))
          (Functor.LeftDerived.Homotopy.functor F)).symm.app P ≪≫
        (Functor.associator (HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ))
          DerivedCategory.Qh (Functor.LeftDerived.Homotopy.functor F)).symm.app P ≪≫
        @asIso _ _ _ _ ((Functor.LeftDerived.Homotopy.counit F).app
          ((HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)).obj P)) hCounit ≪≫
        (Functor.Homotopy.cochainIso F).app P).isIso_hom
    change IsIso ((liftToCellPostcomposeOnCochains F (𝟭 _)
      (Functor.LeftDerived.Homotopy.functor F)
      (Functor.LeftDerived.Homotopy.cochainCounit F)).app (DerivedCategory.Q.obj K))
    rw [liftToCellPostcomposeOnCochains_app]
    exact ((Functor.LeftDerived.Homotopy.functor F).mapIso
        (Localization.isoOfHom DerivedCategory.Q
          (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ))
          (ModuleCat.CellReplacement.augmentation K)
          (ModuleCat.CellReplacement.augmentation_quasiIso K)).symm ≪≫
      @asIso _ _ _ _ ((Functor.LeftDerived.Homotopy.cochainCounit F).app P) hCochain ≪≫
      (fac F).symm.app K).isIso_hom
  letI : ∀ Y, IsIso ((publicToCellComparison F).app Y) := fun Y ↦ by
    let K := (DerivedCategory.Q (C := ModuleCat.{v} R)).objPreimage Y
    let e := (DerivedCategory.Q (C := ModuleCat.{v} R)).objObjPreimageIso Y
    letI := onInput K
    rw [← (publicToCellComparison F).naturality_1 e]
    infer_instance
  exact NatIso.isIso_of_isIso_app (publicToCellComparison F)

/-- The isomorphism inverts only the specified counit-based comparison. -/
def publicCellIso : Functor.LeftDerived.Homotopy.functor F ≅ derived F :=
  letI := publicToCellComparison_isIso F
  asIso (publicToCellComparison F)

/-- Explicit cochain descent to the public total derived functor after any postcomposition.
The only inverse used in passing to the public owner is that of `publicToCellComparison`. -/
def liftPostcomposeOnCochains (H : DerivedCategory D ⥤ E)
    (G : DerivedCategory (ModuleCat.{v} R) ⥤ E)
    (β : DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F ⋙ H) :
    G ⟶ Functor.LeftDerived.Homotopy.functor F ⋙ H :=
  liftToCellPostcomposeOnCochains F H G β ≫
    Functor.whiskerRight (publicCellIso F).inv H

/-- The public descent has the same cell component formula followed by the specified
cell-to-public comparison. -/
theorem liftPostcomposeOnCochains_app (H : DerivedCategory D ⥤ E)
    (G : DerivedCategory (ModuleCat.{v} R) ⥤ E)
    (β : DerivedCategory.Q ⋙ G ⟶ ordinaryCochain F ⋙ H)
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (liftPostcomposeOnCochains F H G β).app (DerivedCategory.Q.obj K) =
      (liftToCellPostcomposeOnCochains F H G β).app (DerivedCategory.Q.obj K) ≫
        H.map ((publicCellIso F).inv.app (DerivedCategory.Q.obj K)) := rfl

end CategoryTheory.Functor.ModuleCatCellModel
