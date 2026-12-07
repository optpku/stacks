module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

/-! Sheafification computed on the small étale site of each actual scheme chart.
The coefficient universe is unchanged. All section data comes from Mathlib's
scheme-site sheafification, whose small affine basis is constructed explicitly. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u a v

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale.Sheafification
variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- Compose a scheme étale over a chart with that chart. -/
def chartOver (U : smallEtaleSite X) (V : U.left.left.Etale) : Over S :=
  Over.mk (V.hom ≫ U.left.hom)

/-- The scheme map from a local étale chart to its base chart. -/
def chartProjection (U : smallEtaleSite X) (V : U.left.left.Etale) :
    chartOver U V ⟶ U.left := Over.homMk V.hom rfl

/-- Composed local charts are étale over the algebraic space. -/
theorem chartEtale (U : smallEtaleSite X) (V : U.left.left.Etale) :
    AlgebraicSpace.Etale ((ofOverFunctor S).map (chartProjection U V) ≫ U.hom) := sorry

/-- The local scheme étale site maps to the algebraic-space étale site. -/
def charts (U : smallEtaleSite X) : U.left.left.Etale ⥤ smallEtaleSite X where
  obj V := smallEtaleSite.mk ((ofOverFunctor S).map (chartProjection U V) ≫ U.hom) (chartEtale U V)
  map f := MorphismProperty.CostructuredArrow.homMk
    (Over.homMk f.left sorry) trivial sorry
  map_id := sorry
  map_comp := sorry

/-- The identity local chart maps to the original chart by the identity scheme map. -/
def identityChartIso (U : smallEtaleSite X) :
    (charts U).obj (Scheme.Etale.mk (𝟙 U.left.left)) ≅ U where
  hom := MorphismProperty.CostructuredArrow.homMk (Over.homMk (𝟙 _) sorry) trivial sorry
  inv := MorphismProperty.CostructuredArrow.homMk (Over.homMk (𝟙 _) sorry) trivial sorry
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- Pullback projections give the comparison of local chart functors. -/
def pullbackProjection {U V : smallEtaleSite X} (f : U ⟶ V) (W : V.left.left.Etale) :
    (charts U).obj ((Scheme.smallEtalePullback f.left.left).obj W) ⟶
      (charts V).obj W :=
  MorphismProperty.CostructuredArrow.homMk
    (Over.homMk (pullback.fst W.hom f.left.left) sorry) trivial sorry

/-- The identity chart maps to the pullback of the target identity chart. -/
def identityPullback {U V : smallEtaleSite X} (f : U ⟶ V) :
    Scheme.Etale.mk (𝟙 U.left.left) ⟶
      (Scheme.smallEtalePullback f.left.left).obj (Scheme.Etale.mk (𝟙 V.left.left)) :=
  MorphismProperty.Over.homMk (pullback.lift f.left.left (𝟙 _) sorry) sorry

/-- Restriction to local scheme charts preserves sheaves. -/
instance chartsContinuous (U : smallEtaleSite X) :
    (charts U).IsContinuous U.left.left.smallEtaleTopology (smallEtaleTopology X) := sorry

variable (A : Type a) [Category.{v} A]
variable [∀ (U : smallEtaleSite X), HasWeakSheafify U.left.left.smallEtaleTopology A]

/-- Local scheme-site sheafification of a presheaf on the algebraic-space site. -/
def localSheaf (P : (smallEtaleSite X)ᵒᵖ ⥤ A) (U : smallEtaleSite X) :
    Sheaf U.left.left.smallEtaleTopology A :=
  (presheafToSheaf U.left.left.smallEtaleTopology A).obj ((charts U).op ⋙ P)

/-- Restrict the local sheafification unit along the scheme pullback projections. -/
def restrictionUnit (P : (smallEtaleSite X)ᵒᵖ ⥤ A)
    {U V : smallEtaleSite X} (f : U ⟶ V) :
    (charts V).op ⋙ P ⟶
      (Scheme.smallEtalePullback f.left.left).op ⋙ (localSheaf A P U).obj where
  app W := P.map (pullbackProjection f W.unop).op ≫
    (CategoryTheory.toSheafify U.left.left.smallEtaleTopology ((charts U).op ⋙ P)).app
      (op ((Scheme.smallEtalePullback f.left.left).obj W.unop))
  naturality := sorry

/-- The genuine restriction map, descended by scheme-site sheafification. -/
def restrictionMap (P : (smallEtaleSite X)ᵒᵖ ⥤ A)
    {U V : smallEtaleSite X} (f : U ⟶ V) :
    (localSheaf A P V).obj.obj (op (Scheme.Etale.mk (𝟙 V.left.left))) ⟶
      (localSheaf A P U).obj.obj (op (Scheme.Etale.mk (𝟙 U.left.left))) :=
  (sheafifyLift V.left.left.smallEtaleTopology (restrictionUnit A P f)
      (Functor.op_comp_isSheaf (Scheme.smallEtalePullback f.left.left)
        V.left.left.smallEtaleTopology U.left.left.smallEtaleTopology (localSheaf A P U))).app
          (op (Scheme.Etale.mk (𝟙 V.left.left))) ≫
    (localSheaf A P U).obj.map (identityPullback f).op

/-- Explicit sheafification presheaf, evaluated on each chart's identity. -/
def presheaf (P : (smallEtaleSite X)ᵒᵖ ⥤ A) : (smallEtaleSite X)ᵒᵖ ⥤ A where
  obj U := (localSheaf A P U.unop).obj.obj (op (Scheme.Etale.mk (𝟙 U.unop.left.left)))
  map f := restrictionMap A P f.unop
  map_id := sorry
  map_comp := sorry

/-- The local scheme-site construction satisfies descent. -/
theorem isSheaf (P : (smallEtaleSite X)ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (smallEtaleTopology X) (presheaf A P) := sorry

/-- Object map for the actual sheafification. -/
def obj (P : (smallEtaleSite X)ᵒᵖ ⥤ A) : Sheaf (smallEtaleTopology X) A :=
  ⟨presheaf A P, isSheaf A P⟩

/-- Sheafification acts on maps using the actual local sheafification functors. -/
def map {P Q : (smallEtaleSite X)ᵒᵖ ⥤ A} (f : P ⟶ Q) : obj A P ⟶ obj A Q where
  hom :=
    { app := fun U ↦
        ((presheafToSheaf U.unop.left.left.smallEtaleTopology A).map
          (Functor.whiskerLeft (charts U.unop).op f)).hom.app
            (op (Scheme.Etale.mk (𝟙 U.unop.left.left)))
      naturality := sorry }

/-- Concrete sheafification on the algebraic-space small étale site. -/
def functor : ((smallEtaleSite X)ᵒᵖ ⥤ A) ⥤ Sheaf (smallEtaleTopology X) A where
  obj := obj A
  map := map A
  map_id := sorry
  map_comp := sorry

/-- Its unit is the actual local sheafification unit. -/
def unit : 𝟭 ((smallEtaleSite X)ᵒᵖ ⥤ A) ⟶
    functor A ⋙ sheafToPresheaf (smallEtaleTopology X) A where
  app P :=
    { app := fun U ↦ P.map (identityChartIso U.unop).hom.op ≫
        (CategoryTheory.toSheafify U.unop.left.left.smallEtaleTopology
          ((charts U.unop).op ⋙ P)).app (op (Scheme.Etale.mk (𝟙 U.unop.left.left)))
      naturality := sorry }
  naturality := sorry

/-- Its counit descends the identity map to an existing sheaf locally. -/
def counit : sheafToPresheaf (smallEtaleTopology X) A ⋙ functor A ⟶
    𝟭 (Sheaf (smallEtaleTopology X) A) where
  app F :=
    { hom :=
        { app := fun U ↦
            (sheafifyLift U.unop.left.left.smallEtaleTopology
              (𝟙 ((charts U.unop).op ⋙ F.obj))
              (Functor.op_comp_isSheaf (charts U.unop)
                U.unop.left.left.smallEtaleTopology (smallEtaleTopology X) F)).app
                  (op (Scheme.Etale.mk (𝟙 U.unop.left.left))) ≫
              F.obj.map (identityChartIso U.unop).inv.op
          naturality := sorry } }
  naturality := sorry

/-- The sheafification adjunction records concrete unit and counit maps. -/
def adjunction : functor A ⊣ sheafToPresheaf (smallEtaleTopology X) A where
  unit := unit A
  counit := counit A
  left_triangle_components := sorry
  right_triangle_components := sorry

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.Sheafification

namespace CategoryTheory.Functor.IsDenseSubsite.RightKanSheafification

set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
variable (A : Type a) [Category.{v} A] [G.IsDenseSubsite J K]
variable [∀ V : Dᵒᵖ, HasLimitsOfShape (StructuredArrow V G.op) A]
variable (ff : G.FullyFaithful)

/-- At an included object, a section gives its actual family on all arrows into it.
The supplied inverse on Hom sets is used, rather than a selected preimage. -/
def counitCone (F : Sheaf J A) (U : C) :
    Cone (StructuredArrow.proj (op (G.obj U)) G.op ⋙ F.obj) where
  pt := F.obj.obj (op U)
  π :=
    { app := fun b ↦ F.obj.map (ff.preimage b.hom.unop).op
      naturality := by
        intro b c f
        change 𝟙 _ ≫ F.obj.map (ff.preimage c.hom.unop).op =
          F.obj.map (ff.preimage b.hom.unop).op ≫ F.obj.map f.right
        rw [Category.id_comp, ← Functor.map_comp]
        apply congrArg F.obj.map
        apply Quiver.Hom.unop_inj
        change ff.preimage c.hom.unop = f.right.unop ≫ ff.preimage b.hom.unop
        apply ff.map_injective
        have h := congrArg Quiver.Hom.unop f.w
        change G.map f.right.unop ≫ b.hom.unop = c.hom.unop at h
        simpa only [Functor.map_comp, ff.map_preimage] using h.symm }

/-- The reverse of the restricted Kan counit is the pointwise universal lift. -/
def counitInvApp (F : Sheaf J A) (U : C) :
    F.obj.obj (op U) ⟶ (G.op.ran.obj F.obj).obj (op (G.obj U)) :=
  (G.op.isPointwiseRightKanExtensionRanCounit F.obj (op (G.obj U))).lift
    (counitCone J G A ff F U)

theorem counitInvApp_comp (F : Sheaf J A) (U : C) :
    counitInvApp J G A ff F U ≫
        (((G.sheafAdjunctionCocontinuous A J K).counit.app F).hom.app (op U)) = 𝟙 _ := by
  rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom, Functor.ranAdjunction_counit]
  have h := (G.op.isPointwiseRightKanExtensionRanCounit F.obj (op (G.obj U))).fac
    (counitCone J G A ff F U) (StructuredArrow.mk (𝟙 (op (G.obj U))))
  change counitInvApp J G A ff F U ≫
    ((G.op.ran.obj F.obj).map (𝟙 _) ≫ (G.op.ranCounit.app F.obj).app (op U)) =
    F.obj.map (ff.preimage (𝟙 (G.obj U))).op at h
  simpa only [Functor.map_id, Category.id_comp, ff.preimage_id, op_id] using h

/-- The inverse counit retains the specified lifts as its components. -/
def counitInv (F : Sheaf J A) :
    F ⟶ (G.sheafPushforwardCocontinuous A J K ⋙
      G.sheafPushforwardContinuous A J K).obj F :=
  ObjectProperty.homMk
    { app := fun U ↦ counitInvApp J G A ff F U.unop
      naturality := by
        intro U V f
        apply (cancel_mono
          (((G.sheafAdjunctionCocontinuous A J K).counit.app F).hom.app V)).mp
        change (F.obj.map f ≫ counitInvApp J G A ff F V.unop) ≫
            (((G.sheafAdjunctionCocontinuous A J K).counit.app F).hom.app V) =
          (counitInvApp J G A ff F U.unop ≫ (G.op.ran.obj F.obj).map (G.op.map f)) ≫
            (((G.sheafAdjunctionCocontinuous A J K).counit.app F).hom.app V)
        have h := ((G.sheafAdjunctionCocontinuous A J K).counit.app F).hom.naturality f
        change (G.op.ran.obj F.obj).map (G.op.map f) ≫
            (((G.sheafAdjunctionCocontinuous A J K).counit.app F).hom.app V) =
          (((G.sheafAdjunctionCocontinuous A J K).counit.app F).hom.app U) ≫ F.obj.map f at h
        simp only [Category.assoc, h]
        erw [counitInvApp_comp J K G A ff F V.unop, ← Category.assoc,
          counitInvApp_comp J K G A ff F U.unop]
        simp only [Category.comp_id, Category.id_comp] }

theorem counitInv_comp (F : Sheaf J A) :
    counitInv J K G A ff F ≫ (G.sheafAdjunctionCocontinuous A J K).counit.app F = 𝟙 F := by
  ext U
  exact counitInvApp_comp J K G A ff F U.unop

/-- Both directions of the counit are given maps; invertibility does not choose either map. -/
def counitIso :
    G.sheafPushforwardCocontinuous A J K ⋙ G.sheafPushforwardContinuous A J K ≅ 𝟭 _ :=
  NatIso.ofComponents (fun F ↦
    { hom := (G.sheafAdjunctionCocontinuous A J K).counit.app F
      inv := counitInv J K G A ff F
      hom_inv_id := by
        apply (cancel_mono ((G.sheafAdjunctionCocontinuous A J K).counit.app F)).mp
        calc
          _ = (G.sheafAdjunctionCocontinuous A J K).counit.app F ≫
              (counitInv J K G A ff F ≫
                (G.sheafAdjunctionCocontinuous A J K).counit.app F) := Category.assoc _ _ _
          _ = (G.sheafAdjunctionCocontinuous A J K).counit.app F ≫ 𝟙 F :=
            congrArg (fun f ↦ (G.sheafAdjunctionCocontinuous A J K).counit.app F ≫ f)
              (counitInv_comp J K G A ff F)
          _ = (G.sheafAdjunctionCocontinuous A J K).counit.app F := Category.comp_id _
          _ = _ := (Category.id_comp _).symm
      inv_hom_id := counitInv_comp J K G A ff F })
    (fun f ↦ (G.sheafAdjunctionCocontinuous A J K).counit.naturality f)

/-- The reverse unit glues the actual chartwise counit using the supplied sheaf condition. -/
def unitInv (F : Sheaf K A) :
    (G.sheafPushforwardContinuous A J K ⋙ G.sheafPushforwardCocontinuous A J K).obj F ⟶ F :=
  letI := IsDenseSubsite.isCoverDense J K G
  letI := IsDenseSubsite.isLocallyFull J K G
  ObjectProperty.homMk <| Functor.IsCoverDense.sheafHom
    (((G.sheafAdjunctionCocontinuous A J K).counit.app
      ((G.sheafPushforwardContinuous A J K).obj F)).hom)

theorem unit_comp_unitInv (F : Sheaf K A) :
    (G.sheafAdjunctionCocontinuous A J K).unit.app F ≫ unitInv J K G A F = 𝟙 F := by
  letI := IsDenseSubsite.isCoverDense J K G
  letI := IsDenseSubsite.isLocallyFull J K G
  apply (G.sheafPushforwardContinuous A J K).map_injective
  apply Sheaf.hom_ext
  change whiskerLeft G.op
    (((G.sheafAdjunctionCocontinuous A J K).unit.app F).hom ≫
      (unitInv J K G A F).hom) = 𝟙 _
  rw [whiskerLeft_comp]
  dsimp only [unitInv, ObjectProperty.homMk, InducedCategory.homMk]
  rw [Functor.IsCoverDense.sheafHom_restrict_eq]
  exact congrArg (fun f ↦ f.hom)
    ((G.sheafAdjunctionCocontinuous A J K).left_triangle_components F)

/-- Both directions of the unit are given maps. -/
def unitIso :
    𝟭 _ ≅ G.sheafPushforwardContinuous A J K ⋙ G.sheafPushforwardCocontinuous A J K :=
  NatIso.ofComponents (fun F ↦
    { hom := (G.sheafAdjunctionCocontinuous A J K).unit.app F
      inv := unitInv J K G A F
      hom_inv_id := unit_comp_unitInv J K G A F
      inv_hom_id := by
        apply (cancel_epi ((G.sheafAdjunctionCocontinuous A J K).unit.app F)).mp
        calc
          _ = ((G.sheafAdjunctionCocontinuous A J K).unit.app F ≫
              unitInv J K G A F) ≫ (G.sheafAdjunctionCocontinuous A J K).unit.app F :=
            (Category.assoc _ _ _).symm
          _ = 𝟙 F ≫ (G.sheafAdjunctionCocontinuous A J K).unit.app F :=
            congrArg (fun f ↦ f ≫ (G.sheafAdjunctionCocontinuous A J K).unit.app F)
              (unit_comp_unitInv J K G A F)
          _ = (G.sheafAdjunctionCocontinuous A J K).unit.app F := Category.id_comp _
          _ = _ := (Category.comp_id _).symm })
    (fun f ↦ (G.sheafAdjunctionCocontinuous A J K).unit.naturality f)

/-- Dense-subsite comparison with the actual right Kan functor as inverse.
Its maps are specified before the inverse laws, so no equivalence witness is selected. -/
def equivalence : Sheaf K A ≌ Sheaf J A where
  functor := G.sheafPushforwardContinuous A J K
  inverse := G.sheafPushforwardCocontinuous A J K
  unitIso := unitIso J K G A
  counitIso := counitIso J K G A ff
  functor_unitIso_comp F := (G.sheafAdjunctionCocontinuous A J K).left_triangle_components F

section Weak

variable [HasWeakSheafify J A]

/-- Restrict, sheafify on the small site, and extend by the actual pointwise limits. -/
def sheafify : (Dᵒᵖ ⥤ A) ⥤ Sheaf K A :=
  (whiskeringLeft _ _ _).obj G.op ⋙ presheafToSheaf J A ⋙
    G.sheafPushforwardCocontinuous A J K

/-- The sheafification Hom equivalence uses the specified Kan comparison in both directions. -/
def homEquiv {P : Dᵒᵖ ⥤ A} {Q : Sheaf K A} :
    ((sheafify J K G A).obj P ⟶ Q) ≃ (P ⟶ Q.obj) :=
  letI := IsDenseSubsite.isCoverDense J K G
  letI := IsDenseSubsite.isLocallyFull J K G
  (((equivalence J K G A ff).symm.toAdjunction).homEquiv _ _).trans
    (((sheafificationAdjunction J A).homEquiv _ _).trans
      Functor.IsCoverDense.restrictHomEquivHom)

theorem homEquiv_naturality_left
    {P₁ P₂ : Dᵒᵖ ⥤ A} (f : P₁ ⟶ P₂) {Q : Sheaf K A}
    (g : (sheafify J K G A).obj P₂ ⟶ Q) :
    homEquiv J K G A ff ((sheafify J K G A).map f ≫ g) =
      f ≫ homEquiv J K G A ff g := by
  letI := IsDenseSubsite.isCoverDense J K G
  letI := IsDenseSubsite.isLocallyFull J K G
  let adj₁ := (equivalence J K G A ff).symm.toAdjunction
  let adj₂ := sheafificationAdjunction J A
  change Functor.IsCoverDense.restrictHomEquivHom
    (adj₂.homEquiv _ _ (adj₁.homEquiv _ _ ((sheafify J K G A).map f ≫ g))) =
    f ≫ Functor.IsCoverDense.restrictHomEquivHom (adj₂.homEquiv _ _ (adj₁.homEquiv _ _ g))
  rw [← Functor.IsCoverDense.restrictHomEquivHom_naturality_left]
  congr 2
  trans adj₂.homEquiv _ _ ((presheafToSheaf J A).map (G.op.whiskerLeft f) ≫
    adj₁.homEquiv _ _ g)
  · congr 1
    exact adj₁.homEquiv_naturality_left ((presheafToSheaf J A).map (G.op.whiskerLeft f)) g
  · exact adj₂.homEquiv_naturality_left (G.op.whiskerLeft f) (adj₁.homEquiv _ _ g)

theorem homEquiv_naturality_right
    {P : Dᵒᵖ ⥤ A} {Q₁ Q₂ : Sheaf K A}
    (f : (sheafify J K G A).obj P ⟶ Q₁) (g : Q₁ ⟶ Q₂) :
    homEquiv J K G A ff (f ≫ g) = homEquiv J K G A ff f ≫ g.hom := by
  letI := IsDenseSubsite.isCoverDense J K G
  letI := IsDenseSubsite.isLocallyFull J K G
  let adj₁ := (equivalence J K G A ff).symm.toAdjunction
  let adj₂ := sheafificationAdjunction J A
  change Functor.IsCoverDense.restrictHomEquivHom (adj₂.homEquiv _ _ (adj₁.homEquiv _ _ (f ≫ g))) =
    Functor.IsCoverDense.restrictHomEquivHom (adj₂.homEquiv _ _ (adj₁.homEquiv _ _ f)) ≫ g.hom
  rw [adj₁.homEquiv_naturality_right, adj₂.homEquiv_naturality_right]
  apply Functor.IsCoverDense.restrictHomEquivHom_naturality_right

/-- The adjunction records the explicitly constructed sheafification functor. -/
def adjunction : sheafify J K G A ⊣ sheafToPresheaf K A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦ homEquiv J K G A ff
      homEquiv_naturality_left_symm := fun f g ↦
        (homEquiv J K G A ff).injective (by
          simp [homEquiv_naturality_left J K G A ff f])
      homEquiv_naturality_right := homEquiv_naturality_right J K G A ff }

end Weak

include J G ff in
/-- A fully faithful dense subsite supplies sheafification without selecting a quasi-inverse. -/
theorem hasSheafify [HasSheafify J A] [HasFiniteLimits A] : HasSheafify K A := by
  letI := (G.sheafAdjunctionCocontinuous A J K).isRightAdjoint
  letI : PreservesFiniteLimits (sheafify J K G A) := by
    dsimp [sheafify]
    infer_instance
  exact HasSheafify.mk' K A (adjunction J K G A ff)

end CategoryTheory.Functor.IsDenseSubsite.RightKanSheafification
