module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Denominator.Final

/-!
# Total Derived Values Computed by Local Replacements

If one endpoint of a local equivalence computes a derived functor, the original functor at that
endpoint is canonically isomorphic to the total derived value at the other endpoint.  This file
packages that ubiquitous replacement step, independently of complexes or a chosen localization
model, and exposes both orientations of each comparison.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {D : Type u₁} {D' : Type u₂} {E : Type u₃}
variable [Category.{v₁} D] [Category.{v₂} D'] [Category.{v₃} E]
variable (F : D ⥤ D') (S : MorphismProperty D) [S.ContainsIdentities]
variable (Q : D ⥤ E) [Q.IsLocalization S]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Computation is local: every denominator out of `X` need only admit a further
refinement whose composite is inverted by `F`. No replacements at other objects are needed. -/
theorem RightDerived.ComputesAt.of_denominator_refinements
    [S.HasLeftCalculusOfFractions] (X : D)
    (h : ∀ {Y : D} (s : X ⟶ Y), S s →
      ∃ (Z : D) (t : Y ⟶ Z), S t ∧ IsIso (F.map (s ≫ t))) :
    RightDerived.ComputesAt F S X := by
  classical
  let A := MorphismProperty.Under S ⊤ X
  letI : IsFiltered A := {
    nonempty := ⟨MorphismProperty.Under.mk ⊤ (𝟙 X) (S.id_mem X)⟩
    cocone_objs U V := by
      obtain ⟨φ, hφ⟩ :=
        (MorphismProperty.RightFraction.mk U.hom U.prop V.hom).exists_leftFraction
      exact ⟨MorphismProperty.Under.mk ⊤ (V.hom ≫ φ.s)
        (S.comp_mem _ _ V.prop φ.hs),
        MorphismProperty.Under.homMk φ.f hφ.symm,
        MorphismProperty.Under.homMk φ.s rfl, trivial⟩
    cocone_maps {U V} f g := by
      obtain ⟨Z, t, ht, heq⟩ := MorphismProperty.HasLeftCalculusOfFractions.ext
        f.right g.right U.hom U.prop
        ((MorphismProperty.Under.w f).trans (MorphismProperty.Under.w g).symm)
      exact ⟨MorphismProperty.Under.mk ⊤ (V.hom ≫ t)
        (S.comp_mem _ _ V.prop ht), MorphismProperty.Under.homMk t rfl,
        MorphismProperty.Under.Hom.ext heq⟩ }
  let P : ObjectProperty A := fun U => IsIso (F.map U.hom)
  have reaches (U : A) : ∃ V : P.FullSubcategory, Nonempty (U ⟶ P.ι.obj V) := by
    obtain ⟨Z, t, ht, hiso⟩ := h U.hom U.prop
    exact ⟨⟨MorphismProperty.Under.mk ⊤ (U.hom ≫ t)
      (S.comp_mem _ _ U.prop ht), hiso⟩,
      ⟨MorphismProperty.Under.homMk t rfl⟩⟩
  letI : P.ι.Final := Functor.final_of_exists_of_isFiltered_of_fullyFaithful P.ι reaches
  let H := P.ι ⋙ MorphismProperty.Under.toCostructuredArrow S X
  let M := CostructuredArrow.proj S.Q (S.Q.obj X) ⋙ F
  let c₀ : Limits.Cocone (H ⋙ M) := {
    pt := F.obj X
    ι := {
      app := fun U => @CategoryTheory.inv _ _ _ _ (F.map U.obj.hom) U.property
      naturality := by
        intro U V f
        letI : IsIso (F.map U.obj.hom) := U.property
        letI : IsIso (F.map V.obj.hom) := V.property
        change F.map f.hom.right ≫ CategoryTheory.inv (F.map V.obj.hom) = CategoryTheory.inv (F.map U.obj.hom) ≫ 𝟙 _
        rw [Category.comp_id]
        apply (cancel_epi (F.map U.obj.hom)).mp
        rw [← Category.assoc, ← F.map_comp, MorphismProperty.Under.w f.hom]
        simp } }
  let c : Limits.Cocone M := Functor.Final.extendCocone.obj c₀
  let U₀ : P.FullSubcategory :=
    ⟨MorphismProperty.Under.mk ⊤ (𝟙 X) (S.id_mem X), by
      change IsIso (F.map (𝟙 X))
      rw [F.map_id]
      infer_instance⟩
  let i := H.obj U₀
  have hleg (U : P.FullSubcategory) :
      c.ι.app (H.obj U) = @CategoryTheory.inv _ _ _ _ (F.map U.obj.hom) U.property := by
    change (Functor.Final.extendCocone.obj c₀).ι.app (H.obj U) = c₀.ι.app U
    simpa only [Functor.map_id, Category.id_comp] using
      (Functor.Final.extendCocone_obj_ι_app' c₀ (𝟙 (H.obj U)))
  have hi : c.ι.app i = 𝟙 (F.obj X) := by
    rw [hleg]
    change CategoryTheory.inv (F.map (𝟙 X)) = 𝟙 _
    simp
  have hc : c.IsEssentiallyConstant := by
    refine ⟨i, { section_ := 𝟙 (F.obj X), id := ?_ }, ?_⟩
    · change 𝟙 (F.obj X) ≫ (c.ι.app i : F.obj X ⟶ F.obj X) = 𝟙 (F.obj X)
      rw [Category.id_comp, hi]
    · intro j
      let U := Functor.Final.lift H j
      let b := Functor.Final.homToLift H j
      let a : i ⟶ H.obj U := H.map (ObjectProperty.homMk
        (MorphismProperty.Under.homMk U.obj.hom (by
          change 𝟙 X ≫ U.obj.hom = U.obj.hom
          exact Category.id_comp _)))
      refine ⟨H.obj U, a, b, ?_⟩
      have hj := Functor.Final.extendCocone_obj_ι_app' c₀ b
      change F.map b.left = c.ι.app j ≫ 𝟙 (F.obj X) ≫ F.map U.obj.hom
      erw [Category.id_comp]
      have hj' : c.ι.app j = F.map b.left ≫
          @CategoryTheory.inv _ _ _ _ (F.map U.obj.hom) U.property := hj
      rw [hj']
      change F.map b.left = (F.map b.left ≫
        @CategoryTheory.inv _ _ _ _ (F.map U.obj.hom) U.property) ≫ F.map U.obj.hom
      letI : IsIso (F.map U.obj.hom) := U.property
      simp
  letI : RightDerived.DefinedAt F S X := ⟨⟨c, hc⟩⟩
  refine { isEssentiallyConstant := ⟨c, hc⟩, isIso_valueLeg := ?_ }
  let e : F.obj X ≅ Limits.colimit M :=
    hc.isColimit.coconePointUniqueUpToIso (Limits.colimit.isColimit M)
  have he : (c.ι.app i : F.obj X ⟶ F.obj X) ≫ e.hom = Limits.colimit.ι M i :=
    hc.isColimit.comp_coconePointUniqueUpToIso_hom (Limits.colimit.isColimit M) i
  erw [hi, Category.id_comp] at he
  have hid : CostructuredArrow.mk
      (Localization.isoOfHom S.Q S (𝟙 X) (S.id_mem X)).inv = i := by
    rfl
  change IsIso (Limits.colimit.ι M _)
  rw [hid, ← he]
  infer_instance

section Right

variable [F.HasPointwiseRightDerivedFunctor S]


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- At an object which computes the right derived functor, the total right-derived unit is the
canonical comparison isomorphism. -/
@[stacks 05SX "the right-derived computation isomorphism"]
noncomputable def RightDerived.ComputesAt.unitIso
    (X : D) (hX : RightDerived.ComputesAt F S X) :
    F.obj X ≅ (F.totalRightDerived Q S).obj (Q.obj X) := by
  let e := Localization.compUniqFunctor S.Q Q S
  let G := (Localization.uniq S.Q Q S).functor ⋙ F.totalRightDerived Q S
  let β : F ⟶ S.Q ⋙ G :=
    F.totalRightDerivedUnit Q S ≫ whiskerRight e.inv _ ≫ (associator _ _ _).hom
  have : G.IsLeftKanExtension β :=
    (isLeftKanExtension_iff_postcomp₁ _ e (F.totalRightDerivedUnit Q S)).mp
      (IsRightDerivedFunctor.isLeftKanExtension _ _ S)
  have : G.IsRightDerivedFunctor β S := ⟨inferInstance⟩
  let p := (isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
    (F' := G) (F := F) (L := S.Q) (α := β) S) (S.Q.obj X)
  let eX : (F.totalRightDerived Q S).obj (Q.obj X) ≅ RightDerived.Value.obj F S X :=
    (F.totalRightDerived Q S).mapIso (e.app X).symm ≪≫ p.isoColimit
  let vX := RightDerived.ComputesAt.valueIsoOf F S X hX
  have hunit : (F.totalRightDerivedUnit Q S).app X ≫ eX.hom = vX.hom := by
    change (F.totalRightDerivedUnit Q S).app X ≫ eX.hom =
      Limits.colimit.ι (CostructuredArrow.proj S.Q (S.Q.obj X) ⋙ F)
        (CostructuredArrow.mk (Localization.isoOfHom S.Q S (𝟙 X) (S.id_mem X)).inv)
    rw [Localization.isoOfHom_id_inv]
    simpa [eX, β, G] using
      p.ι_isoColimit_hom (CostructuredArrow.mk (𝟙 (S.Q.obj X)))
  exact {
    hom := (F.totalRightDerivedUnit Q S).app X
    inv := eX.hom ≫ vX.inv
    hom_inv_id := by rw [← Category.assoc, hunit, vX.hom_inv_id]
    inv_hom_id := by
      apply (cancel_mono eX.hom).mp
      simp only [Category.assoc, hunit, vX.inv_hom_id, Category.comp_id,
        Category.id_comp] }

/-- The forward computation isomorphism is the total right-derived unit. -/
@[simp]
theorem RightDerived.ComputesAt.unitIso_hom
    (X : D) (hX : RightDerived.ComputesAt F S X) :
    (RightDerived.ComputesAt.unitIso F S Q X hX).hom =
      (F.totalRightDerivedUnit Q S).app X := rfl

/-- The inverse computation isomorphism is the inverse of the total right-derived unit. -/
@[simp]
theorem RightDerived.ComputesAt.unitIso_inv
    (X : D) (hX : RightDerived.ComputesAt F S X) :
    (RightDerived.ComputesAt.unitIso F S Q X hX).inv =
      @CategoryTheory.inv _ _ _ _ ((F.totalRightDerivedUnit Q S).app X)
        (RightDerived.ComputesAt.unitIso F S Q X hX).isIso_hom := by
  exact @IsIso.eq_inv_of_hom_inv_id _ _ _ _
    ((F.totalRightDerivedUnit Q S).app X)
    (RightDerived.ComputesAt.unitIso F S Q X hX).isIso_hom
    (RightDerived.ComputesAt.unitIso F S Q X hX).inv
    (RightDerived.ComputesAt.unitIso F S Q X hX).hom_inv_id

/-- A local replacement by an object computing the right derived functor computes the total
right-derived value at the original object. -/
@[stacks 05SX "computing a total right-derived value by a local replacement"]
noncomputable def RightDerived.ComputesAt.replacementIso
    {X Y : D} (s : X ⟶ Y) (hs : S s)
    (hY : RightDerived.ComputesAt F S Y) :
    F.obj Y ≅ (F.totalRightDerived Q S).obj (Q.obj X) :=
  RightDerived.ComputesAt.unitIso F S Q Y hY ≪≫
    (F.totalRightDerived Q S).mapIso (Localization.isoOfHom Q S s hs).symm

/-- The forward replacement comparison is the derived unit followed by transport against the
localized replacement. -/
@[simp]
theorem RightDerived.ComputesAt.replacementIso_hom
    {X Y : D} (s : X ⟶ Y) (hs : S s)
    (hY : RightDerived.ComputesAt F S Y) :
    (RightDerived.ComputesAt.replacementIso F S Q s hs hY).hom =
      (F.totalRightDerivedUnit Q S).app Y ≫
        (F.totalRightDerived Q S).map (Localization.isoOfHom Q S s hs).inv := sorry

/-- The inverse replacement comparison transports along the localized replacement before using
the inverse derived unit. -/
@[simp]
theorem RightDerived.ComputesAt.replacementIso_inv
    {X Y : D} (s : X ⟶ Y) (hs : S s)
    (hY : RightDerived.ComputesAt F S Y) :
    (RightDerived.ComputesAt.replacementIso F S Q s hs hY).inv =
      (F.totalRightDerived Q S).map (Localization.isoOfHom Q S s hs).hom ≫
        (RightDerived.ComputesAt.unitIso F S Q Y hY).inv := sorry

/-- Replacement comparisons are natural with respect to commutative squares of local
replacements. -/
@[reassoc]
theorem RightDerived.ComputesAt.replacementIso_hom_naturality
    {X₁ X₂ Y₁ Y₂ : D}
    (sX : X₁ ⟶ X₂) (hsX : S sX) (hX₂ : RightDerived.ComputesAt F S X₂)
    (sY : Y₁ ⟶ Y₂) (hsY : S sY) (hY₂ : RightDerived.ComputesAt F S Y₂)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (comm : sX ≫ g = f ≫ sY) :
    F.map g ≫ (RightDerived.ComputesAt.replacementIso F S Q sY hsY hY₂).hom =
      (RightDerived.ComputesAt.replacementIso F S Q sX hsX hX₂).hom ≫
        (F.totalRightDerived Q S).map (Q.map f) := sorry

/-- The inverse replacement comparisons satisfy the reverse naturality square. -/
@[reassoc]
theorem RightDerived.ComputesAt.replacementIso_inv_naturality
    {X₁ X₂ Y₁ Y₂ : D}
    (sX : X₁ ⟶ X₂) (hsX : S sX) (hX₂ : RightDerived.ComputesAt F S X₂)
    (sY : Y₁ ⟶ Y₂) (hsY : S sY) (hY₂ : RightDerived.ComputesAt F S Y₂)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (comm : sX ≫ g = f ≫ sY) :
    (RightDerived.ComputesAt.replacementIso F S Q sX hsX hX₂).inv ≫ F.map g =
      (F.totalRightDerived Q S).map (Q.map f) ≫
        (RightDerived.ComputesAt.replacementIso F S Q sY hsY hY₂).inv := sorry

end Right

section Left

variable [F.HasPointwiseLeftDerivedFunctor S]


/-- At an object which computes the left derived functor, the total left-derived counit is the
canonical comparison isomorphism. -/
@[stacks 05SX "the left-derived computation isomorphism"]
noncomputable def LeftDerived.ComputesAt.counitIso
    (X : D) (hX : LeftDerived.ComputesAt F S X) :
    (F.totalLeftDerived Q S).obj (Q.obj X) ≅ F.obj X where
  hom := (F.totalLeftDerivedCounit Q S).app X
  inv := by
    let e := Localization.compUniqFunctor S.Q Q S
    let G := (Localization.uniq S.Q Q S).functor ⋙ F.totalLeftDerived Q S
    let β : S.Q ⋙ G ⟶ F :=
      (associator _ _ _).inv ≫ whiskerRight e.hom _ ≫ F.totalLeftDerivedCounit Q S
    have : G.IsRightKanExtension β :=
      (isRightKanExtension_iff_postcomp₁ _ e (F.totalLeftDerivedCounit Q S)).mp
        (IsLeftDerivedFunctor.isRightKanExtension _ _ S)
    have : G.IsLeftDerivedFunctor β S := ⟨inferInstance⟩
    let eX : (F.totalLeftDerived Q S).obj (Q.obj X) ≅ LeftDerived.Value.obj F S X :=
      (F.totalLeftDerived Q S).mapIso (e.app X).symm ≪≫
        ((isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
          (F' := G) (F := F) (L := S.Q) (α := β) S) (S.Q.obj X)).isoLimit
    exact (LeftDerived.ComputesAt.valueIsoOf F S X hX).inv ≫ eX.inv
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The forward computation isomorphism is the total left-derived counit. -/
@[simp]
theorem LeftDerived.ComputesAt.counitIso_hom
    (X : D) (hX : LeftDerived.ComputesAt F S X) :
    (LeftDerived.ComputesAt.counitIso F S Q X hX).hom =
      (F.totalLeftDerivedCounit Q S).app X := rfl

/-- The inverse computation isomorphism is the inverse of the total left-derived counit. -/
@[simp]
theorem LeftDerived.ComputesAt.counitIso_inv
    (X : D) (hX : LeftDerived.ComputesAt F S X) :
    (LeftDerived.ComputesAt.counitIso F S Q X hX).inv =
      @CategoryTheory.inv _ _ _ _ ((F.totalLeftDerivedCounit Q S).app X)
        (LeftDerived.ComputesAt.counitIso F S Q X hX).isIso_hom := sorry

/-- A local coreplacement by an object computing the left derived functor computes the total
left-derived value at the target object. -/
@[stacks 05SX "computing a total left-derived value by a local coreplacement"]
noncomputable def LeftDerived.ComputesAt.coreplacementIso
    {X Y : D} (s : X ⟶ Y) (hs : S s)
    (hX : LeftDerived.ComputesAt F S X) :
    (F.totalLeftDerived Q S).obj (Q.obj Y) ≅ F.obj X :=
  (F.totalLeftDerived Q S).mapIso (Localization.isoOfHom Q S s hs).symm ≪≫
    LeftDerived.ComputesAt.counitIso F S Q X hX

/-- The forward coreplacement comparison transports against the localized coreplacement and
then applies the left-derived counit. -/
@[simp]
theorem LeftDerived.ComputesAt.coreplacementIso_hom
    {X Y : D} (s : X ⟶ Y) (hs : S s)
    (hX : LeftDerived.ComputesAt F S X) :
    (LeftDerived.ComputesAt.coreplacementIso F S Q s hs hX).hom =
      (F.totalLeftDerived Q S).map (Localization.isoOfHom Q S s hs).inv ≫
        (F.totalLeftDerivedCounit Q S).app X := sorry

/-- The inverse coreplacement comparison first uses the inverse left-derived counit and then
transports along the localized coreplacement. -/
@[simp]
theorem LeftDerived.ComputesAt.coreplacementIso_inv
    {X Y : D} (s : X ⟶ Y) (hs : S s)
    (hX : LeftDerived.ComputesAt F S X) :
    (LeftDerived.ComputesAt.coreplacementIso F S Q s hs hX).inv =
      (LeftDerived.ComputesAt.counitIso F S Q X hX).inv ≫
        (F.totalLeftDerived Q S).map (Localization.isoOfHom Q S s hs).hom := sorry

/-- Coreplacement comparisons are natural with respect to commutative squares of local
coreplacements. -/
@[reassoc]
theorem LeftDerived.ComputesAt.coreplacementIso_hom_naturality
    {X₁ X₂ Y₁ Y₂ : D}
    (sX : X₁ ⟶ X₂) (hsX : S sX) (hX₁ : LeftDerived.ComputesAt F S X₁)
    (sY : Y₁ ⟶ Y₂) (hsY : S sY) (hY₁ : LeftDerived.ComputesAt F S Y₁)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (comm : sX ≫ g = f ≫ sY) :
    (F.totalLeftDerived Q S).map (Q.map g) ≫
        (LeftDerived.ComputesAt.coreplacementIso F S Q sY hsY hY₁).hom =
      (LeftDerived.ComputesAt.coreplacementIso F S Q sX hsX hX₁).hom ≫ F.map f := sorry

/-- The inverse coreplacement comparisons satisfy the reverse naturality square. -/
@[reassoc]
theorem LeftDerived.ComputesAt.coreplacementIso_inv_naturality
    {X₁ X₂ Y₁ Y₂ : D}
    (sX : X₁ ⟶ X₂) (hsX : S sX) (hX₁ : LeftDerived.ComputesAt F S X₁)
    (sY : Y₁ ⟶ Y₂) (hsY : S sY) (hY₁ : LeftDerived.ComputesAt F S Y₁)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (comm : sX ≫ g = f ≫ sY) :
    (LeftDerived.ComputesAt.coreplacementIso F S Q sX hsX hX₁).inv ≫
        (F.totalLeftDerived Q S).map (Q.map g) =
      F.map f ≫ (LeftDerived.ComputesAt.coreplacementIso F S Q sY hsY hY₁).inv := sorry

end Left

end CategoryTheory.Functor
