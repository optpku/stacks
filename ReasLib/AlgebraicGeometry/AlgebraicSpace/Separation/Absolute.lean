module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation

/-!
# Absolute separation axioms for algebraic spaces

An algebraic space over a scheme is absolutely separated, locally separated,
quasi-separated, or Zariski locally quasi-separated when the corresponding
relative property holds after extending the base to the terminal scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat Functor

noncomputable section

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicSpace

-- The comparison maps below keep the actual sections and their structure maps.
-- Package the explicit isomorphisms in `Nonempty` since only their existence is used in proofs.
private theorem absolute_identityExtensionIso {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) :
    Nonempty (extendBasePresheaf (𝟙 S) F ≅ F) := by
  let k {T : Over S} (φ : T ⟶ Over.mk (𝟙 S)) : T ⟶ Over.mk φ.left :=
    Over.homMk (𝟙 _) ((Category.id_comp φ.left).trans ((Category.comp_id φ.left).symm.trans (Over.w φ)))
  let forward : extendBasePresheaf (𝟙 S) F ⟶ F :=
    { app := fun T ↦ ofHom fun σ ↦ F.map (k σ.1).op σ.2
      naturality := by
        intro T U f
        ext ⟨φ, s⟩
        change F.map (k (f.unop ≫ φ)).op
          (F.map (restrictIndex f.unop φ).op s) =
          F.map f (F.map (k φ).op s)
        rw [← types_comp_apply, ← F.map_comp, ← types_comp_apply, ← F.map_comp]
        congr 2 }
  let backward : F ⟶ extendBasePresheaf (𝟙 S) F :=
    { app := fun T ↦ ofHom fun x ↦
        ⟨Over.homMk T.unop.hom (Category.comp_id _), x⟩
      naturality := by
        intro T U f
        ext x
        have aux : ∀ (T U : Over S) (a : U ⟶ T) (x : F.obj (op T)),
            (⟨Over.homMk U.hom (Category.comp_id _), F.map a.op x⟩ :
              (extendBasePresheaf (𝟙 S) F).obj (op U)) =
            ⟨a ≫ Over.homMk T.hom (Category.comp_id _),
              F.map (restrictIndex a (Over.homMk T.hom (Category.comp_id _))).op x⟩ := by
          intro T U a x
          obtain ⟨A, t, rfl⟩ := T.mk_surjective
          obtain ⟨B, t', rfl⟩ := U.mk_surjective
          obtain ⟨a, ha, rfl⟩ := Over.homMk_surjective a
          change B ⟶ A at a
          change a ≫ t = t' at ha
          subst t'
          rfl
        exact aux T.unop U.unop f.unop x }
  refine ⟨⟨forward, backward, ?_, ?_⟩⟩
  · ext T ⟨φ, s⟩
    rcases T with ⟨T⟩
    obtain ⟨A, t, rfl⟩ := T.mk_surjective
    obtain ⟨a, ha, rfl⟩ := Over.homMk_surjective φ
    change A ⟶ S at a
    change a ≫ 𝟙 S = t at ha
    have hat : a = t := (Category.comp_id a).symm.trans ha
    cases hat
    have hk : k (Over.homMk t (Category.comp_id _) : Over.mk t ⟶ Over.mk (𝟙 S)) =
        𝟙 (Over.mk t) := by apply Over.OverMorphism.ext; rfl
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      change F.map (k (Over.homMk t (Category.comp_id _))).op s = s
      erw [hk]
      exact ConcreteCategory.congr_hom (F.map_id _) s
  · ext T s
    change F.map (k (Over.homMk T.unop.hom (Category.comp_id _))).op s = s
    have hk : k (Over.homMk T.unop.hom (Category.comp_id _)) = 𝟙 T.unop := by
      apply Over.OverMorphism.ext
      rfl
    erw [hk]
    exact ConcreteCategory.congr_hom (F.map_id T) s

private theorem absolute_diagonalIso_iff {S : Scheme.{u}} (P : MorphismProperty (Over S))
    {F G : (Over S)ᵒᵖ ⥤ Type u} (e : F ≅ G) :
    P.presheaf (Limits.diag F) ↔ P.presheaf (Limits.diag G) := by
  exact P.presheaf.arrow_mk_iso_iff
    (Arrow.isoMk e (prod.mapIso e e) (prod.diag_map e.hom).symm)

private theorem absolute_terminalDiagonal_iff
    (P : MorphismProperty (Over (⊤_ Scheme.{u})))
    (F : (Over (⊤_ Scheme.{u}))ᵒᵖ ⥤ Type u) :
    P.presheaf (Limits.diag (extendBasePresheaf (terminal.from _) F)) ↔
      P.presheaf (Limits.diag F) := by
  have ht : terminal.from (⊤_ Scheme.{u}) = 𝟙 _ := terminalIsTerminal.hom_ext _ _
  rw [ht]
  obtain ⟨e⟩ := absolute_identityExtensionIso F
  exact absolute_diagonalIso_iff P e

private theorem absolute_zariskiLocalIso_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (e : X.functorOfPoints ≅ Y.functorOfPoints) :
    IsZariskiLocallyQuasiSeparated X ↔ IsZariskiLocallyQuasiSeparated Y := by
  have transfer : ∀ {X Y : AlgebraicSpace S}
      (e : X.functorOfPoints ≅ Y.functorOfPoints),
      IsZariskiLocallyQuasiSeparated X → IsZariskiLocallyQuasiSeparated Y := by
    intro X Y e hX
    obtain ⟨I, hI, Fi, ι, hcover, hqs⟩ := hX.exists_zariskiCover
    letI := hI
    refine ⟨⟨I, hI, Fi, fun i ↦ (ι i : (Fi i).functorOfPoints ⟶ X.functorOfPoints) ≫ e.hom,
      ⟨?_, ?_⟩, hqs⟩⟩
    · intro i
      exact (MorphismProperty.cancel_right_of_respectsIso
        (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion)).presheaf _ e.hom).mpr
          (hcover.1 i)
    · have he : (Sigma.desc (C := (Over S)ᵒᵖ ⥤ Type u) fun i ↦
          (ι i : (Fi i).functorOfPoints ⟶ X.functorOfPoints) ≫ e.hom) =
          (Sigma.desc (C := (Over S)ᵒᵖ ⥤ Type u) fun i ↦ (ι i : (Fi i).functorOfPoints ⟶ X.functorOfPoints)) ≫
            e.hom := by
        apply Sigma.hom_ext
        intro i
        simp
      erw [he]
      letI := hcover.2
      infer_instance
  exact ⟨transfer e, transfer e.symm⟩

private theorem absolute_terminalPresheaf_property {A B : Scheme.{u}}
    (hA : IsTerminal A) (hB : IsTerminal B)
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {F G : (Over A)ᵒᵖ ⥤ Type u} (α : F ⟶ G)
    (hα : (P.over (X := A)).presheaf α) :
    (P.over (X := B)).presheaf
      (whiskerLeft (Over.map (hB.uniqueUpToIso hA).hom).op α) := by
  let e := hB.uniqueUpToIso hA
  let J := Over.map e.hom
  let K := Over.map e.inv
  let H := (whiskeringLeft _ _ (Type u)).obj J.op
  let y (T : Over A) : H.obj (yoneda.obj T) ≅ yoneda.obj (K.obj T) :=
    NatIso.ofComponents (fun U ↦ Equiv.toIso
      { toFun := fun f ↦ Over.homMk f.left (hB.hom_ext _ _)
        invFun := fun f ↦ Over.homMk f.left (hA.hom_ext _ _)
        left_inv := fun f ↦ by apply Over.OverMorphism.ext; rfl
        right_inv := fun f ↦ by apply Over.OverMorphism.ext; rfl })
      (by intro U V f; ext a; apply Over.OverMorphism.ext; rfl)
  letI : (P.over (X := B)).RespectsIso := by
    rw [MorphismProperty.over_eq_inverseImage]
    infer_instance
  change (P.over (X := B)).relative yoneda (H.map α)
  apply MorphismProperty.relative.of_exists
  intro U g
  let c : K.obj (J.obj U) ≅ U :=
    Over.isoMk (Iso.refl U.left) (hB.hom_ext _ _)
  let r : H.obj (yoneda.obj (J.obj U)) ≅ yoneda.obj U :=
    y (J.obj U) ≪≫ yoneda.mapIso c
  let g₀ : yoneda.obj (J.obj U) ⟶ G := H.preimage (r.hom ≫ g)
  obtain ⟨V, snd, fst, hpb⟩ := hα.rep g₀
  let fst' := (y V).inv ≫ H.map fst
  let snd' := K.map snd ≫ c.hom
  have hp : IsPullback fst' (yoneda.map snd') (H.map α) g := by
    apply (hpb.map H).of_iso (y V) (Iso.refl _) r (Iso.refl _)
    · simp [fst']
    · ext T f
      apply Over.OverMorphism.ext
      change (f.left ≫ snd.left) ≫ 𝟙 _ = f.left ≫ (snd.left ≫ 𝟙 _)
      exact Category.assoc _ _ _
    · simp
    · simpa only [Iso.refl_hom, Category.comp_id] using H.map_preimage (r.hom ≫ g)
  refine ⟨K.obj V, fst', snd', hp, ?_⟩
  change P (snd.left ≫ 𝟙 _)
  rw [Category.comp_id]
  exact hα.property g₀ fst snd hpb

private theorem absolute_terminalDiagonal_property {A B : Scheme.{u}}
    (hA : IsTerminal A) (hB : IsTerminal B)
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (F : (Over A)ᵒᵖ ⥤ Type u)
    (h : (P.over (X := A)).presheaf (Limits.diag F)) :
    (P.over (X := B)).presheaf
      (Limits.diag ((Over.map (hB.uniqueUpToIso hA).hom).op ⋙ F)) := by
  let H := (whiskeringLeft _ _ (Type u)).obj
    (Over.map (hB.uniqueUpToIso hA).hom).op
  have he : H.map (Limits.diag F) ≫ prodComparison H F F =
      Limits.diag (H.obj F) := by
    apply prod.hom_ext <;> simp [← Functor.map_comp, Limits.diag]
  change (P.over (X := B)).presheaf (Limits.diag (H.obj F))
  rw [← he]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).mpr
    (absolute_terminalPresheaf_property hA hB P _ h)

private theorem absolute_terminalExtension_iso {S A B : Scheme.{u}}
    (hA : IsTerminal A) (hB : IsTerminal B) (F : (Over S)ᵒᵖ ⥤ Type u) :
    Nonempty ((Over.map (hB.uniqueUpToIso hA).hom).op ⋙
      extendBasePresheaf (hA.from S) F ≅ extendBasePresheaf (hB.from S) F) := by
  refine ⟨NatIso.ofComponents (fun T ↦ Equiv.toIso
    { toFun := fun σ ↦ ⟨Over.homMk σ.1.left (hB.hom_ext _ _), σ.2⟩
      invFun := fun σ ↦ ⟨Over.homMk σ.1.left (hA.hom_ext _ _), σ.2⟩
      left_inv := fun σ ↦ by cases σ; rfl
      right_inv := fun σ ↦ by cases σ; rfl }) ?_⟩
  intro T U f
  ext σ
  rfl

private theorem absolute_terminalExtensionDiagonal_iff {S A B : Scheme.{u}}
    (hA : IsTerminal A) (hB : IsTerminal B)
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (F : (Over S)ᵒᵖ ⥤ Type u) :
    (P.over (X := A)).presheaf (Limits.diag (extendBasePresheaf (hA.from S) F)) ↔
      (P.over (X := B)).presheaf (Limits.diag (extendBasePresheaf (hB.from S) F)) := by
  have transfer : ∀ {A B : Scheme.{u}} (hA : IsTerminal A) (hB : IsTerminal B),
      (P.over (X := A)).presheaf (Limits.diag (extendBasePresheaf (hA.from S) F)) →
      (P.over (X := B)).presheaf (Limits.diag (extendBasePresheaf (hB.from S) F)) := by
    intro A B hA hB h
    obtain ⟨e⟩ := absolute_terminalExtension_iso hA hB F
    exact (absolute_diagonalIso_iff _ e).mp (absolute_terminalDiagonal_property hA hB P _ h)
  exact ⟨transfer hA hB, transfer hB hA⟩

/-- View an algebraic space over `S` over the terminal scheme via `terminal.from S`. -/
abbrev extendBaseTerminal {S : Scheme.{u}} (X : AlgebraicSpace S) :
    AlgebraicSpace (⊤_ Scheme.{u}) :=
  extendBase (terminal.from S) X

/-- An algebraic space is absolutely quasi-separated when its extension to the
terminal scheme is quasi-separated over that scheme. -/
@[mk_iff]
class IsAbsolutelyQuasiSeparated {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- The space viewed over the terminal scheme is quasi-separated. -/
  isQuasiSeparated_extendBase : IsQuasiSeparated (extendBaseTerminal X)

/-- Absolute quasi-separatedness gives relative quasi-separatedness of the
extension to the terminal scheme. -/
instance instIsQuasiSeparated_extendBaseTerminal {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsAbsolutelyQuasiSeparated X] : IsQuasiSeparated (extendBaseTerminal X) :=
  IsAbsolutelyQuasiSeparated.isQuasiSeparated_extendBase

/-- Over the terminal scheme, absolute quasi-separatedness agrees with
relative quasi-separatedness. -/
theorem isAbsolutelyQuasiSeparated_iff_isQuasiSeparated {X : AlgebraicSpace (⊤_ Scheme.{u})} :
    IsAbsolutelyQuasiSeparated X ↔ IsQuasiSeparated X := by
  simp only [isAbsolutelyQuasiSeparated_iff, isQuasiSeparated_iff]
  exact absolute_terminalDiagonal_iff _ _

/-- A relatively quasi-separated algebraic space over the terminal scheme is
absolutely quasi-separated. -/
instance instIsAbsolutelyQuasiSeparated {X : AlgebraicSpace (⊤_ Scheme.{u})}
    [IsQuasiSeparated X] : IsAbsolutelyQuasiSeparated X :=
  isAbsolutelyQuasiSeparated_iff_isQuasiSeparated.mpr inferInstance

/-- Viewing over the terminal scheme is `extendBase` along `terminal.from S`. -/
theorem extendBaseTerminal_eq {S : Scheme.{u}} (X : AlgebraicSpace S) :
    extendBaseTerminal X = extendBase (terminal.from S) X :=
  rfl

/-- An algebraic space is absolutely separated if it is separated after viewing over the
terminal scheme. -/
@[mk_iff]
class IsAbsolutelySeparated {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- The viewed space is separated over the terminal scheme. -/
  isSeparated_extendBase : IsSeparated (extendBaseTerminal X)

/-- An algebraic space is absolutely locally separated if it is locally separated after viewing
over the terminal scheme. This does not include quasi-separatedness. -/
@[mk_iff]
class IsAbsolutelyLocallySeparated {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- The viewed space is locally separated over the terminal scheme. -/
  isLocallySeparated_extendBase : IsLocallySeparated (extendBaseTerminal X)

/-- An algebraic space is absolutely Zariski locally quasi-separated if it is Zariski locally
quasi-separated after viewing over the terminal scheme. -/
@[mk_iff]
class IsAbsolutelyZariskiLocallyQuasiSeparated {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop where
  /-- The viewed space is Zariski locally quasi-separated over the terminal scheme. -/
  isZariskiLocallyQuasiSeparated_extendBase :
    IsZariskiLocallyQuasiSeparated (extendBaseTerminal X)

/-- Absolute separatedness means the diagonal of the viewed space is a closed immersion. -/
theorem IsAbsolutelySeparated.spec {S : Scheme.{u}} (X : AlgebraicSpace S) :
    IsAbsolutelySeparated X ↔
      (MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion)).presheaf (diag (extendBaseTerminal X)) :=
  ⟨fun h ↦ h.isSeparated_extendBase.isClosedImmersion_diagonal, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Absolute local separatedness means the diagonal of the viewed space is an immersion. -/
theorem IsAbsolutelyLocallySeparated.spec {S : Scheme.{u}} (X : AlgebraicSpace S) :
    IsAbsolutelyLocallySeparated X ↔
      (MorphismProperty.over (@AlgebraicGeometry.IsImmersion)).presheaf (diag (extendBaseTerminal X)) :=
  ⟨fun h ↦ h.isLocallySeparated_extendBase.isImmersion_diagonal, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Absolute quasi-separatedness means the diagonal of the viewed space is quasi-compact. -/
theorem IsAbsolutelyQuasiSeparated.spec {S : Scheme.{u}} (X : AlgebraicSpace S) :
    IsAbsolutelyQuasiSeparated X ↔
      (MorphismProperty.over (@QuasiCompact)).presheaf (diag (extendBaseTerminal X)) :=
  ⟨fun h ↦ h.isQuasiSeparated_extendBase.quasiCompact_diagonal, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Absolute Zariski-local quasi-separatedness means the viewed space admits a Zariski covering by
quasi-separated open subspaces. -/
theorem IsAbsolutelyZariskiLocallyQuasiSeparated.spec {S : Scheme.{u}} (X : AlgebraicSpace S) :
    IsAbsolutelyZariskiLocallyQuasiSeparated X ↔
      ∃ (I : Type u) (_ : Small.{u} I) (Fi : I → AlgebraicSpace (⊤_ Scheme.{u}))
        (ι : ∀ i, Fi i ⟶ extendBaseTerminal X),
        IsZariskiCover (extendBaseTerminal X) Fi ι ∧ ∀ i, IsQuasiSeparated (Fi i) :=
  ⟨fun h ↦ h.isZariskiLocallyQuasiSeparated_extendBase.exists_zariskiCover, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Over the terminal scheme, absolute separatedness agrees with relative separatedness. -/
theorem isAbsolutelySeparated_iff_isSeparated {X : AlgebraicSpace (⊤_ Scheme.{u})} :
    IsAbsolutelySeparated X ↔ IsSeparated X := by
  simp only [isAbsolutelySeparated_iff, isSeparated_iff]
  exact absolute_terminalDiagonal_iff _ _

/-- Over the terminal scheme, absolute local separatedness agrees with relative local
separatedness. -/
theorem isAbsolutelyLocallySeparated_iff_isLocallySeparated
    {X : AlgebraicSpace (⊤_ Scheme.{u})} :
    IsAbsolutelyLocallySeparated X ↔ IsLocallySeparated X := by
  simp only [isAbsolutelyLocallySeparated_iff, isLocallySeparated_iff]
  exact absolute_terminalDiagonal_iff _ _

/-- Over the terminal scheme, absolute Zariski-local quasi-separatedness agrees with the relative
notion. -/
theorem IsAbsolutelyZariskiLocallyQuasiSeparated.iff_relative
    {X : AlgebraicSpace (⊤_ Scheme.{u})} :
    IsAbsolutelyZariskiLocallyQuasiSeparated X ↔ IsZariskiLocallyQuasiSeparated X := by
  rw [isAbsolutelyZariskiLocallyQuasiSeparated_iff]
  obtain ⟨e⟩ := absolute_identityExtensionIso X.functorOfPoints
  apply absolute_zariskiLocalIso_iff
  change extendBasePresheaf (terminal.from _) X.functorOfPoints ≅ X.functorOfPoints
  have ht : terminal.from (⊤_ Scheme.{u}) = 𝟙 _ := terminalIsTerminal.hom_ext _ _
  rw [ht]
  exact e

/-- Absolute separatedness is the relative separatedness of the viewed space. -/
instance instIsSeparated_extendBaseTerminal {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsAbsolutelySeparated X] : IsSeparated (extendBaseTerminal X) :=
  IsAbsolutelySeparated.isSeparated_extendBase

/-- Absolute local separatedness is the relative local separatedness of the viewed space. -/
instance instIsLocallySeparated_extendBaseTerminal {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsAbsolutelyLocallySeparated X] : IsLocallySeparated (extendBaseTerminal X) :=
  IsAbsolutelyLocallySeparated.isLocallySeparated_extendBase

/-- Absolute Zariski-local quasi-separatedness is the relative property of the viewed space. -/
instance instIsZariskiLocallyQuasiSeparated_extendBaseTerminal {S : Scheme.{u}}
    (X : AlgebraicSpace S) [IsAbsolutelyZariskiLocallyQuasiSeparated X] :
    IsZariskiLocallyQuasiSeparated (extendBaseTerminal X) :=
  IsAbsolutelyZariskiLocallyQuasiSeparated.isZariskiLocallyQuasiSeparated_extendBase

/-- A relatively separated algebraic space over the terminal scheme is absolutely separated. -/
instance instIsAbsolutelySeparated {X : AlgebraicSpace (⊤_ Scheme.{u})} [IsSeparated X] :
    IsAbsolutelySeparated X :=
  isAbsolutelySeparated_iff_isSeparated.mpr inferInstance

/-- A relatively locally separated algebraic space over the terminal scheme is absolutely
locally separated. -/
instance instIsAbsolutelyLocallySeparated {X : AlgebraicSpace (⊤_ Scheme.{u})}
    [IsLocallySeparated X] : IsAbsolutelyLocallySeparated X :=
  isAbsolutelyLocallySeparated_iff_isLocallySeparated.mpr inferInstance

/-- A relatively Zariski locally quasi-separated algebraic space over the terminal scheme is
absolutely Zariski locally quasi-separated. -/
instance instIsAbsolutelyZariskiLocallyQuasiSeparated {X : AlgebraicSpace (⊤_ Scheme.{u})}
    [IsZariskiLocallyQuasiSeparated X] : IsAbsolutelyZariskiLocallyQuasiSeparated X :=
  IsAbsolutelyZariskiLocallyQuasiSeparated.iff_relative.mpr inferInstance

/-- An absolutely separated algebraic space is absolutely locally separated. -/
instance (priority := 900) instIsAbsolutelyLocallySeparated_of_isAbsolutelySeparated
    {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAbsolutelySeparated X] :
    IsAbsolutelyLocallySeparated X :=
  ⟨inferInstance⟩

/-- An absolutely separated algebraic space is absolutely quasi-separated. -/
instance (priority := 900) instIsAbsolutelyQuasiSeparated_of_isAbsolutelySeparated
    {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAbsolutelySeparated X] :
    IsAbsolutelyQuasiSeparated X :=
  ⟨inferInstance⟩

/-- An absolutely quasi-separated algebraic space is absolutely Zariski locally
quasi-separated. -/
instance (priority := 900) instIsAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated
    {S : Scheme.{u}} (X : AlgebraicSpace S) [IsAbsolutelyQuasiSeparated X] :
    IsAbsolutelyZariskiLocallyQuasiSeparated X :=
  ⟨inferInstance⟩

/-- View an algebraic space over `S` over `Spec ℤ` by extending its base along
the unique morphism from `S` to `Spec ℤ`. -/
def toSpecZ {S : Scheme.{u}} (X : AlgebraicSpace S) :
    AlgebraicSpace (Spec (.of (ULift.{u} ℤ))) :=
  extendBase (AlgebraicGeometry.specULiftZIsTerminal.from S) X

/-- Absolute quasi-separatedness agrees with relative quasi-separatedness
after extending the base to `Spec ℤ`. -/
theorem isAbsolutelyQuasiSeparated_iff_isQuasiSeparated_toSpecZ
    {S : Scheme.{u}} (X : AlgebraicSpace S) :
    IsAbsolutelyQuasiSeparated X ↔ IsQuasiSeparated (toSpecZ X) := by
  simp only [isAbsolutelyQuasiSeparated_iff, isQuasiSeparated_iff]
  exact absolute_terminalExtensionDiagonal_iff terminalIsTerminal specULiftZIsTerminal
    (@QuasiCompact) X.functorOfPoints

/-- An absolutely quasi-separated algebraic space remains quasi-separated
when viewed over `Spec ℤ`. -/
instance instIsQuasiSeparated_toSpecZ {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsAbsolutelyQuasiSeparated X] : IsQuasiSeparated (toSpecZ X) :=
  (isAbsolutelyQuasiSeparated_iff_isQuasiSeparated_toSpecZ X).mp inferInstance

end AlgebraicGeometry.AlgebraicSpace
