module

public import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Rank.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u v w z

namespace AlgebraicGeometry.Scheme.Modules

/-- A finite-type quasicoherent module with scheme-theoretic support finite over the target
of a finite-type separated morphism and invertible pushforward admits a section along which
it is a pushforward. -/
theorem exists_section_pushforward_iso
    {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent]
    (h_support : IsFinite ((Scheme.Modules.schemeTheoreticSupport F).subschemeι ≫ f))
    [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)] :
    ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y ∧
      Nonempty (F ≅ (Scheme.Modules.pushforward s).obj
        ((Scheme.Modules.pushforward f).obj F)) := sorry

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem section_comparison_mate
    {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
    {L : C ⥤ D} {R : D ⥤ C} {L' : D ⥤ C} {R' : C ⥤ D}
    (a : L ⊣ R) (a' : L' ⊣ R') (e : 𝟭 C ≅ L ⋙ L') (F : D) :
    R.map (a'.unit.app F) ≫
        (conjugateEquiv (a.comp a') Adjunction.id e.hom).app (L'.obj F) =
      e.hom.app (R.obj F) ≫ L'.map (a.counit.app F) := by
  rw [conjugateEquiv_adjunction_id, Adjunction.comp_counit_app]
  calc
    _ = e.hom.app (R.obj F) ≫ L'.map (L.map (R.map (a'.unit.app F))) ≫
        L'.map (a.counit.app (R'.obj (L'.obj F))) ≫ a'.counit.app (L'.obj F) := by
      simpa only [Functor.id_map, Functor.comp_map, Functor.id_obj,
        Functor.comp_obj, Category.assoc] using
        congrArg (fun k ↦ k ≫ L'.map (a.counit.app (R'.obj (L'.obj F))) ≫
          a'.counit.app (L'.obj F)) (e.hom.naturality (R.map (a'.unit.app F)))
    _ = e.hom.app (R.obj F) ≫ L'.map (a.counit.app F ≫ a'.unit.app F) ≫
        a'.counit.app (L'.obj F) := by
      simpa only [Functor.map_comp, Functor.id_obj, Functor.comp_obj, Category.assoc] using
        congrArg (fun k ↦ e.hom.app (R.obj F) ≫ L'.map k ≫
          a'.counit.app (L'.obj F)) (a.counit_naturality (a'.unit.app F))
    _ = _ := by
      have ht : L'.map (a'.unit.app F) ≫ a'.counit.app (L'.obj F) =
          𝟙 (L'.obj F) := a'.left_triangle_components F
      simpa only [Functor.map_comp, Category.assoc] using
        (congrArg (fun k ↦ (e.hom.app (R.obj F) ≫ L'.map (a.counit.app F)) ≫ k) ht).trans
          (Category.comp_id _)

private theorem section_comparison_isClosedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) : IsClosedImmersion s := by
  haveI : IsClosedImmersion (s ≫ f) := by rw [hs]; infer_instance
  exact IsClosedImmersion.of_comp s f

private theorem section_comparison_section_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [IsReduced Y]
    (s t : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (ht : t ≫ f = 𝟙 Y)
    (h : Set.range t ⊆ Set.range s) : t = s := by
  letI := section_comparison_isClosedImmersion f s hs
  obtain ⟨g, hg⟩ := (IsClosedImmersion.exists_lift_iff_range_subset s t).mpr h
  have hg' : g = 𝟙 Y := by
    calc
      g = g ≫ s ≫ f := by rw [hs, Category.comp_id]
      _ = t ≫ f := by rw [← Category.assoc, hg]
      _ = 𝟙 Y := ht
  simpa [hg'] using hg.symm

private theorem section_comparison_support_invertible {Y : Scheme.{u}} (L : Y.Modules) [Invertible L] :
    moduleSupport L = Set.univ := by
  letI := isFiniteLocallyFreeOfRankOne_of_invertible L
  apply Set.eq_univ_of_forall
  intro y
  apply (RingedSpace.mem_moduleSupport_iff L y).mpr
  obtain ⟨e⟩ := RingedSpace.stalkModuleCat_freeRankOne L y
  refine ⟨e.inv (1 : Y.presheaf.stalk y), ?_⟩
  intro h
  have h' := congrArg (fun m ↦ e.hom m) h
  have : (1 : Y.presheaf.stalk y) = 0 := by
    simpa only [← ConcreteCategory.comp_apply, Iso.inv_hom_id,
      ConcreteCategory.id_apply, map_zero] using h'
  exact one_ne_zero this

private theorem section_comparison_pushforward_full {X Y : Scheme.{u}} (s : Y ⟶ X) [IsClosedImmersion s] :
    (pushforward s).Full := by
  exact (RingedSpace.IsClosedImmersion.pushforwardFullyFaithful (i := s.toShHom)).full

private theorem section_comparison_pushforward_faithful {X Y : Scheme.{u}} (s : Y ⟶ X) [IsClosedImmersion s] :
    (pushforward s).Faithful := by
  exact (RingedSpace.IsClosedImmersion.pushforwardFullyFaithful (i := s.toShHom)).faithful

/-- A finite-type quasicoherent module supported on a section of a separated, locally
finite-type morphism has scheme-theoretic support finite over the target. -/
theorem schemeTheoreticSupport_isFinite_of_support_subset_section
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent] (h_support : moduleSupport F ⊆ Set.range s) :
    IsFinite ((schemeTheoreticSupport F).subschemeι ≫ f) := by
  letI := section_comparison_isClosedImmersion f s hs
  let I := schemeTheoreticSupport F
  have h_support' : (I.support : Set X) ⊆ Set.range s := by
    rw [← moduleSupport_eq_of_isSchemeTheoreticSupport F I
      (schemeTheoreticSupport_isSchemeTheoreticSupport F)]
    exact h_support
  haveI : IsProper (s.ker.subschemeι ≫ f) := by
    apply (MorphismProperty.cancel_left_of_respectsIso @IsProper s.toImage _).mp
    change IsProper (s.toImage ≫ s.imageι ≫ f)
    rw [← Category.assoc, s.toImage_imageι, hs]
    infer_instance
  have hproper_s : ClosedSubset.IsProperOver f s.ker.support ↔
      ∃ T : Scheme.ClosedSubschemeStructure s.ker.support, IsProper (T.ι ≫ f) :=
    (ClosedSubset.isProperOver_tfae f s.ker.support).out 0 1
  haveI : ClosedSubset.IsProperOver f s.ker.support :=
    hproper_s.mpr ⟨Scheme.ClosedSubschemeStructure.ofIdeal s.ker, by
      change IsProper (s.ker.subschemeι ≫ f)
      infer_instance⟩
  haveI : ClosedSubset.IsProperOver f I.support :=
    ClosedSubset.IsProperOver.mono (h_support'.trans s.range_subset_ker_support)
  have hproper_I : ClosedSubset.IsProperOver f I.support ↔
      ∀ T : Scheme.ClosedSubschemeStructure I.support, IsProper (T.ι ≫ f) :=
    (ClosedSubset.isProperOver_tfae f I.support).out 0 2
  haveI : IsProper (I.subschemeι ≫ f) :=
    hproper_I.mp inferInstance (Scheme.ClosedSubschemeStructure.ofIdeal I)
  have hinj : Function.Injective (I.subschemeι ≫ f) := by
    intro x y h
    apply I.subschemeι.isClosedEmbedding.injective
    obtain ⟨a, ha⟩ := h_support' (I.range_subschemeι.le ⟨x, rfl⟩)
    obtain ⟨b, hb⟩ := h_support' (I.range_subschemeι.le ⟨y, rfl⟩)
    have hab : a = b := by
      have hsection (z : Y) : f (s z) = z := by
        simpa using congrArg (fun k : Y ⟶ Y ↦ k z) hs
      simpa only [Scheme.Hom.comp_apply, ← ha, ← hb, hsection] using h
    rw [← ha, ← hb, hab]
  haveI : LocallyQuasiFinite (I.subschemeι ≫ f) :=
    LocallyQuasiFinite.of_injective hinj
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

set_option backward.isDefEq.respectTransparency false in
/-- Under the invertible-pushforward hypotheses, the module is fixed by restriction to the
specified section followed by pushforward. The auxiliary section in the existence theorem
is proved equal to `s` inside this proposition. -/
theorem section_pullback_pushforward_unit_isIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent] (h_support : moduleSupport F ⊆ Set.range s)
    [Invertible ((pushforward f).obj F)] [IsReduced Y] :
    IsIso ((pullbackPushforwardAdjunction s).unit.app F) := by
  obtain ⟨t, ht, ⟨e⟩⟩ := exists_section_pushforward_iso f F
    (schemeTheoreticSupport_isFinite_of_support_subset_section f s hs F h_support)
  letI := section_comparison_isClosedImmersion f t ht
  letI := section_comparison_pushforward_full t
  letI := section_comparison_pushforward_faithful t
  let hR : (pushforward t).FullyFaithful :=
    RingedSpace.IsClosedImmersion.pushforwardFullyFaithful (i := t.toShHom)
  let e' : (pullback t).obj F ≅ (pushforward f).obj F :=
    (pullback t).mapIso e ≪≫
      ((pullbackPushforwardAdjunction t).counitIsoOfRFullyFaithful hR).app
        ((pushforward f).obj F)
  have hsupp : moduleSupport ((pullback t).obj F) =
      moduleSupport ((pushforward f).obj F) := by
    apply Set.Subset.antisymm
    · exact (SheafOfModules.supportedOn.iff_of_iso e' _).mpr (Set.Subset.refl _)
    · exact (SheafOfModules.supportedOn.iff_of_iso e' _).mp (Set.Subset.refl _)
  have ht_range : Set.range t ⊆ Set.range s := by
    rintro _ ⟨y, rfl⟩
    apply h_support
    have hy : y ∈ moduleSupport ((pullback t).obj F) := by
      rw [hsupp, section_comparison_support_invertible]
      trivial
    rw [moduleSupport_pullback_eq_preimage F t] at hy
    exact hy
  have ht_eq : t = s := section_comparison_section_eq f s t hs ht ht_range
  subst t
  exact (pullbackPushforwardAdjunction s).isIso_unit_app_of_iso e

/-- The canonical restriction comparison from the pushforward of `F` to the pullback of
`F` along a specified section.  It is obtained from the counit for `f`, together with the
specified equality `s ≫ f = 𝟙 Y` and the canonical pullback composition comparisons. -/
noncomputable def section_pullback_comparison
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) :
    (Scheme.Modules.pushforward f).obj F ⟶
      (Scheme.Modules.pullback s).obj F :=
  (Scheme.Modules.pullbackId Y).inv.app
      ((Scheme.Modules.pushforward f).obj F) ≫
    (Scheme.Modules.pullbackCongr hs).inv.app
      ((Scheme.Modules.pushforward f).obj F) ≫
    (Scheme.Modules.pullbackComp s f).inv.app
      ((Scheme.Modules.pushforward f).obj F) ≫
    (Scheme.Modules.pullback s).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app F)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction comparison is invertible whenever the pullback-pushforward unit for the
specified section is invertible. This implication uses only the adjunctions. -/
theorem section_pullback_comparison_isIso_of_unit
    {X Y : Scheme.{u}} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    (F : X.Modules)
    [IsIso ((pullbackPushforwardAdjunction s).unit.app F)] :
    IsIso (section_pullback_comparison f s hs F) := by
  let e : 𝟭 Y.Modules ≅ pullback f ⋙ pullback s :=
    (pullbackId Y).symm ≪≫ (pullbackCongr hs).symm ≪≫ (pullbackComp s f).symm
  let a := (pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction s)
  let b := conjugateEquiv a Adjunction.id e.hom
  letI : IsIso b := conjugateEquiv_iso a Adjunction.id e.hom
  have heq :
      (pushforward f).map ((pullbackPushforwardAdjunction s).unit.app F) ≫
        b.app ((pullback s).obj F) = section_pullback_comparison f s hs F := by
    simpa only [b, a, section_pullback_comparison, e, Iso.trans_hom,
      Iso.symm_hom, NatTrans.comp_app, Category.assoc] using
      section_comparison_mate (pullbackPushforwardAdjunction f) (pullbackPushforwardAdjunction s) e F
  rw [← heq]
  infer_instance

/-- The substantive invertibility statement for the restriction comparison. -/
theorem section_pullback_comparison_isIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent]
    (h_support : Scheme.Modules.moduleSupport F ⊆ Set.range s.base)
    [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)]
    [IsReduced Y] :
    IsIso (section_pullback_comparison f s hs F) := by
  letI := section_pullback_pushforward_unit_isIso f s hs F h_support
  exact section_pullback_comparison_isIso_of_unit f s hs F

/-- The inverse of the canonical restriction comparison, with its required invertibility
instance supplied by `section_pullback_comparison_isIso`. -/
noncomputable def section_pullback_comparison_inv
    {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent]
    (h_support : Scheme.Modules.moduleSupport F ⊆ Set.range s.base)
    [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)]
    [IsReduced Y] :
    (Scheme.Modules.pullback s).obj F ⟶
      (Scheme.Modules.pushforward f).obj F := by
  letI : IsIso (section_pullback_comparison f s hs F) :=
    section_pullback_comparison_isIso f s hs F h_support
  exact inv (section_pullback_comparison f s hs F)

/-- The canonical comparison from `F` to the pushforward along a specified section.  It is
the transpose of the inverse of `section_pullback_comparison`, so it does not choose an
auxiliary section or an arbitrary isomorphism. -/
noncomputable def section_pushforward_comparison
    {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent]
    (h_support : Scheme.Modules.moduleSupport F ⊆ Set.range s.base)
    [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)]
    [IsReduced Y] :
    F ⟶ (Scheme.Modules.pushforward s).obj
      ((Scheme.Modules.pushforward f).obj F) := by
  letI : IsIso (section_pullback_comparison f s hs F) :=
    section_pullback_comparison_isIso f s hs F h_support
  exact (Scheme.Modules.pullbackPushforwardAdjunction s).homEquiv F
      ((Scheme.Modules.pushforward f).obj F)
    (section_pullback_comparison_inv f s hs F h_support)

/-- Computation rule for the specified comparison: its adjunction transpose is the inverse
of the canonical restriction comparison. -/
theorem section_pushforward_comparison_homEquiv
    {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent]
    (h_support : Scheme.Modules.moduleSupport F ⊆ Set.range s.base)
    [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)]
    [IsReduced Y] :
    ((Scheme.Modules.pullbackPushforwardAdjunction s).homEquiv F
        ((Scheme.Modules.pushforward f).obj F)).symm
      (section_pushforward_comparison f s hs F h_support) =
      section_pullback_comparison_inv f s hs F h_support := by
  simp [section_pushforward_comparison, section_pullback_comparison_inv]

set_option backward.isDefEq.respectTransparency false in
/-- The substantive invertibility statement for the canonical comparison. -/
theorem section_pushforward_comparison_isIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent]
    (h_support : Scheme.Modules.moduleSupport F ⊆ Set.range s.base)
    [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)]
    [IsReduced Y] :
    IsIso (section_pushforward_comparison f s hs F h_support) := by
  letI := section_pullback_pushforward_unit_isIso f s hs F h_support
  letI := section_pullback_comparison_isIso f s hs F h_support
  rw [section_pushforward_comparison, Adjunction.homEquiv_unit]
  dsimp only [section_pullback_comparison_inv]
  infer_instance

/-- The canonical isomorphism attached to the specified section and comparison. -/
noncomputable def section_pushforward_comparison_iso
    {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent]
    (h_support : Scheme.Modules.moduleSupport F ⊆ Set.range s.base)
    [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)]
    [IsReduced Y] :
    F ≅ (Scheme.Modules.pushforward s).obj
      ((Scheme.Modules.pushforward f).obj F) := by
  letI : IsIso (section_pushforward_comparison f s hs F h_support) :=
    section_pushforward_comparison_isIso f s hs F h_support
  exact asIso (section_pushforward_comparison f s hs F h_support)

@[simp]
theorem section_pushforward_comparison_iso_hom
    {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent]
    (h_support : Scheme.Modules.moduleSupport F ⊆ Set.range s.base)
    [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)]
    [IsReduced Y] :
    (section_pushforward_comparison_iso f s hs F h_support).hom =
      section_pushforward_comparison f s hs F h_support := by
  letI : IsIso (section_pushforward_comparison f s hs F h_support) :=
    section_pushforward_comparison_isIso f s hs F h_support
  exact asIso_hom _

/-- A finite-type quasicoherent module supported on the image of a specified section of a
finite-type separated morphism, whose pushforward is invertible over a reduced target, is
canonically the pushforward along that same section. -/
theorem section_pushforward_iso_of_support_subset
    {X Y : Scheme.{u}} (f : X ⟶ Y) [f.FiniteType] [IsSeparated f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent]
    (h_support : Scheme.Modules.moduleSupport F ⊆ Set.range s.base)
    [Scheme.Modules.Invertible ((Scheme.Modules.pushforward f).obj F)] [IsReduced Y] :
    Nonempty (F ≅ (Scheme.Modules.pushforward s).obj
      ((Scheme.Modules.pushforward f).obj F)) :=
  ⟨section_pushforward_comparison_iso f s hs F h_support⟩

end AlgebraicGeometry.Scheme.Modules
