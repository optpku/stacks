module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Colimits
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.FilteredColimit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Truncation
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.RightDerived.Bounds

/-!
# Coproducts and derived pushforward

This module records preservation of coproducts by derived pushforward on complexes with
quasicoherent cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.DerivedQCoh.pushforwardCohomologyIn

attribute [local instance] RingedSpace.Modules.isGrothendieckAbelian
attribute [local instance 1200] HomologicalComplex.instHasColimitsOfShape
  HomologicalComplex.instHasFiniteColimits hasFiniteCoproducts_of_hasFiniteColimits
  hasColimitsOfShape_discrete
  DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  DerivedCategory.Coproduct.q_preservesCoproduct_of_exact

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary higher direct images of module sheaves preserve filtered colimits.
The underlying additive sheaf functor preserves and reflects these colimits,
so the ordinary additive-sheaf computation applies before total derivation. -/
theorem ordinary_preservesFilteredColimits {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (q : ℕ)
    (J : Type u) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J
      (RingedSpace.Hom.higherDirectImageModuleFunctor f.toShHom q) := by
  let U := RingedSpace.moduleUnderlyingSheaf X.toRingedSpace
  let V := RingedSpace.moduleUnderlyingSheaf S.toRingedSpace
  let H := TopCat.Sheaf.higherDirectImageFunctor f.toShHom.hom.base q
  let R := RingedSpace.Hom.higherDirectImageModuleFunctor f.toShHom q
  letI : PreservesColimitsOfShape J H := by
    constructor
    intro D
    letI : IsIso (colimit.post D H) :=
      Scheme.higherDirectImageColimitComparison_isIso_of_quasiCompact_quasiSeparated f D q
    exact preservesColimit_of_isIso_post H D
  letI : PreservesColimits U :=
    SheafOfModules.toSheaf_preservesColimits X.toRingedSpace.ringCatSheaf
  letI : PreservesColimits V :=
    SheafOfModules.toSheaf_preservesColimits S.toRingedSpace.ringCatSheaf
  letI : V.Faithful :=
    inferInstanceAs (SheafOfModules.toSheaf S.toRingedSpace.ringCatSheaf).Faithful
  letI : Balanced S.toRingedSpace.Modules := inferInstance
  letI : Functor.ReflectsMonomorphisms V := Functor.reflectsMonomorphisms_of_faithful V
  letI : Functor.ReflectsEpimorphisms V := Functor.reflectsEpimorphisms_of_faithful V
  letI : V.ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_reflectsMonomorphisms_of_reflectsEpimorphisms V
  obtain ⟨e⟩ := RingedSpace.Hom.HigherDirectImage.Underlying.functor_isIsomorphic f.toShHom q
  letI : PreservesColimitsOfShape J (R ⋙ V) :=
    preservesColimitsOfShape_of_natIso e.symm
  letI : ReflectsColimitsOfShape J V := reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves R V

set_option maxHeartbeats 600000 in
open CoproductsFromFiniteFiltered in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem sigmaComparison_isIso_of_finiteSubsets
    {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    (I : Type u) [HasCoproductsOfShape I A] [HasCoproductsOfShape I B]
    [HasColimitsOfShape (Finset (Discrete I)) A]
    [HasColimitsOfShape (Finset (Discrete I)) B]
    (H : A ⥤ B) [H.Additive]
    [PreservesColimitsOfShape (Finset (Discrete I)) H] (L : I → A) :
    IsIso (sigmaComparison H L) := by
  classical
  let D := liftToFinsetObj (Discrete.functor L)
  let D' := liftToFinsetObj (Discrete.functor (fun i => H.obj (L i)))
  let e : colimit D ≅ ∐ L :=
    (colimit.isColimit D).coconePointUniqueUpToIso (isColimitFiniteSubproductsCocone L)
  have he (s : Finset (Discrete I)) :
      colimit.ι D s ≫ e.hom = Sigma.desc (fun i : s => Sigma.ι L i.val.as) :=
    (colimit.isColimit D).comp_coconePointUniqueUpToIso_hom
      (isColimitFiniteSubproductsCocone L) s
  let α : D' ⟶ D ⋙ H :=
    { app s := sigmaComparison H (fun i : s => L i.val.as)
      naturality := by
        intro s t h
        apply Sigma.hom_ext
        intro i
        change Sigma.ι (fun j : s => H.obj (L j.val.as)) i ≫
            (Sigma.desc (fun j : s =>
              Sigma.ι (fun k : t => H.obj (L k.val.as)) ⟨j.val, h.down.down j.property⟩) ≫
                sigmaComparison H (fun k : t => L k.val.as)) =
          Sigma.ι (fun j : s => H.obj (L j.val.as)) i ≫
            (sigmaComparison H (fun j : s => L j.val.as) ≫
              H.map (Sigma.desc (fun j : s =>
                Sigma.ι (fun k : t => L k.val.as) ⟨j.val, h.down.down j.property⟩)))
        rw [Sigma.ι_desc_assoc, ι_comp_sigmaComparison,
          ι_comp_sigmaComparison_assoc, ← H.map_comp, Sigma.ι_desc] }
  let e' : colimit D' ≅ ∐ (fun i => H.obj (L i)) :=
    (colimit.isColimit D').coconePointUniqueUpToIso
      (isColimitFiniteSubproductsCocone (fun i => H.obj (L i)))
  have hfac : colimMap α ≫ colimit.post D H ≫ H.map e.hom =
      e'.hom ≫ sigmaComparison H L := by
    apply colimit.hom_ext
    intro s
    rw [ι_colimMap_assoc, colimit.ι_post_assoc]
    have he' : colimit.ι D' s ≫ e'.hom =
        Sigma.desc (fun i : s => Sigma.ι (fun j => H.obj (L j)) i.val.as) :=
      (colimit.isColimit D').comp_coconePointUniqueUpToIso_hom
        (isColimitFiniteSubproductsCocone (fun i => H.obj (L i))) s
    rw [← Category.assoc (colimit.ι D' s), he']
    apply Sigma.hom_ext
    intro i
    change Sigma.ι (fun j : s => H.obj (L j.val.as)) i ≫
        (sigmaComparison H (fun j : s => L j.val.as) ≫
          H.map (colimit.ι D s) ≫ H.map e.hom) = _
    rw [ι_comp_sigmaComparison_assoc, ← H.map_comp, ← H.map_comp, he,
      Sigma.ι_desc, Sigma.ι_desc_assoc, ι_comp_sigmaComparison]
  haveI (s : Finset (Discrete I)) : IsIso (α.app s) := by
    change IsIso (sigmaComparison H (fun i : s => L i.val.as))
    infer_instance
  haveI : IsIso α := NatIso.isIso_of_isIso_app α
  haveI : IsIso (e'.hom ≫ sigmaComparison H L) := by
    rw [← hfac]
    infer_instance
  exact IsIso.of_isIso_comp_left e'.hom _

/-- The ordinary higher-direct-image computation for an arbitrary coproduct of
module sheaves. Finite subsums form a filtered diagram, including the empty
subsum, and ordinary higher direct image preserves that diagram. -/
theorem ordinary_sigmaComparison_isIso {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (q : ℕ) (I : Type u)
    (M : I → X.toRingedSpace.Modules) :
    IsIso (sigmaComparison
      (RingedSpace.Hom.higherDirectImageModuleFunctor f.toShHom q) M) := by
  letI := ordinary_preservesFilteredColimits f q (Finset (Discrete I))
  letI := RingedSpace.Modules.isGrothendieckAbelian X.toRingedSpace
  letI := RingedSpace.Modules.isGrothendieckAbelian S.toRingedSpace
  exact sigmaComparison_isIso_of_finiteSubsets I _ M

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A common cohomological lower bound suffices for the actual ambient derived
pushforward to commute with this coproduct. Ordinary higher direct images are
computed first; the bounded-below total-derived colimit theorem then applies.
No uniform upper bound, compact target, or quasicoherence assumption is used. -/
theorem ambient_sigmaComparison_isIso_of_isGE {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (I : Type u)
    (E : I → X.toRingedSpace.ModuleDerived) (a : ℤ)
    (hE : ∀ i, (E i).IsGE a) :
    IsIso (sigmaComparison (RingedSpace.moduleDerivedPushforward f.toShHom) E) := by
  classical
  let A := X.toRingedSpace.Modules
  let B := S.toRingedSpace.Modules
  letI := RingedSpace.Modules.isGrothendieckAbelian X.toRingedSpace
  letI := RingedSpace.Modules.isGrothendieckAbelian S.toRingedSpace
  letI : HasDerivedCategory.{u + 1} A := HasDerivedCategory.standard A
  letI : HasDerivedCategory.{u + 1} B := HasDerivedCategory.standard B
  let F := RingedSpace.Hom.pushforward f.toShHom
  let Q : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
  let R : DerivedCategory A ⥤ DerivedCategory B := Functor.RightDerived.Cochain.functor F
  letI := RingedSpace.moduleDerivedPushforward.everywhereDefined f.toShHom
  letI : R.CommShift ℤ :=
    Functor.CommShift.ofIso (Functor.RightDerived.Cochain.homotopyIso.{u} F) ℤ
  letI : NatTrans.CommShift (Functor.RightDerived.Cochain.homotopyIso.{u} F).hom ℤ :=
    Functor.CommShift.ofIso_compatibility (Functor.RightDerived.Cochain.homotopyIso.{u} F) ℤ
  letI : R.IsTriangulated :=
    Functor.isTriangulated_of_iso (Functor.RightDerived.Cochain.homotopyIso.{u} F)
  have hlower : Functor.RightDerived.Cochain.PreservesDerivedLowerBounds F := by
    intro K b hK
    simpa only [add_zero] using
      (Functor.RightDerived.Homotopy.mapsGE F R
        (Functor.RightDerived.Cochain.homotopyUnit F)) K b hK
  let L : I → CochainComplex A ℤ := fun i => (Q.objPreimage (E i)).truncGE a
  have hL (i : I) : (L i).IsStrictlyGE a := inferInstance
  haveI (i : I) : QuasiIso ((Q.objPreimage (E i)).πTruncGE a) := by
    haveI := hE i
    haveI : (Q.obj (Q.objPreimage (E i))).IsGE a :=
      DerivedCategory.TStructure.t.isGE_of_iso (Q.objObjPreimageIso (E i)).symm a
    haveI : (Q.objPreimage (E i)).IsGE a :=
      (DerivedCategory.isGE_Q_obj_iff _ _).mp inferInstance
    infer_instance
  let e (i : I) : Q.obj (L i) ≅ E i :=
    (asIso (Q.map ((Q.objPreimage (E i)).πTruncGE a))).symm ≪≫ Q.objObjPreimageIso (E i)
  have hmodel : IsIso (sigmaComparison R (fun i => Q.obj (L i))) := by
    rw [DerivedCategory.isIso_iff]
    intro p
    let H : DerivedCategory B ⥤ B := DerivedCategory.homologyFunctor B p
    letI : PreservesColimitsOfShape (Discrete I) H :=
      DerivedCategory.CohomologyIn.homologyFunctor_preservesCoproducts_of_exact p
    have hcalc : IsIso (sigmaComparison (Q ⋙ R ⋙ H) L) := by
      have h := Functor.RightDerived.Cochain.colimitComparison_isIso_of_common_lower_bound
        F (Discrete.functor L) a p (fun i => hL i.as) hlower (by
          intro q D
          letI : PreservesColimitsOfShape (Discrete I) (F.rightDerived q) := by
            letI (M : I → A) : IsIso (sigmaComparison (F.rightDerived q) M) :=
              ordinary_sigmaComparison_isIso f q I M
            letI (M : I → A) : PreservesColimit (Discrete.functor M) (F.rightDerived q) :=
              PreservesCoproduct.of_iso_comparison _ _
            exact preservesColimitsOfShape_of_discrete _
          infer_instance)
      rw [Functor.RightDerived.Cochain.colimitComparison_eq_post] at h
      letI := h
      letI : PreservesColimit (Discrete.functor L)
          (Functor.RightDerived.Cochain.homology F p) :=
        preservesColimit_of_isIso_post
          (Functor.RightDerived.Cochain.homology F p) (Discrete.functor L)
      change IsIso (sigmaComparison (Functor.RightDerived.Cochain.homology F p) L)
      infer_instance
    have hfac : sigmaComparison (Q ⋙ R ⋙ H) L =
        sigmaComparison H (fun i => R.obj (Q.obj (L i))) ≫
          H.map (sigmaComparison R (fun i => Q.obj (L i))) ≫
            H.map (R.map (sigmaComparison Q L)) := by
      apply Sigma.hom_ext
      intro i
      rw [ι_comp_sigmaComparison]
      change H.map (R.map (Q.map (Sigma.ι L i))) =
        Sigma.ι (fun i => H.obj (R.obj (Q.obj (L i)))) i ≫
          sigmaComparison H (fun i => R.obj (Q.obj (L i))) ≫
            H.map (sigmaComparison R (fun i => Q.obj (L i))) ≫
              H.map (R.map (sigmaComparison Q L))
      rw [ι_comp_sigmaComparison_assoc, ← H.map_comp_assoc,
        ι_comp_sigmaComparison, ← H.map_comp, ← R.map_comp, ι_comp_sigmaComparison]
    haveI : IsIso (sigmaComparison H (fun i => R.obj (Q.obj (L i))) ≫
        H.map (sigmaComparison R (fun i => Q.obj (L i))) ≫
          H.map (R.map (sigmaComparison Q L))) := by
      rw [← hfac]
      exact hcalc
    haveI : IsIso (H.map (sigmaComparison R (fun i => Q.obj (L i))) ≫
        H.map (R.map (sigmaComparison Q L))) :=
      IsIso.of_isIso_comp_left (sigmaComparison H (fun i => R.obj (Q.obj (L i)))) _
    exact IsIso.of_isIso_comp_right
      (H.map (sigmaComparison R (fun i => Q.obj (L i))))
      (H.map (R.map (sigmaComparison Q L)))
  letI := hmodel
  letI : PreservesColimit (Discrete.functor (fun i => Q.obj (L i))) R :=
    PreservesCoproduct.of_iso_comparison _ _
  let ed : Discrete.functor (fun i => Q.obj (L i)) ≅ Discrete.functor E :=
    Discrete.natIso (fun i => e i.as)
  letI : PreservesColimit (Discrete.functor E) R :=
    preservesColimit_of_iso_diagram R ed
  letI : PreservesColimit (Discrete.functor E)
      (RingedSpace.moduleDerivedPushforward f.toShHom) :=
    preservesColimit_of_natIso (Discrete.functor E)
      (Functor.RightDerived.Cochain.homotopyIso F).symm
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The specified comparison for an arbitrary scheme-universe family with a
common lower bound. Forgetting the full subcategory reduces to the ambient
calculation, and the inclusion reflects the resulting isomorphism. -/
theorem sigmaComparison_isIso_of_isGE {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (I : Type u)
    (E : I → DerivedQCoh X) (a : ℤ) (hE : ∀ i, (E i).obj.IsGE a) :
    IsIso (sigmaComparison (pushforwardCohomologyIn f) E) := by
  let F := pushforwardCohomologyIn f
  let U := inclusion X
  let V := inclusion S
  let R : X.toRingedSpace.ModuleDerived ⥤ S.toRingedSpace.ModuleDerived :=
    RingedSpace.moduleDerivedPushforward f.toShHom
  haveI : IsIso (sigmaComparison R (fun i => U.obj (E i))) :=
    ambient_sigmaComparison_isIso_of_isGE f I (fun i => (E i).obj) a hE
  letI : PreservesColimit (Discrete.functor (fun i => U.obj (E i))) R :=
    PreservesCoproduct.of_iso_comparison _ _
  let ed : Discrete.functor (fun i => U.obj (E i)) ≅ Discrete.functor E ⋙ U :=
    Discrete.natIso (fun _ => Iso.refl _)
  letI : PreservesColimit (Discrete.functor E ⋙ U) R :=
    preservesColimit_of_iso_diagram R ed
  letI : PreservesColimit (Discrete.functor E) (F ⋙ V) :=
    preservesColimit_of_natIso (Discrete.functor E) (inclusionIso f).symm
  letI : PreservesColimit (Discrete.functor E) F :=
    preservesColimit_of_reflects_of_preserves F V
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Shift the degree-zero uniform upper bound without imposing a lower bound
on the input. The shift is the actual shift of the quasicoherent derived object. -/
theorem ambientPushforward_mapsLE_of_upperBound
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (N : ℤ)
    (hN : ∀ E : DerivedQCoh X, E.obj.IsLE 0 →
      ((pushforwardCohomologyIn f).obj E).obj.IsLE (N - 1))
    (E : DerivedQCoh X) (b : ℤ) (hE : E.obj.IsLE b) :
    ((RingedSpace.moduleDerivedPushforward f.toShHom).obj E.obj).IsLE (b + N - 1) := by
  let R := RingedSpace.moduleDerivedPushforward f.toShHom
  letI := RingedSpace.moduleDerivedPushforward.everywhereDefined f.toShHom
  letI := hE
  let E' : DerivedQCoh X := ⟨E.obj⟦b⟧,
    (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).le_shift b E.obj E.property⟩
  have hshift : E'.obj.IsLE 0 :=
    DerivedCategory.TStructure.t.isLE_shift E.obj b b 0 (by omega)
  haveI : ((shiftFunctor X.toRingedSpace.ModuleDerived b ⋙ R).obj E.obj).IsLE
      (N - 1) := hN E' hshift
  haveI : ((R.obj E.obj)⟦b⟧).IsLE (N - 1) :=
    DerivedCategory.TStructure.t.isLE_of_iso ((R.commShiftIso b).app E.obj) _
  exact DerivedCategory.TStructure.t.isLE_of_shift (R.obj E.obj)
    (b + N - 1) b (N - 1) (by omega)

set_option backward.isDefEq.respectTransparency false in
/-- The uniform upper bound makes the specified lower-truncation projection
invisible to pushforward homology in the retained range. Only quasicoherent
cohomology is needed for the omitted upper-bounded term of the triangle. -/
theorem ambientPushforward_truncGE_homologyMap_isIso_of_upperBound
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (N : ℤ)
    (hN : ∀ E : DerivedQCoh X, E.obj.IsLE 0 →
      ((pushforwardCohomologyIn f).obj E).obj.IsLE (N - 1))
    (E : DerivedQCoh X) (a p : ℤ) (hp : a + N - 1 ≤ p) :
    IsIso ((DerivedCategory.homologyFunctor S.toRingedSpace.Modules p).map
      ((RingedSpace.moduleDerivedPushforward f.toShHom).map
        ((DerivedCategory.TStructure.t.truncGEπ a).app E.obj))) := by
  let R := RingedSpace.moduleDerivedPushforward f.toShHom
  letI := RingedSpace.moduleDerivedPushforward.everywhereDefined f.toShHom
  let t := DerivedCategory.TStructure.t (C := X.toRingedSpace.Modules)
  let P := RingedSpace.quasiCoherentModuleProperty X.toRingedSpace
  let K := (t.truncLT a).obj E.obj
  have hK : DerivedCategory.cohomologyIn P K := by
    intro q
    by_cases hq : q < a
    · letI := DerivedCategory.TruncLT.homologyMap_isIso E.obj a q hq
      exact P.prop_of_iso
        (asIso ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules q).map
          ((t.truncLTι a).app E.obj))).symm (E.property q)
    · exact P.prop_of_isZero (DerivedCategory.isZero_of_isLE K (a - 1) q (by omega))
  let T := R.mapTriangle.obj ((t.triangleLTGE a).obj E.obj)
  have hT : T ∈ distTriang _ :=
    R.map_distinguished _ (t.triangleLTGE_distinguished a E.obj)
  haveI : (R.obj K).IsLE (a - 1 + N - 1) :=
    ambientPushforward_mapsLE_of_upperBound f N hN ⟨K, hK⟩ (a - 1) inferInstance
  have h₀ := DerivedCategory.isZero_of_isLE (R.obj K) (a - 1 + N - 1) p (by omega)
  have h₁ := DerivedCategory.isZero_of_isLE (R.obj K) (a - 1 + N - 1) (p + 1) (by omega)
  haveI : Mono ((DerivedCategory.homologyFunctor S.toRingedSpace.Modules p).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT p).2
      (h₀.eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor S.toRingedSpace.Modules p).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT p (p + 1)).2
      (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor S.toRingedSpace.Modules p).map T.mor₂)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A uniform upper bound on quasicoherent derived pushforward reduces an
arbitrary family to a common lower truncation in each degree. -/
theorem ambient_sigmaComparison_isIso_of_upperBound
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (N : ℤ)
    (hN : ∀ E : DerivedQCoh X, E.obj.IsLE 0 →
      ((pushforwardCohomologyIn f).obj E).obj.IsLE (N - 1))
    (I : Type u) (E : I → DerivedQCoh X) :
    IsIso (sigmaComparison (RingedSpace.moduleDerivedPushforward f.toShHom)
      (fun i => (E i).obj)) := by
  let R := RingedSpace.moduleDerivedPushforward f.toShHom
  let K : I → X.toRingedSpace.ModuleDerived := fun i => (E i).obj
  rw [DerivedCategory.isIso_iff]
  intro p
  let a := p - N + 1
  let t := DerivedCategory.TStructure.t (C := X.toRingedSpace.Modules)
  let L : I → X.toRingedSpace.ModuleDerived := fun i => (t.truncGE a).obj (K i)
  let π : ∀ i, K i ⟶ L i := fun i => (t.truncGEπ a).app (K i)
  let H := DerivedCategory.homologyFunctor S.toRingedSpace.Modules p
  have hπ : Limits.Sigma.map π ≫ sigmaComparison (t.truncGE a) K =
      (t.truncGEπ a).app (∐ K) :=
    DerivedCategory.Coproduct.truncGE_sigmaComparison_projection K a
  haveI : IsIso (sigmaComparison R L) :=
    ambient_sigmaComparison_isIso_of_isGE f I L a (fun _ => inferInstance)
  haveI : IsIso (sigmaComparison (t.truncGE a) K) :=
    DerivedCategory.Coproduct.truncGE_sigmaComparison_isIso K a
  haveI : IsIso (H.map (Limits.Sigma.map (fun i => R.map (π i)))) :=
    DerivedCategory.Coproduct.homology_sigmaMap_isIso (fun i => R.map (π i)) p
      (fun i => ambientPushforward_truncGE_homologyMap_isIso_of_upperBound
        f N hN (E i) a p (by dsimp [a]; omega))
  have hK : DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) (∐ K) :=
    coproduct_hasQuasicoherentCohomology X I (Discrete.functor K)
      (fun i => (E i.as).property)
  haveI : IsIso (H.map (R.map (Limits.Sigma.map π))) := by
    haveI : IsIso (H.map (R.map (Limits.Sigma.map π)) ≫
        H.map (R.map (sigmaComparison (t.truncGE a) K))) := by
      rw [← H.map_comp, ← R.map_comp, hπ]
      exact ambientPushforward_truncGE_homologyMap_isIso_of_upperBound
        f N hN ⟨∐ K, hK⟩ a p (by dsimp [a]; omega)
    exact IsIso.of_isIso_comp_right _
      (H.map (R.map (sigmaComparison (t.truncGE a) K)))
  have he := congrArg H.map (DerivedCategory.Coproduct.sigmaComparison_naturality R π)
  rw [Functor.map_comp, Functor.map_comp] at he
  haveI : IsIso (H.map (sigmaComparison R K) ≫ H.map (R.map (Limits.Sigma.map π))) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (H.map (R.map (Limits.Sigma.map π)))

set_option backward.isDefEq.respectTransparency false in
/-- Over a quasi-compact target, the derived uniform upper bound gives the
specified comparison for an arbitrary family, without a lower bound on its
members. Compactness is explicit and is not asserted for a general target. -/
theorem sigmaComparison_isIso_of_compactSpace
    {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    [CompactSpace S] (I : Type u) (E : I → DerivedQCoh X) :
    IsIso (sigmaComparison (pushforwardCohomologyIn f) E) := by
  obtain ⟨N, hN⟩ := uniformUpperBound f
  let F := pushforwardCohomologyIn f
  let U := inclusion X
  let V := inclusion S
  let R := RingedSpace.moduleDerivedPushforward f.toShHom
  haveI : IsIso (sigmaComparison R (fun i => U.obj (E i))) :=
    ambient_sigmaComparison_isIso_of_upperBound f N hN I E
  letI : PreservesColimit (Discrete.functor (fun i => U.obj (E i))) R :=
    PreservesCoproduct.of_iso_comparison _ _
  let ed : Discrete.functor (fun i => U.obj (E i)) ≅ Discrete.functor E ⋙ U :=
    Discrete.natIso (fun _ => Iso.refl _)
  letI : PreservesColimit (Discrete.functor E ⋙ U) R :=
    preservesColimit_of_iso_diagram R ed
  letI : PreservesColimit (Discrete.functor E) (F ⋙ V) :=
    preservesColimit_of_natIso (Discrete.functor E) (inclusionIso f).symm
  letI : PreservesColimit (Discrete.functor E) F :=
    preservesColimit_of_reflects_of_preserves F V
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem sigmaComparison_square
    {C D A B : Type*} [Category C] [Category D] [Category A] [Category B]
    (F : C ⥤ D) (G : D ⥤ B) (U : C ⥤ A) (V : A ⥤ B)
    (α : F ⋙ G ⟶ U ⋙ V) (I : Type u)
    [HasCoproductsOfShape I C] [HasCoproductsOfShape I D]
    [HasCoproductsOfShape I A] [HasCoproductsOfShape I B] (E : I → C) :
    sigmaComparison G (fun i => F.obj (E i)) ≫
        G.map (sigmaComparison F E) ≫ α.app (∐ E) =
      Limits.Sigma.map (fun i => α.app (E i)) ≫
        sigmaComparison V (fun i => U.obj (E i)) ≫
          V.map (sigmaComparison U E) := by
  apply Sigma.hom_ext
  intro i
  simp only [ι_comp_sigmaComparison_assoc, Sigma.ι_map_assoc,
    ← Functor.map_comp_assoc, ι_comp_sigmaComparison]
  change G.map (F.map (Sigma.ι E i)) ≫ α.app (∐ E) =
    α.app (E i) ≫ Sigma.ι (fun j => V.obj (U.obj (E j))) i ≫
      sigmaComparison V (fun j => U.obj (E j)) ≫ V.map (sigmaComparison U E)
  rw [ι_comp_sigmaComparison_assoc, ← V.map_comp, ι_comp_sigmaComparison]
  exact α.naturality (Sigma.ι E i)

set_option backward.isDefEq.respectTransparency false in
/-- The open-base-change mate commutes with the actual coproduct comparison.
Both sides start with the coproduct of restricted direct images. The right
side then uses restriction on the source and direct image along the restricted
morphism. This holds for any target open, hence for target affine opens. -/
theorem openRestrictionComparison_sigmaComparison {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (V : S.Opens) (I : Type u)
    (E : I → DerivedQCoh X) :
    sigmaComparison (inclusion S ⋙
        RingedSpace.moduleRestrictionToOpenDerived S.toRingedSpace V)
        (fun i => (pushforwardCohomologyIn f).obj (E i)) ≫
      (inclusion S ⋙ RingedSpace.moduleRestrictionToOpenDerived S.toRingedSpace V).map
        (sigmaComparison (pushforwardCohomologyIn f) E) ≫
      (openRestrictionComparison f V).app (∐ E) =
    Limits.Sigma.map (fun i => (openRestrictionComparison f V).app (E i)) ≫
      sigmaComparison (RingedSpace.moduleDerivedPushforward
          (RingedSpace.restrictedMorphismToOpen f.toShHom V))
        (fun i => (inclusion X ⋙
          RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
            (RingedSpace.preimageOpen f.toShHom V)).obj (E i)) ≫
      (RingedSpace.moduleDerivedPushforward
        (RingedSpace.restrictedMorphismToOpen f.toShHom V)).map
        (sigmaComparison (inclusion X ⋙
          RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
            (RingedSpace.preimageOpen f.toShHom V)) E) := by
  exact sigmaComparison_square (pushforwardCohomologyIn f)
    (inclusion S ⋙ RingedSpace.moduleRestrictionToOpenDerived S.toRingedSpace V)
    (inclusion X ⋙ RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
      (RingedSpace.preimageOpen f.toShHom V))
    (RingedSpace.moduleDerivedPushforward
      (RingedSpace.restrictedMorphismToOpen f.toShHom V))
    (openRestrictionComparison f V) I E

set_option backward.isDefEq.respectTransparency false in
/-- Exact open restriction preserves scheme-universe coproducts. -/
theorem openRestriction_preservesCoproducts (X : Scheme.{u}) (V : X.Opens) (I : Type u) :
    PreservesColimitsOfShape (Discrete I)
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V) := by
  let R := RingedSpace.moduleRestrictionToOpen X.toRingedSpace V
  letI := RingedSpace.OpenSubspace.Restriction.additive X.toRingedSpace V
  letI := RingedSpace.OpenSubspace.Restriction.preservesFiniteLimits X.toRingedSpace V
  letI := RingedSpace.OpenSubspace.Restriction.preservesFiniteColimits X.toRingedSpace V
  letI : PreservesColimitsOfSize.{u, u} R :=
    (RingedSpace.Hom.pullbackPushforwardAdjunction
      (X.toRingedSpace.ofRestrict V.isOpenEmbedding)).leftAdjoint_preservesColimits
  exact DerivedCategory.Coproduct.exactFunctor_preservesCoproductsOfShape (J := I) R

set_option backward.isDefEq.respectTransparency false in
/-- The scheme restriction and intrinsic ringed-space restriction use the same
morphism, by the uniqueness of the lift through the target open immersion. -/
theorem morphismRestrict_toShHom {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) :
    (f ∣_ V).toShHom = RingedSpace.restrictedMorphismToOpen f.toShHom V := by
  apply InducedCategory.hom_ext
  exact PresheafedSpace.IsOpenImmersion.lift_uniq
    (S.toRingedSpace.ofRestrict V.isOpenEmbedding).hom
    ((X.toRingedSpace.ofRestrict
      (RingedSpace.preimageOpen f.toShHom V).isOpenEmbedding).hom ≫ f.toShHom.hom)
    (RingedSpace.restrictedMorphismToOpen_range_subset f.toShHom V)
    (f ∣_ V).toShHom.hom
    (congrArg (fun j : (f ⁻¹ᵁ V).toScheme ⟶ S => j.toShHom.hom)
      (morphismRestrict_ι f V))

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ambient isomorphisms are detected by homology on all target affine opens.
The criterion only uses exact restriction and cover-local detection for module
sheaves; it does not impose negative-Ext vanishing on derived objects. -/
theorem isIso_of_affineOpen_restrictions {S : Scheme.{u}}
    {K L : S.toRingedSpace.ModuleDerived} (g : K ⟶ L)
    (hg : ∀ V : S.affineOpens,
      IsIso ((RingedSpace.moduleRestrictionToOpenDerived S.toRingedSpace V.1).map g)) :
    IsIso g := by
  rw [DerivedCategory.isIso_iff]
  intro q
  have hcover : (_root_.Opens.grothendieckTopology S).CoversTop
      (fun V : S.affineOpens => V.1) :=
    (_root_.Opens.coversTop_iff S (fun V : S.affineOpens => V.1)).2
      (iSup_affineOpens_eq_top S)
  apply SheafOfModules.RingedSite.Localization.isIso_of_coversTop S.sheaf hcover
  intro V
  let R := RingedSpace.moduleRestrictionToOpen S.toRingedSpace V.1
  letI := RingedSpace.OpenSubspace.Restriction.additive S.toRingedSpace V.1
  letI := RingedSpace.OpenSubspace.Restriction.preservesFiniteLimits S.toRingedSpace V.1
  letI := RingedSpace.OpenSubspace.Restriction.preservesFiniteColimits S.toRingedSpace V.1
  haveI : IsIso ((RingedSpace.moduleRestrictionToOpenDerived S.toRingedSpace V.1).map g) := hg V
  have hlocal : IsIso ((DerivedCategory.homologyFunctor
      (RingedSpace.openSubspaceModuleCategory S.toRingedSpace V.1) q).map
        ((RingedSpace.moduleRestrictionToOpenDerived S.toRingedSpace V.1).map g)) :=
    inferInstance
  have h : IsIso (R.map ((DerivedCategory.homologyFunctor S.toRingedSpace.Modules q).map g)) :=
    (NatIso.isIso_map_iff
      ((RingedSpace.OpenSubspace.Restriction.exact S.toRingedSpace V.1).homologyFunctorIso q)
      g).mp hlocal
  have h' := (NatIso.isIso_map_iff
    (RingedSpace.OpenSubspace.BaseChange.restrictionBridge S.toRingedSpace V.1)
    ((DerivedCategory.homologyFunctor S.toRingedSpace.Modules q).map g)).mpr h
  change IsIso ((V.1.sheafOfModulesEquivOver S.toRingedSpace.ringCatSheaf).functor.map
    (((DerivedCategory.homologyFunctor S.toRingedSpace.Modules q).map g).over V.1)) at h'
  change IsIso (((DerivedCategory.homologyFunctor S.toRingedSpace.Modules q).map g).over V.1)
  exact (isIso_iff_of_reflects_iso
    (((DerivedCategory.homologyFunctor S.toRingedSpace.Modules q).map g).over V.1)
    (V.1.sheafOfModulesEquivOver S.toRingedSpace.ringCatSheaf).functor).mp h'

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison for any scheme-universe family is invertible.
On every target affine open, a uniform relative bound reduces each degree to a
common lower truncation. The restriction square and local homology detection
then give the assertion without compactness of the whole target. -/
theorem sigmaComparison_isIso {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (I : Type u)
    (E : I → DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    IsIso (sigmaComparison (pushforwardCohomologyIn f) E) := by
  let F := pushforwardCohomologyIn f
  suffices h : IsIso ((inclusion S).map (sigmaComparison F E)) by
    letI := h
    exact isIso_of_reflects_iso _ (inclusion S)
  apply isIso_of_affineOpen_restrictions
  intro V
  let U := inclusion X ⋙ RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
    (RingedSpace.preimageOpen f.toShHom V.1)
  let G := inclusion S ⋙ RingedSpace.moduleRestrictionToOpenDerived S.toRingedSpace V.1
  let R := RingedSpace.moduleDerivedPushforward
    (RingedSpace.restrictedMorphismToOpen f.toShHom V.1)
  letI := openRestriction_preservesCoproducts X (f ⁻¹ᵁ V.1) I
  letI := openRestriction_preservesCoproducts S V.1 I
  let E' : I → DerivedQCoh (f ⁻¹ᵁ V.1).toScheme := fun i =>
    ⟨U.obj (E i), OpenImmersion.restriction_quasicoherent (f ⁻¹ᵁ V.1) (E i)⟩
  obtain ⟨N, hN⟩ := uniformUpperBound (f ∣_ V.1)
  have hR := ambient_sigmaComparison_isIso_of_upperBound (f ∣_ V.1) N hN I E'
  rw [morphismRestrict_toShHom] at hR
  haveI : IsIso (sigmaComparison R (fun i => U.obj (E i))) := hR
  letI : IsIso (openRestrictionComparison f V.1) := openRestrictionComparison_isIso f V.1
  haveI : IsIso (Limits.Sigma.map (fun i => (openRestrictionComparison f V.1).app (E i))) := by
    change IsIso (Limits.Sigma.mapIso
      (fun i => (asIso (openRestrictionComparison f V.1)).app (E i))).hom
    infer_instance
  haveI : IsIso (sigmaComparison G (fun i => F.obj (E i)) ≫
      G.map (sigmaComparison F E) ≫ (openRestrictionComparison f V.1).app (∐ E)) := by
    rw [openRestrictionComparison_sigmaComparison f V.1 I E]
    infer_instance
  haveI : IsIso (G.map (sigmaComparison F E) ≫
      (openRestrictionComparison f V.1).app (∐ E)) :=
    IsIso.of_isIso_comp_left (sigmaComparison G (fun i => F.obj (E i))) _
  change IsIso (G.map (sigmaComparison F E))
  exact IsIso.of_isIso_comp_right (G.map (sigmaComparison F E))
    ((openRestrictionComparison f V.1).app (∐ E))

/-- Derived pushforward along a quasi-compact and quasi-separated morphism preserves
coproducts indexed by types in the scheme universe. -/
instance preservesCoproducts {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (pushforwardCohomologyIn f) := by
  letI (E : I → DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
      IsIso (sigmaComparison (pushforwardCohomologyIn f) E) :=
    sigmaComparison_isIso f I E
  letI (E : I → DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
      PreservesColimit (Discrete.functor E) (pushforwardCohomologyIn f) :=
    PreservesCoproduct.of_iso_comparison (pushforwardCohomologyIn f) E
  exact preservesColimitsOfShape_of_discrete (pushforwardCohomologyIn f)

end AlgebraicGeometry.Scheme.DerivedQCoh.pushforwardCohomologyIn
