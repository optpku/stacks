module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteType.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.FourierMukai
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FourierMukai

/-- The derived pushforward of the structure sheaf along the relative diagonal. -/
noncomputable def relativeDiagonalKernel
    {S X : Scheme.{u}} (f : X ⟶ S) :
    RingedSpace.ModuleDerived (Limits.pullback f f).toRingedSpace :=
  (RingedSpace.moduleDerivedPushforward
      (Limits.pullback.diagonal f).toShHom).obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf))

/-- The relative diagonal kernel is the degree-zero derived pushforward of the diagonal
structure module. -/
theorem relativeDiagonalKernel_isomorphic_singlePushforward
    {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] :
    IsIsomorphic (relativeDiagonalKernel f)
      ((DerivedCategory.singleFunctor (Limits.pullback f f).toRingedSpace.Modules 0).obj
        (Scheme.Hom.pushforwardStructureModule (Limits.pullback.diagonal f))) := sorry

/-- The underived relative diagonal structure module is quasicoherent. -/
theorem relativeDiagonalModule_isQuasicoherent
    {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] :
    (Scheme.Hom.pushforwardStructureModule (Limits.pullback.diagonal f)).IsQuasicoherent := by
  letI : (SheafOfModules.unit (Limits.pullback f f).ringCatSheaf :
      (Limits.pullback f f).Modules).IsQuasicoherent :=
    Scheme.structureSheaf_isQuasicoherent _
  letI : IsFinite (Limits.pullback.diagonal f) := inferInstance
  letI : QuasiCompact (Limits.pullback.diagonal f) := inferInstance
  letI : QuasiSeparated (Limits.pullback.diagonal f) := inferInstance
  dsimp [Scheme.Hom.pushforwardStructureModule]
  infer_instance

/-- The relative diagonal kernel has quasicoherent cohomology. -/
theorem relativeDiagonalKernel_quasicoherent
    {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] :
    Scheme.ModuleDerived.quasicoherentProperty (Limits.pullback f f)
      (relativeDiagonalKernel f) := by
  let Y := Limits.pullback f f
  let F := Scheme.Hom.pushforwardStructureModule (Limits.pullback.diagonal f)
  let K := (DerivedCategory.singleFunctor Y.toRingedSpace.Modules 0).obj F
  have hF : F.IsQuasicoherent := relativeDiagonalModule_isQuasicoherent f
  obtain ⟨e⟩ := relativeDiagonalKernel_isomorphic_singlePushforward f
  intro n
  apply ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
    ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules n).mapIso e).symm
  by_cases hn : n = 0
  · subst n
    exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso
        Y.toRingedSpace.Modules 0).app F).symm hF
  · have hz : Limits.IsZero
        ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules n).obj K) := by
      rcases lt_or_gt_of_ne hn with hn | hn
      · exact DerivedCategory.isZero_of_isGE K 0 n hn
      · exact DerivedCategory.isZero_of_isLE K 0 n hn
    exact (Scheme.quasiCoherentModuleProperty Y).prop_of_isZero hz

/-- The underived relative diagonal structure module is of finite type. -/
theorem relativeDiagonalModule_isFiniteType
    {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] :
    (Scheme.Hom.pushforwardStructureModule (Limits.pullback.diagonal f)).IsFiniteType := by
  let R := X.ringCatSheaf
  let e : SheafOfModules.free (R := R) PUnit.{u + 1} ≅ SheafOfModules.unit R :=
    Limits.coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit R)
  let g : SheafOfModules.free (R := R) PEmpty.{u + 1} ⟶
      SheafOfModules.free (R := R) PUnit.{u + 1} := 0
  have hg : g ≫ e.hom = 0 := by simp only [g, Limits.zero_comp]
  let p := SheafOfModules.presentationOfIsCokernelFree g e.hom hg
    (Limits.CokernelCofork.IsColimit.ofπ e.hom hg (fun a _ => e.inv ≫ a)
      (fun a _ => by rw [Iso.hom_inv_id_assoc])
      (fun a _ m hm => by rw [← hm, Iso.inv_hom_id_assoc]))
  let q := p.quasicoherentData
  letI : q.IsFinitePresentation :=
    { isFinite_presentation := fun _ =>
        { isFiniteType_generators := ⟨inferInstanceAs (Finite PUnit.{u + 1})⟩
          isFiniteType_relations := ⟨inferInstanceAs (Finite PEmpty.{u + 1})⟩ } }
  letI : (SheafOfModules.unit R).IsFinitePresentation := ⟨⟨q, inferInstance⟩⟩
  letI : (SheafOfModules.unit R).IsQuasicoherent := Scheme.structureSheaf_isQuasicoherent X
  dsimp [Scheme.Hom.pushforwardStructureModule]
  infer_instance

/-- The relative diagonal structure module is flat over the first projection. -/
theorem relativeDiagonalModule_flat_fst
    {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] :
    SheafOfModules.IsFlatOver
      (Scheme.Hom.pushforwardStructureModule (Limits.pullback.diagonal f))
      (Limits.pullback.fst f f).toShHom := sorry

/-- The relative diagonal structure module is flat over the second projection. -/
theorem relativeDiagonalModule_flat_snd
    {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] :
    SheafOfModules.IsFlatOver
      (Scheme.Hom.pushforwardStructureModule (Limits.pullback.diagonal f))
      (Limits.pullback.snd f f).toShHom := sorry

/-- The Fourier--Mukai transform with the relative diagonal kernel is naturally isomorphic
to the identity functor. -/
theorem relativeDiagonalFunctor_iso_id
    {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] :
    IsIsomorphic (FourierMukai.functor f f (relativeDiagonalKernel f))
      (𝟭 (RingedSpace.ModuleDerived X.toRingedSpace)) := sorry

/-- The Fourier--Mukai transform with the relative diagonal kernel is objectwise isomorphic
to the identity. -/
theorem relativeDiagonalFunctor_obj_iso
    {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    (M : RingedSpace.ModuleDerived X.toRingedSpace) :
    IsIsomorphic ((FourierMukai.functor f f (relativeDiagonalKernel f)).obj M) M := by
  rcases relativeDiagonalFunctor_iso_id f with ⟨e⟩
  exact ⟨e.app M⟩

end AlgebraicGeometry.Scheme.FourierMukai
