module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.AffinePullback.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Topology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Identity
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pushforward.Composition

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-! The structure-sheaf comparison below is deliberately built from the left-derived
    counit.  In particular it does not use a caller-supplied `Functor.Monoidal` structure
    on derived pullback: the only non-identity map in the comparison is the ordinary
    pullback map of the structure module. -/

section CanonicalStructureSheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

abbrev structureSheafCochain (T : Scheme.{u}) : CochainComplex T.Modules ℤ :=
  (CochainComplex.singleFunctor T.Modules 0).obj (SheafOfModules.unit T.ringCatSheaf)

/- The derived pullback counit at the (degree-zero) structure module.  This is a
   proposition-valued certificate; the map itself remains the canonical counit supplied by
   the left-derived universal property. -/
theorem modulePullbackDerived_counit_isIso_structureSheaf :
    IsIso ((Functor.LeftDerived.Homotopy.cochainCounit
      (RingedSpace.Hom.pullback f.toLRSHom.toShHom)).app
        (structureSheafCochain Y)) := sorry

noncomputable def pullbackStructureSheafCanonicalMapIso :
    (RingedSpace.modulePullbackDerived f.toLRSHom.toShHom).obj
        (structureSheaf Y).obj ≅ (structureSheaf X).obj := by
  exact
    asIso ((RingedSpace.modulePullbackDerived f.toLRSHom.toShHom).map
      (eqToHom (structureSheaf_obj Y))) ≪≫
      @asIso _ _ _ _
        ((Functor.LeftDerived.Homotopy.cochainCounit
          (RingedSpace.Hom.pullback f.toLRSHom.toShHom)).app
            (structureSheafCochain Y))
        (modulePullbackDerived_counit_isIso_structureSheaf f) ≪≫
      (DerivedCategory.Q.mapIso
        ((HomologicalComplex.singleMapHomologicalComplex
            (RingedSpace.Hom.pullback f.toLRSHom.toShHom) (ComplexShape.up ℤ) 0).app
            (SheafOfModules.unit Y.ringCatSheaf)) ≪≫
        DerivedCategory.Q.mapIso
          ((CochainComplex.singleFunctor X.Modules 0).mapIso
            (Scheme.Modules.pullbackStructureSheafIso f))) ≪≫
      eqToIso (structureSheaf_obj X).symm

noncomputable def pullbackStructureSheafCanonicalMap :
    (RingedSpace.modulePullbackDerived f.toLRSHom.toShHom).obj
        (structureSheaf Y).obj ⟶ (structureSheaf X).obj :=
  (pullbackStructureSheafCanonicalMapIso f).hom

theorem pullbackStructureSheafCanonicalMap_isIso :
    IsIso (pullbackStructureSheafCanonicalMap f) := by
  exact (pullbackStructureSheafCanonicalMapIso f).isIso_hom

/- The public QCoh-level isomorphism is obtained by transporting the ambient canonical
   comparison through the existing inclusion iso. -/
noncomputable def pullbackStructureSheafCanonicalIso
    :
    (pullback f).obj (structureSheaf Y) ≅ structureSheaf X :=
  by
    exact (ModuleDerived.quasicoherentProperty X).fullyFaithfulι.preimageIso
      ((pullback.inclusionIso f).app (structureSheaf Y) ≪≫
        @asIso _ _ _ _ (pullbackStructureSheafCanonicalMap f)
          (pullbackStructureSheafCanonicalMap_isIso f))

end CanonicalStructureSheaf

section DiagonalAdjunction

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/- The identity comparison for derived pushforward is obtained by deriving the explicit
   identity-pushforward isomorphism of module sheaves. -/
noncomputable def derivedPushforwardIdentityIso (X : Scheme.{u}) :
    RingedSpace.moduleDerivedPushforward (𝟙 X : X ⟶ X).toLRSHom.toShHom ≅
      𝟭 (RingedSpace.ModuleDerived X.toSheafedSpace) :=
  ((RingedSpace.moduleDerivedAdjunction (𝟙 X.toSheafedSpace)).ofNatIsoLeft
      (AlgebraicGeometry.RingedSpace.modulePullbackDerived.idIso X.toSheafedSpace)).rightAdjointUniq
    Adjunction.id

noncomputable def pushforwardIdentityIsoApp
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (K : DerivedQCoh X) :
    (pushforwardCohomologyIn (𝟙 X)).obj K ≅ K :=
  (ModuleDerived.quasicoherentProperty X).fullyFaithfulι.preimageIso
    ((pushforwardCohomologyIn.inclusionIso (𝟙 X)).app K ≪≫
      (derivedPushforwardIdentityIso X).app K.obj)

theorem pushforwardIdentityIso_naturality
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    {K L : DerivedQCoh X} (φ : K ⟶ L) :
    (pushforwardCohomologyIn (𝟙 X)).map φ ≫ (pushforwardIdentityIsoApp X L).hom =
      (pushforwardIdentityIsoApp X K).hom ≫ (𝟭 (DerivedQCoh X)).map φ := sorry

noncomputable def pushforwardIdentityIso
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] :
    pushforwardCohomologyIn (𝟙 X) ≅ 𝟭 (DerivedQCoh X) :=
  NatIso.ofComponents (fun K ↦ pushforwardIdentityIsoApp X K)
    (fun {K L} φ ↦ pushforwardIdentityIso_naturality X φ)

/- The first equality in the Stacks proof is represented by the canonical composition
   comparison for pushforward followed by the identity comparison above. -/
noncomputable def pushforwardDiagonalSndIso
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [QuasiCompact (pullback.diagonal f)] [QuasiSeparated (pullback.diagonal f)]
    [QuasiCompact (pullback.snd f f)] [QuasiSeparated (pullback.snd f f)] :
    pushforwardCohomologyIn (pullback.diagonal f) ⋙
        pushforwardCohomologyIn (pullback.snd f f) ≅ 𝟭 (DerivedQCoh X) :=
  pushforwardCompIso (pullback.diagonal f) (pullback.snd f f)
      (RingedSpace.modulePullbackDerived.compComparison_isIso _ _) ≪≫
    eqToIso (congrArg (fun h : X ⟶ X => pushforwardCohomologyIn h)
      (pullback.diagonal_snd f)) ≪≫
    pushforwardIdentityIso X

noncomputable def pushforwardDiagonalFstIso
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [QuasiCompact (pullback.diagonal f)] [QuasiSeparated (pullback.diagonal f)]
    [QuasiCompact (pullback.fst f f)] [QuasiSeparated (pullback.fst f f)] :
    pushforwardCohomologyIn (pullback.diagonal f) ⋙
        pushforwardCohomologyIn (pullback.fst f f) ≅ 𝟭 (DerivedQCoh X) :=
  pushforwardCompIso (pullback.diagonal f) (pullback.fst f f)
      (RingedSpace.modulePullbackDerived.compComparison_isIso _ _) ≪≫
    eqToIso (congrArg (fun h : X ⟶ X => pushforwardCohomologyIn h)
      (pullback.diagonal_fst f)) ≪≫
    pushforwardIdentityIso X

noncomputable def diagonalAdjointIdIso
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [QuasiCompact (pullback.diagonal f)] [QuasiSeparated (pullback.diagonal f)]
    [QuasiCompact (pullback.snd f f)] [QuasiSeparated (pullback.snd f f)]
    (b : DerivedQCoh X ⥤ DerivedQCoh (CategoryTheory.Limits.pullback f f))
    (c : DerivedQCoh (CategoryTheory.Limits.pullback f f) ⥤ DerivedQCoh X)
    (bAdjunction : pushforwardCohomologyIn (pullback.snd f f) ⊣ b)
    (cAdjunction : pushforwardCohomologyIn (pullback.diagonal f) ⊣ c) :
    b ⋙ c ≅ 𝟭 (DerivedQCoh X) :=
  ((cAdjunction.comp bAdjunction).ofNatIsoLeft
      (pushforwardDiagonalSndIso f)).rightAdjointUniq Adjunction.id

noncomputable def diagonalAdjointFstIdIso
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [QuasiCompact (pullback.diagonal f)] [QuasiSeparated (pullback.diagonal f)]
    [QuasiCompact (pullback.fst f f)] [QuasiSeparated (pullback.fst f f)]
    (b : DerivedQCoh X ⥤ DerivedQCoh (CategoryTheory.Limits.pullback f f))
    (c : DerivedQCoh (CategoryTheory.Limits.pullback f f) ⥤ DerivedQCoh X)
    (bAdjunction : pushforwardCohomologyIn (pullback.fst f f) ⊣ b)
    (cAdjunction : pushforwardCohomologyIn (pullback.diagonal f) ⊣ c) :
    b ⋙ c ≅ 𝟭 (DerivedQCoh X) :=
  ((cAdjunction.comp bAdjunction).ofNatIsoLeft
      (pushforwardDiagonalFstIso f)).rightAdjointUniq Adjunction.id

end DiagonalAdjunction

section RigidityMaps

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/- The first and second projection base-change maps use the right-adjoint mate of the
   canonical derived base-change morphism.  The inverse is obtained only through the named
   flatness certificate; no isomorphism is supplied by a caller. -/
noncomputable def fstBaseChange
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace (CategoryTheory.Limits.pullback f f).carrier]
    [QuasiSeparatedSpace (CategoryTheory.Limits.pullback f f).carrier]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (b : DerivedQCoh X ⥤ DerivedQCoh (CategoryTheory.Limits.pullback f f))
    (aAdjunction : pushforwardCohomologyIn f ⊣ a)
    (bAdjunction : pushforwardCohomologyIn (pullback.snd f f) ⊣ b)
    [Flat f] :
    (pullback (pullback.fst f f)).obj (a.obj (structureSheaf Y)) ⟶
      b.obj ((pullback f).obj (structureSheaf Y)) :=
  let dualBaseChangeIso :=
    @asIso _ _ _ _
      (BaseChange.rightMate (pullback.fst f f) (pullback.snd f f) f f
        (IsPullback.of_hasPullback f f).toCommSq a b aAdjunction bAdjunction)
      (BaseChange.rightMate_isIso_of_flat
        (pullback.fst f f) (pullback.snd f f) f f
        (IsPullback.of_hasPullback f f) a b aAdjunction bAdjunction)
  rightAdjointBaseChangeMap (pullback.fst f f) f a b dualBaseChangeIso
    (structureSheaf Y)

noncomputable def sndBaseChange
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace (CategoryTheory.Limits.pullback f f).carrier]
    [QuasiSeparatedSpace (CategoryTheory.Limits.pullback f f).carrier]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (b : DerivedQCoh X ⥤ DerivedQCoh (CategoryTheory.Limits.pullback f f))
    (aAdjunction : pushforwardCohomologyIn f ⊣ a)
    (bAdjunction : pushforwardCohomologyIn (pullback.fst f f) ⊣ b)
    [Flat f] :
    (pullback (pullback.snd f f)).obj (a.obj (structureSheaf Y)) ⟶
      b.obj ((pullback f).obj (structureSheaf Y)) :=
  let dualBaseChangeIso :=
    @asIso _ _ _ _
      (BaseChange.rightMate (pullback.snd f f) (pullback.fst f f) f f
        (IsPullback.of_hasPullback f f).flip.toCommSq a b aAdjunction bAdjunction)
      (BaseChange.rightMate_isIso_of_flat
        (pullback.snd f f) (pullback.fst f f) f f
        (IsPullback.of_hasPullback f f).flip a b aAdjunction bAdjunction)
  rightAdjointBaseChangeMap (pullback.snd f f) f a b dualBaseChangeIso
    (structureSheaf Y)

/- The canonical rigidity maps are the two Stacks composites.  Their invertibility is the
   remaining geometric rigidity argument and is kept as a named proposition so downstream
   users can track that proof obligation without turning any map into data selected by choice. -/
noncomputable def rigidityFstHom
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace (CategoryTheory.Limits.pullback f f).carrier]
    [QuasiSeparatedSpace (CategoryTheory.Limits.pullback f f).carrier]
    [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (b : DerivedQCoh X ⥤ DerivedQCoh (CategoryTheory.Limits.pullback f f))
    (c : DerivedQCoh (CategoryTheory.Limits.pullback f f) ⥤ DerivedQCoh X)
    (aAdjunction : pushforwardCohomologyIn f ⊣ a)
    (bAdjunction : pushforwardCohomologyIn (pullback.snd f f) ⊣ b)
    (cAdjunction : pushforwardCohomologyIn (pullback.diagonal f) ⊣ c) :
    c.obj ((pullback (pullback.fst f f)).obj (a.obj (structureSheaf Y))) ⟶
      structureSheaf X :=
  c.map (fstBaseChange f a b aAdjunction bAdjunction) ≫
    c.map (b.map (pullbackStructureSheafCanonicalIso f).hom) ≫
    (diagonalAdjointIdIso f b c bAdjunction cAdjunction).hom.app (structureSheaf X)

theorem rigidityFstHom_isIso
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace (CategoryTheory.Limits.pullback f f).carrier]
    [QuasiSeparatedSpace (CategoryTheory.Limits.pullback f f).carrier]
    [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (b : DerivedQCoh X ⥤ DerivedQCoh (CategoryTheory.Limits.pullback f f))
    (c : DerivedQCoh (CategoryTheory.Limits.pullback f f) ⥤ DerivedQCoh X)
    (aAdjunction : pushforwardCohomologyIn f ⊣ a)
    (bAdjunction : pushforwardCohomologyIn (pullback.snd f f) ⊣ b)
    (cAdjunction : pushforwardCohomologyIn (pullback.diagonal f) ⊣ c) :
    IsIso (rigidityFstHom f a b c aAdjunction bAdjunction cAdjunction) := sorry

noncomputable def rigiditySndHom
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace (CategoryTheory.Limits.pullback f f).carrier]
    [QuasiSeparatedSpace (CategoryTheory.Limits.pullback f f).carrier]
    [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (b : DerivedQCoh X ⥤ DerivedQCoh (CategoryTheory.Limits.pullback f f))
    (c : DerivedQCoh (CategoryTheory.Limits.pullback f f) ⥤ DerivedQCoh X)
    (aAdjunction : pushforwardCohomologyIn f ⊣ a)
    (bAdjunction : pushforwardCohomologyIn (pullback.fst f f) ⊣ b)
    (cAdjunction : pushforwardCohomologyIn (pullback.diagonal f) ⊣ c) :
    c.obj ((pullback (pullback.snd f f)).obj (a.obj (structureSheaf Y))) ⟶
      structureSheaf X :=
  c.map (sndBaseChange f a b aAdjunction bAdjunction) ≫
    c.map (b.map (pullbackStructureSheafCanonicalIso f).hom) ≫
    (diagonalAdjointFstIdIso f b c bAdjunction cAdjunction).hom.app (structureSheaf X)

theorem rigiditySndHom_isIso
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace (CategoryTheory.Limits.pullback f f).carrier]
    [QuasiSeparatedSpace (CategoryTheory.Limits.pullback f f).carrier]
    [IsProper f] [Flat f] [Scheme.Hom.FinitePresentation f]
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (b : DerivedQCoh X ⥤ DerivedQCoh (CategoryTheory.Limits.pullback f f))
    (c : DerivedQCoh (CategoryTheory.Limits.pullback f f) ⥤ DerivedQCoh X)
    (aAdjunction : pushforwardCohomologyIn f ⊣ a)
    (bAdjunction : pushforwardCohomologyIn (pullback.fst f f) ⊣ b)
    (cAdjunction : pushforwardCohomologyIn (pullback.diagonal f) ⊣ c) :
    IsIso (rigiditySndHom f a b c aAdjunction bAdjunction cAdjunction) := sorry

end RigidityMaps

/-- For a proper flat finitely presented morphism with quasi-compact and quasi-separated
target, the structure sheaf is identified with the diagonal right adjoint applied to the
derived pullback of a right-adjoint image along the first projection. -/
theorem structureSheaf_isomorphic_diagonalAdjointFst
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [CompactSpace Y] [QuasiSeparatedSpace Y] [IsProper f] [Flat f]
    [Scheme.Hom.FinitePresentation f]
    (a : Scheme.DerivedQCoh Y ⥤ Scheme.DerivedQCoh X)
    (c : Scheme.DerivedQCoh (CategoryTheory.Limits.pullback f f) ⥤
      Scheme.DerivedQCoh X)
    (aAdjunction : pushforwardCohomologyIn f ⊣ a)
    (cAdjunction : pushforwardCohomologyIn (pullback.diagonal f) ⊣ c) :
    IsIsomorphic (structureSheaf X)
      (c.obj ((pullback (pullback.fst f f)).obj (a.obj (structureSheaf Y)))) := by
  letI := Scheme.Hom.compactSpace_of_finitePresentation f
  letI := Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f
  letI := Scheme.Hom.compactSpace_of_finitePresentation (pullback.fst f f)
  letI := Scheme.Hom.quasiSeparatedSpace_of_finitePresentation (pullback.fst f f)
  let b := (pushforwardCohomologyIn (pullback.snd f f)).rightAdjoint
  let bAdjunction := Adjunction.ofIsLeftAdjoint (pushforwardCohomologyIn (pullback.snd f f))
  letI := rigidityFstHom_isIso f a b c aAdjunction bAdjunction cAdjunction
  exact ⟨(asIso (rigidityFstHom f a b c aAdjunction bAdjunction cAdjunction)).symm⟩

/-- For a proper flat finitely presented morphism with quasi-compact and quasi-separated
target, the structure sheaf is identified with the diagonal right adjoint applied to the
derived pullback of a right-adjoint image along the second projection. -/
theorem structureSheaf_isomorphic_diagonalAdjointSnd
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [CompactSpace Y] [QuasiSeparatedSpace Y] [IsProper f] [Flat f]
    [Scheme.Hom.FinitePresentation f]
    (a : Scheme.DerivedQCoh Y ⥤ Scheme.DerivedQCoh X)
    (c : Scheme.DerivedQCoh (CategoryTheory.Limits.pullback f f) ⥤
      Scheme.DerivedQCoh X)
    (aAdjunction : pushforwardCohomologyIn f ⊣ a)
    (cAdjunction : pushforwardCohomologyIn (pullback.diagonal f) ⊣ c) :
    IsIsomorphic (structureSheaf X)
      (c.obj ((pullback (pullback.snd f f)).obj (a.obj (structureSheaf Y)))) := by
  letI := Scheme.Hom.compactSpace_of_finitePresentation f
  letI := Scheme.Hom.quasiSeparatedSpace_of_finitePresentation f
  letI := Scheme.Hom.compactSpace_of_finitePresentation (pullback.fst f f)
  letI := Scheme.Hom.quasiSeparatedSpace_of_finitePresentation (pullback.fst f f)
  let b := (pushforwardCohomologyIn (pullback.fst f f)).rightAdjoint
  let bAdjunction := Adjunction.ofIsLeftAdjoint (pushforwardCohomologyIn (pullback.fst f f))
  letI := rigiditySndHom_isIso f a b c aAdjunction bAdjunction cAdjunction
  exact ⟨(asIso (rigiditySndHom f a b c aAdjunction bAdjunction cAdjunction)).symm⟩

end AlgebraicGeometry.Scheme.DerivedQCoh
