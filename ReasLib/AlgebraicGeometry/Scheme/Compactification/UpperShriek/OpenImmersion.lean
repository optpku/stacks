module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Identity
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing.Rigidity

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of

/-- The canonical upper-shriek model for an open immersion is naturally isomorphic to
bounded-below derived pullback. -/
noncomputable def upperShriekIsoPullback {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeSeparatedOver S} (j : X ⟶ Y)
    [h_j : IsOpenImmersion j.hom.left] :
    upperShriek j (openImmersion j) (𝟭 (DerivedQCoh.Plus Y.obj.left)) ≅
      @DerivedQCoh.OpenImmersion.pullbackPlus _ _ j.hom.left h_j :=
  Functor.leftUnitor
    (@DerivedQCoh.OpenImmersion.pullbackPlus _ _ j.hom.left h_j)

/-- The forward component of the open-immersion upper-shriek comparison is the identity. -/
theorem upperShriekIsoPullback_hom_app {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeSeparatedOver S} (j : X ⟶ Y)
    [IsOpenImmersion j.hom.left] (M : DerivedQCoh.Plus Y.obj.left) :
    (upperShriekIsoPullback j).hom.app M = 𝟙 _ := by
  rfl

/-- The identity right-adjoint model, with both right-adjoint functors equal to identity.
The adjunction is transported along the canonical identity-pushforward comparison. -/
noncomputable def openRestrictionIdentityModel (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] :
    DerivedQCoh.PlusRightAdjoint (𝟙 X) where
  right := 𝟭 _
  adjunction := Adjunction.id.ofNatIsoLeft (DerivedQCoh.pushforwardIdentityIso X).symm
  plus := 𝟭 _
  compatibility :=
    Functor.leftUnitor _ ≪≫
      (DerivedCategory.Plus.CohomologyIn.toUnbounded.compιIso _).symm ≪≫
      Functor.isoWhiskerLeft _ (Functor.leftUnitor _).symm

/-- Compactify an open immersion by its target, without selecting a compactification. -/
abbrev openRestrictionIntermediate {U X : Scheme.{u}} (j : U ⟶ X)
    [hj : IsOpenImmersion j] [hq : QuasiCompact j] : Of X (Over.mk j) :=
  @mk X (Over.mk j) (Over.mk (𝟙 X))
    (Over.homMk j (Category.comp_id j)) hj hq (inferInstanceAs (IsProper (𝟙 X)))

namespace UpperShriekCompChoice

/-- Restrict the chosen compactification of `f` along the open immersion `i`.
The intermediate proper map is identity, and the final right-adjoint model has exactly
the right-adjoint functors of `A_g`; only its adjunction is transported by the identity law.
No compactification-independence or right-adjoint existence assertion is used. -/
noncomputable def ofOpenRestriction
    {S : Scheme.{u}} [IsNoetherian S]
    {U X Y : Scheme.FiniteTypeSeparatedOver S} (i : U ⟶ X) (f : X ⟶ Y)
    [h_i : IsOpenImmersion i.hom.left]
    (P_g : Of Y.obj.left (Over.mk f.hom.left))
    (A_g : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_g)) :
    UpperShriekCompChoice i f := by
  let hqi : QuasiCompact i.hom.left := by infer_instance
  let P_bar := @openRestrictionIntermediate _ _ (i.hom.left ≫ ι P_g)
    (@IsOpenImmersion.comp _ _ _ i.hom.left (ι P_g)
      h_i P_g.property.isOpenImmersion)
    (@quasiCompact_comp _ _ _ i.hom.left (ι P_g) hqi P_g.property.quasiCompact)
  refine
    { P_f := openImmersion i
      P_g := P_g
      P_bar := P_bar
      k := ι P_g
      isPullback := IsPullback.of_id_snd
      interior_fac := rfl
      A_f := openRestrictionIdentityModel X.obj.left
      A_g := A_g
      A_bar := openRestrictionIdentityModel (ambient P_g)
      A_fg :=
        { right := A_g.right
          adjunction := ?_
          plus := A_g.plus
          compatibility := A_g.compatibility } }
  change DerivedQCoh.pushforwardCohomologyIn (𝟙 _ ≫ ambientMorphism P_g) ⊣ A_g.right
  simpa only [Category.id_comp] using A_g.adjunction

/-- The restricted interior is the composite open immersion. -/
theorem ofOpenRestriction_ι
    {S : Scheme.{u}} [IsNoetherian S]
    {U X Y : Scheme.FiniteTypeSeparatedOver S} (i : U ⟶ X) (f : X ⟶ Y)
    [h_i : IsOpenImmersion i.hom.left]
    (P_g : Of Y.obj.left (Over.mk f.hom.left))
    (A_g : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_g)) :
    ι (comp i f (ofOpenRestriction i f P_g A_g).P_g
      (ofOpenRestriction i f P_g A_g).P_bar) = i.hom.left ≫ ι P_g := rfl

/-- The proper map of the restricted compactification is the original proper map. -/
theorem ofOpenRestriction_ambientMorphism
    {S : Scheme.{u}} [IsNoetherian S]
    {U X Y : Scheme.FiniteTypeSeparatedOver S} (i : U ⟶ X) (f : X ⟶ Y)
    [h_i : IsOpenImmersion i.hom.left]
    (P_g : Of Y.obj.left (Over.mk f.hom.left))
    (A_g : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_g)) :
    ambientMorphism (comp i f (ofOpenRestriction i f P_g A_g).P_g
      (ofOpenRestriction i f P_g A_g).P_bar) = ambientMorphism P_g :=
  Category.id_comp _

/-- The bounded-below right adjoint is retained literally, rather than compared by choice. -/
theorem ofOpenRestriction_plus
    {S : Scheme.{u}} [IsNoetherian S]
    {U X Y : Scheme.FiniteTypeSeparatedOver S} (i : U ⟶ X) (f : X ⟶ Y)
    [h_i : IsOpenImmersion i.hom.left]
    (P_g : Of Y.obj.left (Over.mk f.hom.left))
    (A_g : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_g)) :
    (ofOpenRestriction i f P_g A_g).A_fg.plus = A_g.plus := rfl

end UpperShriekCompChoice

section IdentityComparison

open CategoryTheory.Functor.LeftDerived.Homotopy.Composition

-- Work first on homotopy representatives, then use uniqueness of the derived lift.
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
private theorem openRestrictionIdentitySource {X Y : RingedSpace.{u}} (j : X ⟶ Y) :
    (toDerivedIso (RingedSpace.Hom.pullback (𝟙 X)) (RingedSpace.Hom.pullback j)
      (RingedSpace.Hom.pullback (𝟙 X ≫ j))
      (RingedSpace.modulePullbackCompIso (𝟙 X) j)).inv =
    Functor.whiskerLeft ((RingedSpace.Hom.pullback j).mapHomotopyCategory (ComplexShape.up ℤ))
      (RingedSpace.modulePullbackDerived.idSourceIso X).hom := by
  have h : (RingedSpace.modulePullbackCompIso (𝟙 X) j).symm =
      Functor.isoWhiskerLeft (RingedSpace.Hom.pullback j)
        (RingedSpace.Hom.pullbackIdIso X) ≪≫ Functor.rightUnitor _ :=
    SheafOfModules.pullback_comp_id _
  simp only [toDerivedIso, h]
  apply NatTrans.ext
  funext K
  rcases K with ⟨K⟩
  let G := RingedSpace.Hom.pullback j
  let c := ComplexShape.up ℤ
  let T := (G.mapHomologicalComplex c).obj K
  let A := (NatIso.mapHomologicalComplex
    (Functor.isoWhiskerLeft G (RingedSpace.Hom.pullbackIdIso X) ≪≫
      Functor.rightUnitor G) c).hom.app K
  let B := (NatTrans.mapHomologicalComplex (RingedSpace.Hom.pullbackIdIso X).hom c).app T
  let C := (Functor.mapHomologicalComplexIdIso X.Modules c).hom.app T
  have hc : A = B ≫ C := by
    ext n
    simp [A, B, C, NatIso.mapHomologicalComplex,
      Functor.mapHomologicalComplexIdIso, NatTrans.mapHomologicalComplex]
    rfl
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.leftUnitor_hom_app,
    RingedSpace.modulePullbackDerived.idSourceIso,
    Functor.mapHomotopyCategoryCompIso, Functor.mapHomotopyCategoryIso,
    Functor.mapHomotopyCategoryIdIso, Quotient.natIsoLift, Quotient.natTransLift,
    Functor.mapHomologicalComplexCompIso, NatTrans.mapHomotopyCategory]
  let F := HomotopyCategory.quotient X.Modules c ⋙ DerivedCategory.Qh
  let q := HomotopyCategory.quotient X.Modules c
  change 𝟙 _ ≫ F.map A = DerivedCategory.Qh.map (q.map B ≫ q.map C) ≫ 𝟙 _
  exact (Category.id_comp _).trans ((congrArg F.map hc).trans
    ((congrArg DerivedCategory.Qh.map (q.map_comp B C)).trans (Category.comp_id _).symm))

open RingedSpace

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
private theorem openRestrictionIdentityComparison {X Y : RingedSpace.{u}} (j : X ⟶ Y) :
    modulePullbackDerived.compComparison (𝟙 X) j =
      (Functor.isoWhiskerLeft (modulePullbackDerived j)
        (modulePullbackDerived.idIso X) ≪≫ Functor.rightUnitor _).hom := by
  have hsource := openRestrictionIdentitySource j
  let εj := (modulePullbackToDerived j).totalLeftDerivedCounit
    DerivedCategory.Qh (ModuleQis Y)
  let εid := (modulePullbackToDerived (𝟙 X)).totalLeftDerivedCounit
    DerivedCategory.Qh (ModuleQis X)
  have hid (T : HomotopyCategory X.Modules (ComplexShape.up ℤ)) :
      (modulePullbackDerived.idIso X).hom.app (DerivedCategory.Qh.obj T) ≫
          (modulePullbackDerived.idSourceIso X).inv.app T = εid.app T := by
    simpa [modulePullbackDerived.idIso, modulePullbackDerived.idCounit] using
      (Functor.leftDerivedNatTrans_app (modulePullbackDerived (𝟙 X))
        (𝟭 X.ModuleDerived) εid (modulePullbackDerived.idCounit X)
        (ModuleQis X) (𝟙 _) T)
  have hid' (T : HomotopyCategory X.Modules (ComplexShape.up ℤ)) :
      εid.app T ≫ (modulePullbackDerived.idSourceIso X).hom.app T =
        (modulePullbackDerived.idIso X).hom.app (DerivedCategory.Qh.obj T) := by
    rw [← hid T]
    simp
  apply Functor.leftDerived_ext (modulePullbackDerived j) εj (ModuleQis Y)
  erw [modulePullbackDerived.compComparison, comparison_fac, hsource]
  apply NatTrans.ext
  funext K
  simp only [counit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.rightUnitor_hom_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Category.id_comp]
  let T := ((RingedSpace.Hom.pullback j).mapHomotopyCategory (ComplexShape.up ℤ)).obj K
  let a := (modulePullbackDerived (𝟙 X)).map (εj.app K)
  let b := (modulePullbackDerived.idIso X).hom.app
    ((modulePullbackDerived j).obj (DerivedCategory.Qh.obj K))
  change (a ≫ (𝟙 _ ≫ εid.app T)) ≫ (modulePullbackDerived.idSourceIso X).hom.app T =
    (b ≫ 𝟙 _) ≫ εj.app K
  calc
    _ = (a ≫ εid.app T) ≫ (modulePullbackDerived.idSourceIso X).hom.app T :=
      congrArg (fun t ↦ (a ≫ t) ≫ (modulePullbackDerived.idSourceIso X).hom.app T)
        (Category.id_comp (εid.app T))
    _ = a ≫ (εid.app T ≫ (modulePullbackDerived.idSourceIso X).hom.app T) :=
      Category.assoc _ _ _
    _ = a ≫ (modulePullbackDerived.idIso X).hom.app (DerivedCategory.Qh.obj T) :=
      congrArg (fun t ↦ a ≫ t) (hid' T)
    _ = b ≫ εj.app K := (modulePullbackDerived.idIso X).hom.naturality (εj.app K)
    _ = (b ≫ 𝟙 _) ≫ εj.app K :=
      (congrArg (fun t ↦ t ≫ εj.app K) (Category.comp_id b)).symm

/-- The ambient derived-pullback compositor used in open restriction satisfies the
identity unit law. This holds for every scheme morphism, without an openness hypothesis. -/
theorem openRestrictionPullbackCompComparison_id {X Y : Scheme.{u}} (j : X ⟶ Y) :
    RingedSpace.modulePullbackDerived.compComparison (𝟙 X : X ⟶ X).toShHom j.toShHom =
      (Functor.isoWhiskerLeft (RingedSpace.modulePullbackDerived j.toShHom)
        (RingedSpace.modulePullbackDerived.idIso X.toRingedSpace) ≪≫
          Functor.rightUnitor _).hom :=
  openRestrictionIdentityComparison j.toShHom

end IdentityComparison

/-- Composition of open pullbacks on bounded-below quasicoherent objects, lifted from
the canonical `modulePullbackDerived` composition comparison through fully faithful
ambient inclusions. Its orientation is pullback along the composite to iterated pullback. -/
noncomputable def openRestrictionPullbackCompIso
    {U X T : Scheme.{u}} (i : U ⟶ X) (j : X ⟶ T)
    [IsOpenImmersion i] [IsOpenImmersion j] :
    DerivedQCoh.OpenImmersion.pullbackPlus (i ≫ j) ≅
      DerivedQCoh.OpenImmersion.pullbackPlus j ⋙
        DerivedQCoh.OpenImmersion.pullbackPlus i := by
  let targetCompatibility :
      (DerivedQCoh.OpenImmersion.pullbackPlus j ⋙
          DerivedQCoh.OpenImmersion.pullbackPlus i) ⋙
          DerivedCategory.Plus.CohomologyIn.ambient
            (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace) ≅
        DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty T.toRingedSpace) ⋙
          ((DerivedQCoh.pullback j ⋙ DerivedQCoh.pullback i) ⋙
            DerivedQCoh.inclusion U) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedQCoh.OpenImmersion.pullbackPlusAmbientIso i) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (DerivedQCoh.OpenImmersion.pullbackPlusRestrictionIso j) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm
  exact DerivedQCoh.Plus.isoOfAmbientIso _ _
    (DerivedQCoh.OpenImmersion.pullbackPlusAmbientIso (i ≫ j) ≪≫
      Functor.isoWhiskerLeft _
        (Functor.isoWhiskerRight
          (DerivedQCoh.pullbackCompIso i j
            (RingedSpace.modulePullbackDerived.compComparison_isIso
              i.toShHom j.toShHom)).symm (DerivedQCoh.inclusion U)) ≪≫
      targetCompatibility.symm)

/-- Open pullback on bounded-below quasicoherent objects agrees with ambient
unbounded derived pullback. All comparisons are the canonical forgetful ones. -/
noncomputable def openRestrictionPullbackAmbientIso
    {U X : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i] :
    DerivedQCoh.OpenImmersion.pullbackPlus i ⋙
        DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙
        RingedSpace.modulePullbackDerived i.toShHom :=
  DerivedQCoh.OpenImmersion.pullbackPlusAmbientIso i ≪≫
    Functor.isoWhiskerLeft _ (DerivedQCoh.pullback.inclusionIso i) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (DerivedCategory.Plus.CohomologyIn.toUnbounded.compιIso
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) _

/-- Stacks 0G56: using the restricted compactification, `(i ≫ f)!` is `f!` followed
by open pullback. The comparison uses only pullback composition and associativity. -/
noncomputable def openRestrictionShriekIso
    {S : Scheme.{u}} [IsNoetherian S]
    {U X Y : Scheme.FiniteTypeSeparatedOver S} (i : U ⟶ X) (f : X ⟶ Y)
    [h_i : IsOpenImmersion i.hom.left]
    (P_g : Of Y.obj.left (Over.mk f.hom.left))
    (A_g : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_g)) :
    upperShriek (i ≫ f)
        (comp i f (UpperShriekCompChoice.ofOpenRestriction i f P_g A_g).P_g
          (UpperShriekCompChoice.ofOpenRestriction i f P_g A_g).P_bar)
        (UpperShriekCompChoice.ofOpenRestriction i f P_g A_g).A_fg.plus ≅
      upperShriek f P_g A_g.plus ⋙
        DerivedQCoh.OpenImmersion.pullbackPlus i.hom.left :=
  Functor.isoWhiskerLeft A_g.plus (@openRestrictionPullbackCompIso _ _ _ i.hom.left (ι P_g)
      h_i P_g.property.isOpenImmersion) ≪≫
    (Functor.associator _ _ _).symm

/-- The forward map is the whiskered open-pullback composition comparison followed by
reassociation; there is no freely supplied isomorphism in this characterization. -/
theorem openRestrictionShriekIso_hom
    {S : Scheme.{u}} [IsNoetherian S]
    {U X Y : Scheme.FiniteTypeSeparatedOver S} (i : U ⟶ X) (f : X ⟶ Y)
    [h_i : IsOpenImmersion i.hom.left]
    (P_g : Of Y.obj.left (Over.mk f.hom.left))
    (A_g : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_g)) :
    (openRestrictionShriekIso i f P_g A_g).hom =
      Functor.whiskerLeft A_g.plus
        (@openRestrictionPullbackCompIso _ _ _ i.hom.left (ι P_g)
          h_i P_g.property.isOpenImmersion).hom ≫
      (Functor.associator A_g.plus
        (@DerivedQCoh.OpenImmersion.pullbackPlus _ _ (ι P_g) P_g.property.isOpenImmersion)
        (@DerivedQCoh.OpenImmersion.pullbackPlus _ _ i.hom.left h_i)).inv := rfl

end AlgebraicGeometry.Scheme.Compactification.Of
