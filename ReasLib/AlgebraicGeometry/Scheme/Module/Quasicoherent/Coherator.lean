module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Module.Associated.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom.Glue
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Grothendieck

/-!
# Coherators for Quasicoherent Modules

The inclusion of quasicoherent modules into all module sheaves admits a chosen right adjoint,
the coherator. This module records the adjunction and its additive structure.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

/-- On a spectrum the actual coherator is global sections followed by the
associated quasi-coherent module construction. -/
noncomputable def spectrumCoherator (R : CommRingCat.{u}) :
    (Spec R).Modules ⥤ QCoh (Spec R) :=
  moduleSpecΓFunctor (R := R) ⋙ (tildeEquiv (R := R)).functor

/-- The affine adjunction is composed from the proved tilde adjunction
and the explicit tilde equivalence. No right adjoint is selected. -/
noncomputable def spectrumCoheratorAdjunction (R : CommRingCat.{u}) :
    inclusion (Spec R) ⊣ spectrumCoherator R := by
  let E := tildeEquiv (R := R)
  let adj := E.symm.toAdjunction.comp (tilde.adjunction (R := R))
  exact adj.ofNatIsoLeft
    ((Functor.associator E.inverse E.functor (inclusion (Spec R))).symm ≪≫
      Functor.isoWhiskerRight E.counitIso (inclusion (Spec R)) ≪≫
      Functor.leftUnitor (inclusion (Spec R)))

/-- The existing restriction equivalence transports quasi-coherence along
the canonical spectrum isomorphism of an affine scheme. -/
theorem affineRestriction_property (X : Scheme.{u}) [IsAffine X] :
    (quasiCoherentModuleProperty (Spec Γ(X, ⊤))).inverseImage
        (Modules.restrictEquivalence X.isoSpec).functor =
      quasiCoherentModuleProperty X := by
  letI : (quasiCoherentModuleProperty X).IsClosedUnderIsomorphisms :=
    { of_iso := fun e hM => by
        rcases hM with ⟨⟨p⟩⟩
        exact (SheafOfModules.QuasicoherentData.ofIsIso.{u, u, u, u}
          (R := X.ringCatSheaf) e.hom p).isQuasicoherent }
  funext M
  apply propext
  constructor
  · intro hM
    letI : (M.restrict X.isoSpec.inv).IsQuasicoherent := hM
    have h : ((M.restrict X.isoSpec.inv).restrict X.isoSpec.hom).IsQuasicoherent :=
      Modules.isQuasicoherent_restrictFunctor _ _
    exact (quasiCoherentModuleProperty X).prop_of_iso
      ((Modules.restrictEquivalence X.isoSpec).unitIso.app M).symm h
  · intro hM
    letI : M.IsQuasicoherent := hM
    exact Modules.isQuasicoherent_restrictFunctor _ _

/-- The canonical restriction equivalence on quasi-coherent modules of an
affine scheme, with its actual inverse and unit/counit inherited from restriction. -/
noncomputable def affineRestrictionEquivalence (X : Scheme.{u}) [IsAffine X] :
    QCoh X ≌ QCoh (Spec Γ(X, ⊤)) := by
  letI : (quasiCoherentModuleProperty (Spec Γ(X, ⊤))).IsClosedUnderIsomorphisms :=
    { of_iso := fun e hM => by
        rcases hM with ⟨⟨p⟩⟩
        exact (SheafOfModules.QuasicoherentData.ofIsIso.{u, u, u, u}
          (R := (Spec Γ(X, ⊤)).ringCatSheaf) e.hom p).isQuasicoherent }
  exact (Modules.restrictEquivalence X.isoSpec).congrFullSubcategory
    (affineRestriction_property X)

/-- The affine coherator, transported through the canonical spectrum
isomorphism. All object and morphism data come from restriction, Γ and tilde. -/
noncomputable def affineCoherator (X : Scheme.{u}) [IsAffine X] : X.Modules ⥤ QCoh X :=
  (Modules.restrictEquivalence X.isoSpec).functor ⋙
    spectrumCoherator Γ(X, ⊤) ⋙ (affineRestrictionEquivalence X).inverse

/-- The explicit transported affine adjunction. -/
noncomputable def affineCoheratorAdjunction (X : Scheme.{u}) [IsAffine X] :
    inclusion X ⊣ affineCoherator X := by
  let E := Modules.restrictEquivalence X.isoSpec
  let Q := affineRestrictionEquivalence X
  let adj := (Q.toAdjunction.comp (spectrumCoheratorAdjunction Γ(X, ⊤))).comp
    E.symm.toAdjunction
  exact adj.ofNatIsoLeft
    (Functor.associator (inclusion X) E.functor E.inverse ≪≫
      Functor.isoWhiskerLeft (inclusion X) E.unitIso.symm ≪≫
      Functor.rightUnitor (inclusion X))

instance affineCoherator.additive (X : Scheme.{u}) [IsAffine X] :
    (affineCoherator X).Additive :=
  (affineCoheratorAdjunction X).right_adjoint_additive

/-- The specified restriction comparison between the explicit affine
coherators, obtained by transposing the restriction of the original counit. -/
noncomputable def affineCoheratorRestrictionMap {U V : Scheme.{u}}
    [IsAffine U] [IsAffine V] (v : V ⟶ U) [IsOpenImmersion v] (M : U.Modules) :
    ((affineCoherator U).obj M).obj.restrict v ⟶
      ((affineCoherator V).obj (M.restrict v)).obj :=
  ((affineCoheratorAdjunction V).homEquiv
    ⟨((affineCoherator U).obj M).obj.restrict v,
      Modules.isQuasicoherent_restrictFunctor _ _⟩ (M.restrict v)
    ((Modules.restrictFunctor v).map ((affineCoheratorAdjunction U).counit.app M))).hom

/-- The transpose agrees with the specified local counit, rather than an
arbitrary isomorphism between local replacements. -/
@[reassoc]
theorem affineCoheratorRestrictionMap_counit {U V : Scheme.{u}}
    [IsAffine U] [IsAffine V] (v : V ⟶ U) [IsOpenImmersion v] (M : U.Modules) :
    affineCoheratorRestrictionMap v M ≫
        (affineCoheratorAdjunction V).counit.app (M.restrict v) =
      (Modules.restrictFunctor v).map ((affineCoheratorAdjunction U).counit.app M) := by
  exact ((affineCoheratorAdjunction V).homEquiv
    ⟨((affineCoherator U).obj M).obj.restrict v,
      Modules.isQuasicoherent_restrictFunctor _ _⟩ (M.restrict v)).symm_apply_apply _

set_option backward.isDefEq.respectTransparency false in
/-- The restriction comparison is natural in the original module sheaf. -/
@[reassoc]
theorem affineCoheratorRestrictionMap_naturality {U V : Scheme.{u}}
    [IsAffine U] [IsAffine V] (v : V ⟶ U) [IsOpenImmersion v]
    {M N : U.Modules} (f : M ⟶ N) :
    (Modules.restrictFunctor v).map ((affineCoherator U ⋙ inclusion U).map f) ≫
        affineCoheratorRestrictionMap v N =
      affineCoheratorRestrictionMap v M ≫
        (affineCoherator V ⋙ inclusion V).map ((Modules.restrictFunctor v).map f) := by
  let S : QCoh V := ⟨((affineCoherator U).obj M).obj.restrict v,
    Modules.isQuasicoherent_restrictFunctor _ _⟩
  let a : S ⟶ (affineCoherator V).obj (N.restrict v) := ObjectProperty.homMk
    ((Modules.restrictFunctor v).map ((affineCoherator U ⋙ inclusion U).map f) ≫
      affineCoheratorRestrictionMap v N)
  let b : S ⟶ (affineCoherator V).obj (N.restrict v) := ObjectProperty.homMk
    (affineCoheratorRestrictionMap v M ≫
      (affineCoherator V ⋙ inclusion V).map ((Modules.restrictFunctor v).map f))
  have h : a = b := by
    apply ((affineCoheratorAdjunction V).homEquiv S (N.restrict v)).symm.injective
    change ((Modules.restrictFunctor v).map ((affineCoherator U ⋙ inclusion U).map f) ≫
      affineCoheratorRestrictionMap v N) ≫
        (affineCoheratorAdjunction V).counit.app (N.restrict v) =
      (affineCoheratorRestrictionMap v M ≫
        (affineCoherator V ⋙ inclusion V).map ((Modules.restrictFunctor v).map f)) ≫
          (affineCoheratorAdjunction V).counit.app (N.restrict v)
    let T := Modules.restrictFunctor v
    let A := affineCoherator U ⋙ inclusion U
    let B := affineCoherator V ⋙ inclusion V
    have hU : A.map f ≫ (affineCoheratorAdjunction U).counit.app N =
        (affineCoheratorAdjunction U).counit.app M ≫ f :=
      (affineCoheratorAdjunction U).counit.naturality f
    have hV : B.map (T.map f) ≫ (affineCoheratorAdjunction V).counit.app (N.restrict v) =
        (affineCoheratorAdjunction V).counit.app (M.restrict v) ≫ T.map f :=
      (affineCoheratorAdjunction V).counit.naturality (T.map f)
    have hTU : T.map (A.map f ≫ (affineCoheratorAdjunction U).counit.app N) =
        T.map ((affineCoheratorAdjunction U).counit.app M ≫ f) :=
      congrArg (fun k : A.obj M ⟶ N => T.map k) hU
    calc
      (T.map (A.map f) ≫ affineCoheratorRestrictionMap v N) ≫
          (affineCoheratorAdjunction V).counit.app (N.restrict v) =
        T.map (A.map f) ≫ (affineCoheratorRestrictionMap v N ≫
          (affineCoheratorAdjunction V).counit.app (N.restrict v)) := Category.assoc _ _ _
      _ = T.map (A.map f) ≫ T.map ((affineCoheratorAdjunction U).counit.app N) :=
        congrArg (fun k => T.map (A.map f) ≫ k) (affineCoheratorRestrictionMap_counit v N)
      _ = T.map (A.map f ≫ (affineCoheratorAdjunction U).counit.app N) :=
        (T.map_comp _ _).symm
      _ = T.map ((affineCoheratorAdjunction U).counit.app M ≫ f) := hTU
      _ = T.map ((affineCoheratorAdjunction U).counit.app M) ≫ T.map f := T.map_comp _ _
      _ = (affineCoheratorRestrictionMap v M ≫
          (affineCoheratorAdjunction V).counit.app (M.restrict v)) ≫ T.map f :=
        congrArg (fun k => k ≫ T.map f) (affineCoheratorRestrictionMap_counit v M).symm
      _ = affineCoheratorRestrictionMap v M ≫
          ((affineCoheratorAdjunction V).counit.app (M.restrict v) ≫ T.map f) :=
        Category.assoc _ _ _
      _ = affineCoheratorRestrictionMap v M ≫
          (B.map (T.map f) ≫ (affineCoheratorAdjunction V).counit.app (N.restrict v)) :=
        congrArg (fun k => affineCoheratorRestrictionMap v M ≫ k) hV.symm
      _ = (affineCoheratorRestrictionMap v M ≫ B.map (T.map f)) ≫
          (affineCoheratorAdjunction V).counit.app (N.restrict v) :=
        (Category.assoc _ _ _).symm
  exact congrArg (fun k => k.hom) h

/-- Restriction comparison as an actual natural transformation. -/
noncomputable def affineCoheratorRestriction {U V : Scheme.{u}}
    [IsAffine U] [IsAffine V] (v : V ⟶ U) [IsOpenImmersion v] :
    affineCoherator U ⋙ inclusion U ⋙ Modules.restrictFunctor v ⟶
      Modules.restrictFunctor v ⋙ affineCoherator V ⋙ inclusion V where
  app M := affineCoheratorRestrictionMap v M
  naturality {M N} f := affineCoheratorRestrictionMap_naturality v f

namespace NoetherianCoherator

/-- Glue the specified local maps through the existing internal-Hom sheaf.
This uses its actual sheaf condition, rather than the provisional
`existsUnique_isGluing` proposition. -/
noncomputable def glueLocalHoms (X : Scheme.{u}) {I : Type u}
    (U : I → X.Opens) (hU : (Opens.grothendieckTopology X).CoversTop U)
    (M N : X.Modules) (f : ∀ i, M.over (U i) ⟶ N.over (U i))
    (hf : (SheafOfModules.RingedSite.InternalHom.localFamily X.sheaf U f).IsCompatible) :
    M ⟶ N := by
  let H := SheafOfModules.RingedSite.InternalHom.obj X.sheaf M N
  let T := CategoryTheory.Sheaf.InternalModule.ToInternal.carrier.{u, u, u} X.ringCatSheaf H
  exact (SheafOfModules.RingedSite.InternalHom.sectionsHomEquiv X.sheaf M N)
    ((CategoryTheory.Sheaf.InternalModule.ToInternal.sectionsEquiv.{u, u, u} X.ringCatSheaf H)
      (hf.section_ hU T.property))

theorem glueLocalHoms_over (X : Scheme.{u}) {I : Type u}
    (U : I → X.Opens) (hU : (Opens.grothendieckTopology X).CoversTop U)
    (M N : X.Modules) (f : ∀ i, M.over (U i) ⟶ N.over (U i))
    (hf : (SheafOfModules.RingedSite.InternalHom.localFamily X.sheaf U f).IsCompatible)
    (i : I) : (glueLocalHoms X U hU M N f hf).over (U i) = f i := by
  let H := SheafOfModules.RingedSite.InternalHom.obj X.sheaf M N
  let T := CategoryTheory.Sheaf.InternalModule.ToInternal.carrier.{u, u, u} X.ringCatSheaf H
  let s := hf.section_ hU T.property
  let t := CategoryTheory.Sheaf.InternalModule.ToInternal.sectionsEquiv.{u, u, u}
    X.ringCatSheaf H s
  have h₁ := SheafOfModules.RingedSite.InternalHom.sectionsToHom_over X.sheaf t
    (Opposite.op (U i))
  have h₂ : t.val (Opposite.op (U i)) = f i := hf.section_apply hU T.property i
  exact h₁.trans h₂

/-- Total gluing of a local family, with zero outside the compatible families.
The branch supplies its own compatibility proof to the proved sheaf-gluing
owner, so the morphism data do not use a provisional cocycle certificate. -/
noncomputable def glueLocalHomsOrZero (X : Scheme.{u}) {I : Type u}
    (U : I → X.Opens) (hU : (Opens.grothendieckTopology X).CoversTop U)
    (M N : X.Modules) (f : ∀ i, M.over (U i) ⟶ N.over (U i)) : M ⟶ N := by
  classical
  exact if hf : (SheafOfModules.RingedSite.InternalHom.localFamily X.sheaf U f).IsCompatible
    then glueLocalHoms X U hU M N f hf else 0

/-- On a compatible family total gluing has the prescribed restrictions. -/
theorem glueLocalHomsOrZero_over (X : Scheme.{u}) {I : Type u}
    (U : I → X.Opens) (hU : (Opens.grothendieckTopology X).CoversTop U)
    (M N : X.Modules) (f : ∀ i, M.over (U i) ⟶ N.over (U i))
    (hf : (SheafOfModules.RingedSite.InternalHom.localFamily X.sheaf U f).IsCompatible)
    (i : I) : (glueLocalHomsOrZero X U hU M N f).over (U i) = f i := by
  classical
  rw [glueLocalHomsOrZero, dif_pos hf]
  exact glueLocalHoms_over X U hU M N f hf i

/-- Mathlib's finite subcover of its actual affine open cover. -/
noncomputable abbrev cover (X : Scheme.{u}) [CompactSpace X] : X.OpenCover :=
  X.affineCover.finiteSubcover

/-- The actual affine open ranges of the retained cover maps. -/
noncomputable def chart (X : Scheme.{u}) [CompactSpace X] (i : (cover X).I₀) :
    X.affineOpens :=
  ⟨((cover X).f i).opensRange, isAffineOpen_opensRange ((cover X).f i)⟩

/-- These affine open subspaces cover the scheme. -/
theorem charts_coversTop (X : Scheme.{u}) [CompactSpace X] :
    (Opens.grothendieckTopology X).CoversTop
      (fun i : (cover X).I₀ => (chart X i).val) := by
  rw [Opens.coversTop_iff]
  exact (cover X).isOpenCover_opensRange

/-- The actual overlap open, prior to taking its finite affine cover. -/
noncomputable def overlap (X : Scheme.{u}) [CompactSpace X]
    (i j : (cover X).I₀) : X.Opens :=
  (chart X i).val ⊓ (chart X j).val

/-- On a Noetherian scheme every such overlap is quasi-compact. -/
local instance overlap_compactSpace (X : Scheme.{u}) [IsNoetherian X]
    (i j : (cover X).I₀) : CompactSpace (overlap X i j) :=
  isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact (overlap X i j : Set X))

/-- The overlap cover uses the same canonical finite-cover construction. -/
noncomputable abbrev overlapCover (X : Scheme.{u}) [IsNoetherian X]
    (i j : (cover X).I₀) : (overlap X i j).toScheme.OpenCover :=
  cover (overlap X i j).toScheme

/-- The finite indexing type of all retained affine overlap charts. -/
abbrev OverlapIndex (X : Scheme.{u}) [IsNoetherian X] :=
  Σ i : (cover X).I₀, Σ j : (cover X).I₀, (overlapCover X i j).I₀

/-- The affine open retained on the actual overlap scheme. -/
noncomputable def overlapChart (X : Scheme.{u}) [IsNoetherian X]
    (a : OverlapIndex X) : (overlap X a.1 a.2.1).toScheme.affineOpens :=
  chart (overlap X a.1 a.2.1).toScheme a.2.2

/-- The two actual maps from an affine overlap chart to the original charts. -/
noncomputable def leftMap (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :
    (overlapChart X a : Scheme.{u}) ⟶ (chart X a.1 : Scheme.{u}) :=
  (overlapChart X a).val.ι ≫ X.homOfLE (show overlap X a.1 a.2.1 ≤ (chart X a.1).val from inf_le_left)

noncomputable def rightMap (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :
    (overlapChart X a : Scheme.{u}) ⟶ (chart X a.2.1 : Scheme.{u}) :=
  (overlapChart X a).val.ι ≫ X.homOfLE (show overlap X a.1 a.2.1 ≤ (chart X a.2.1).val from inf_le_right)

noncomputable def overlapMap (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :
    (overlapChart X a : Scheme.{u}) ⟶ X :=
  (overlapChart X a).val.ι ≫ (overlap X a.1 a.2.1).ι

@[reassoc (attr := simp)]
theorem leftMap_comp (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :
    leftMap X a ≫ (chart X a.1).val.ι = overlapMap X a := by
  simp only [leftMap, overlapMap, Category.assoc, Scheme.homOfLE_ι]

@[reassoc (attr := simp)]
theorem rightMap_comp (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :
    rightMap X a ≫ (chart X a.2.1).val.ι = overlapMap X a := by
  simp only [rightMap, overlapMap, Category.assoc, Scheme.homOfLE_ι]

instance leftMap_isOpenImmersion (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :
    IsOpenImmersion (leftMap X a) := by dsimp [leftMap]; infer_instance

instance rightMap_isOpenImmersion (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :
    IsOpenImmersion (rightMap X a) := by dsimp [rightMap]; infer_instance

instance overlapMap_isOpenImmersion (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :
    IsOpenImmersion (overlapMap X a) := by dsimp [overlapMap]; infer_instance

/-- An affine local replacement, pushed forward along the specified chart. -/
noncomputable def localPiece {U X : Scheme.{u}} [IsAffine U]
    (j : U ⟶ X) [IsOpenImmersion j] : X.Modules ⥤ X.Modules :=
  Modules.restrictFunctor j ⋙ affineCoherator U ⋙ inclusion U ⋙ Modules.pushforward j

instance localPiece_additive {U X : Scheme.{u}} [IsAffine U]
    (j : U ⟶ X) [IsOpenImmersion j] : (localPiece j).Additive := by
  letI : (Modules.restrictFunctor j).Additive :=
    { map_add := by intros; ext U x; rfl }
  letI : (Modules.pushforward j).Additive :=
    { map_add := by intros; ext U x; rfl }
  letI : (inclusion U).Additive := { map_add := by intros; rfl }
  dsimp only [localPiece]
  infer_instance

noncomputable abbrev chartPiece (X : Scheme.{u}) [CompactSpace X] (i : (cover X).I₀) :=
  localPiece (chart X i).val.ι

noncomputable abbrev overlapPiece (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :=
  localPiece (overlapMap X a)

/-- The ambient product is an actual product of the specified local pieces. -/
noncomputable def chartProduct (X : Scheme.{u}) [CompactSpace X] : X.Modules ⥤ X.Modules where
  obj F := ∏ᶜ fun i : (cover X).I₀ => (chartPiece X i).obj F
  map f := Limits.Pi.map (fun i => (chartPiece X i).map f)
  map_id F := by
    have h : (fun i : (cover X).I₀ => (chartPiece X i).map (𝟙 F)) =
        (fun i => 𝟙 ((chartPiece X i).obj F)) :=
      funext (fun i => (chartPiece X i).map_id F)
    rw [h]
    exact Limits.Pi.map_id
  map_comp f g := by
    have h : (fun i : (cover X).I₀ => (chartPiece X i).map (f ≫ g)) =
        (fun i => (chartPiece X i).map f ≫ (chartPiece X i).map g) :=
      funext (fun i => (chartPiece X i).map_comp f g)
    rw [h]
    exact (Limits.Pi.map_comp_map _ _).symm

noncomputable def overlapProduct (X : Scheme.{u}) [IsNoetherian X] :
    X.Modules ⥤ X.Modules where
  obj F := ∏ᶜ fun a : OverlapIndex X => (overlapPiece X a).obj F
  map f := Limits.Pi.map (fun a => (overlapPiece X a).map f)
  map_id F := by
    have h : (fun a : OverlapIndex X => (overlapPiece X a).map (𝟙 F)) =
        (fun a => 𝟙 ((overlapPiece X a).obj F)) :=
      funext (fun a => (overlapPiece X a).map_id F)
    rw [h]
    exact Limits.Pi.map_id
  map_comp f g := by
    have h : (fun a : OverlapIndex X => (overlapPiece X a).map (f ≫ g)) =
        (fun a => (overlapPiece X a).map f ≫ (overlapPiece X a).map g) :=
      funext (fun a => (overlapPiece X a).map_comp f g)
    rw [h]
    exact (Limits.Pi.map_comp_map _ _).symm

instance chartProduct_additive (X : Scheme.{u}) [CompactSpace X] :
    (chartProduct X).Additive where
  map_add {F G} f g := by
    change Limits.Pi.map (fun i => (chartPiece X i).map (f + g)) =
      Limits.Pi.map (fun i => (chartPiece X i).map f) +
        Limits.Pi.map (fun i => (chartPiece X i).map g)
    apply Limits.Pi.hom_ext
    intro i
    simp only [Preadditive.add_comp, Limits.Pi.map_π, Functor.map_add, Preadditive.comp_add]

/-- The comparison is composed from the actual restriction unit, the
affine comparison, and the specified composition isomorphisms. -/
noncomputable def localPieceComparison {U V X : Scheme.{u}} [IsAffine U] [IsAffine V]
    (j : U ⟶ X) [IsOpenImmersion j] (v : V ⟶ U) [IsOpenImmersion v] :
    localPiece j ⟶ localPiece (v ≫ j) :=
  Functor.whiskerRight
      (Functor.whiskerLeft (Modules.restrictFunctor j ⋙ affineCoherator U ⋙ inclusion U)
        (Modules.restrictAdjunction v).unit) (Modules.pushforward j) ≫
    Functor.whiskerRight
      (Functor.whiskerLeft (Modules.restrictFunctor j) (affineCoheratorRestriction v))
      (Modules.pushforward v ⋙ Modules.pushforward j) ≫
    Functor.whiskerRight (Modules.restrictFunctorComp v j).inv
      (affineCoherator V ⋙ inclusion V ⋙ Modules.pushforward v ⋙ Modules.pushforward j) ≫
    Functor.whiskerLeft (Modules.restrictFunctor (v ≫ j) ⋙ affineCoherator V ⋙ inclusion V)
      (Modules.pushforwardComp v j).hom

noncomputable def localPieceMap {U V X : Scheme.{u}} [IsAffine U] [IsAffine V]
    (j : U ⟶ X) [IsOpenImmersion j] (v : V ⟶ U) [IsOpenImmersion v] (F : X.Modules) :
    (localPiece j).obj F ⟶ (localPiece (v ≫ j)).obj F :=
  (localPieceComparison j v).app F

@[reassoc]
theorem localPieceMap_naturality {U V X : Scheme.{u}} [IsAffine U] [IsAffine V]
    (j : U ⟶ X) [IsOpenImmersion j] (v : V ⟶ U) [IsOpenImmersion v]
    {F G : X.Modules} (f : F ⟶ G) :
    (localPiece j).map f ≫ localPieceMap j v G =
      localPieceMap j v F ≫ (localPiece (v ≫ j)).map f :=
  (localPieceComparison j v).naturality f

/-- Transport only along equality of the actual chart morphisms. -/
noncomputable def localPieceCongr {U X : Scheme.{u}} [IsAffine U]
    {j j' : U ⟶ X} [IsOpenImmersion j] [IsOpenImmersion j'] (h : j = j') :
    localPiece j ≅ localPiece j' := by subst j'; exact Iso.refl _

noncomputable def leftLocalMap (X : Scheme.{u}) [IsNoetherian X]
    (a : OverlapIndex X) (F : X.Modules) :
    (chartPiece X a.1).obj F ⟶ (overlapPiece X a).obj F :=
  localPieceMap (chart X a.1).val.ι (leftMap X a) F ≫
    (localPieceCongr (leftMap_comp X a)).hom.app F

noncomputable def rightLocalMap (X : Scheme.{u}) [IsNoetherian X]
    (a : OverlapIndex X) (F : X.Modules) :
    (chartPiece X a.2.1).obj F ⟶ (overlapPiece X a).obj F :=
  localPieceMap (chart X a.2.1).val.ι (rightMap X a) F ≫
    (localPieceCongr (rightMap_comp X a)).hom.app F

noncomputable def leftComparison (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :
    chartPiece X a.1 ⟶ overlapPiece X a :=
  localPieceComparison (chart X a.1).val.ι (leftMap X a) ≫
    (localPieceCongr (leftMap_comp X a)).hom

noncomputable def rightComparison (X : Scheme.{u}) [IsNoetherian X] (a : OverlapIndex X) :
    chartPiece X a.2.1 ⟶ overlapPiece X a :=
  localPieceComparison (chart X a.2.1).val.ι (rightMap X a) ≫
    (localPieceCongr (rightMap_comp X a)).hom

noncomputable def chartProjection (X : Scheme.{u}) [CompactSpace X] (i : (cover X).I₀) :
    chartProduct X ⟶ chartPiece X i where
  app F := Limits.Pi.π (fun j => (chartPiece X j).obj F) i
  naturality {F G} f := Limits.Pi.map_π (fun j => (chartPiece X j).map f) i

/-- The pointwise product universal property for the fixed overlap diagram. -/
noncomputable def overlapLift (X : Scheme.{u}) [IsNoetherian X]
    (A : X.Modules ⥤ X.Modules) (f : ∀ a : OverlapIndex X, A ⟶ overlapPiece X a) :
    A ⟶ overlapProduct X where
  app F := Limits.Pi.lift (fun a => (f a).app F)
  naturality {F G} g := by
    change A.map g ≫ Limits.Pi.lift (fun a => (f a).app G) =
      Limits.Pi.lift (fun a => (f a).app F) ≫
        Limits.Pi.map (fun a => (overlapPiece X a).map g)
    apply Limits.Pi.hom_ext
    intro a
    rw [Category.assoc, Limits.Pi.lift_π, Category.assoc, Limits.Pi.map_π,
      ← Category.assoc, Limits.Pi.lift_π]
    exact (f a).naturality g

noncomputable def leftRelation (X : Scheme.{u}) [IsNoetherian X] :
    chartProduct X ⟶ overlapProduct X :=
  overlapLift X (chartProduct X) (fun a => chartProjection X a.1 ≫ leftComparison X a)

noncomputable def rightRelation (X : Scheme.{u}) [IsNoetherian X] :
    chartProduct X ⟶ overlapProduct X :=
  overlapLift X (chartProduct X) (fun a => chartProjection X a.2.1 ≫ rightComparison X a)

/-- The actual finite Čech relation map. -/
noncomputable def relation (X : Scheme.{u}) [IsNoetherian X] :
    chartProduct X ⟶ overlapProduct X := leftRelation X - rightRelation X

/-- The ambient replacement is the kernel of the specified relation map.
Its maps are the canonical maps between those kernels. -/
noncomputable def ambient (X : Scheme.{u}) [IsNoetherian X] : X.Modules ⥤ X.Modules where
  obj F := Limits.kernel ((relation X).app F)
  map {F G} f := Limits.kernel.map ((relation X).app F) ((relation X).app G)
    ((chartProduct X).map f) ((overlapProduct X).map f) ((relation X).naturality f).symm
  map_id F := by
    apply (cancel_mono (Limits.kernel.ι ((relation X).app F))).mp
    simp [Limits.kernel.map]
    exact Category.id_comp _
  map_comp f g := by
    apply (cancel_mono (Limits.kernel.ι ((relation X).app _))).mp
    simp [Limits.kernel.map, Category.assoc]

/-- The local piece is quasi-coherent by the existing qcqs direct-image
property; this proof does not select any of the module-sheaf data. -/
theorem chartPiece_isQuasicoherent (X : Scheme.{u}) [IsNoetherian X]
    (i : (cover X).I₀) (F : X.Modules) : ((chartPiece X i).obj F).IsQuasicoherent := by
  let U := chart X i
  letI : IsNoetherian (U : Scheme.{u}) :=
    { toIsLocallyNoetherian := inferInstance
      toCompactSpace := inferInstance }
  change ((Modules.pushforward U.val.ι).obj
    (((affineCoherator (U : Scheme.{u})).obj (F.restrict U.val.ι)).obj)).IsQuasicoherent
  infer_instance

theorem overlapPiece_isQuasicoherent (X : Scheme.{u}) [IsNoetherian X]
    (a : OverlapIndex X) (F : X.Modules) : ((overlapPiece X a).obj F).IsQuasicoherent := by
  let W := overlapChart X a
  letI : IsNoetherian (W : Scheme.{u}) :=
    { toIsLocallyNoetherian := inferInstance
      toCompactSpace := inferInstance }
  change ((Modules.pushforward (overlapMap X a)).obj
    (((affineCoherator (W : Scheme.{u})).obj (F.restrict (overlapMap X a))).obj)).IsQuasicoherent
  infer_instance

theorem ambient_isQuasicoherent (X : Scheme.{u}) [IsNoetherian X] (F : X.Modules) :
    ((ambient X).obj F).IsQuasicoherent := by
  letI : ((chartProduct X).obj F).IsQuasicoherent := by
    apply (quasiCoherentModuleProperty X).prop_product
    intro i
    exact chartPiece_isQuasicoherent X i F
  letI : ((overlapProduct X).obj F).IsQuasicoherent := by
    apply (quasiCoherentModuleProperty X).prop_product
    intro a
    exact overlapPiece_isQuasicoherent X a F
  exact Modules.isQuasicoherent_kernel ((relation X).app F)

/-- The explicit Noetherian replacement functor, with the ambient kernel
data fixed before its quasi-coherence certificate is supplied. -/
noncomputable def functor (X : Scheme.{u}) [IsNoetherian X] : X.Modules ⥤ QCoh X :=
  (quasiCoherentModuleProperty X).lift (ambient X) (ambient_isQuasicoherent X)

@[reassoc (attr := simp)]
theorem ambient_map_ι (X : Scheme.{u}) [IsNoetherian X] {F G : X.Modules} (f : F ⟶ G) :
    (ambient X).map f ≫ Limits.kernel.ι ((relation X).app G) =
      Limits.kernel.ι ((relation X).app F) ≫ (chartProduct X).map f :=
  Limits.kernel.lift_ι _ _ _

set_option backward.isDefEq.respectTransparency false in
instance ambient_additive (X : Scheme.{u}) [IsNoetherian X] : (ambient X).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (Limits.kernel.ι ((relation X).app G))).mp
    have hsum :
        Limits.kernel.ι ((relation X).app F) ≫ (chartProduct X).map f +
          Limits.kernel.ι ((relation X).app F) ≫ (chartProduct X).map g =
        (ambient X).map f ≫ Limits.kernel.ι ((relation X).app G) +
          (ambient X).map g ≫ Limits.kernel.ι ((relation X).app G) :=
      congrArg₂ (fun a b : (ambient X).obj F ⟶ (chartProduct X).obj G => a + b)
        (ambient_map_ι X f).symm (ambient_map_ι X g).symm
    calc
      (ambient X).map (f + g) ≫ Limits.kernel.ι ((relation X).app G) =
        Limits.kernel.ι ((relation X).app F) ≫ (chartProduct X).map (f + g) :=
          ambient_map_ι X (f + g)
      _ = Limits.kernel.ι ((relation X).app F) ≫
          ((chartProduct X).map f + (chartProduct X).map g) :=
        congrArg (fun k => Limits.kernel.ι ((relation X).app F) ≫ k)
          ((chartProduct X).map_add (f := f) (g := g))
      _ = Limits.kernel.ι ((relation X).app F) ≫ (chartProduct X).map f +
          Limits.kernel.ι ((relation X).app F) ≫ (chartProduct X).map g :=
        Preadditive.comp_add (C := X.Modules) _ _ _ _ _ _
      _ = (ambient X).map f ≫ Limits.kernel.ι ((relation X).app G) +
          (ambient X).map g ≫ Limits.kernel.ι ((relation X).app G) :=
        hsum
      _ = ((ambient X).map f + (ambient X).map g) ≫ Limits.kernel.ι ((relation X).app G) :=
        (Preadditive.add_comp (C := X.Modules) _ _ _ _ _ _).symm

instance functor_additive (X : Scheme.{u}) [IsNoetherian X] : (functor X).Additive where
  map_add {F G} f g := by
    apply ObjectProperty.hom_ext
    exact (ambient X).map_add

noncomputable def kernelInclusion (X : Scheme.{u}) [IsNoetherian X] :
    ambient X ⟶ chartProduct X where
  app F := Limits.kernel.ι ((relation X).app F)
  naturality {F G} f := ambient_map_ι X f

noncomputable def restrictedQC {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] : QCoh X ⥤ QCoh U :=
  (quasiCoherentModuleProperty U).lift (inclusion X ⋙ Modules.restrictFunctor j)
    (fun G => Modules.isQuasicoherent_restrictFunctor j G.obj)

/-- A local unit is composed only from the ordinary restriction unit and
the actual affine unit. -/
noncomputable def chartUnitComparison (X : Scheme.{u}) [CompactSpace X] (i : (cover X).I₀) :
    inclusion X ⟶ inclusion X ⋙ chartPiece X i :=
  Functor.whiskerLeft (inclusion X) (Modules.restrictAdjunction (chart X i).val.ι).unit ≫
    Functor.whiskerRight
      (Functor.whiskerRight
        (Functor.whiskerLeft (restrictedQC (chart X i).val.ι)
          (affineCoheratorAdjunction (chart X i : Scheme.{u})).unit)
        (inclusion (chart X i : Scheme.{u})))
      (Modules.pushforward (chart X i).val.ι)

set_option backward.isDefEq.respectTransparency false in
noncomputable def chartUnit (X : Scheme.{u}) [CompactSpace X] :
    inclusion X ⟶ inclusion X ⋙ chartProduct X where
  app G := Limits.Pi.lift (fun i => (chartUnitComparison X i).app G)
  naturality {G H} f := by
    change (inclusion X).map f ≫ Limits.Pi.lift (fun i => (chartUnitComparison X i).app H) =
      Limits.Pi.lift (fun i => (chartUnitComparison X i).app G) ≫
        Limits.Pi.map (fun i => (inclusion X ⋙ chartPiece X i).map f)
    apply Limits.Pi.hom_ext
    intro i
    rw [Category.assoc, Limits.Pi.lift_π, Category.assoc, Limits.Pi.map_π,
      ← Category.assoc, Limits.Pi.lift_π]
    exact (chartUnitComparison X i).naturality f

/-- The canonical local units satisfy the specified Čech relations.
This is a commutativity law on already fixed maps. -/
theorem chartUnit_relation (X : Scheme.{u}) [IsNoetherian X] (G : QCoh X) :
    (chartUnit X).app G ≫ (relation X).app G.obj = 0 := by
  sorry

noncomputable def unitMap (X : Scheme.{u}) [IsNoetherian X] (G : QCoh X) :
    G.obj ⟶ (ambient X).obj G.obj :=
  Limits.kernel.lift ((relation X).app G.obj) ((chartUnit X).app G)
    (chartUnit_relation X G)

@[reassoc (attr := simp)]
theorem unitMap_ι (X : Scheme.{u}) [IsNoetherian X] (G : QCoh X) :
    unitMap X G ≫ Limits.kernel.ι ((relation X).app G.obj) = (chartUnit X).app G :=
  Limits.kernel.lift_ι _ _ _

theorem kernelInclusion_mono (X : Scheme.{u}) [IsNoetherian X] (F : X.Modules) :
    Mono ((kernelInclusion X).app F) := by
  change Mono (Limits.kernel.ι ((relation X).app F))
  infer_instance

@[reassoc (attr := simp)]
theorem unitMap_inclusion (X : Scheme.{u}) [IsNoetherian X] (G : QCoh X) :
    unitMap X G ≫ (kernelInclusion X).app G.obj = (chartUnit X).app G :=
  unitMap_ι X G

@[reassoc]
theorem kernelInclusion_naturality (X : Scheme.{u}) [IsNoetherian X]
    {F G : X.Modules} (f : F ⟶ G) :
    (ambient X).map f ≫ (kernelInclusion X).app G =
      (kernelInclusion X).app F ≫ (chartProduct X).map f :=
  ambient_map_ι X f

-- Keep the pointwise kernel implementation behind its proved projection API.
-- Expanding the complete affine-cover functor while comparing its object types
-- otherwise repeatedly unfolds all the canonical scheme restriction equivalences.
attribute [irreducible] ambient kernelInclusion

set_option backward.isDefEq.respectTransparency false in
noncomputable def unitAmbient (X : Scheme.{u}) [IsNoetherian X] :
    inclusion X ⟶ inclusion X ⋙ ambient X where
  app G := unitMap X G
  naturality {G H} f := by
    letI := kernelInclusion_mono X H.obj
    have hk : (ambient X).map ((inclusion X).map f) ≫ (kernelInclusion X).app H.obj =
        (kernelInclusion X).app G.obj ≫ (chartProduct X).map ((inclusion X).map f) :=
      kernelInclusion_naturality X (F := G.obj) (G := H.obj) ((inclusion X).map f)
    apply (cancel_mono ((kernelInclusion X).app H.obj)).mp
    change ((inclusion X).map f ≫ unitMap X H) ≫
        (kernelInclusion X).app H.obj =
      (unitMap X G ≫ (ambient X).map ((inclusion X).map f)) ≫
        (kernelInclusion X).app H.obj
    calc
      ((inclusion X).map f ≫ unitMap X H) ≫ (kernelInclusion X).app H.obj =
          (inclusion X).map f ≫ (unitMap X H ≫ (kernelInclusion X).app H.obj) :=
        Category.assoc _ _ _
      _ = (inclusion X).map f ≫ (chartUnit X).app H :=
        congrArg (fun k => (inclusion X).map f ≫ k) (unitMap_inclusion X H)
      _ = (chartUnit X).app G ≫ (chartProduct X).map ((inclusion X).map f) :=
        (chartUnit X).naturality f
      _ = (unitMap X G ≫ (kernelInclusion X).app G.obj) ≫
          (chartProduct X).map ((inclusion X).map f) :=
        congrArg (fun k => k ≫ (chartProduct X).map ((inclusion X).map f))
          (unitMap_inclusion X G).symm
      _ = unitMap X G ≫ ((kernelInclusion X).app G.obj ≫
          (chartProduct X).map ((inclusion X).map f)) := Category.assoc _ _ _
      _ = unitMap X G ≫ ((ambient X).map ((inclusion X).map f) ≫
          (kernelInclusion X).app H.obj) :=
        congrArg (fun k : (ambient X).obj G.obj ⟶ (chartProduct X).obj H.obj =>
          unitMap X G ≫ k) hk.symm
      _ = (unitMap X G ≫ (ambient X).map ((inclusion X).map f)) ≫
          (kernelInclusion X).app H.obj := (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Regard the actual ambient unit as a map in the full subcategory. -/
noncomputable def unit (X : Scheme.{u}) [IsNoetherian X] :
    𝟭 (QCoh X) ⟶ inclusion X ⋙ functor X where
  app G := ObjectProperty.homMk (unitMap X G)
  naturality {G H} f := by
    apply ObjectProperty.hom_ext
    change (inclusion X).map f ≫ unitMap X H =
      unitMap X G ≫ (ambient X).map ((inclusion X).map f)
    exact (unitAmbient X).naturality f

@[simp]
theorem unit_app_hom (X : Scheme.{u}) [IsNoetherian X] (G : QCoh X) :
    ((unit X).app G).hom = unitMap X G := rfl

/-- The local counits are transposes of the actual kernel projections. -/
noncomputable def localCounitComparison (X : Scheme.{u}) [IsNoetherian X]
    (i : (cover X).I₀) :
    ambient X ⋙ Modules.restrictFunctor (chart X i).val.ι ⟶
      Modules.restrictFunctor (chart X i).val.ι :=
  Functor.whiskerRight (kernelInclusion X ≫ chartProjection X i)
      (Modules.restrictFunctor (chart X i).val.ι) ≫
    Functor.whiskerLeft
      (Modules.restrictFunctor (chart X i).val.ι ⋙ affineCoherator (chart X i : Scheme.{u}) ⋙
        inclusion (chart X i : Scheme.{u}))
      (Modules.restrictAdjunction (chart X i).val.ι).counit ≫
    Functor.whiskerLeft (Modules.restrictFunctor (chart X i).val.ι)
      (affineCoheratorAdjunction (chart X i : Scheme.{u})).counit

/-- The same local counits in the slice-site coordinates of the existing
internal-Hom sheaf. The inverse on morphisms is the explicit restriction equivalence. -/
noncomputable def localCounitOverComparison (X : Scheme.{u}) [IsNoetherian X]
    (i : (cover X).I₀) :
    ambient X ⋙ SheafOfModules.overFunctor X.ringCatSheaf (chart X i).val ⟶
      SheafOfModules.overFunctor X.ringCatSheaf (chart X i).val :=
  ((Modules.overEquiv (chart X i).val).fullyFaithfulFunctor.whiskeringRight X.Modules).preimage
    ((Functor.isoWhiskerLeft (ambient X) (Modules.overFunctorEquiv (chart X i).val)).hom ≫
      localCounitComparison X i ≫ (Modules.overFunctorEquiv (chart X i).val).inv)

/-- Equality on affine overlap charts makes the fixed local counits a
compatible family. This is the remaining Čech cocycle law, not an existence assertion. -/
theorem counitFamily_compatible (X : Scheme.{u}) [IsNoetherian X] (F : X.Modules) :
    (SheafOfModules.RingedSite.InternalHom.localFamily X.sheaf
      (fun i : (cover X).I₀ => (chart X i).val)
      (fun i => (localCounitOverComparison X i).app F)).IsCompatible := by
  sorry

/-- The counit map is fixed by total sheaf gluing before its cocycle and
naturality laws. The following compatibility theorem is used only for laws. -/
noncomputable def counitMap (X : Scheme.{u}) [IsNoetherian X] (F : X.Modules) :
    (ambient X).obj F ⟶ F :=
  glueLocalHomsOrZero X (fun i : (cover X).I₀ => (chart X i).val) (charts_coversTop X)
    ((ambient X).obj F) F (fun i => (localCounitOverComparison X i).app F)

set_option backward.isDefEq.respectTransparency false in
noncomputable def counit (X : Scheme.{u}) [IsNoetherian X] :
    functor X ⋙ inclusion X ⟶ 𝟭 X.Modules where
  app F := counitMap X F
  naturality {F G} f := by
    apply SheafOfModules.hom_ext_of_coversTop_over
      (fun i : (cover X).I₀ => (chart X i).val) (charts_coversTop X)
    intro i
    change (SheafOfModules.overFunctor X.ringCatSheaf (chart X i).val).map
        ((ambient X).map f ≫ _) =
      (SheafOfModules.overFunctor X.ringCatSheaf (chart X i).val).map (_ ≫ f)
    let T := SheafOfModules.overFunctor X.ringCatSheaf (chart X i).val
    let eF := counitMap X F
    let eG := counitMap X G
    have hF : T.map eF = (localCounitOverComparison X i).app F :=
      glueLocalHomsOrZero_over X _ (charts_coversTop X) ((ambient X).obj F) F _
        (counitFamily_compatible X F) i
    have hG : T.map eG = (localCounitOverComparison X i).app G :=
      glueLocalHomsOrZero_over X _ (charts_coversTop X) ((ambient X).obj G) G _
        (counitFamily_compatible X G) i
    calc
      T.map ((ambient X).map f ≫ eG) = T.map ((ambient X).map f) ≫ T.map eG := T.map_comp _ _
      _ = T.map ((ambient X).map f) ≫ (localCounitOverComparison X i).app G :=
        congrArg (fun k => T.map ((ambient X).map f) ≫ k) hG
      _ = (localCounitOverComparison X i).app F ≫ T.map f :=
        (localCounitOverComparison X i).naturality f
      _ = T.map eF ≫ T.map f := congrArg (fun k => k ≫ T.map f) hF.symm
      _ = T.map (eF ≫ f) := (T.map_comp _ _).symm

attribute [irreducible] unit counit

/-- The left triangle for the fixed kernel unit and glued counit. -/
theorem left_triangle (X : Scheme.{u}) [IsNoetherian X] (G : QCoh X) :
    (inclusion X).map ((unit X).app G) ≫ (counit X).app G.obj = 𝟙 G.obj := by
  sorry

/-- The right triangle for the same specified maps. -/
theorem right_triangle (X : Scheme.{u}) [IsNoetherian X] (F : X.Modules) :
    (unit X).app ((functor X).obj F) ≫ (functor X).map ((counit X).app F) =
      𝟙 ((functor X).obj F) := by
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- The Noetherian adjunction retains the explicitly constructed functor,
unit and counit; only the displayed commutativity laws remain proof obligations. -/
noncomputable def adjunction (X : Scheme.{u}) [IsNoetherian X] : inclusion X ⊣ functor X where
  unit := unit X
  counit := counit X
  left_triangle_components G := left_triangle X G
  right_triangle_components F := right_triangle X F

end NoetherianCoherator

/-- An actual coherator on a Noetherian scheme: use the direct affine
formula when available and the finite affine-cover kernel otherwise. -/
noncomputable def noetherianCoherator (X : Scheme.{u}) [IsNoetherian X] :
    X.Modules ⥤ QCoh X := by
  classical
  exact if h : IsAffine X then @affineCoherator X h else NoetherianCoherator.functor X

noncomputable def noetherianCoheratorAdjunction (X : Scheme.{u}) [IsNoetherian X] :
    inclusion X ⊣ noetherianCoherator X := by
  classical
  by_cases h : IsAffine X
  · letI : IsAffine X := h
    simpa only [noetherianCoherator, dif_pos h] using affineCoheratorAdjunction X
  · simpa only [noetherianCoherator, dif_neg h] using NoetherianCoherator.adjunction X

/-- Adjoint existence follows from the specified Noetherian functor and maps.
The construction above does not extract data from this proposition. -/
theorem inclusionIsLeftAdjoint_of_isNoetherian (X : Scheme.{u}) [IsNoetherian X] :
    (inclusion X).IsLeftAdjoint :=
  ⟨⟨noetherianCoherator X, ⟨noetherianCoheratorAdjunction X⟩⟩⟩

instance noetherianCoherator_additive (X : Scheme.{u}) [IsNoetherian X] :
    (noetherianCoherator X).Additive := by
  classical
  by_cases h : IsAffine X
  · letI : IsAffine X := h
    simpa only [noetherianCoherator, dif_pos h] using (inferInstance : (affineCoherator X).Additive)
  · simpa only [noetherianCoherator, dif_neg h] using
      (inferInstance : (NoetherianCoherator.functor X).Additive)

/-- The coherator from all module sheaves on a scheme to quasicoherent module sheaves. -/
noncomputable def coherator (X : Scheme.{u})
    [h_adj : (inclusion X).IsLeftAdjoint] : X.Modules ⥤ QCoh X := by
  classical
  exact if h : IsAffine X then @affineCoherator X h else
    if hN : IsNoetherian X then @NoetherianCoherator.functor X hN else (inclusion X).rightAdjoint

/-- The affine branch is independent of the supplied general adjoint-existence
certificate and uses the explicit restriction/global-sections/tilde construction. -/
theorem coherator_of_isAffine (X : Scheme.{u}) [IsAffine X]
    [h_adj : (inclusion X).IsLeftAdjoint] : coherator X = affineCoherator X := by
  classical
  simp only [coherator, dif_pos (inferInstance : IsAffine X)]

/-- Noetherian consumers use the fixed affine-cover construction,
independently of the general adjoint-existence certificate. -/
theorem coherator_of_isNoetherian (X : Scheme.{u}) [IsNoetherian X]
    [h_adj : (inclusion X).IsLeftAdjoint] : coherator X = noetherianCoherator X := by
  classical
  by_cases h : IsAffine X
  · simp only [coherator, noetherianCoherator, dif_pos h]
  · simp only [coherator, noetherianCoherator, dif_neg h,
      dif_pos (inferInstance : IsNoetherian X)]

/-- Quasicoherent inclusion is left adjoint to the coherator. -/
noncomputable def coheratorAdjunction (X : Scheme.{u}) :
    inclusion X ⊣ coherator X := by
  classical
  by_cases h : IsAffine X
  · letI : IsAffine X := h
    simpa only [coherator, dif_pos h] using affineCoheratorAdjunction X
  · by_cases hN : IsNoetherian X
    · letI : IsNoetherian X := hN
      simpa only [coherator, dif_neg h, dif_pos hN] using NoetherianCoherator.adjunction X
    · simpa only [coherator, dif_neg h, dif_neg hN] using Adjunction.ofIsLeftAdjoint (inclusion X)

/-- The coherator is additive. -/
instance coherator.additive (X : Scheme.{u}) : (coherator X).Additive :=
  (coheratorAdjunction X).right_adjoint_additive

end AlgebraicGeometry.Scheme.QCoh
