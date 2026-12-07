module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ExtensionByZero
public import ReasLib.CategoryTheory.Pro.Presentation

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem

variable {X Y : Scheme.{v}} (f : X ⟶ Y)
variable [IsNoetherian X] [IsNoetherian Y] [IsProper f]

/-- The positive bounded coherent tower obtained by applying proper derived pushforward to each
stage of a Deligne system. -/
noncomputable def properPushforwardTower
    {U : Scheme.{v}} {j : U ⟶ X} [IsNoetherian U] [IsOpenImmersion j]
    (S : DeligneSystem j) :
    PNatInverseSystem Dᵇ[SheafOfModules.isCoherent Y.ringCatSheaf] :=
  S.boundedTower ⋙ AlgebraicGeometry.Scheme.ModuleDerived.properPushforward f

/-- The derived base-change mate for the preimage of an open, constructed from the actual
unbounded adjunctions and the canonical pullback-composition comparisons. -/
noncomputable def properPushforwardOpenBaseChange (V : Y.Opens) :
    RingedSpace.Hom.DerivedBaseChange.source f.toShHom V.ι.toShHom ⟶
      RingedSpace.Hom.DerivedBaseChange.target (f ⁻¹ᵁ V).ι.toShHom (f ∣_ V).toShHom :=
  let sq : CommSq (f ⁻¹ᵁ V).ι.toShHom (f ∣_ V).toShHom f.toShHom V.ι.toShHom :=
    (isPullback_morphismRestrict f V).flip.toCommSq.map
      (Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace)
  RingedSpace.Hom.DerivedBaseChange.map
    (RingedSpace.moduleDerivedAdjunction f.toShHom)
    (RingedSpace.moduleDerivedAdjunction (f ∣_ V).toShHom)
    (RingedSpace.Hom.DerivedBaseChange.pullbackIsoOfCompIso sq
      (RingedSpace.modulePullbackDerived.canonicalCompIso (f ∣_ V).toShHom V.ι.toShHom)
      (RingedSpace.modulePullbackDerived.canonicalCompIso (f ⁻¹ᵁ V).ι.toShHom f.toShHom))

/-- Restrict a properly pushed Deligne stage to `V`, apply the canonical base-change mate,
and identify the restricted Deligne stage with `K`. This map is fixed independently of any
pro-isomorphism. No inverse of a base-change map is chosen. -/
noncomputable def properPushforwardStageRestriction
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf])
    (n : OrderDual ℕ+) :
    (ambient (SheafOfModules.isCoherent V.toScheme.ringCatSheaf)).obj
        ((restriction V.ι).obj
          ((properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)).obj n)) ⟶
      (ambient (SheafOfModules.isCoherent V.toScheme.ringCatSheaf)).obj
        ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K) :=
  let S := extension (f ⁻¹ᵁ V).ι K
  let E := (boundedTower (f ⁻¹ᵁ V).ι S).obj n
  (RingedSpace.modulePullbackDerived V.ι.toShHom).map
      ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward.ambientIso f).hom.app E) ≫
    (properPushforwardOpenBaseChange f V).app
        ((ambient (SheafOfModules.isCoherent X.ringCatSheaf)).obj E) ≫
    (RingedSpace.moduleDerivedPushforward (f ∣_ V).toShHom).map
      ((RingedSpace.modulePullbackDerived (f ⁻¹ᵁ V).ι.toShHom).map
          ((boundedTowerAmbientIso (f ⁻¹ᵁ V).ι S).hom.app n) ≫
        S.restrictionIso.hom.app n ≫
        (ambient (SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf)).map
          (eqToHom (extension_value (f ⁻¹ᵁ V).ι K))) ≫
    (AlgebraicGeometry.Scheme.ModuleDerived.properPushforward.ambientIso
      (f ∣_ V)).inv.app K

/-- A comparison isomorphism is restriction-compatible when each of its stage components,
restricted to `V` and followed by the canonical base-change identification of the pushed stage,
is the identity of the constant value `Rg_* K`. This is the normalization used in the first
proof of Stacks, Lemma 48.31.1 (Tag 0G4W), via Lemma 48.30.3 (Tag 0G4L). -/
def RestrictsToConstantProperPushforward
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf])
    (e :
      (extensionByZero V.ι).obj
          ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K) ≅
        (CategoryTheory.Pro.lim
            (C := Dᵇ[SheafOfModules.isCoherent Y.ringCatSheaf]) (OrderDual ℕ+)).obj
          (properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K))) : Prop :=
  ∀ n : OrderDual ℕ+,
    (ambient (SheafOfModules.isCoherent V.toScheme.ringCatSheaf)).map
      ((extensionValueIso V.ι (extension V.ι) (extension_value V.ι)
          ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K)).inv ≫
        (boundedHomColimitToRestriction V.ι
          (extension V.ι
            ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K))).app
          ((properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)).obj n)
          ((Pro.homColimit.homEquiv
            (boundedTower V.ι (extension V.ι
              ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K)))
            (properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)) e.hom).app
              ((properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)).obj n)
              ((colimit.ι ((properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)).op ⋙
                coyoneda) (Opposite.op n)).app
                  ((properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)).obj n) (𝟙 _)))) ≫
      properPushforwardStageRestriction f K n = 𝟙 _

/-- The bounded-coherent form of the fixed ambient base-change restriction map. -/
noncomputable def properPushforwardStageMap
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf])
    (n : OrderDual ℕ+) :=
  (ambient (SheafOfModules.isCoherent V.toScheme.ringCatSheaf)).preimage
    (properPushforwardStageRestriction f K n)

/-- Proper open base change identifies the restriction of every pushed stage with the
constant value, compatibly with the tower transition maps. -/
theorem properPushforwardStageMap_certificate
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf]) :
    (∀ n, IsIso (properPushforwardStageMap f K n)) ∧
    (∀ (n m : OrderDual ℕ+) (t : n ⟶ m),
      (restriction V.ι).map
          ((properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)).map t) ≫
        properPushforwardStageMap f K m = properPushforwardStageMap f K n) := sorry

/-- Invert the specified Hom comparison in `Type`, rather than select a pro-morphism
from an existence assertion. Its inverse is unique. -/
noncomputable def properPushforwardStageLift
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf])
    (n : OrderDual ℕ+) :
    (extensionByZero V.ι).obj
        ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K) ⟶
      Pro.yoneda.obj ((properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)).obj n) := by
  let C := (AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K
  let F := properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)
  let h := TypeCat.ofHom (extensionByZeroHomMap V.ι C (F.obj n))
  letI : IsIso h := (isIso_iff_bijective h).2
    (extensionByZeroHomMap_bijective V.ι C (F.obj n))
  letI := (properPushforwardStageMap_certificate f K).1 n
  exact (inv h) (inv (properPushforwardStageMap f K n))

/-- Applying constant restriction to a stage lift returns the prescribed inverse. -/
theorem properPushforwardStageLift_spec
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf])
    (n : OrderDual ℕ+) :
    letI := (properPushforwardStageMap_certificate f K).1 n
    extensionByZeroHomMap V.ι
      ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K)
      ((properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)).obj n)
      (properPushforwardStageLift f K n) = inv (properPushforwardStageMap f K n) := by
  let C := (AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K
  let F := properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)
  let h := TypeCat.ofHom (extensionByZeroHomMap V.ι C (F.obj n))
  letI : IsIso h := (isIso_iff_bijective h).2
    (extensionByZeroHomMap_bijective V.ι C (F.obj n))
  letI := (properPushforwardStageMap_certificate f K).1 n
  exact (asIso h).inv_hom_id_apply _

set_option backward.isDefEq.respectTransparency false in
/-- The fixed stage lifts give compatible Hom-colimit classes. -/
theorem properPushforwardStageLift_compatible
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf])
    (n m : OrderDual ℕ+) (t : n ⟶ m) :
    let C := (AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K
    let A := boundedTower V.ι (extension V.ι C)
    let F := properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)
    (Pro.homColimit A).map (F.map t)
        (proHomColimitEquiv A (F.obj n) (properPushforwardStageLift f K n)) =
      proHomColimitEquiv A (F.obj m) (properPushforwardStageLift f K m) := by
  let C := (AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K
  let A := boundedTower V.ι (extension V.ι C)
  let F := properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)
  let p := boundedHomColimitToRestriction V.ι (extension V.ι C)
  letI := (properPushforwardStageMap_certificate f K).1 n
  letI := (properPushforwardStageMap_certificate f K).1 m
  apply (proHomColimitEquiv A (F.obj m)).symm.injective
  apply (extensionByZeroHomMap_bijective V.ι C (F.obj m)).1
  let q := proHomColimitEquiv A (F.obj m)
  change (extensionValueIso V.ι (extension V.ι) (extension_value V.ι) C).inv ≫
      p.app (F.obj m) (q (q.symm
        ((Pro.homColimit A).map (F.map t)
          (proHomColimitEquiv A (F.obj n) (properPushforwardStageLift f K n))))) =
    (extensionValueIso V.ι (extension V.ι) (extension_value V.ι) C).inv ≫
      p.app (F.obj m) (q (q.symm
        (proHomColimitEquiv A (F.obj m) (properPushforwardStageLift f K m))))
  simp only [Equiv.apply_symm_apply]
  have hp := p.naturality (F.map t)
  have hp' := ConcreteCategory.congr_hom hp
    (proHomColimitEquiv A (F.obj n) (properPushforwardStageLift f K n))
  change p.app (F.obj m) ((Pro.homColimit A).map (F.map t) _) =
    p.app (F.obj n) _ ≫ (restriction V.ι).map (F.map t) at hp'
  rw [hp', ← Category.assoc]
  change extensionByZeroHomMap V.ι C (F.obj n) (properPushforwardStageLift f K n) ≫
    (restriction V.ι).map (F.map t) =
    extensionByZeroHomMap V.ι C (F.obj m) (properPushforwardStageLift f K m)
  rw [properPushforwardStageLift_spec, properPushforwardStageLift_spec]
  apply (cancel_mono (properPushforwardStageMap f K m)).1
  rw [Category.assoc, (properPushforwardStageMap_certificate f K).2 n m t]
  simp

/-- The canonical comparison, assembled from the inverse constant-restriction maps at every
stage. Compatibility is a proof field of the explicit family, never a choice of a family. -/
noncomputable def properPushforwardComparison
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf]) :
    (extensionByZero V.ι).obj
        ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K) ⟶
      (Pro.lim (C := Dᵇ[SheafOfModules.isCoherent Y.ringCatSheaf]) (OrderDual ℕ+)).obj
        (properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)) :=
  let C := (AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K
  let A := boundedTower V.ι (extension V.ι C)
  let F := properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)
  (Pro.homColimit.homEquiv A F).symm
    ((Pro.homColimit.natTransEquivLimit A F).symm
      (Types.Limit.mk (F ⋙ Pro.homColimit A)
        (fun n => proHomColimitEquiv A (F.obj n) (properPushforwardStageLift f K n))
        (properPushforwardStageLift_compatible f K)))

/-- The specified comparison is invertible; its unique inverse has the normalized restriction.
The last clause expresses uniqueness among all normalized isomorphisms. -/
theorem properPushforwardComparison_certificate
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf]) :
    IsIso (properPushforwardComparison f K) ∧
    (∀ (h : IsIso (properPushforwardComparison f K)),
      RestrictsToConstantProperPushforward f K (@asIso _ _ _ _
        (properPushforwardComparison f K) h)) ∧
    (∀ e, RestrictsToConstantProperPushforward f K e →
      e.hom = properPushforwardComparison f K) := sorry

/-- The comparison Iso uses only the unique inverse of the specified canonical morphism. -/
noncomputable def iso_extensionByZero_properPushforwardLim
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf]) :
    (extensionByZero V.ι).obj
        ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K) ≅
      (CategoryTheory.Pro.lim
          (C := Dᵇ[SheafOfModules.isCoherent Y.ringCatSheaf]) (OrderDual ℕ+)).obj
        (properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)) :=
  by
  letI := (properPushforwardComparison_certificate f K).1
  exact asIso (properPushforwardComparison f K)


/-- The constructed comparison has the prescribed constant restriction. -/
theorem iso_extensionByZero_properPushforwardLim_spec
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf]) :
    RestrictsToConstantProperPushforward f K
      (iso_extensionByZero_properPushforwardLim f K) :=
  (properPushforwardComparison_certificate f K).2.1 _

/-- The normalization on the constant restriction determines the comparison uniquely. -/
theorem iso_extensionByZero_properPushforwardLim_unique
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf])
    (e : (extensionByZero V.ι).obj
        ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K) ≅
      (CategoryTheory.Pro.lim
        (C := Dᵇ[SheafOfModules.isCoherent Y.ringCatSheaf]) (OrderDual ℕ+)).obj
          (properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)))
    (he : RestrictsToConstantProperPushforward f K e) :
    e = iso_extensionByZero_properPushforwardLim f K := by
  apply Iso.ext
  exact (properPushforwardComparison_certificate f K).2.2 e he

theorem existsUnique_iso_extensionByZero_properPushforwardLim
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    (K : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf]) :
    ∃! e :
      (extensionByZero V.ι).obj
          ((AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V)).obj K) ≅
        (CategoryTheory.Pro.lim
            (C := Dᵇ[SheafOfModules.isCoherent Y.ringCatSheaf]) (OrderDual ℕ+)).obj
          (properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K)),
      RestrictsToConstantProperPushforward f K e  := by
  exact ⟨iso_extensionByZero_properPushforwardLim f K,
    iso_extensionByZero_properPushforwardLim_spec f K,
    fun e he => iso_extensionByZero_properPushforwardLim_unique f K e he⟩

/-- The functor sending a bounded coherent complex on the preimage of an open of `Y` to the
pro-object presented by the stagewise proper pushforward of its chosen Deligne extension. -/
noncomputable def properPushforwardLim
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)] :
    Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf] ⥤
      CategoryTheory.Pro Dᵇ[SheafOfModules.isCoherent Y.ringCatSheaf] where
  obj K :=
    (CategoryTheory.Pro.lim
        (C := Dᵇ[SheafOfModules.isCoherent Y.ringCatSheaf]) (OrderDual ℕ+)).obj
      (properPushforwardTower f (extension (f ⁻¹ᵁ V).ι K))
  map {K L} g :=
    Pro.mapPresentedHom (AlgebraicGeometry.Scheme.ModuleDerived.properPushforward f)
      (boundedTower (f ⁻¹ᵁ V).ι (extension (f ⁻¹ᵁ V).ι K))
      (boundedTower (f ⁻¹ᵁ V).ι (extension (f ⁻¹ᵁ V).ι L))
      ((extensionByZero (f ⁻¹ᵁ V).ι).map g)
  map_id K := by
    rw [(extensionByZero (f ⁻¹ᵁ V).ι).map_id]
    exact Pro.mapPresentedHom_id
      (AlgebraicGeometry.Scheme.ModuleDerived.properPushforward f)
      (boundedTower (f ⁻¹ᵁ V).ι (extension (f ⁻¹ᵁ V).ι K))
  map_comp {K L M} g h := by
    rw [(extensionByZero (f ⁻¹ᵁ V).ι).map_comp]
    exact Pro.mapPresentedHom_comp
      (AlgebraicGeometry.Scheme.ModuleDerived.properPushforward f)
      (boundedTower (f ⁻¹ᵁ V).ι (extension (f ⁻¹ᵁ V).ι K))
      (boundedTower (f ⁻¹ᵁ V).ι (extension (f ⁻¹ᵁ V).ι L))
      (boundedTower (f ⁻¹ᵁ V).ι (extension (f ⁻¹ᵁ V).ι M))
      ((extensionByZero (f ⁻¹ᵁ V).ι).map g)
      ((extensionByZero (f ⁻¹ᵁ V).ι).map h)

/-- Functoriality of the normalized comparison: on each constant restriction both
composites induce the proper pushforward of the input morphism. -/
theorem properPushforwardComparison_naturality
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)]
    {K L : Dᵇ[SheafOfModules.isCoherent (f ⁻¹ᵁ V).toScheme.ringCatSheaf]}
    (g : K ⟶ L) :
    (AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V) ⋙
      extensionByZero V.ι).map g ≫ (iso_extensionByZero_properPushforwardLim f L).hom =
    (iso_extensionByZero_properPushforwardLim f K).hom ≫
      (properPushforwardLim f).map g := sorry

/-- Canonical natural isomorphism identifying proper pushforward after extension by zero along
the open immersion of `V` with extension by zero after proper pushforward, realized on the
Deligne presentation by the pro-limit of the stagewise proper-pushed-forward tower. -/
noncomputable def extensionByZero_pushforwardIso
    {V : Y.Opens} [IsNoetherian V] [IsNoetherian (f ⁻¹ᵁ V)] :
    AlgebraicGeometry.Scheme.ModuleDerived.properPushforward (f ∣_ V) ⋙
        extensionByZero V.ι ≅
      properPushforwardLim f (V := V) :=
  NatIso.ofComponents (iso_extensionByZero_properPushforwardLim f)
    (fun g => properPushforwardComparison_naturality f g)

end AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem
