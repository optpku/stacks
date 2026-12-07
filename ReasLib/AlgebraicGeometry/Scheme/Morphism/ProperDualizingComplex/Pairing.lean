module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Duality
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CoherentBounded
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Ext
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Proper
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.Bounded Scheme.Hom
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

/-- The degree-zero trace associated to the identity of the proper dualizing complex. -/
noncomputable def trace
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] :
    cohomologyOverField f (properDualizingComplex f) 0 ⟶ fieldObject k :=
  extComparison f 0 (properDualizingComplex f)
    (ShiftedHom.mk₀ 0 rfl (𝟙 (properDualizingComplex f)))

/-- The trace is the proper-duality comparison applied to the degree-zero identity class. -/
theorem trace_eq_extComparison_identity
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] :
    trace f = extComparison f 0 (properDualizingComplex f)
      (ShiftedHom.mk₀ 0 rfl (𝟙 (properDualizingComplex f))) := rfl

/-- After an explicit identification of the affine-derived field object with `k`, the identity
of the proper dualizing complex defines the trace `H⁰(X, ω) ⟶ k`. -/
noncomputable def traceWith
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] :
    cohomologyOverField f (properDualizingComplex f) 0 ⟶ ModuleCat.of k k :=
  trace f ≫ e.hom

/-- The `k`-valued trace is the canonical trace followed by the chosen field-object
identification. -/
theorem traceWith_eq
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] :
    traceWith e f = trace f ≫ e.hom := rfl

/-- Lift an ambient derived `Ext` class uniquely to the full subcategory of derived
quasicoherent objects. -/
noncomputable def ambientExtLift
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) (K : DerivedQCoh X)
    (α : DerivedExt.value f K.obj (properDualizingComplex f).obj i) :
    Ext⁽i⁾(K, properDualizingComplex f) :=
  (DerivedQCoh.inclusion X).preimage
    (α ≫ ((DerivedQCoh.inclusion X).commShiftIso i).inv.app
      (properDualizingComplex f))

/-- Mapping `ambientExtLift` back to the ambient derived category recovers its input. -/
theorem ambientExtLift_map
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) (K : DerivedQCoh X)
    (α : DerivedExt.value f K.obj (properDualizingComplex f).obj i) :
    ShiftedHom.map (ambientExtLift f i K α) (DerivedQCoh.inclusion X) = α := by
  unfold ambientExtLift ShiftedHom.map
  simp only [Functor.map_preimage]
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun g ↦ α ≫ g)
      (((DerivedQCoh.inclusion X).commShiftIso i).inv_hom_id_app
        (properDualizingComplex f))).trans (Category.comp_id α))

/-- An ambient derived `Ext` class has at most one lift to derived quasicoherent objects. -/
theorem ambientExtLift_unique
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) (K : DerivedQCoh X)
    (α : DerivedExt.value f K.obj (properDualizingComplex f).obj i)
    (g : Ext⁽i⁾(K, properDualizingComplex f))
    (hg : ShiftedHom.map g (DerivedQCoh.inclusion X) = α) :
    ambientExtLift f i K α = g := by
  apply (DerivedQCoh.inclusion X).map_injective
  have h := (ambientExtLift_map f i K α).trans hg.symm
  exact (cancel_mono
    (((DerivedQCoh.inclusion X).commShiftIso i).hom.app
      (properDualizingComplex f))).1 h

/-- Proper cohomology of `K[-i]` in degree zero, identified with proper cohomology of `K`
in degree `-i`. -/
noncomputable def cohomologyNegShiftIso
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) (K : DerivedQCoh X) :
    cohomologyOverField f (K⟦-i⟧) 0 ≅ cohomologyOverField f K (-i) :=
  cohomologyShiftIso f 0 (-i) K ≪≫
    eqToIso (congrArg (cohomologyOverField f K)
      ((congrArg Neg.neg (Int.zero_sub (-i))).trans (Int.neg_neg (-i))))

set_option backward.isDefEq.respectTransparency false in
/-- Additivity of the degree-`i` trace pairing on ambient derived `Ext` classes. -/
theorem pairingWith_map_add
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) (K : DerivedQCoh X)
    (α β : DerivedExt.value f K.obj (properDualizingComplex f).obj i) :
    ((extComparison f i K (ambientExtLift f i K (α + β))) ≫ e.hom).hom =
      ((extComparison f i K (ambientExtLift f i K α)) ≫ e.hom).hom +
        ((extComparison f i K (ambientExtLift f i K β)) ≫ e.hom).hom := by
  letI : (shiftEquiv (DerivedQCoh X) i).symm.functor.Additive := by
    change (shiftFunctor (DerivedQCoh X) (-i)).Additive
    infer_instance
  letI := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (pushforwardCohomologyIn f)
  letI : (pushforwardCohomologyIn f).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  letI := affineGlobalSectionsIsEquivalence (CommRingCat.of k)
  letI : Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair)
      (affineGlobalSections (CommRingCat.of k)) :=
    (Adjunction.isEquivalencePreservesLimits.{0, 0}
      (affineGlobalSections (CommRingCat.of k))).preservesLimitsOfShape
  letI : (affineGlobalSections (CommRingCat.of k)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_full _
  letI : (affineGlobalSections (CommRingCat.of k)).Additive :=
    Functor.additive_of_preserves_binary_products _
  letI : ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0).shift (0 : ℤ)).Additive :=
    Functor.additive_of_iso
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0).isoShift (0 : ℤ))
  have h : ambientExtLift f i K (α + β) =
      ambientExtLift f i K α + ambientExtLift f i K β := by
    apply ambientExtLift_unique
    simp only [ShiftedHom.map_add, ambientExtLift_map]
  have hs (g h : Ext⁽i⁾(K, properDualizingComplex f)) :
      ShiftedHom.sourceShiftEquiv K (properDualizingComplex f) i (g + h) =
        ShiftedHom.sourceShiftEquiv K (properDualizingComplex f) i g +
          ShiftedHom.sourceShiftEquiv K (properDualizingComplex f) i h :=
    ((shiftEquiv (DerivedQCoh X) i).symm.toAdjunction.homAddEquiv K
      (properDualizingComplex f)).symm.map_add g h
  have ha (g h : K⟦-i⟧ ⟶ properDualizingComplex f) :
      ((Adjunction.ofIsLeftAdjoint (pushforwardCohomologyIn f)).homEquiv
        (K⟦-i⟧) (structureSheaf (Spec (CommRingCat.of k)))).symm (g + h) =
      ((Adjunction.ofIsLeftAdjoint (pushforwardCohomologyIn f)).homEquiv
        (K⟦-i⟧) (structureSheaf (Spec (CommRingCat.of k)))).symm g +
      ((Adjunction.ofIsLeftAdjoint (pushforwardCohomologyIn f)).homEquiv
        (K⟦-i⟧) (structureSheaf (Spec (CommRingCat.of k)))).symm h :=
    ((Adjunction.ofIsLeftAdjoint (pushforwardCohomologyIn f)).homAddEquiv _ _).symm.map_add
      g h
  simp only [extComparison, h, hs, ha,
    Functor.map_add, ShiftedHom.mk₀_add, DerivedCategory.ShiftedHom.Boundary.toHomology,
    Functor.shiftMap, Preadditive.add_comp, ModuleCat.hom_add]

/-- Homogeneity of the degree-`i` trace pairing on ambient derived `Ext` classes. -/
theorem pairingWith_map_smul
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) (K : DerivedQCoh X)
    (r : k) (α : DerivedExt.value f K.obj (properDualizingComplex f).obj i) :
    ((extComparison f i K (ambientExtLift f i K (r • α))) ≫ e.hom).hom =
      r • ((extComparison f i K (ambientExtLift f i K α)) ≫ e.hom).hom := sorry

/-- The degree-`i` derived `Ext` module pairs linearly with `H⁻ⁱ(X, K)` by the proper-duality
comparison and the chosen identification of its target with `k`. -/
noncomputable def pairingWith
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) (K : DerivedQCoh X) :
    DerivedExt.value f K.obj (properDualizingComplex f).obj i →ₗ[k]
      Module.Dual k (cohomologyOverField f K (-i)) where
  toFun α := ((extComparison f i K (ambientExtLift f i K α)) ≫ e.hom).hom
  map_add' α β := pairingWith_map_add e f i K α β
  map_smul' r α := pairingWith_map_smul e f i K r α

/-- Evaluating `pairingWith` is evaluation of the proper-duality comparison followed by
the chosen identification with `k`. -/
theorem pairingWith_apply
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) (K : DerivedQCoh X)
    (α : DerivedExt.value f K.obj (properDualizingComplex f).obj i) :
    pairingWith e f i K α =
      ((extComparison f i K (ambientExtLift f i K α)) ≫ e.hom).hom := rfl

/-- The value of the degree-`i` pairing on `(α, β)` is `t (α (β))`, after identifying
`β ∈ H⁻ⁱ(X, K)` with degree-zero cohomology of `K[-i]`. -/
theorem pairingWith_trace
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) (K : DerivedQCoh X)
    (α : DerivedExt.value f K.obj (properDualizingComplex f).obj i)
    (β : cohomologyOverField f K (-i)) :
    pairingWith e f i K α β =
      traceWith e f
        (cohomologyOverFieldMap f
          (ShiftedHom.sourceShiftEquiv K (properDualizingComplex f) i
            (ambientExtLift f i K α)) 0
          ((cohomologyNegShiftIso f i K).inv β)) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- For arbitrary derived quasicoherent `K`, the degree-`i` pairing identifies `Extⁱ_X(K, ω)`
with the `k`-linear dual of `H⁻ⁱ(X, K)`. -/
theorem pairingWith_bijective
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) (K : DerivedQCoh X) :
    Function.Bijective (pairingWith e f i K) := by
  constructor
  · intro α β h
    have h' : extComparison f i K (ambientExtLift f i K α) =
        extComparison f i K (ambientExtLift f i K β) := by
      apply (cancel_mono e.hom).mp
      exact ModuleCat.hom_ext h
    have hl := (extComparison_bijective f i K).injective h'
    change (α : Ext⁽i⁾(K.obj, (properDualizingComplex f).obj)) = β
    simpa only [ambientExtLift_map] using
      congrArg (fun g ↦ ShiftedHom.map g (DerivedQCoh.inclusion X)) hl
  · intro v
    obtain ⟨g, hg⟩ := (extComparison_bijective f i K).surjective
      (ModuleCat.ofHom v ≫ e.inv)
    refine ⟨ShiftedHom.map g (DerivedQCoh.inclusion X), ?_⟩
    have hl : ambientExtLift f i K (ShiftedHom.map g (DerivedQCoh.inclusion X)) = g :=
      ambientExtLift_unique f i K _ g rfl
    change (extComparison f i K (ambientExtLift f i K _) ≫ e.hom).hom = v
    rw [hl, hg, Category.assoc, e.inv_hom_id, Category.comp_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every proper-cohomology group of a bounded complex with coherent cohomology is
finite-dimensional over the ground field. -/
instance boundedCohomologyFinite
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (K : Dᵇ[SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf]) (j : ℤ) :
    FiniteDimensional k
      (cohomologyOverField f
        ((@coherentBoundedToDerivedQCoh X
          (LocallyOfFiniteType.isLocallyNoetherian f)).obj K) j) := by
  letI := FiniteType.isNoetherian f
  let E := (pushforwardCohomologyIn f).obj
    (((coherentBoundedToDerivedQCoh X).obj K)⟦j⟧)
  let M := RingedSpace.ModuleDerived.cohomologySheaf E.obj 0
  have hM : M.IsCoherent := by
    let A := (coherentBoundedToDerivedQCoh X).obj K
    let B := DerivedCategory.Bounded.CohomologyIn.ambient
      (SheafOfModules.isCoherent X.ringCatSheaf)
    let sourceIso : (A⟦j⟧).obj ≅ B.obj (K⟦j⟧) :=
      ((DerivedQCoh.inclusion X).commShiftIso j).app A ≪≫
        ((B.commShiftIso j).app K).symm
    let pushedIso := (pushforwardCohomologyIn.inclusionIso f).app (A⟦j⟧) ≪≫
      (RingedSpace.moduleDerivedPushforward f.toShHom).mapIso sourceIso ≪≫
        ((Scheme.ModuleDerived.properPushforward.ambientIso f).app (K⟦j⟧)).symm
    have h := Scheme.ModuleDerived.properPushforwardInBounded_obj_coherent f (K⟦j⟧)
    exact (SheafOfModules.isCoherent (Spec (CommRingCat.of k)).ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of k)).Modules 0).mapIso
        pushedIso).symm (h 0)
  have hΓ :=
    (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_forall_affineOpen_finite_sections
      M).mp hM |>.2 ⊤ (isAffineOpen_top _)
  letI := hΓ
  let σ := (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
  letI : RingHomSurjective σ := ⟨(ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom).surjective⟩
  let l : Γ(M, ⊤) →ₛₗ[σ]
      ((moduleSpecΓFunctor (R := CommRingCat.of k)).obj M) :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro r x
        change r • x =
          (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
            ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom r) • x
        simp }
  letI : FiniteDimensional k
      ((moduleSpecΓFunctor (R := CommRingCat.of k)).obj M) :=
    Module.Finite.of_surjective l (fun x ↦ ⟨x, rfl⟩)
  obtain ⟨e⟩ := affineGlobalSections_homologyZero (CommRingCat.of k) E
  exact FiniteDimensional.of_injective e.hom.hom
    (ConcreteCategory.bijective_of_isIso e.hom).injective

/-- Every derived `Ext` group from a bounded complex with coherent cohomology to the proper
dualizing complex is finite-dimensional over the ground field. -/
instance boundedExtFinite
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (K : Dᵇ[SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf]) (i : ℤ) :
    FiniteDimensional k
      (DerivedExt.value f
        ((@coherentBoundedToDerivedQCoh X
          (LocallyOfFiniteType.isLocallyNoetherian f)).obj K).obj
        (properDualizingComplex f).obj i) := by
  obtain ⟨e⟩ := fieldObject_isomorphic_field k
  exact FiniteDimensional.of_injective (pairingWith e f i _)
    (pairingWith_bijective e f i _).injective

/-- For a bounded complex with coherent cohomology, the degree-`i` trace pairing is perfect
in the usual finite-dimensional sense. -/
instance pairingWith_isPerfPair
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (K : Dᵇ[SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf]) (i : ℤ) :
    LinearMap.IsPerfPair
      (pairingWith e f i
        ((@coherentBoundedToDerivedQCoh X
          (LocallyOfFiniteType.isLocallyNoetherian f)).obj K)) := by
  exact LinearMap.IsPerfPair.of_bijective _ (pairingWith_bijective e f i _)


/-- Naturality of the `k`-valued proper-duality pairing for a morphism of derived
quasicoherent objects. -/
theorem pairingWith_naturality
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) {K L : DerivedQCoh X} (a : K ⟶ L) :
    (pairingWith e f i K).comp
        (((DerivedExt.bifunctor f i).map
          ((DerivedQCoh.inclusion X).map a).op).app
            (properDualizingComplex f).obj).hom =
      (cohomologyOverFieldMap f a (-i)).hom.dualMap.comp
        (pairingWith e f i L) := by
  ext α β
  have h : ambientExtLift f i K
      ((((DerivedExt.bifunctor f i).map
        ((DerivedQCoh.inclusion X).map a).op).app
          (properDualizingComplex f).obj).hom α) =
      a ≫ ambientExtLift f i L α := by
    apply ambientExtLift_unique
    change ShiftedHom.map (a ≫ ambientExtLift f i L α)
      (DerivedQCoh.inclusion X) = (DerivedQCoh.inclusion X).map a ≫ α
    simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
    rw [← ShiftedHom.map, ambientExtLift_map]
    rfl
  exact (congrArg (fun g ↦ (extComparison f i K g ≫ e.hom).hom β) h).trans
    (congrArg (fun g ↦ (g ≫ e.hom).hom β)
      (extComparison_naturality f i a (ambientExtLift f i L α)))

/-- Naturality of the `k`-valued proper-duality pairing for a morphism of quasicoherent
modules: pullback of derived `Ext` is the `k`-linear dual of the induced map on proper
cohomology. -/
theorem pairingWith_module_naturality
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) {F G : QCoh X} (φ : F ⟶ G) :
    (pairingWith e f i (moduleObject F)).comp
        (((DerivedExt.bifunctor f i).map
          ((DerivedQCoh.inclusion X).map (moduleObjectMap φ)).op).app
            (properDualizingComplex f).obj).hom =
      (cohomologyOverFieldMap f (moduleObjectMap φ) (-i)).hom.dualMap.comp
        (pairingWith e f i (moduleObject G)) := by
  exact pairingWith_naturality e f i (moduleObjectMap φ)

/-- Pointwise evaluation of the quasicoherent-module naturality of the `k`-valued
proper-duality pairing. -/
theorem pairingWith_module_naturality_apply
    {k : Type u} [Field k] {X : Scheme.{u}}
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (i : ℤ) {F G : QCoh X} (φ : F ⟶ G)
    (α : DerivedExt.value f (moduleObject G).obj
      (properDualizingComplex f).obj i)
    (β : cohomologyOverField f (moduleObject F) (-i)) :
    pairingWith e f i (moduleObject F)
        ((((DerivedExt.bifunctor f i).map
          ((DerivedQCoh.inclusion X).map (moduleObjectMap φ)).op).app
            (properDualizingComplex f).obj).hom α) β =
      pairingWith e f i (moduleObject G) α
        ((cohomologyOverFieldMap f (moduleObjectMap φ) (-i)).hom β) := by
  exact congrArg (fun p ↦ p α β) (pairingWith_module_naturality e f i φ)

end AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex
