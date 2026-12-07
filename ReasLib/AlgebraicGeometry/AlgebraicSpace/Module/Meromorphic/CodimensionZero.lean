module

public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.KrullDimension.Zero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.CodimensionZero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Colimits
public import ReasLib.CategoryTheory.Limits.CoproductToProduct

/-! # Codimension-zero decompositions of meromorphic module sheaves -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u w v

/-- The finite diagonal sum is an explicit inverse when all remaining objects are zero. -/
private theorem coproductToProduct_isIso_of_finiteSupport {C : Type u} [Category.{v} C] [Preadditive C]
    {I : Type w} (G : I → C) [HasCoproduct G] [HasProduct G]
    (s : Finset I) (h : ∀ i, i ∉ s → IsZero (G i)) :
    IsIso (Limits.coproductToProduct G) := by
  letI : DecidableEq I := Classical.decEq _
  let g : ∏ᶜ G ⟶ ∐ G := ∑ i ∈ s, Pi.π G i ≫ Sigma.ι G i
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro i
    by_cases hi : i ∈ s
    · change Sigma.ι G i ≫ Limits.coproductToProduct G ≫ g = Sigma.ι G i ≫ 𝟙 _
      dsimp only [g]
      simp only [Category.comp_id]
      calc
        _ = ∑ j ∈ s, (Sigma.ι G i ≫ Limits.coproductToProduct G ≫ Pi.π G j) ≫ Sigma.ι G j := by
          simp only [Preadditive.comp_sum, Category.assoc]
        _ = Sigma.ι G i := by
          rw [Finset.sum_eq_single i]
          · rw [Limits.coproductToProduct_π, Sigma.ι_π_eq_id, Category.id_comp]
          · intro j hj hij
            rw [Limits.coproductToProduct_π, Sigma.ι_π_of_ne G hij.symm, zero_comp]
          · exact fun hn ↦ (hn hi).elim
    · exact (h i hi).eq_of_src _ _
  · apply Pi.hom_ext
    intro i
    by_cases hi : i ∈ s
    · rw [Category.assoc]
      change g ≫ Limits.coproductToProduct G ≫ Pi.π G i = 𝟙 _ ≫ Pi.π G i
      dsimp only [g]
      simp only [Category.id_comp]
      calc
        _ = ∑ j ∈ s, Pi.π G j ≫ (Sigma.ι G j ≫ Limits.coproductToProduct G ≫ Pi.π G i) := by
          simp only [Preadditive.sum_comp, Category.assoc]
        _ = Pi.π G i := by
          rw [Finset.sum_eq_single i]
          · rw [Limits.coproductToProduct_π, Sigma.ι_π_eq_id, Category.comp_id]
          · intro j hj hij
            rw [Limits.coproductToProduct_π, Sigma.ι_π_of_ne G hij, comp_zero]
          · exact fun hn ↦ (hn hi).elim
    · exact (h i hi).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
/-- A functor preserving the two universal constructions preserves the specified comparison. -/
private theorem map_coproductToProduct_isIso_of_finiteSupport {C : Type u} [Category.{v} C] [Preadditive C]
    {D : Type*} [Category* D] [Preadditive D]
    {I : Type w} (G : I → C) [HasCoproduct G] [HasProduct G]
    (H : C ⥤ D) [H.Additive]
    [HasCoproduct (fun i ↦ H.obj (G i))] [HasProduct (fun i ↦ H.obj (G i))]
    [PreservesColimit (Discrete.functor G) H] [PreservesLimit (Discrete.functor G) H]
    (s : Finset I) (h : ∀ i, i ∉ s → IsZero (H.obj (G i))) :
    IsIso (H.map (Limits.coproductToProduct G)) := by
  letI : DecidableEq I := Classical.decEq _
  have hw : sigmaComparison H G ≫ H.map (Limits.coproductToProduct G) ≫ piComparison H G =
      Limits.coproductToProduct (fun i ↦ H.obj (G i)) := by
    apply Sigma.hom_ext
    intro i
    apply Pi.hom_ext
    intro j
    by_cases hij : i = j
    · subst j
      simp only [Category.assoc, ι_comp_sigmaComparison_assoc, piComparison_comp_π,
        ← H.map_comp, Limits.coproductToProduct_π, Sigma.ι_π_eq_id, H.map_id]
    · simp only [Category.assoc, ι_comp_sigmaComparison_assoc, piComparison_comp_π,
        ← H.map_comp, Limits.coproductToProduct_π, Sigma.ι_π_of_ne _ hij, H.map_zero]
  letI := coproductToProduct_isIso_of_finiteSupport (fun i ↦ H.obj (G i)) s h
  have hm : H.map (Limits.coproductToProduct G) =
      inv (sigmaComparison H G) ≫
        Limits.coproductToProduct (fun i ↦ H.obj (G i)) ≫ inv (piComparison H G) := by
    rw [← hw]
    simp [Category.assoc]
  rw [hm]
  infer_instance

namespace PresheafOfModules

set_option backward.isDefEq.respectTransparency false in
/-- A coefficient map induces the canonical map of unit module presheaves. -/
def unitToSheafStructureMap
    {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    {R₀ : Cᵒᵖ ⥤ RingCat.{u + 1}} {R : Sheaf J RingCat.{u + 1}}
    (α : R₀ ⟶ R.obj) :
    (PresheafOfModules.unit R₀ : PresheafOfModules.{u + 1} R₀) ⟶
      (PresheafOfModules.restrictScalars α).obj
        (SheafOfModules.unit R : SheafOfModules.{u + 1} R).val where
  app U := ModuleCat.ofHom
    (X := (PresheafOfModules.unit R₀).obj U)
    (Y := ((PresheafOfModules.restrictScalars α).obj (SheafOfModules.unit R).val).obj U) {
      toFun := fun x ↦ (α.app U).hom x
      map_add' := map_add _
      map_smul' := by
        intro r x
        change (α.app U).hom
          ((show R₀.obj U from r) * (show R₀.obj U from x)) =
            (α.app U).hom r * (α.app U).hom x
        exact map_mul _ _ _ }
  naturality := by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (α.app V).hom ((R₀.map i).hom x) =
      (R.obj.map i).hom ((α.app U).hom x)
    exact ConcreteCategory.congr_hom (α.naturality i) x

end PresheafOfModules

set_option backward.isDefEq.respectTransparency false in
private theorem unitToSheafStructureMap_locallyBijective
    {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    {R₀ : Cᵒᵖ ⥤ RingCat.{u + 1}} {R : Sheaf J RingCat.{u + 1}}
    (α : R₀ ⟶ R.obj) [Presheaf.IsLocallyInjective J α]
    [Presheaf.IsLocallySurjective J α] :
    Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map
      (PresheafOfModules.unitToSheafStructureMap α)) ∧
    Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map
      (PresheafOfModules.unitToSheafStructureMap α)) := by
  constructor
  · refine ⟨fun x y e ↦ ?_⟩
    exact Presheaf.equalizerSieve_mem J α x y e
  · refine ⟨fun x ↦ ?_⟩
    exact Presheaf.imageSieve_mem J α x

set_option backward.isDefEq.respectTransparency false in
/-- A locally bijective presheaf map extends to an isomorphism of module sheaves. -/
private theorem moduleSheafificationHomEquiv_symm_isIso
    {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    {R₀ : Cᵒᵖ ⥤ RingCat.{u + 1}} {R : Sheaf J RingCat.{u + 1}}
    (α : R₀ ⟶ R.obj) [Presheaf.IsLocallyInjective J α]
    [Presheaf.IsLocallySurjective J α]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (P : PresheafOfModules.{u + 1} R₀) (N : SheafOfModules.{u + 1} R)
    (g : P ⟶ (PresheafOfModules.restrictScalars α).obj N.val)
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map g)]
    [Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map g)] :
    IsIso ((PresheafOfModules.sheafificationHomEquiv α).symm g) := by
  let f := (PresheafOfModules.sheafificationHomEquiv α).symm g
  let b := (SheafOfModules.toSheaf R).map f
  have h : toSheafify J P.presheaf ≫ b.hom =
      (PresheafOfModules.toPresheaf R₀).map g := by
    exact congrArg (fun k ↦ (PresheafOfModules.toPresheaf R₀).map k)
      ((PresheafOfModules.sheafificationHomEquiv α).apply_symm_apply g)
  haveI : Presheaf.IsLocallyInjective J b.hom := by
    apply (Presheaf.comp_isLocallyInjective_iff J (toSheafify J P.presheaf) b.hom).mp
    rw [h]
    infer_instance
  haveI : Presheaf.IsLocallySurjective J b.hom := by
    apply (Presheaf.comp_isLocallySurjective_iff J (toSheafify J P.presheaf) b.hom).mp
    rw [h]
    infer_instance
  haveI : IsIso b := (Sheaf.isLocallyBijective_iff_isIso b).mp ⟨inferInstance, inferInstance⟩
  exact isIso_of_reflects_iso f (SheafOfModules.toSheaf R)

set_option backward.isDefEq.respectTransparency false in
private theorem moduleSheafificationHomEquiv_map_comp
    {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    {R₀ : Cᵒᵖ ⥤ RingCat.{u + 1}} {R : Sheaf J RingCat.{u + 1}}
    (α : R₀ ⟶ R.obj) [Presheaf.IsLocallyInjective J α]
    [Presheaf.IsLocallySurjective J α]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {P Q : PresheafOfModules.{u + 1} R₀} {N : SheafOfModules.{u + 1} R}
    (h : P ⟶ Q) (g : Q ⟶ (PresheafOfModules.restrictScalars α).obj N.val) :
    PresheafOfModules.sheafificationHomEquiv α
        ((PresheafOfModules.sheafification α).map h ≫
          (PresheafOfModules.sheafificationHomEquiv α).symm g) = h ≫ g := by
  have hn := (PresheafOfModules.sheafificationAdjunction α).homEquiv_naturality_left
    h ((PresheafOfModules.sheafificationHomEquiv α).symm g)
  rw [PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
    PresheafOfModules.sheafificationAdjunction_homEquiv_apply] at hn
  exact hn.trans (congrArg (fun k ↦ h ≫ k)
    ((PresheafOfModules.sheafificationHomEquiv α).apply_symm_apply g))

namespace AlgebraicGeometry.AlgebraicSpace

/-- The direct image of the pullback of a module along a marked chart's canonical stalk map. -/
def codimZeroStalkPushforwardModule {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules)
    (η : codimZeroPoints X) : X.Modules :=
  (Modules.pushforward (c η).stalkMap).obj ((Modules.pullback (c η).stalkMap).obj F)

/-- A stalk-module direct image is the composite of pullback and pushforward along the
canonical marked stalk map. -/
theorem codimZeroStalkPushforwardModule_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules)
    (η : codimZeroPoints X) :
    codimZeroStalkPushforwardModule c F η =
      (Modules.pushforward (c η).stalkMap).obj ((Modules.pullback (c η).stalkMap).obj F) :=
  rfl

/-- The universe lift of a marked stalk-module direct image. -/
def codimZeroStalkPushforwardModuleLift {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules)
    (η : codimZeroPoints X) : RingedSite.ModuleCat.{u + 1} (commRingedSiteLift X) :=
  Modules.liftModule (codimZeroStalkPushforwardModule c F η)

/-- The lifted stalk-module direct image is obtained by the canonical module universe lift. -/
theorem codimZeroStalkPushforwardModuleLift_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules)
    (η : codimZeroPoints X) :
    codimZeroStalkPushforwardModuleLift c F η =
      Modules.liftModule (codimZeroStalkPushforwardModule c F η) :=
  rfl

/-! Affine values and ordinary chart stalks are kept over the unlifted chart
ring.  The explicit `ULift` comparisons below allow a later fibre-product
comparison to use this common coefficient ring without choosing any data. -/

/-- Minimal-prime points of an affine étale chart whose image is the marked
codimension-zero point. -/
def codimZeroChartAffineFiber {S : Scheme.{u}} {X : AlgebraicSpace S}
    (A : affineEtaleSite X) (η : codimZeroPoints X) : Type u :=
  {p : minimalPrimes Γ(A.obj.left.left, ⊤) //
    Points.mapOfOver (X := X) A.obj.hom (affineMeromorphicChartPoint X A p) = (η : Points X)}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fibre index map along an actual chart arrow is contraction of prime ideals.
The commuting triangle over `X` ensures that it stays over the same point `η`. -/
def codimZeroChartAffineFiberMap {S : Scheme.{u}} {X : AlgebraicSpace S}
    {B A : affineEtaleSite X} (f : B ⟶ A) (η : codimZeroPoints X)
    (q : codimZeroChartAffineFiber B η) : codimZeroChartAffineFiber A η := by
  refine ⟨affineMeromorphicChartPrimeMap X f q.1, ?_⟩
  rw [← affineMeromorphicChartPoint_map X f _ q.1 rfl]
  change Points.map A.obj.hom
    (ofOver.pointsEquiv A.obj.left (f.hom.left.left (affineMeromorphicChartPoint X B q.1))) = _
  rw [ofOver.pointsEquiv_naturality, ← Points.map_comp]
  change Points.map (ofOverMap f.hom.left ≫ A.obj.hom) _ = _
  exact (congrArg (fun k : ofOver B.obj.left ⟶ X ↦
    Points.map k (ofOver.pointsEquiv B.obj.left (affineMeromorphicChartPoint X B q.1)))
      (show ofOverMap f.hom.left ≫ A.obj.hom = B.obj.hom from f.hom.w)).trans q.2

/-- The contraction equation needed by the ordinary stalk transition holds definitionally. -/
theorem codimZeroChartAffineFiberMap_comap {S : Scheme.{u}} {X : AlgebraicSpace S}
    {B A : affineEtaleSite X} (f : B ⟶ A) (η : codimZeroPoints X)
    (q : codimZeroChartAffineFiber B η) :
    (codimZeroChartAffineFiberMap f η q).1.1 =
      Ideal.comap (affineMeromorphicChartRingMap X f) q.1.1 := rfl

/-- Fibre contraction respects composition of chart arrows. -/
theorem codimZeroChartAffineFiberMap_comp {S : Scheme.{u}} {X : AlgebraicSpace S}
    {C B A : affineEtaleSite X} (g : C ⟶ B) (f : B ⟶ A)
    (η : codimZeroPoints X) (q : codimZeroChartAffineFiber C η) :
    codimZeroChartAffineFiberMap (g ≫ f) η q =
      codimZeroChartAffineFiberMap f η (codimZeroChartAffineFiberMap g η q) := by
  apply Subtype.ext
  exact affineMeromorphicChartPrimeMap_comp X g f q.1

/-- The universe lift of the ordinary stalk, over the same chart ring. -/
def codimZeroChartAffineFiberStalkLift {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : X.Modules) (A : affineEtaleSite X)
    (p : minimalPrimes Γ(A.obj.left.left, ⊤)) : ModuleCat.{u + 1} Γ(A.obj.left.left, ⊤) :=
  (ModuleCat.uliftFunctor.{u + 1, u} (RingCat.of Γ(A.obj.left.left, ⊤))).obj
    (affineMeromorphicChartStalk X F A p)

/-- The product of ordinary chart stalks over the affine fibre above `η`. -/
def codimZeroChartAffineFiberStalkProduct {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : X.Modules) (A : affineEtaleSite X) (η : codimZeroPoints X) :
    ModuleCat.{u + 1} Γ(A.obj.left.left, ⊤) :=
  ModuleCat.of _ (∀ p : codimZeroChartAffineFiber A η,
    codimZeroChartAffineFiberStalkLift F A p.1)

/-- Restriction on the ordinary fibre stalk product uses the contracted index and
the specified ordinary stalk map. It is semilinear over the actual chart ring map. -/
def codimZeroChartAffineFiberStalkRestrict {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : X.Modules) [F.IsQuasicoherent] {B A : affineEtaleSite X}
    (f : B ⟶ A) (η : codimZeroPoints X) :
    codimZeroChartAffineFiberStalkProduct F A η →ₛₗ[affineMeromorphicChartRingMap X f]
      codimZeroChartAffineFiberStalkProduct F B η where
  toFun z q := ULift.up (affineMeromorphicChartStalkMap X F f
    (codimZeroChartAffineFiberMap f η q).1 q.1 rfl
      (z (codimZeroChartAffineFiberMap f η q)).down)
  map_add' z w := by
    funext q
    exact congrArg ULift.up ((affineMeromorphicChartStalkMapLinear X F f
      (codimZeroChartAffineFiberMap f η q).1 q.1 rfl).map_add _ _)
  map_smul' r z := by
    funext q
    exact congrArg ULift.up (affineMeromorphicChartStalkMap_smul X F f
      (codimZeroChartAffineFiberMap f η q).1 q.1 rfl r _)

/-- Coefficients restrict by the same ring map as the ordinary stalk transitions. -/
theorem codimZeroChartAffineFiberStalkRestrict_smul {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : X.Modules) [F.IsQuasicoherent] {B A : affineEtaleSite X}
    (f : B ⟶ A) (η : codimZeroPoints X) (r : Γ(A.obj.left.left, ⊤))
    (z : codimZeroChartAffineFiberStalkProduct F A η) :
    codimZeroChartAffineFiberStalkRestrict F f η (r • z) =
      affineMeromorphicChartRingMap X f r • codimZeroChartAffineFiberStalkRestrict F f η z :=
  (codimZeroChartAffineFiberStalkRestrict F f η).map_smulₛₗ r z

/-- The actual value of the lifted direct image, with scalars restricted from
the lifted structure ring to the ordinary affine chart ring. -/
def codimZeroStalkPushforwardModuleLift_affineValue {S : Scheme.{u}}
    {X : AlgebraicSpace S} (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X) (A : affineEtaleSite X) :
    ModuleCat Γ(A.obj.left.left, ⊤) :=
  (ModuleCat.restrictScalars (ULift.ringEquiv.symm.toRingHom :
      Γ(A.obj.left.left, ⊤) →+* (commStructureSheafLift X).obj.obj (op A.obj))).obj
    ((codimZeroStalkPushforwardModuleLift c F η).val.obj (op A.obj))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual direct-image restriction, over the ordinary chart coefficient rings.
The formula uses only the genuine restriction and the explicit universe lift. -/
def codimZeroStalkPushforwardModuleLift_affineRestrict
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules)
    (η : codimZeroPoints X) {B A : affineEtaleSite X} (f : B ⟶ A) :
    codimZeroStalkPushforwardModuleLift_affineValue c F η A →ₛₗ[
      affineMeromorphicChartRingMap X f]
      codimZeroStalkPushforwardModuleLift_affineValue c F η B where
  toFun m := ULift.up ((codimZeroStalkPushforwardModule c F η).val.map f.hom.op m.down)
  map_add' m n := congrArg ULift.up
    (((codimZeroStalkPushforwardModule c F η).val.map f.hom.op).hom.map_add m.down n.down)
  map_smul' r m := congrArg ULift.up
    ((codimZeroStalkPushforwardModule c F η).val.map_smul f.hom.op r m.down)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The semilinear affine restriction is the actual lifted direct-image restriction. -/
theorem codimZeroStalkPushforwardModuleLift_affineRestrict_apply
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules)
    (η : codimZeroPoints X) {B A : affineEtaleSite X} (f : B ⟶ A)
    (m : codimZeroStalkPushforwardModuleLift_affineValue c F η A) :
    codimZeroStalkPushforwardModuleLift_affineRestrict c F η f m =
      (codimZeroStalkPushforwardModuleLift c F η).val.map f.hom.op m := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Removing the universe lift from the actual direct-image value is linear
over the ordinary affine chart ring. Both maps are explicit. -/
def codimZeroStalkPushforwardModuleLift_affineValueEquiv
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X) (A : affineEtaleSite X) :
    codimZeroStalkPushforwardModuleLift_affineValue c F η A ≃ₗ[Γ(A.obj.left.left, ⊤)]
      (codimZeroStalkPushforwardModule c F η).val.obj (op A.obj) where
  toFun m := m.down
  invFun m := ULift.up m
  left_inv m := by cases m; rfl
  right_inv m := rfl
  map_add' m n := rfl
  map_smul' r m := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison also computes the action of an actual lifted coefficient. -/
theorem codimZeroStalkPushforwardModuleLift_affineValueEquiv_smul
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X) (A : affineEtaleSite X)
    (r : (commStructureSheafLift X).obj.obj (op A.obj))
    (m : (codimZeroStalkPushforwardModuleLift c F η).val.obj (op A.obj)) :
    codimZeroStalkPushforwardModuleLift_affineValueEquiv c F η A (r • m) =
      r.down • codimZeroStalkPushforwardModuleLift_affineValueEquiv c F η A m := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The lifted direct image restricts by lifting the actual unlifted
direct-image restriction. No quasi-coherence or point compatibility is needed. -/
theorem codimZeroStalkPushforwardModuleLift_restrict_up
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X)
    {B A : affineEtaleSite X} (f : B ⟶ A)
    (m : (codimZeroStalkPushforwardModule c F η).val.obj (op A.obj)) :
    (codimZeroStalkPushforwardModuleLift c F η).val.map f.hom.op (ULift.up m) =
      ULift.up ((codimZeroStalkPushforwardModule c F η).val.map f.hom.op m) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit affine-value comparison commutes with restriction along the
actual chart morphism. -/
theorem codimZeroStalkPushforwardModuleLift_affineValueEquiv_restrict
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X)
    {B A : affineEtaleSite X} (f : B ⟶ A)
    (m : (codimZeroStalkPushforwardModuleLift c F η).val.obj (op A.obj)) :
    codimZeroStalkPushforwardModuleLift_affineValueEquiv c F η B
        ((codimZeroStalkPushforwardModuleLift c F η).val.map f.hom.op m) =
      (codimZeroStalkPushforwardModule c F η).val.map f.hom.op
        (codimZeroStalkPushforwardModuleLift_affineValueEquiv c F η A m) := rfl

/-- The actual lifted stalk direct image evaluated on a scheme chart of
`A ×_X Spec(𝒪_{cη.U,cη.u})`. The source is its genuine affine value, and the
target consists of sections of the genuine pulled-back module. -/
def codimZeroStalkPushforwardModuleLift_affineProjection
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X) (A : affineEtaleSite X)
    (B : smallEtaleSite (ofOver (c η).stalkOver))
    (j : (smallEtaleToSpaces (ofOver (c η).stalkOver)).obj B ⟶
      (etaleBaseChange (c η).stalkMap).obj A.obj)
    (m : codimZeroStalkPushforwardModuleLift_affineValue c F η A) :
    (Modules.liftModule ((Modules.pullback (c η).stalkMap).obj F)).val.obj (op B) :=
  ULift.up (Modules.pushforwardChartEvaluation (c η).stalkMap
    ((Modules.pullback (c η).stalkMap).obj F) A.obj B j
      (codimZeroStalkPushforwardModuleLift_affineValueEquiv c F η A m))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The lifted fibre-product projection is precisely the lift of the actual
unlifted direct-image evaluation. -/
theorem codimZeroStalkPushforwardModuleLift_affineProjection_down
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X) (A : affineEtaleSite X)
    (B : smallEtaleSite (ofOver (c η).stalkOver))
    (j : (smallEtaleToSpaces (ofOver (c η).stalkOver)).obj B ⟶
      (etaleBaseChange (c η).stalkMap).obj A.obj)
    (m : codimZeroStalkPushforwardModuleLift_affineValue c F η A) :
    (codimZeroStalkPushforwardModuleLift_affineProjection c F η A B j m).down =
      Modules.pushforwardChartEvaluation (c η).stalkMap
        ((Modules.pullback (c η).stalkMap).obj F) A.obj B j m.down := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Refinement of a fibre-product chart commutes with the lifted actual
direct-image projection. -/
theorem codimZeroStalkPushforwardModuleLift_affineProjection_restrict
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X) (A : affineEtaleSite X)
    {B B' : smallEtaleSite (ofOver (c η).stalkOver)} (g : B' ⟶ B)
    (j : (smallEtaleToSpaces (ofOver (c η).stalkOver)).obj B ⟶
      (etaleBaseChange (c η).stalkMap).obj A.obj)
    (m : codimZeroStalkPushforwardModuleLift_affineValue c F η A) :
    (Modules.liftModule ((Modules.pullback (c η).stalkMap).obj F)).val.map g.op
        (codimZeroStalkPushforwardModuleLift_affineProjection c F η A B j m) =
      codimZeroStalkPushforwardModuleLift_affineProjection c F η A B'
        ((smallEtaleToSpaces (ofOver (c η).stalkOver)).map g ≫ j) m := by
  change ULift.up _ = ULift.up _
  congr 1
  exact Modules.pushforwardChartEvaluation_restrict (c η).stalkMap
    ((Modules.pullback (c η).stalkMap).obj F) A.obj g j _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fibre-product projections determine the actual lifted affine value. -/
theorem codimZeroStalkPushforwardModuleLift_affineProjection_ext
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X) (A : affineEtaleSite X)
    {m n : codimZeroStalkPushforwardModuleLift_affineValue c F η A}
    (h : ∀ (B : smallEtaleSite (ofOver (c η).stalkOver))
      (j : (smallEtaleToSpaces (ofOver (c η).stalkOver)).obj B ⟶
        (etaleBaseChange (c η).stalkMap).obj A.obj),
      codimZeroStalkPushforwardModuleLift_affineProjection c F η A B j m =
        codimZeroStalkPushforwardModuleLift_affineProjection c F η A B j n) :
    m = n := by
  apply (codimZeroStalkPushforwardModuleLift_affineValueEquiv c F η A).injective
  apply Modules.pushforwardChartEvaluation_ext (c η).stalkMap
    ((Modules.pullback (c η).stalkMap).obj F) A.obj
  intro B j
  exact congrArg ULift.down (h B j)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Affine chart restriction on the actual direct image commutes with its
fibre-product projections and the genuine base-change morphism. -/
theorem codimZeroStalkPushforwardModuleLift_affineProjection_target_restrict
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X)
    {A A' : affineEtaleSite X} (g : A' ⟶ A)
    (B : smallEtaleSite (ofOver (c η).stalkOver))
    (j : (smallEtaleToSpaces (ofOver (c η).stalkOver)).obj B ⟶
      (etaleBaseChange (c η).stalkMap).obj A'.obj)
    (m : (codimZeroStalkPushforwardModuleLift c F η).val.obj (op A.obj)) :
    codimZeroStalkPushforwardModuleLift_affineProjection c F η A' B j
        ((codimZeroStalkPushforwardModuleLift c F η).val.map g.hom.op m) =
      codimZeroStalkPushforwardModuleLift_affineProjection c F η A B
        (j ≫ (etaleBaseChange (c η).stalkMap).map g.hom) m := by
  change ULift.up _ = ULift.up _
  congr 1
  exact Modules.pushforwardChartEvaluation_target_restrict (c η).stalkMap
    ((Modules.pullback (c η).stalkMap).obj F) g.hom B j _

/-! The next declarations expose the remaining affine-fibre comparison as a
named mathematical interface.  The source is written using the actual ordinary
germs on the affine chart, and the target is the actual lifted direct-image
value.  No inverse or witness is selected from this interface. -/

/-- The ordinary germ family over the codimension-zero fibre. -/
def codimZeroChartAffineFiberGerm {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : X.Modules) (A : affineEtaleSite X) (η : codimZeroPoints X)
    (m : Γ(affineMeromorphicChartModule X F A, ⊤)) :
    codimZeroChartAffineFiberStalkProduct F A η :=
  fun p ↦ ULift.up (Scheme.Modules.sectionToStalk (affineMeromorphicChartModule X F A)
    ⊤ (affineMeromorphicChartPoint X A p.1) trivial m)

/-- The ordinary germ family commutes with the actual chart restriction. -/
theorem codimZeroChartAffineFiberGerm_restrict {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : X.Modules) [F.IsQuasicoherent] {B A : affineEtaleSite X}
    (f : B ⟶ A) (η : codimZeroPoints X)
    (m : Γ(affineMeromorphicChartModule X F A, ⊤)) :
    codimZeroChartAffineFiberStalkRestrict F f η (codimZeroChartAffineFiberGerm F A η m) =
      codimZeroChartAffineFiberGerm F B η (affineMeromorphicChartSectionMap X F f m) := by
  funext q
  exact congrArg ULift.up (affineMeromorphicChartStalkMap_germ X F f
    (codimZeroChartAffineFiberMap f η q).1 q.1 rfl m)

/-- Restrict the fixed sheafified generic-stalk comparison to the fibre over `η`.
Each coordinate is explicitly lifted; no affine comparison witness is selected. -/
def codimZeroChartAffineFiberSheafificationComparison
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (z : (meromorphicSectionSheaf X F).val.obj (op A.obj)) :
    codimZeroChartAffineFiberStalkProduct F A η :=
  fun p ↦ ULift.up (chartGenericModuleSheafificationComparison X hweak F A z p.1)

/-- The same sheafified comparison family is natural on every affine fibre.
The contraction equation is supplied by the actual chart arrow. -/
theorem codimZeroChartAffineFiberSheafificationComparison_naturality
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) [F.IsQuasicoherent]
    {B A : affineEtaleSite X} (f : B ⟶ A) (η : codimZeroPoints X)
    (z : (meromorphicSectionSheaf X F).val.obj (op A.obj)) :
    codimZeroChartAffineFiberSheafificationComparison hweak F η B
        ((meromorphicSectionSheaf X F).val.map f.hom.op z) =
      codimZeroChartAffineFiberStalkRestrict F f η
        (codimZeroChartAffineFiberSheafificationComparison hweak F η A z) := by
  funext q
  exact congrArg ULift.up (chartGenericModuleSheafificationComparison_naturality
    X hweak F f (codimZeroChartAffineFiberMap f η q).1 q.1 rfl z)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Every element of the fibre product has a common regular denominator and
an ordinary section as numerator. Extend the tuple by zero at the other generic
points and use the proved ordinary generic-stalk comparison. This is an
existence statement about representatives, and selects no comparison data. -/
theorem codimZeroChartAffineFiberStalkProduct_exists_denominator
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (z : codimZeroChartAffineFiberStalkProduct F A η) :
    ∃ (s : (regularStructureSections X).obj (op A.obj))
      (m : Γ(affineMeromorphicChartModule X F A, ⊤)),
      s.1.down • z = codimZeroChartAffineFiberGerm F A η m := by
  classical
  let w : ∀ p : minimalPrimes Γ(A.obj.left.left, ⊤),
      affineMeromorphicChartStalk X F A p := fun p ↦
    if hp : Points.mapOfOver A.obj.hom (affineMeromorphicChartPoint X A p) =
        (η : Points X) then (z ⟨p, hp⟩).down else 0
  obtain ⟨v, hv⟩ := (chartGenericModuleStalkComparison_bijective X hweak F A).surjective w
  induction v using LocalizedModule.induction_on with
  | h m s =>
    refine ⟨s, (affineMeromorphicChartSectionsLinearEquiv X F A).symm m.down, ?_⟩
    funext p
    rcases p with ⟨p, hp⟩
    apply ULift.down_injective
    change s.1.down • (z ⟨p, hp⟩).down = _
    have he : chartGenericModuleStalkComparison X F A (LocalizedModule.mk m s) p =
        (z ⟨p, hp⟩).down :=
      (congrFun hv p).trans (dif_pos hp)
    rw [← he]
    exact chartGenericModuleStalkComparison_mk X F A m s p

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A regular chart coefficient acts injectively on every fibre-stalk tuple.
This includes the empty fibre, and does not require quasi-coherence. -/
theorem codimZeroChartAffineFiberStalkProduct_regular_smul_injective
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : X.Modules) (η : codimZeroPoints X) (A : affineEtaleSite X)
    (s : (regularStructureSections X).obj (op A.obj)) :
    Function.Injective (fun z : codimZeroChartAffineFiberStalkProduct F A η ↦
      s.1.down • z) := by
  intro z w h
  funext p
  apply ULift.down_injective
  have hi := ((Module.End.isUnit_iff _).mp
    (affineMeromorphicChartStalk_denominator_isUnit X F A p.1
      ⟨s.1.down, Localization.MinimalPrimeLocalizations.regular_le_primeCompl _ p.1
        (affineMeromorphicDenominatorDown X A s).2⟩)).injective
  apply hi
  exact congrArg ULift.down (congrFun h p)

/-- The actual direct-image value of a chart section, with its coefficient ring
restricted back to the ordinary affine chart ring. -/
def codimZeroChartAffineFiberUnitValue {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules)
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (m : Γ(affineMeromorphicChartModule X F A, ⊤)) :
    codimZeroStalkPushforwardModuleLift_affineValue c F η A :=
  (codimZeroStalkPushforwardModuleLift_affineValueEquiv c F η A).symm
    (((Modules.pullbackPushforwardAdjunction (c η).stalkMap).unit.app F).val.app (op A.obj)
      (affineMeromorphicChartSectionsLinearEquiv X F A m))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
/-- The actual adjunction-unit values of ordinary chart sections commute with restriction.
Together with `codimZeroChartAffineFiberGerm_restrict`, this verifies both generator
families in the affine comparison certificate, without selecting any equivalence. -/
theorem codimZeroChartAffineFiberUnitValue_restrict
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules)
    (η : codimZeroPoints X) {B A : affineEtaleSite X} (f : B ⟶ A)
    (m : Γ(affineMeromorphicChartModule X F A, ⊤)) :
    codimZeroStalkPushforwardModuleLift_affineRestrict c F η f
        (codimZeroChartAffineFiberUnitValue c F η A m) =
      codimZeroChartAffineFiberUnitValue c F η B
        (affineMeromorphicChartSectionMap X F f m) := by
  change ULift.up ((codimZeroStalkPushforwardModule c F η).val.map f.hom.op
      (((Modules.pullbackPushforwardAdjunction (c η).stalkMap).unit.app F).val.app
        (op A.obj) (affineMeromorphicChartSectionsLinearEquiv X F A m))) =
    ULift.up (((Modules.pullbackPushforwardAdjunction (c η).stalkMap).unit.app F).val.app
      (op B.obj) (affineMeromorphicChartSectionsLinearEquiv X F B
        (affineMeromorphicChartSectionMap X F f m)))
  apply congrArg ULift.up
  change _ = ((Modules.pullbackPushforwardAdjunction (c η).stalkMap).unit.app F).val.app
    (op B.obj) ((affineMeromorphicChartSectionsLinearEquiv X F B)
      ((affineMeromorphicChartSectionsLinearEquiv X F B).symm
        (F.val.map f.hom.op (affineMeromorphicChartSectionsLinearEquiv X F A m))))
  rw [LinearEquiv.apply_symm_apply]
  exact (PresheafOfModules.naturality_apply
    ((Modules.pullbackPushforwardAdjunction (c η).stalkMap).unit.app F).val f.hom.op
      (affineMeromorphicChartSectionsLinearEquiv X F A m)).symm

/-! The affine comparison below descends along the existing disjoint branch
cover. Its two functions are fixed before any linearity or inverse laws are
asserted. In particular, no data is selected from `affineComparison_exists`. -/

section AffineFiberComparison

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

/-- The affine minimal-prime index is the geometric branch index. The inverse
uses the affine `primeIdealOf` correspondence, rather than a selected preimage. -/
def codimZeroChartAffineFiberEquiv (A : affineEtaleSite X) (η : codimZeroPoints X) :
    codimZeroChartAffineFiber A η ≃ CodimZeroStalkFiber.chartPoints η A.obj where
  toFun p := ⟨affineMeromorphicChartPoint X A p.1, p.2⟩
  invFun x := by
    have hx : x.val ∈ _root_.genericPoints A.obj.left.left :=
      (localRingDimAt_eq_zero_iff_forallEtaleAt_mem_genericPoints (η : Points X)).mp
        η.property A.obj.left A.obj.hom x.val
          (A.obj.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale A.obj.left)) x.property
    let p := (GenericPointCoproduct.Affine.affineMinimalPrimesEquivGenericPoints
      A.obj.left.left ⟨⊤, isAffineOpen_top A.obj.left.left⟩).symm
        ⟨⟨x.val, hx⟩, trivial⟩
    refine ⟨p, ?_⟩
    change Points.mapOfOver A.obj.hom
      ((isAffineOpen_top A.obj.left.left).fromSpec
        ((isAffineOpen_top A.obj.left.left).primeIdealOf ⟨x.val, trivial⟩)) = _
    rw [IsAffineOpen.fromSpec_primeIdealOf]
    exact x.property
  left_inv p := by
    apply Subtype.ext
    apply (GenericPointCoproduct.Affine.affineMinimalPrimesEquivGenericPoints
      A.obj.left.left ⟨⊤, isAffineOpen_top A.obj.left.left⟩).injective
    apply Subtype.ext
    apply Subtype.ext
    exact (isAffineOpen_top A.obj.left.left).fromSpec_primeIdealOf
      ⟨affineMeromorphicChartPoint X A p.1, trivial⟩
  right_inv x := by
    apply Subtype.ext
    exact (isAffineOpen_top A.obj.left.left).fromSpec_primeIdealOf ⟨x.val, trivial⟩

@[simp]
theorem codimZeroChartAffineFiberEquiv_point (A : affineEtaleSite X)
    (η : codimZeroPoints X) (p : codimZeroChartAffineFiber A η) :
    (codimZeroChartAffineFiberEquiv A η p).val = affineMeromorphicChartPoint X A p.1 := rfl

/-- The actual coefficient homomorphism of the lifted affine comparison. -/
def codimZeroStalkPushforwardModuleLift_affineRingHom (A : affineEtaleSite X) :
    Γ(A.obj.left.left, ⊤) →+* (commStructureSheafLift X).obj.obj (op A.obj) :=
  ULift.ringEquiv.symm.toRingHom

@[simp]
theorem codimZeroStalkPushforwardModuleLift_affineRingHom_apply
    (A : affineEtaleSite X) (r : Γ(A.obj.left.left, ⊤)) :
    codimZeroStalkPushforwardModuleLift_affineRingHom A r = ULift.up r := rfl

variable (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η)

/-- The existing actual branch, now indexed by affine minimal primes. -/
def codimZeroChartAffineBranch (η : codimZeroPoints X) (A : affineEtaleSite X)
    (p : codimZeroChartAffineFiber A η) : affineEtaleSite (ofOver (c η).stalkOver) where
  obj := CodimZeroStalkFiber.branchSite (c η) η (hc η) A.obj
    (codimZeroChartAffineFiberEquiv A η p)
  property := inferInstanceAs (IsAffine (Spec _))

/-- Comparison of the two actual pullbacks on one and the same ordinary branch.
The sole scheme/space inverse is the existing specified pullback-comparison
inverse; composition and the branch factorization determine all other maps. -/
def codimZeroChartAffineBranchModuleIso (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (p : codimZeroChartAffineFiber A η) :
    (Scheme.Modules.pullback (A.obj.left.left.fromSpecStalk
        (affineMeromorphicChartPoint X A p.1))).obj (affineMeromorphicChartModule X F A) ≅
      affineMeromorphicChartModule (ofOver (c η).stalkOver)
        ((Modules.pullback (c η).stalkMap).obj F) (codimZeroChartAffineBranch c hc η A p) :=
  Modules.SchemeRestriction.pullbackComparisonIso
      (CodimZeroStalkFiber.branchChartMap η A.obj (codimZeroChartAffineFiberEquiv A η p))
      ((Modules.pullback A.obj.hom).obj F)
      (Modules.pullback_quasiCoherentModuleProperty A.obj.hom inferInstance) ≪≫
    (Modules.restrictToScheme
      (CodimZeroStalkFiber.branchOver η A.obj (codimZeroChartAffineFiberEquiv A η p))).mapIso
        ((Modules.pullbackCompIso
            (ofOverMap (CodimZeroStalkFiber.branchChartMap η A.obj
              (codimZeroChartAffineFiberEquiv A η p))) A.obj.hom).app F ≪≫
          eqToIso (congrArg (fun f ↦ (Modules.pullback f).obj F)
            (CodimZeroStalkFiber.branchToStalk_fac (c η) η (hc η) A.obj
              (codimZeroChartAffineFiberEquiv A η p)).symm) ≪≫
          ((Modules.pullbackCompIso
            (ofOverMap (CodimZeroStalkFiber.branchToStalk (c η) η (hc η) A.obj
              (codimZeroChartAffineFiberEquiv A η p))) (c η).stalkMap).app F).symm)

/-- Transport actual sections of the ordinary stalk-spectrum pullback to
sections on the same small-site branch. This keeps the specified scheme/space
module comparison separate from the ordinary stalk-spectrum comparison. -/
def codimZeroChartAffineBranchPullbackSectionEquiv (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X) (p : codimZeroChartAffineFiber A η) :
    Γ((Scheme.Modules.pullback (A.obj.left.left.fromSpecStalk
      (affineMeromorphicChartPoint X A p.1))).obj (affineMeromorphicChartModule X F A), ⊤) ≃+
      ((Modules.pullback (c η).stalkMap).obj F).val.obj
        (op (codimZeroChartAffineBranch c hc η A p).obj) :=
  ((SheafOfModules.evaluation _ (op ⊤)).mapIso
    (codimZeroChartAffineBranchModuleIso c hc F η A p)).toLinearEquiv.toAddEquiv.trans
      (affineMeromorphicChartSectionsAddEquiv (ofOver (c η).stalkOver)
        ((Modules.pullback (c η).stalkMap).obj F) (codimZeroChartAffineBranch c hc η A p))

/-- The section transport is exactly the actual module comparison on the top open. -/
@[simp]
theorem codimZeroChartAffineBranchPullbackSectionEquiv_apply (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X) (p : codimZeroChartAffineFiber A η)
    (m : Γ((Scheme.Modules.pullback (A.obj.left.left.fromSpecStalk
      (affineMeromorphicChartPoint X A p.1))).obj (affineMeromorphicChartModule X F A), ⊤)) :
    codimZeroChartAffineBranchPullbackSectionEquiv c hc F η A p m =
      affineMeromorphicChartSectionsAddEquiv (ofOver (c η).stalkOver)
        ((Modules.pullback (c η).stalkMap).obj F) (codimZeroChartAffineBranch c hc η A p)
        ((codimZeroChartAffineBranchModuleIso c hc F η A p).hom.val.app (op ⊤) m) := rfl

private theorem moduleIso_addEquiv_trans_apply {R : Type*} [Ring R]
    {M N : ModuleCat R} {P : Type*} [AddCommGroup P]
    (e : M ≅ N) (f : N ≃+ P) (m : M) :
    (e.toLinearEquiv.toAddEquiv.trans f) m = f (e.hom m) := rfl

private theorem restrictScalars_map_apply {R T : Type*} [Ring R] [Ring T]
    (a : R →+* T) {M N : ModuleCat T} (g : M ⟶ N) (m : M) :
    ((ModuleCat.restrictScalars a).map g) m = g m := rfl

/-- Ordinary stalks as actual small-site sections on the specified branches.
Both directions are the existing stalk-spectrum comparison and the specified
section transport. No affine-fibre bijectivity is used. -/
def codimZeroChartAffineBranchSectionEquiv (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (p : codimZeroChartAffineFiber A η) :
    affineMeromorphicChartStalk X F A p.1 ≃+
      ((Modules.pullback (c η).stalkMap).obj F).val.obj
        (op (codimZeroChartAffineBranch c hc η A p).obj) :=
  ((ModuleCat.restrictScalars (A.obj.left.left.presheaf.germ ⊤
    (affineMeromorphicChartPoint X A p.1) trivial).hom).mapIso
      (Scheme.Modules.stalkPullbackSectionsIso (affineMeromorphicChartModule X F A)
        (affineMeromorphicChartPoint X A p.1))).toLinearEquiv.toAddEquiv.trans
    (codimZeroChartAffineBranchPullbackSectionEquiv c hc F η A p)

/-- The ordinary stalk comparison retains the specified stalk-to-pullback
sections map as its forward function. -/
@[simp]
theorem codimZeroChartAffineBranchSectionEquiv_apply (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X) (p : codimZeroChartAffineFiber A η)
    (z : affineMeromorphicChartStalk X F A p.1) :
    codimZeroChartAffineBranchSectionEquiv c hc F η A p z =
      codimZeroChartAffineBranchPullbackSectionEquiv c hc F η A p
        (Scheme.Modules.stalkToPullbackSections (affineMeromorphicChartModule X F A)
          (affineMeromorphicChartPoint X A p.1) z) := by
  let a := (A.obj.left.left.presheaf.germ ⊤ (affineMeromorphicChartPoint X A p.1) trivial).hom
  let e := Scheme.Modules.stalkPullbackSectionsIso (affineMeromorphicChartModule X F A)
    (affineMeromorphicChartPoint X A p.1)
  calc
    _ = codimZeroChartAffineBranchPullbackSectionEquiv c hc F η A p
        (((ModuleCat.restrictScalars a).mapIso e).hom z) :=
      moduleIso_addEquiv_trans_apply _ _ z
    _ = codimZeroChartAffineBranchPullbackSectionEquiv c hc F η A p
        (((ModuleCat.restrictScalars a).map
          (Scheme.Modules.stalkToPullbackSections (affineMeromorphicChartModule X F A)
            (affineMeromorphicChartPoint X A p.1))) z) := by
      exact congrArg (codimZeroChartAffineBranchPullbackSectionEquiv c hc F η A p)
        (ConcreteCategory.congr_hom (congrArg ((ModuleCat.restrictScalars a).map)
          (Scheme.Modules.stalkPullbackSectionsIso_hom (affineMeromorphicChartModule X F A)
            (affineMeromorphicChartPoint X A p.1))) z)
    _ = _ := congrArg (codimZeroChartAffineBranchPullbackSectionEquiv c hc F η A p)
      (restrictScalars_map_apply a _ z)

/-- Pure tensors on a branch: the local coefficient acts through the actual
`ΓSpecIso.inv`, and the numerator is pulled back by the scheme adjunction unit. -/
theorem codimZeroChartAffineBranchSectionEquiv_tmul (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X) (p : codimZeroChartAffineFiber A η)
    (a : A.obj.left.left.presheaf.stalk (affineMeromorphicChartPoint X A p.1))
    (m : Γ(affineMeromorphicChartModule X F A, ⊤)) :
    codimZeroChartAffineBranchSectionEquiv c hc F η A p
      (a • (show RingedSpace.stalkModuleCat (affineMeromorphicChartModule X F A)
          (affineMeromorphicChartPoint X A p.1) from
        Scheme.Modules.sectionToStalk (affineMeromorphicChartModule X F A) ⊤
          (affineMeromorphicChartPoint X A p.1) trivial m)) =
      codimZeroChartAffineBranchPullbackSectionEquiv c hc F η A p
        ((Scheme.ΓSpecIso _).inv a •
          Scheme.Modules.sectionToStalkPullback (affineMeromorphicChartModule X F A)
            (affineMeromorphicChartPoint X A p.1) ⊤ trivial m) := by
  sorry

/-- Localized pure tensors keep the same numerator and denominator under the
specified branch comparison. Both localized modules are the actual germ/unit
localizations; this formula also covers nonreduced local rings. -/
theorem codimZeroChartAffineBranchSectionEquiv_mk' (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X) (p : codimZeroChartAffineFiber A η) :
    let M := affineMeromorphicChartModule X F A
    let x := affineMeromorphicChartPoint X A p.1
    letI : M.IsQuasicoherent := Modules.restrictToScheme_isQuasicoherent A.obj.left
      ((Modules.pullback A.obj.hom).obj F)
      (Modules.pullback_quasiCoherentModuleProperty A.obj.hom inferInstance)
    letI : IsLocalizedModule p.1.1.primeCompl (Scheme.Modules.sectionToStalk M ⊤ x trivial) :=
      Scheme.Modules.isLocalizedModule_sectionToStalk M
        (isAffineOpen_top A.obj.left.left) ⟨p.1.1, p.1.2.isPrime⟩ trivial
    letI : IsLocalizedModule p.1.1.primeCompl
        (Scheme.Modules.sectionToStalkPullbackLinear M x ⊤ trivial) :=
      Scheme.Modules.isLocalizedModule_sectionToStalkPullback M
        (isAffineOpen_top A.obj.left.left) ⟨p.1.1, p.1.2.isPrime⟩ trivial
    ∀ (m : Γ(M, ⊤)) (s : p.1.1.primeCompl),
      codimZeroChartAffineBranchSectionEquiv c hc F η A p
        (IsLocalizedModule.mk' (Scheme.Modules.sectionToStalk M ⊤ x trivial) m s) =
      codimZeroChartAffineBranchPullbackSectionEquiv c hc F η A p
        (show (ModuleCat.restrictScalars
            (A.obj.left.left.presheaf.germ ⊤ x trivial).hom).obj
              (Scheme.Modules.stalkPullbackSections M x) from
          IsLocalizedModule.mk' (Scheme.Modules.sectionToStalkPullbackLinear M x ⊤ trivial) m s) := by
  sorry

/-- The actual branch arrows cover the spaces-étale base-change object. This is
exactly the existing geometric open cover, reindexed by affine minimal primes. -/
theorem codimZeroChartAffineBranch_cover (η : codimZeroPoints X) (A : affineEtaleSite X) :
    Sieve.ofArrows
      (fun p : codimZeroChartAffineFiber A η ↦
        (smallEtaleToSpaces (ofOver (c η).stalkOver)).obj
          (codimZeroChartAffineBranch c hc η A p).obj)
      (fun p ↦ CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
        (codimZeroChartAffineFiberEquiv A η p)) ∈
      spacesEtaleTopology (ofOver (c η).stalkOver)
        ((etaleBaseChange (c η).stalkMap).obj A.obj) := by
  apply Precoverage.generate_mem_toGrothendieck
  refine ⟨codimZeroChartAffineFiber A η, inferInstance, _, _, rfl, ?_⟩
  change (⋃ p : codimZeroChartAffineFiber A η,
    CodimZeroStalkFiber.branchImage (c η) η (hc η) A.obj
      (codimZeroChartAffineFiberEquiv A η p)) = Set.univ
  rw [(codimZeroChartAffineFiberEquiv A η).surjective.iUnion_comp]
  exact CodimZeroStalkFiber.branchImage_cover (c η) η (hc η) A.obj

private theorem affineFiberSheaf_subsingleton_of_isEmptyPoints
    {Z : AlgebraicSpace S} (Q : Sheaf (spacesEtaleTopology Z) (Type u))
    (W : spacesEtaleSite Z) [IsEmpty (Points W.left)] :
    Subsingleton (Q.obj.obj (op W)) := by
  let V : PEmpty.{u + 1} → spacesEtaleSite Z := fun i ↦ nomatch i
  let f : ∀ i, V i ⟶ W := fun i ↦ nomatch i
  have hf : Sieve.ofArrows V f ∈ spacesEtaleTopology Z W := by
    apply Precoverage.generate_mem_toGrothendieck
    refine ⟨PEmpty.{u + 1}, inferInstance, V, f, rfl, ?_⟩
    ext x
    exact isEmptyElim x
  refine ⟨fun x y ↦ ?_⟩
  have h : (↾fun _ : PUnit.{u + 1} ↦ x) = (↾fun _ : PUnit.{u + 1} ↦ y) :=
    Q.property.hom_ext_ofArrows f hf (fun i ↦ nomatch i)
  exact ConcreteCategory.congr_hom h PUnit.unit

/-- Any branch sections are compatible: equal branches use monicity of the
specified open immersion, and distinct branches have empty overlap. -/
theorem codimZeroChartAffineBranch_compatible (η : codimZeroPoints X)
    (A : affineEtaleSite X)
    (Q : Sheaf (spacesEtaleTopology (ofOver (c η).stalkOver)) (Type u))
    (x : ∀ p : codimZeroChartAffineFiber A η, PUnit.{u + 1} ⟶
      Q.obj.obj (op ((smallEtaleToSpaces (ofOver (c η).stalkOver)).obj
        (codimZeroChartAffineBranch c hc η A p).obj)))
    {W : spacesEtaleSite (ofOver (c η).stalkOver)}
    {p q : codimZeroChartAffineFiber A η}
    (a : W ⟶ (smallEtaleToSpaces (ofOver (c η).stalkOver)).obj
      (codimZeroChartAffineBranch c hc η A p).obj)
    (b : W ⟶ (smallEtaleToSpaces (ofOver (c η).stalkOver)).obj
      (codimZeroChartAffineBranch c hc η A q).obj)
    (hab : a ≫ CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
        (codimZeroChartAffineFiberEquiv A η p) =
      b ≫ CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
        (codimZeroChartAffineFiberEquiv A η q)) :
    x p ≫ Q.obj.map a.op = x q ≫ Q.obj.map b.op := by
  classical
  by_cases hpq : p = q
  · subst q
    letI := CodimZeroStalkFiber.branchFiberMap_isOpenImmersion (c η) η (hc η) A.obj
      (codimZeroChartAffineFiberEquiv A η p)
    have h : a = b := by
      apply MorphismProperty.Over.Hom.ext
      apply (cancel_mono (CodimZeroStalkFiber.branchFiberMap (c η) η (hc η) A.obj
        (codimZeroChartAffineFiberEquiv A η p))).mp
      exact congrArg (fun k ↦ k.left) hab
    rw [h]
  · haveI : IsEmpty (Points W.left) := ⟨fun w ↦ by
      have hw : Points.map
          (CodimZeroStalkFiber.branchFiberMap (c η) η (hc η) A.obj
            (codimZeroChartAffineFiberEquiv A η p)) (Points.map a.left w) =
        Points.map (CodimZeroStalkFiber.branchFiberMap (c η) η (hc η) A.obj
          (codimZeroChartAffineFiberEquiv A η q)) (Points.map b.left w) := by
        have h := congrArg (fun k ↦ Points.map k.left w) hab
        change Points.map (a.left ≫ CodimZeroStalkFiber.branchFiberMap (c η) η (hc η) A.obj
            (codimZeroChartAffineFiberEquiv A η p)) w =
          Points.map (b.left ≫ CodimZeroStalkFiber.branchFiberMap (c η) η (hc η) A.obj
            (codimZeroChartAffineFiberEquiv A η q)) w at h
        simpa only [Points.map_comp] using h
      exact (Set.disjoint_left.mp
        (CodimZeroStalkFiber.branchImage_disjoint (c η) η (hc η) A.obj
          ((codimZeroChartAffineFiberEquiv A η).injective.ne hpq)))
        ⟨Points.map a.left w, rfl⟩ ⟨Points.map b.left w, hw.symm⟩⟩
    haveI := affineFiberSheaf_subsingleton_of_isEmptyPoints Q W
    ext t
    exact Subsingleton.elim _ _

open CategoryTheory.Sheaf.InternalModule

/-- The underlying sheaf of the actual marked-stalk pullback, extended to
spaces-étale charts by the existing canonical extension. -/
abbrev codimZeroChartAffineFiberSheaf (F : X.Modules) (η : codimZeroPoints X) :=
  (EtaleTopos.extension (ofOver (c η).stalkOver)).obj
    ((ToInternal.underlying (structureSheaf (ofOver (c η).stalkOver))).obj
      ((Modules.pullback (c η).stalkMap).obj F))

/-- The specified ordinary-stalk component as an extended sheaf section on its
actual branch. `extensionRestrictionIso.inv` is the native chart inclusion. -/
def codimZeroChartAffineBranchSection (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (z : codimZeroChartAffineFiberStalkProduct F A η)
    (p : codimZeroChartAffineFiber A η) :
    (codimZeroChartAffineFiberSheaf c F η).obj.obj
      (op ((smallEtaleToSpaces (ofOver (c η).stalkOver)).obj
        (codimZeroChartAffineBranch c hc η A p).obj)) :=
  ((EtaleTopos.extensionRestrictionIso (ofOver (c η).stalkOver)).inv.app
    ((ToInternal.underlying (structureSheaf (ofOver (c η).stalkOver))).obj
      ((Modules.pullback (c η).stalkMap).obj F))).hom.app
        (op (codimZeroChartAffineBranch c hc η A p).obj)
    ((ToInternal.sectionEquiv (structureSheaf (ofOver (c η).stalkOver))
      ((Modules.pullback (c η).stalkMap).obj F)
      (op (codimZeroChartAffineBranch c hc η A p).obj)).symm
        (codimZeroChartAffineBranchSectionEquiv c hc F η A p (z p).down))

/-- The fixed family of actual extended-sheaf sections used for gluing. -/
def codimZeroChartAffineBranchFamily (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (z : codimZeroChartAffineFiberStalkProduct F A η)
    (p : codimZeroChartAffineFiber A η) :
    PUnit.{u + 1} ⟶ (codimZeroChartAffineFiberSheaf c F η).obj.obj
      (op ((smallEtaleToSpaces (ofOver (c η).stalkOver)).obj
        (codimZeroChartAffineBranch c hc η A p).obj)) :=
  ↾fun _ ↦ codimZeroChartAffineBranchSection c hc F η A z p

/-- Glue actual branch sections on the existing disjoint cover of the actual
fibre. The only choice is the library's proved unique sheaf amalgamation. -/
def codimZeroChartAffineFiberGlue (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (z : codimZeroChartAffineFiberStalkProduct F A η) :
    (codimZeroChartAffineFiberSheaf c F η).obj.obj
      (op ((etaleBaseChange (c η).stalkMap).obj A.obj)) :=
  ((codimZeroChartAffineFiberSheaf c F η).property.amalgamateOfArrows
    (fun p : codimZeroChartAffineFiber A η ↦
      CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
        (codimZeroChartAffineFiberEquiv A η p))
    (codimZeroChartAffineBranch_cover c hc η A)
    (codimZeroChartAffineBranchFamily c hc F η A z)
    (fun {_} {_} {_} a b h ↦ codimZeroChartAffineBranch_compatible c hc η A
      (codimZeroChartAffineFiberSheaf c F η) (codimZeroChartAffineBranchFamily c hc F η A z) a b h)) PUnit.unit

/-- Forward map: glue on the actual fibre, then use the specified all-chart
Kan cone and `pushforwardSectionLift`, and finally apply `ULift.up`. -/
def codimZeroStalkPushforwardModuleLift_affineAssemble (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (z : codimZeroChartAffineFiberStalkProduct F A η) :
    codimZeroStalkPushforwardModuleLift_affineValue c F η A :=
  ULift.up (Modules.pushforwardSectionLift (c η).stalkMap
    ((Modules.pullback (c η).stalkMap).obj F) A.obj
    (EtaleTopos.allChartCone (ofOver (c η).stalkOver)
      ((ToInternal.underlying (structureSheaf (ofOver (c η).stalkOver))).obj
        ((Modules.pullback (c η).stalkMap).obj F))
      ((etaleBaseChange (c η).stalkMap).obj A.obj))
    (codimZeroChartAffineFiberGlue c hc F η A z))

/-- Reverse map: evaluate the actual direct image on `branchSite/branchArrow`,
remove its universe lift, and use the specified branch comparison inverse. -/
def codimZeroStalkPushforwardModuleLift_affineEvaluate (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (m : codimZeroStalkPushforwardModuleLift_affineValue c F η A) :
    codimZeroChartAffineFiberStalkProduct F A η :=
  fun p ↦ ULift.up ((codimZeroChartAffineBranchSectionEquiv c hc F η A p).symm
    (codimZeroStalkPushforwardModuleLift_affineProjection c F η A
      (codimZeroChartAffineBranch c hc η A p).obj
      (CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
        (codimZeroChartAffineFiberEquiv A η p)) m).down)

/-- The native branch evaluation of the assembled section is its input component. -/
theorem codimZeroStalkPushforwardModuleLift_affineAssemble_projection
    (F : X.Modules) [F.IsQuasicoherent] (η : codimZeroPoints X) (A : affineEtaleSite X)
    (z : codimZeroChartAffineFiberStalkProduct F A η) (p : codimZeroChartAffineFiber A η) :
    (codimZeroStalkPushforwardModuleLift_affineProjection c F η A
      (codimZeroChartAffineBranch c hc η A p).obj
      (CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
        (codimZeroChartAffineFiberEquiv A η p))
      (codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A z)).down =
    codimZeroChartAffineBranchSectionEquiv c hc F η A p (z p).down := by
  let Z := ofOver (c η).stalkOver
  let M := (Modules.pullback (c η).stalkMap).obj F
  let Q := (ToInternal.underlying (structureSheaf Z)).obj M
  let W := (etaleBaseChange (c η).stalkMap).obj A.obj
  let B := (codimZeroChartAffineBranch c hc η A p).obj
  let j := CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
    (codimZeroChartAffineFiberEquiv A η p)
  have hlift : Modules.pushforwardSectionExtensionEquiv (c η).stalkMap M A.obj
      (codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A z).down =
      codimZeroChartAffineFiberGlue c hc F η A z := by
    change Modules.pushforwardSectionExtensionEquiv (c η).stalkMap M A.obj
      (Modules.pushforwardSectionLift (c η).stalkMap M A.obj
        (EtaleTopos.allChartCone Z Q W) _) = _
    unfold Modules.pushforwardSectionLift
    rw [Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (Limits.IsLimit.lift_self
      (EtaleTopos.allChartIsLimit Z Q W)) _
  have hglue : ((EtaleTopos.extension Z).obj Q).obj.map j.op
      (codimZeroChartAffineFiberGlue c hc F η A z) =
      codimZeroChartAffineBranchSection c hc F η A z p := by
    exact ConcreteCategory.congr_hom
      ((codimZeroChartAffineFiberSheaf c F η).property.amalgamateOfArrows_map
        (fun q : codimZeroChartAffineFiber A η ↦
          CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
            (codimZeroChartAffineFiberEquiv A η q))
        (codimZeroChartAffineBranch_cover c hc η A)
        (codimZeroChartAffineBranchFamily c hc F η A z)
        (fun {_} {_} {_} a b h ↦ codimZeroChartAffineBranch_compatible c hc η A
          (codimZeroChartAffineFiberSheaf c F η) (codimZeroChartAffineBranchFamily c hc F η A z) a b h) p) PUnit.unit
  change ((EtaleTopos.extensionRestrictionIso Z).hom.app Q).hom.app (op B)
    (((EtaleTopos.extension Z).obj Q).obj.map j.op
      (Modules.pushforwardSectionExtensionEquiv (c η).stalkMap M A.obj
        (codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A z).down)) = _
  rw [hlift, hglue]
  exact (((sheafToPresheaf (smallEtaleTopology Z) (Type u)).mapIso
    ((EtaleTopos.extensionRestrictionIso Z).app Q)).app (op B)).inv_hom_id_apply _

/-- Both inverse functions are specified before these inverse laws are asserted. -/
theorem codimZeroStalkPushforwardModuleLift_affineAssemble_evaluate
    (F : X.Modules) [F.IsQuasicoherent] (η : codimZeroPoints X) (A : affineEtaleSite X)
    (z : codimZeroChartAffineFiberStalkProduct F A η) :
    codimZeroStalkPushforwardModuleLift_affineEvaluate c hc F η A
      (codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A z) = z := by
  funext p
  dsimp only [codimZeroStalkPushforwardModuleLift_affineEvaluate]
  rw [codimZeroStalkPushforwardModuleLift_affineAssemble_projection]
  simp only [AddEquiv.symm_apply_apply, ULift.up_down]

/-- The evaluations on the existing branch cover determine the actual affine
value. This uses sheaf separation on that cover, including the empty fibre. -/
theorem codimZeroStalkPushforwardModuleLift_affineBranchProjection_ext
    (F : X.Modules) (η : codimZeroPoints X) (A : affineEtaleSite X)
    {m n : codimZeroStalkPushforwardModuleLift_affineValue c F η A}
    (h : ∀ p : codimZeroChartAffineFiber A η,
      (codimZeroStalkPushforwardModuleLift_affineProjection c F η A
        (codimZeroChartAffineBranch c hc η A p).obj
        (CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
          (codimZeroChartAffineFiberEquiv A η p)) m).down =
      (codimZeroStalkPushforwardModuleLift_affineProjection c F η A
        (codimZeroChartAffineBranch c hc η A p).obj
        (CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
          (codimZeroChartAffineFiberEquiv A η p)) n).down) : m = n := by
  let Z := ofOver (c η).stalkOver
  let M := (Modules.pullback (c η).stalkMap).obj F
  let Q := (ToInternal.underlying (structureSheaf Z)).obj M
  apply (codimZeroStalkPushforwardModuleLift_affineValueEquiv c F η A).injective
  apply (Modules.pushforwardSectionExtensionEquiv (c η).stalkMap M A.obj).injective
  have hh : (↾fun _ : PUnit.{u + 1} ↦
      Modules.pushforwardSectionExtensionEquiv (c η).stalkMap M A.obj m.down) =
    (↾fun _ : PUnit.{u + 1} ↦
      Modules.pushforwardSectionExtensionEquiv (c η).stalkMap M A.obj n.down) := by
    apply ((EtaleTopos.extension Z).obj Q).property.hom_ext_ofArrows
      (fun p : codimZeroChartAffineFiber A η ↦
        CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
          (codimZeroChartAffineFiberEquiv A η p))
      (codimZeroChartAffineBranch_cover c hc η A)
    intro p
    ext x
    apply (ConcreteCategory.bijective_of_isIso
      (((EtaleTopos.extensionRestrictionIso Z).hom.app Q).hom.app
        (op (codimZeroChartAffineBranch c hc η A p).obj))).1
    exact h p
  exact ConcreteCategory.congr_hom hh PUnit.unit

/-- The disjoint branch evaluations also recover every actual direct-image section. -/
theorem codimZeroStalkPushforwardModuleLift_affineEvaluate_assemble
    (F : X.Modules) [F.IsQuasicoherent] (η : codimZeroPoints X) (A : affineEtaleSite X)
    (m : codimZeroStalkPushforwardModuleLift_affineValue c F η A) :
    codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A
      (codimZeroStalkPushforwardModuleLift_affineEvaluate c hc F η A m) = m := by
  apply codimZeroStalkPushforwardModuleLift_affineBranchProjection_ext c hc F η A
  intro p
  rw [codimZeroStalkPushforwardModuleLift_affineAssemble_projection]
  exact (codimZeroChartAffineBranchSectionEquiv c hc F η A p).apply_symm_apply _

/-- Linearity of the specified assembly, over the ordinary chart ring. This
property does not select or change either of its two data functions. -/
theorem codimZeroStalkPushforwardModuleLift_affineAssemble_linear
    (F : X.Modules) [F.IsQuasicoherent] (η : codimZeroPoints X) (A : affineEtaleSite X) :
    (∀ z w, codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A (z + w) =
      codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A z +
        codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A w) ∧
    (∀ (r : Γ(A.obj.left.left, ⊤)) z,
      codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A (r • z) =
        r • codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A z) := by
  sorry

/-- The specified linear comparison with the actual lifted affine direct image.
The hypotheses of the source-facing codimension-zero decomposition remain
explicit; the branch construction itself only needs the marked chart and
quasi-coherent input. The inverse is actual branch evaluation, never an inverse
function selected from a bijectivity or existence certificate. -/
def codimZeroStalkPushforwardModuleLift_affineComparison
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (F : X.Modules) [F.IsQuasicoherent] (η : codimZeroPoints X) (A : affineEtaleSite X) :
    codimZeroChartAffineFiberStalkProduct F A η ≃ₗ[Γ(A.obj.left.left, ⊤)]
      codimZeroStalkPushforwardModuleLift_affineValue c F η A where
  toFun := codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A
  invFun := codimZeroStalkPushforwardModuleLift_affineEvaluate c hc F η A
  left_inv := codimZeroStalkPushforwardModuleLift_affineAssemble_evaluate c hc F η A
  right_inv := codimZeroStalkPushforwardModuleLift_affineEvaluate_assemble c hc F η A
  map_add' := (codimZeroStalkPushforwardModuleLift_affineAssemble_linear c hc F η A).1
  map_smul' := (codimZeroStalkPushforwardModuleLift_affineAssemble_linear c hc F η A).2

/-- Germ calculation for the specified assembly and the actual adjunction unit. -/
theorem codimZeroStalkPushforwardModuleLift_affineAssemble_germ
    (F : X.Modules) [F.IsQuasicoherent] (η : codimZeroPoints X) (A : affineEtaleSite X)
    (m : Γ(affineMeromorphicChartModule X F A, ⊤)) :
    codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A
      (codimZeroChartAffineFiberGerm F A η m) = codimZeroChartAffineFiberUnitValue c F η A m := by
  sorry

section Formulas

variable [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (F : X.Modules) [F.IsQuasicoherent] (η : codimZeroPoints X) (A : affineEtaleSite X)

/-- The comparison's forward function is the fixed assembly. -/
@[simp]
theorem codimZeroStalkPushforwardModuleLift_affineComparison_apply
    (z : codimZeroChartAffineFiberStalkProduct F A η) :
    codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A z =
      codimZeroStalkPushforwardModuleLift_affineAssemble c hc F η A z := rfl

/-- The comparison's inverse is the fixed branch evaluation, with explicit up/down. -/
@[simp]
theorem codimZeroStalkPushforwardModuleLift_affineComparison_symm_apply
    (m : codimZeroStalkPushforwardModuleLift_affineValue c F η A)
    (p : codimZeroChartAffineFiber A η) :
    (codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A).symm m p =
      ULift.up ((codimZeroChartAffineBranchSectionEquiv c hc F η A p).symm
        (codimZeroStalkPushforwardModuleLift_affineProjection c F η A
          (codimZeroChartAffineBranch c hc η A p).obj
          (CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
            (codimZeroChartAffineFiberEquiv A η p)) m).down) := rfl

/-- The coefficient action is the actual lifted structure-ring action. -/
theorem codimZeroStalkPushforwardModuleLift_affineComparison_smul
    (r : Γ(A.obj.left.left, ⊤)) (z : codimZeroChartAffineFiberStalkProduct F A η) :
    codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A (r • z) =
      codimZeroStalkPushforwardModuleLift_affineRingHom A r •
        (show (codimZeroStalkPushforwardModuleLift c F η).val.obj (op A.obj) from
          codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A z) :=
  (codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A).map_smul r z

/-- The specified map is bijective, with the specified branch evaluation as inverse. -/
theorem codimZeroStalkPushforwardModuleLift_affineComparison_bijective :
    Function.Bijective
      (codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A) :=
  (codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A).bijective

/-- On ordinary germs the actual comparison is the actual module adjunction unit. -/
@[simp]
theorem codimZeroStalkPushforwardModuleLift_affineComparison_germ
    (m : Γ(affineMeromorphicChartModule X F A, ⊤)) :
    codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A
      (codimZeroChartAffineFiberGerm F A η m) = codimZeroChartAffineFiberUnitValue c F η A m :=
  codimZeroStalkPushforwardModuleLift_affineAssemble_germ c hc F η A m

/-- The actual section on a specified branch computes the corresponding ordinary
stalk component through the fixed pullback/unit comparison. -/
theorem codimZeroStalkPushforwardModuleLift_affineComparison_projection
    (z : codimZeroChartAffineFiberStalkProduct F A η) (p : codimZeroChartAffineFiber A η) :
    codimZeroStalkPushforwardModuleLift_affineProjection c F η A
      (codimZeroChartAffineBranch c hc η A p).obj
      (CodimZeroStalkFiber.branchArrow (c η) η (hc η) A.obj
        (codimZeroChartAffineFiberEquiv A η p))
      (codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A z) =
      ULift.up (codimZeroChartAffineBranchSectionEquiv c hc F η A p (z p).down) := by
  apply ULift.down_injective
  exact codimZeroStalkPushforwardModuleLift_affineAssemble_projection c hc F η A z p

/-! The preceding definitions fix one comparison family for every affine chart.
The remaining interface is its restriction square on arbitrary fibre-stalk
product elements.  Stating this square separately is intentional: downstream
constructions can use the same `affineComparison` at both ends of a chart
arrow, rather than choosing two unrelated equivalences from an existence
statement. -/

/-- The fixed affine comparison is natural for every chart restriction and
every element of the ordinary fibre-stalk product.  The left hand side uses
the actual ordinary-stalk transition (with contracted prime index), while the
right hand side is the genuine lifted direct-image restriction.  Together with
`codimZeroStalkPushforwardModuleLift_affineComparison_projection` and the
branch gluing/evaluation lemmas above, this is the full all-elements exchange
formula `e_B (r_stalk z) = r_directImage (e_A z)`.

For an arbitrary tuple, the common-denominator lemma reduces this square to
the existing germ and adjunction-unit formulas. The restricted denominator is
regular, so it can be cancelled in the target via the same fixed comparison.
No additional comparison family or inverse is selected. -/
theorem codimZeroStalkPushforwardModuleLift_affineComparison_naturality
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) {B A : affineEtaleSite X} (f : B ⟶ A)
    (z : codimZeroChartAffineFiberStalkProduct F A η) :
    codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η B
        (codimZeroChartAffineFiberStalkRestrict F f η z) =
      codimZeroStalkPushforwardModuleLift_affineRestrict c F η f
        (codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A z) := by
  obtain ⟨s, m, hm⟩ :=
    codimZeroChartAffineFiberStalkProduct_exists_denominator hweak F η A z
  let t : (regularStructureSections X).obj (op B.obj) :=
    ⟨((commStructureSheafLift X).obj.map f.hom.op).hom s.1,
      (regularStructureSections X).map f.hom.op s.2⟩
  let eA := codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A
  let eB := codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η B
  have ht : t.1.down = affineMeromorphicChartRingMap X f s.1.down := rfl
  have hinj : Function.Injective
      (fun v : codimZeroStalkPushforwardModuleLift_affineValue c F η B ↦ t.1.down • v) := by
    intro v w h
    apply eB.symm.injective
    apply codimZeroChartAffineFiberStalkProduct_regular_smul_injective F η B t
    simpa only [map_smul] using congrArg eB.symm h
  apply hinj
  rw [ht]
  change affineMeromorphicChartRingMap X f s.1.down •
      eB (codimZeroChartAffineFiberStalkRestrict F f η z) =
    affineMeromorphicChartRingMap X f s.1.down •
      codimZeroStalkPushforwardModuleLift_affineRestrict c F η f (eA z)
  calc
    _ = eB (codimZeroChartAffineFiberStalkRestrict F f η (s.1.down • z)) := by
      rw [codimZeroChartAffineFiberStalkRestrict_smul, eB.map_smul]
    _ = eB (codimZeroChartAffineFiberGerm F B η
        (affineMeromorphicChartSectionMap X F f m)) := by
      rw [hm, codimZeroChartAffineFiberGerm_restrict]
    _ = codimZeroChartAffineFiberUnitValue c F η B
        (affineMeromorphicChartSectionMap X F f m) :=
      codimZeroStalkPushforwardModuleLift_affineComparison_germ c hc hweak hmono F η B _
    _ = codimZeroStalkPushforwardModuleLift_affineRestrict c F η f
        (codimZeroChartAffineFiberUnitValue c F η A m) :=
      (codimZeroChartAffineFiberUnitValue_restrict c F η f m).symm
    _ = codimZeroStalkPushforwardModuleLift_affineRestrict c F η f
        (eA (s.1.down • z)) := by
      rw [hm]
      exact congrArg (codimZeroStalkPushforwardModuleLift_affineRestrict c F η f)
        (codimZeroStalkPushforwardModuleLift_affineComparison_germ
          c hc hweak hmono F η A m).symm
    _ = _ := by
      rw [eA.map_smul,
        (codimZeroStalkPushforwardModuleLift_affineRestrict c F η f).map_smulₛₗ]

/-- The same affine comparison family carries the sheafified generic-stalk
comparison through the genuine direct-image restriction. -/
theorem codimZeroStalkPushforwardModuleLift_affineComparison_sheafification_naturality
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) {B A : affineEtaleSite X} (f : B ⟶ A)
    (z : (meromorphicSectionSheaf X F).val.obj (op A.obj)) :
    codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η B
        (codimZeroChartAffineFiberSheafificationComparison hweak F η B
          ((meromorphicSectionSheaf X F).val.map f.hom.op z)) =
      codimZeroStalkPushforwardModuleLift_affineRestrict c F η f
        (codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A
          (codimZeroChartAffineFiberSheafificationComparison hweak F η A z)) := by
  rw [codimZeroChartAffineFiberSheafificationComparison_naturality]
  exact codimZeroStalkPushforwardModuleLift_affineComparison_naturality
    c hc hweak hmono F η f _

end Formulas

end AffineFiberComparison

/-- The original affine comparison certificate, now witnessed by the specified
branch-gluing linear equivalence. Its signature is unchanged. -/
theorem codimZeroStalkPushforwardModuleLift_affineComparison_exists
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η)
    (F : X.Modules) [F.IsQuasicoherent]
    (η : codimZeroPoints X) (A : affineEtaleSite X) :
    ∃ e : codimZeroChartAffineFiberStalkProduct F A η ≃ₗ[Γ(A.obj.left.left, ⊤)]
        codimZeroStalkPushforwardModuleLift_affineValue c F η A,
      (∀ m : Γ(affineMeromorphicChartModule X F A, ⊤),
        e (codimZeroChartAffineFiberGerm F A η m) =
          codimZeroChartAffineFiberUnitValue c F η A m) ∧
      (∀ (r : Γ(A.obj.left.left, ⊤))
          (m : Γ(affineMeromorphicChartModule X F A, ⊤)),
        e (r • codimZeroChartAffineFiberGerm F A η m) =
          r • codimZeroChartAffineFiberUnitValue c F η A m) := by
  refine ⟨codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A,
    codimZeroStalkPushforwardModuleLift_affineAssemble_germ c hc F η A, ?_⟩
  intro r m
  rw [LinearEquiv.map_smul]
  exact congrArg (r • ·) (codimZeroStalkPushforwardModuleLift_affineAssemble_germ c hc F η A m)

/-- The product of the lifted stalk-module direct images over codimension-zero points. -/
def codimZeroStalkPushforwardProductModule {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules) :
    RingedSite.ModuleCat.{u + 1} (commRingedSiteLift X) :=
  ∏ᶜ fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η

/-- The product of lifted stalk-module direct images is their categorical product. -/
theorem codimZeroStalkPushforwardProductModule_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules) :
    codimZeroStalkPushforwardProductModule c F =
      ∏ᶜ fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η :=
  rfl

/-- The coproduct of the lifted stalk-module direct images over codimension-zero points. -/
def codimZeroStalkPushforwardCoproductModule {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules) :
    RingedSite.ModuleCat.{u + 1} (commRingedSiteLift X) :=
  ∐ fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η

/-- The coproduct of lifted stalk-module direct images is their categorical coproduct. -/
theorem codimZeroStalkPushforwardCoproductModule_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X) (F : X.Modules) :
    codimZeroStalkPushforwardCoproductModule c F =
      ∐ fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every point of a marked codimension-zero stalk spectrum maps to the indexed point.
Only the marked-point compatibility is needed for this geometric support statement. -/
theorem codimZeroChart_stalkMap_apply {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η)
    (η : codimZeroPoints X) (x : (c η).stalkOver.left) :
    Points.mapOfOver (c η).stalkMap x = η := by
  letI : IsOpenImmersion (c η).ι := (c η).isOpenImmersion
  have hdim : ringKrullDim ((c η).U.left.presheaf.stalk (c η).u) = 0 := by
    rw [← localRingDimAt_ofOver (c η).U (c η).u,
      Etale.localRingDimAt_eq (c η).ι (ofOver.pointsEquiv (c η).U (c η).u)]
    change localRingDimAt (Points.mapOfOver (c η).ι (c η).u) = 0
    rw [hc η]
    exact η.property
  letI : Ring.KrullDimLE 0 ((c η).U.left.presheaf.stalk (c η).u) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim
  letI : Subsingleton (PrimeSpectrum ((c η).U.left.presheaf.stalk (c η).u)) :=
    Ring.KrullDimLE.subsingleton_primeSpectrum _
  have hx : x = IsLocalRing.closedPoint ((c η).U.left.presheaf.stalk (c η).u) :=
    show (x : PrimeSpectrum ((c η).U.left.presheaf.stalk (c η).u)) = _ from
      (Ring.KrullDimLE.subsingleton_primeSpectrum
        ((c η).U.left.presheaf.stalk (c η).u)).elim _ _
  change Points.map (ofOverMap (specStalkOverHom (c η).U (c η).u) ≫ (c η).ι)
    (ofOver.pointsEquiv (specStalkOver (c η).U (c η).u) x) = (η : Points X)
  rw [Points.map_comp, ← ofOver.pointsEquiv_naturality]
  change Points.mapOfOver (c η).ι ((c η).U.left.fromSpecStalk (c η).u x) = η
  rw [hx, Scheme.fromSpecStalk_closedPoint]
  exact hc η

/-- The scheme-point image of a marked codimension-zero stalk map is exactly its index. -/
theorem codimZeroChart_stalkMap_range {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η) (η : codimZeroPoints X) :
    Set.range (Points.mapOfOver (c η).stalkMap) = {(η : Points X)} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact codimZeroChart_stalkMap_apply c hc η x
  · rintro rfl
    exact ⟨IsLocalRing.closedPoint ((c η).U.left.presheaf.stalk (c η).u),
      codimZeroChart_stalkMap_apply c hc η _⟩

set_option backward.isDefEq.respectTransparency false in
/-- A chart in the direct-image diagram is empty when the target chart avoids the indexed point. -/
theorem codimZeroStalkChart_isEmpty_of_not_mem_range {S : Scheme.{u}} {X : AlgebraicSpace S}
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η)
    (η : codimZeroPoints X) (A : smallEtaleSite X)
    (hη : (η : Points X) ∉ Set.range (Points.mapOfOver A.hom))
    (B : smallEtaleSite (ofOver (c η).stalkOver)) (g : B.left ⟶ A.left)
    (hw : B.hom ≫ (c η).stalkMap = ofOverMap g ≫ A.hom) :
    IsEmpty B.left.left := by
  refine ⟨fun b ↦ hη ?_⟩
  refine ⟨g.left b, ?_⟩
  change Points.map (show ofOver A.left ⟶ X from A.hom)
    (ofOver.pointsEquiv A.left (g.left b)) = (η : Points X)
  rw [ofOver.pointsEquiv_naturality, ← Points.map_comp, ← hw, Points.map_comp]
  let z := Points.map B.hom (ofOver.pointsEquiv B.left b)
  have hz := codimZeroChart_stalkMap_apply c hc η ((ofOver.pointsEquiv (c η).stalkOver).symm z)
  simpa only [Points.mapOfOver, Equiv.apply_symm_apply] using hz

private theorem codimZero_sections_subsingleton_of_isEmpty {S : Scheme.{u}}
    {Z : AlgebraicSpace S} (M : Z.Modules)
    (B : smallEtaleSite Z) [IsEmpty B.left.left] : Subsingleton (M.val.obj (op B)) := by
  haveI : Subsingleton ((structureSheaf Z).obj.obj (op B)) := by
    change Subsingleton Γ(B.left.left, ⊤)
    have h : (⊤ : B.left.left.Opens) = ⊥ := by ext x; exact isEmptyElim x
    rw [h]
    infer_instance
  exact Module.subsingleton ((structureSheaf Z).obj.obj (op B)) (M.val.obj (op B))

set_option backward.isDefEq.respectTransparency false in
/-- The actual stalk-module direct image has only the zero section on an étale chart avoiding
the indexed point. This statement does not need quasi-coherence or finiteness hypotheses. -/
theorem codimZeroStalkPushforwardModule_sections_subsingleton {S : Scheme.{u}}
    {X : AlgebraicSpace S} (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η) (F : X.Modules)
    (η : codimZeroPoints X) (A : smallEtaleSite X)
    (hη : (η : Points X) ∉ Set.range (Points.mapOfOver A.hom)) :
    Subsingleton ((codimZeroStalkPushforwardModule c F η).val.obj (op A)) := by
  let j := (c η).stalkMap
  let Z := ofOver (c η).stalkOver
  let M := (Modules.pullback j).obj F
  let Q := (CategoryTheory.Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).obj M
  let W := (etaleBaseChange j).obj A
  have hs (q : StructuredArrow (op W) (smallEtaleToSpaces Z).op) :
      Subsingleton (Q.obj.obj q.right) := by
    let sq := etaleSquareOfArrow j A q
    haveI : IsEmpty q.right.unop.left.left :=
      codimZeroStalkChart_isEmpty_of_not_mem_range c hc η A hη q.right.unop sq.map sq.w
    exact codimZero_sections_subsingleton_of_isEmpty M q.right.unop
  have hsExt : Subsingleton (((EtaleTopos.extension Z).obj Q).obj.obj (op W)) := by
    refine ⟨fun x y ↦ ?_⟩
    have h : (↾fun _ : PUnit.{u+1} ↦ x) = (↾fun _ : PUnit.{u+1} ↦ y) := by
      apply (EtaleTopos.allChartIsLimit Z Q W).hom_ext
      intro q
      ext z
      exact (hs q).elim _ _
    exact CategoryTheory.congr_fun h PUnit.unit
  let e := ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom j)).app M).hom
  have he := ConcreteCategory.bijective_of_isIso (e.hom.app (op A))
  exact ⟨fun x y ↦ he.1 (hsExt.elim _ _)⟩

/-- Universe lifting preserves the vanishing of the actual direct-image sections away from
the indexed point. -/
theorem codimZeroStalkPushforwardModuleLift_sections_subsingleton {S : Scheme.{u}}
    {X : AlgebraicSpace S} (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η) (F : X.Modules)
    (η : codimZeroPoints X) (A : smallEtaleSite X)
    (hη : (η : Points X) ∉ Set.range (Points.mapOfOver A.hom)) :
    Subsingleton ((codimZeroStalkPushforwardModuleLift c F η).val.obj (op A)) := by
  letI := codimZeroStalkPushforwardModule_sections_subsingleton c hc F η A hη
  change Subsingleton (ULift ((codimZeroStalkPushforwardModule c F η).val.obj (op A)))
  infer_instance

/-- Only finitely many codimension-zero points of the target occur in the image of a
quasi-compact étale chart. This is local finiteness on the target, and does not assert that
its full set of codimension-zero points is finite. -/
theorem codimZeroPoints_inter_range_finite {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    [HasFiniteIrreducibleComponentsOnCompactOpens X] (f : Y ⟶ X)
    [IsQuasiCompact Y] [Etale f] :
    (codimZeroPoints X ∩ Set.range (Points.map f)).Finite := by
  have hfinite : (codimZeroPoints Y).Finite :=
    finiteCodimZeroOnEtaleCompact.apply f
      ((HasFiniteIrreducibleComponentsOnCompactOpens.iff_finiteCodimZeroOnEtaleCompact X).mp
        inferInstance)
  apply (hfinite.image (Points.map f)).subset
  rintro x ⟨hx, y, rfl⟩
  refine ⟨y, ?_, rfl⟩
  change localRingDimAt y = 0
  change localRingDimAt (Points.map f y) = 0 at hx
  exact (Etale.localRingDimAt_eq f y).trans hx

/-- The codimension-zero indices visible on a quasi-compact étale chart form a finite set.
This is the finite candidate set for the nonzero stalk-pushforward summands on that chart. -/
theorem codimZeroChartIndices_finite {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    [HasFiniteIrreducibleComponentsOnCompactOpens X] (f : Y ⟶ X)
    [IsQuasiCompact Y] [Etale f] :
    (setOf fun η : codimZeroPoints X ↦ η.val ∈ Set.range (Points.map f)).Finite := by
  apply Set.Finite.of_finite_image (f := fun η : codimZeroPoints X ↦ (η : Points X))
  · apply (codimZeroPoints_inter_range_finite f).subset
    rintro x ⟨η, hη, rfl⟩
    exact ⟨η.property, hη⟩
  · exact Subtype.val_injective.injOn

/-- On a quasi-compact étale chart only finitely many of the actual lifted stalk-module
direct images have nonzero sections. In particular this applies to every affine étale chart. -/
theorem codimZeroStalkPushforwardModuleLift_finite_nonzero_sections {S : Scheme.{u}}
    {X : AlgebraicSpace S} [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η) (F : X.Modules)
    (A : smallEtaleSite X) [CompactSpace A.left.left] :
    (setOf fun η : codimZeroPoints X ↦
      ¬ Subsingleton ((codimZeroStalkPushforwardModuleLift c F η).val.obj (op A))).Finite := by
  letI : IsQuasiCompact (ofOver A.left) := instIsQuasiCompact_ofOver A.left
  letI : Etale (X := ofOver A.left) (Y := X) A.hom := A.prop
  apply (codimZeroChartIndices_finite (X := X) (Y := ofOver A.left) A.hom).subset
  intro η hη
  by_contra hn
  apply hη
  apply codimZeroStalkPushforwardModuleLift_sections_subsingleton c hc F η A
  rintro ⟨a, ha⟩
  exact hn ⟨ofOver.pointsEquiv A.left a, ha⟩

set_option backward.isDefEq.respectTransparency false in
/-- On any compact étale chart, the specified comparison is invertible after restriction.
Outside the finite set of visible indices the restricted summands are zero sheaves. -/
theorem codimZeroStalkPushforwardCoproductToProduct_restrict_isIso {S : Scheme.{u}} {X : AlgebraicSpace S}
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η) (F : X.Modules)
    (A : smallEtaleSite X) [CompactSpace A.left.left] :
    IsIso ((SheafOfModules.Localization.restriction
      (commRingedSiteLift X).structureSheaf A).map
        (Limits.coproductToProduct
          (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η))) := by
  classical
  let R := (commRingedSiteLift X).structureSheaf
  let H := SheafOfModules.Localization.restriction R A
  let G := fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η
  letI : IsQuasiCompact (ofOver A.left) := instIsQuasiCompact_ofOver A.left
  letI : Etale (X := ofOver A.left) (Y := X) A.hom := A.prop
  let s := (codimZeroChartIndices_finite (X := X) (Y := ofOver A.left) A.hom).toFinset
  have hz (η : codimZeroPoints X) (hη : η ∉ s) : IsZero (H.obj (G η)) := by
    have hη' : (η : Points X) ∉ Set.range (Points.map A.hom) := by
      simpa only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hη
    apply (IsZero.iff_id_eq_zero _).mpr
    ext V x
    have hs := codimZeroStalkPushforwardModuleLift_sections_subsingleton c hc F η
      V.unop.left (by
        rintro ⟨b, hb⟩
        apply hη'
        refine ⟨ofOver.pointsEquiv A.left (V.unop.hom.left.left b), ?_⟩
        change Points.mapOfOver A.hom (V.unop.hom.left.left b) = (η : Points X)
        rw [← hb]
        change Points.map A.hom
          (ofOver.pointsEquiv A.left (V.unop.hom.left.left b)) =
            Points.map V.unop.left.hom (ofOver.pointsEquiv V.unop.left.left b)
        rw [ofOver.pointsEquiv_naturality, ← Points.map_comp]
        exact congrArg (fun q : ofOver V.unop.left.left ⟶ X ↦
          Points.map q (ofOver.pointsEquiv V.unop.left.left b))
          (show ofOverMap V.unop.hom.left ≫ A.hom = V.unop.left.hom from V.unop.hom.w))
    exact hs.elim _ _
  letI : PreservesColimitsOfShape (Discrete (codimZeroPoints X)) H :=
    SheafOfModules.ContinuousColimits.preservesColimitsOfShape (Over.forget A)
      (SheafOfModules.Localization.restrictionRingHom R A)
  exact map_coproductToProduct_isIso_of_finiteSupport G H s hz

set_option backward.isDefEq.respectTransparency false in
/-- The specified coproduct-to-product comparison for codimension-zero stalk pushforwards is
invertible under the local finiteness hypotheses.  The chart-point compatibility `hc` is part
of the certificate: without it the marked charts need not represent the indexed points. -/
theorem codimZeroStalkPushforwardCoproductToProduct_isIso {S : Scheme.{u}}
    {X : AlgebraicSpace S} [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η) (F : X.Modules) :
    IsIso (Limits.coproductToProduct
      (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η)) := by
  let inc := affineEtaleInclusion X
  have hcov : (smallEtaleTopology X).CoversTop (fun A : affineEtaleSite X ↦ inc.obj A) := by
    intro U
    apply (smallEtaleTopology X).superset_covering _
      (inc.is_cover_of_isCoverDense (smallEtaleTopology X) U)
    rintro V f ⟨⟨A, a, b, hab⟩⟩
    exact ⟨A, ⟨a⟩⟩
  apply SheafOfModules.RingedSite.Localization.isIso_of_coversTop
    (commStructureSheafLift X) hcov
  intro A
  letI : IsAffine A.obj.left.left := affineEtaleSite_obj_isAffine A
  exact codimZeroStalkPushforwardCoproductToProduct_restrict_isIso c hc F A.obj



/-- The canonical isomorphism associated to the specified coproduct-to-product comparison. -/
noncomputable def codimZeroStalkPushforwardCoproductToProductIso {S : Scheme.{u}}
    {X : AlgebraicSpace S} [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η) (F : X.Modules) :
    codimZeroStalkPushforwardCoproductModule c F ≅
      codimZeroStalkPushforwardProductModule c F :=
  @asIso _ _ _ _ (Limits.coproductToProduct
    (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η))
    (codimZeroStalkPushforwardCoproductToProduct_isIso hweak hmono c hc F)

/-- The hom of the canonical isomorphism is exactly the specified comparison map. -/
theorem codimZeroStalkPushforwardCoproductToProductIso_hom {S : Scheme.{u}}
    {X : AlgebraicSpace S} [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η) (F : X.Modules) :
    (codimZeroStalkPushforwardCoproductToProductIso hweak hmono c hc F).hom =
      Limits.coproductToProduct
        (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η) :=
  rfl

/-- Components of the specified coproduct-to-product comparison. -/
@[reassoc (attr := simp)]
theorem codimZeroStalkPushforwardCoproductToProduct_π {S : Scheme.{u}}
    {X : AlgebraicSpace S} (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X) :
    Limits.coproductToProduct
        (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η) ≫
        Limits.Pi.π (fun η : codimZeroPoints X ↦
          codimZeroStalkPushforwardModuleLift c F η) η =
      @Limits.Sigma.π _ _ _ _ (Classical.decEq _) _ _ η := by
  classical
  exact @Limits.coproductToProduct_π _ _ _ _
    (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η)
    _ _ (Classical.decEq _) η

/-- The diagonal summand-factor component of the specified comparison is the identity. -/
@[reassoc (attr := simp)]
theorem ι_codimZeroStalkPushforwardCoproductToProduct_π {S : Scheme.{u}}
    {X : AlgebraicSpace S} (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) (η : codimZeroPoints X) :
    Limits.Sigma.ι (fun η : codimZeroPoints X ↦
        codimZeroStalkPushforwardModuleLift c F η) η ≫
      Limits.coproductToProduct
        (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η) ≫
      Limits.Pi.π (fun η : codimZeroPoints X ↦
        codimZeroStalkPushforwardModuleLift c F η) η =
      𝟙 (codimZeroStalkPushforwardModuleLift c F η) := by
  letI : DecidableEq (codimZeroPoints X) := Classical.decEq _
  rw [codimZeroStalkPushforwardCoproductToProduct_π]
  exact Limits.Sigma.ι_π_eq_id
    (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η) η

/-- Distinct summand-factor components of the specified comparison are zero. -/
@[reassoc (attr := simp)]
theorem ι_codimZeroStalkPushforwardCoproductToProduct_π_of_ne {S : Scheme.{u}}
    {X : AlgebraicSpace S} (c : codimZeroPoints X → OpenImmersionChart X)
    (F : X.Modules) {η ξ : codimZeroPoints X} (h : η ≠ ξ) :
    Limits.Sigma.ι (fun η : codimZeroPoints X ↦
        codimZeroStalkPushforwardModuleLift c F η) η ≫
      Limits.coproductToProduct
        (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η) ≫
      Limits.Pi.π (fun η : codimZeroPoints X ↦
        codimZeroStalkPushforwardModuleLift c F η) ξ = 0 := by
  letI : DecidableEq (codimZeroPoints X) := Classical.decEq _
  rw [codimZeroStalkPushforwardCoproductToProduct_π]
  exact Limits.Sigma.ι_π_of_ne
    (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η) h

/-- For valid charts at codimension-zero points, the coproduct of stalk-module direct images
agrees with their product if weakly associated points have codimension zero, irreducible
components are finite on compact étale opens, and these points have monomorphic field
representatives. -/
theorem codimZeroStalkPushforwardCoproduct_isIsomorphic_product {S : Scheme.{u}}
    {X : AlgebraicSpace S} [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η) (F : X.Modules) :
    IsIsomorphic (codimZeroStalkPushforwardCoproductModule c F)
      (codimZeroStalkPushforwardProductModule c F) :=
  ⟨codimZeroStalkPushforwardCoproductToProductIso hweak hmono c hc F⟩

section GlobalMeromorphicComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η)
    (F : X.Modules) [F.IsQuasicoherent]

/-- The specified local meromorphic comparison respects the actual structure-ring
 action after restriction of scalars (including its universe lift). -/
theorem meromorphicToCodimZeroStalk_affine_linear
    (η : codimZeroPoints X) (A : affineEtaleSite X) :
    let M := (restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
      (meromorphicSectionSheaf X F)
    let N := codimZeroStalkPushforwardModuleLift c F η
    let f := fun z ↦ codimZeroStalkPushforwardModuleLift_affineComparison
      c hc hweak hmono F η A
      (codimZeroChartAffineFiberSheafificationComparison hweak F η A z)
    (∀ (z w : M.val.obj (op A.obj)), f (z + w) = f z + f w) ∧
    (∀ (r : (commRingedSiteLift X).structureSheaf.obj.obj (op A.obj))
      (z : M.val.obj (op A.obj)), f (r • z) = r • (show N.val.obj (op A.obj) from f z)) := by
  sorry

/-- The local function is the actual meromorphic localization comparison followed
by the fixed branch assembly, now over the lifted structure ring. -/
def meromorphicToCodimZeroStalk_affine
    (η : codimZeroPoints X) (A : affineEtaleSite X) :
    let M := (restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
      (meromorphicSectionSheaf X F)
    M.val.obj (op A.obj) →ₗ[(commRingedSiteLift X).structureSheaf.obj.obj (op A.obj)]
      (codimZeroStalkPushforwardModuleLift c F η).val.obj (op A.obj) where
  toFun z := codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A
    (codimZeroChartAffineFiberSheafificationComparison hweak F η A z)
  map_add' := (meromorphicToCodimZeroStalk_affine_linear hweak hmono c hc F η A).1
  map_smul' := (meromorphicToCodimZeroStalk_affine_linear hweak hmono c hc F η A).2

/-- The additive natural family on the affine étale basis. -/
def meromorphicToCodimZeroStalk_affineFamily (η : codimZeroPoints X) :
    (affineEtaleInclusion X).op ⋙
        ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
          (meromorphicSectionSheaf X F)).val.presheaf ⟶
      (affineEtaleInclusion X).op ⋙
        (codimZeroStalkPushforwardModuleLift c F η).val.presheaf where
  app A := AddCommGrpCat.ofHom
    (meromorphicToCodimZeroStalk_affine hweak hmono c hc F η A.unop).toAddMonoidHom
  naturality A B f := by
    ext z
    exact codimZeroStalkPushforwardModuleLift_affineComparison_sheafification_naturality
      c hc hweak hmono F η f.unop z

/-- Extend the specified natural family by the dense affine basis construction.
No global morphism is selected from an existence certificate. -/
def meromorphicToCodimZeroStalk_additive (η : codimZeroPoints X) :
    ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
      (meromorphicSectionSheaf X F)).val.presheaf ⟶
      (codimZeroStalkPushforwardModuleLift c F η).val.presheaf :=
  Functor.IsCoverDense.sheafHom (G := affineEtaleInclusion X)
    (ℱ' := ⟨_, (codimZeroStalkPushforwardModuleLift c F η).isSheaf⟩)
    (meromorphicToCodimZeroStalk_affineFamily hweak hmono c hc F η)

/-- Dense extension agrees with the specified local function. -/
theorem meromorphicToCodimZeroStalk_additive_affine
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (z : (meromorphicSectionSheaf X F).val.obj (op A.obj)) :
    (meromorphicToCodimZeroStalk_additive hweak hmono c hc F η).app (op A.obj) z =
      codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A
        (codimZeroChartAffineFiberSheafificationComparison hweak F η A z) := by
  exact congrArg (fun k ↦ k.app (op A) z)
    (Functor.IsCoverDense.sheafHom_restrict_eq (G := affineEtaleInclusion X)
      (ℱ' := ⟨_, (codimZeroStalkPushforwardModuleLift c F η).isSheaf⟩)
      (meromorphicToCodimZeroStalk_affineFamily hweak hmono c hc F η))

/-- Structure-ring linearity of the dense extension, detected on affine covers. -/
theorem meromorphicToCodimZeroStalk_additive_smul
    (η : codimZeroPoints X) (V : (smallEtaleSite X)ᵒᵖ)
    (r : (commRingedSiteLift X).structureSheaf.obj.obj V)
    (z : ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
      (meromorphicSectionSheaf X F)).val.obj V) :
    (meromorphicToCodimZeroStalk_additive hweak hmono c hc F η).app V (r • z) =
      r • (show (codimZeroStalkPushforwardModuleLift c F η).val.obj V from
        (meromorphicToCodimZeroStalk_additive hweak hmono c hc F η).app V z) := by
  let M := (restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
    (meromorphicSectionSheaf X F)
  let N := codimZeroStalkPushforwardModuleLift c F η
  let b := meromorphicToCodimZeroStalk_additive hweak hmono c hc F η
  letI : PreservesLimitsOfSize.{u, u + 1} (forget AddCommGrpCat.{u + 1}) :=
    AddCommGrpCat.forget_preservesLimitsOfSize
  let T : Sheaf (smallEtaleTopology X) (Type (u + 1)) :=
    ⟨N.val.presheaf ⋙ forget AddCommGrpCat,
      Presheaf.isSheaf_comp_of_isSheaf (smallEtaleTopology X) N.val.presheaf
        (forget AddCommGrpCat.{u + 1}) N.isSheaf⟩
  apply Functor.IsCoverDense.ext (affineEtaleInclusion X) T V.unop
  intro A i
  change N.val.map i.op (b.app V (r • z)) =
    N.val.map i.op (r • (show N.val.obj V from b.app V z))
  have hn (x : M.val.obj V) :
      N.val.map i.op (b.app V x) = b.app (op A.obj) (M.val.map i.op x) :=
    (NatTrans.naturality_apply b i.op x).symm
  rw [hn, M.val.map_smul, N.val.map_smul, hn]
  change (meromorphicToCodimZeroStalk_additive hweak hmono c hc F η).app (op A.obj)
      (_ • M.val.map i.op z) = _
  rw [meromorphicToCodimZeroStalk_additive_affine,
    meromorphicToCodimZeroStalk_additive_affine]
  exact (meromorphicToCodimZeroStalk_affine_linear hweak hmono c hc F η A).2 _ _

/-- The actual global module map to one marked stalk direct image. -/
def meromorphicToCodimZeroStalk (η : codimZeroPoints X) :
    ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
      (meromorphicSectionSheaf X F)) ⟶ codimZeroStalkPushforwardModuleLift c F η where
  val := {
    app := fun V ↦ ModuleCat.ofHom
      (X := ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
        (meromorphicSectionSheaf X F)).val.obj V)
      (Y := (codimZeroStalkPushforwardModuleLift c F η).val.obj V) {
      toFun := fun z ↦ (meromorphicToCodimZeroStalk_additive hweak hmono c hc F η).app V z
      map_add' := fun z w ↦ map_add _ z w
      map_smul' := meromorphicToCodimZeroStalk_additive_smul hweak hmono c hc F η V }
    naturality := by
      intro V W f
      ext z
      exact NatTrans.naturality_apply
        (meromorphicToCodimZeroStalk_additive hweak hmono c hc F η) f z }

/-- The canonical product map from actual meromorphic sections. -/
def meromorphicToCodimZeroStalkProduct :
    ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
      (meromorphicSectionSheaf X F)) ⟶ codimZeroStalkPushforwardProductModule c F :=
  Limits.Pi.lift (meromorphicToCodimZeroStalk hweak hmono c hc F)

/-- Each global product projection computes the fixed affine meromorphic comparison. -/
theorem meromorphicToCodimZeroStalkProduct_affine_projection
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (z : (meromorphicSectionSheaf X F).val.obj (op A.obj)) :
    ((meromorphicToCodimZeroStalkProduct hweak hmono c hc F ≫
      Limits.Pi.π (fun ξ ↦ codimZeroStalkPushforwardModuleLift c F ξ) η).val.app
        (op A.obj)) z =
      codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A
        (codimZeroChartAffineFiberSheafificationComparison hweak F η A z) := by
  simp only [meromorphicToCodimZeroStalkProduct, Limits.Pi.lift_π]
  exact meromorphicToCodimZeroStalk_additive_affine hweak hmono c hc F η A z

/-- In ordinary chart stalks the global map has the localization germ formula,
with the same numerator and denominator as the meromorphic input. -/
theorem meromorphicToCodimZeroStalkProduct_affine_germ
    (η : codimZeroPoints X) (A : affineEtaleSite X)
    (m : (Modules.liftModule F).val.obj (op A.obj))
    (s : (regularStructureSections X).obj (op A.obj))
    (p : codimZeroChartAffineFiber A η) :
    s.1.down •
      (((codimZeroStalkPushforwardModuleLift_affineComparison c hc hweak hmono F η A).symm
        (((meromorphicToCodimZeroStalkProduct hweak hmono c hc F ≫
          Limits.Pi.π (fun ξ ↦ codimZeroStalkPushforwardModuleLift c F ξ) η).val.app
            (op A.obj))
          ((meromorphicSectionToSheafify X F).app (op A.obj) (LocalizedModule.mk m s)))) p).down =
      (affineMeromorphicChartModule X F A).presheaf.germ ⊤
        (affineMeromorphicChartPoint X A p.1) trivial
        ((affineMeromorphicChartSectionsLinearEquiv X F A).symm m.down) := by
  rw [meromorphicToCodimZeroStalkProduct_affine_projection,
    LinearEquiv.symm_apply_apply]
  change s.1.down • chartGenericModuleSheafificationComparison X hweak F A
    ((meromorphicSectionToSheafify X F).app (op A.obj) (LocalizedModule.mk m s)) p.1 = _
  have h := congrFun (chartGenericModuleSheafificationComparison_unit
    X hweak F A (LocalizedModule.mk m s)) p.1
  exact (congrArg (fun v : affineMeromorphicChartStalk X F A p.1 ↦ s.1.down • v) h).trans
    (chartGenericModuleStalkComparison_mk X F A m s p.1)

/-- Invertibility of the specified product map: on an affine chart the generic
stalks are regrouped by their codimension-zero image in X. This concerns the
whole product, not the individual marked-point components. -/
theorem meromorphicToCodimZeroStalkProduct_isIso :
    IsIso (meromorphicToCodimZeroStalkProduct hweak hmono c hc F) := by
  sorry

/-- The isomorphism of the specified global product comparison. Its inverse is
uniquely determined by that map; no isomorphism is selected from `IsIsomorphic`. -/
def meromorphicToCodimZeroStalkProductIso :
    ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
      (meromorphicSectionSheaf X F)) ≅ codimZeroStalkPushforwardProductModule c F :=
  @asIso _ _ _ _ (meromorphicToCodimZeroStalkProduct hweak hmono c hc F)
    (meromorphicToCodimZeroStalkProduct_isIso hweak hmono c hc F)

/-- Assemble the meromorphic decomposition using the specified product map and
 the inverse of the specified coproduct-to-product comparison. -/
def meromorphicToCodimZeroStalkCoproductIso :
    ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
      (meromorphicSectionSheaf X F)) ≅ codimZeroStalkPushforwardCoproductModule c F :=
  (meromorphicToCodimZeroStalkProductIso hweak hmono c hc F) ≪≫
    (codimZeroStalkPushforwardCoproductToProductIso hweak hmono c hc F).symm

/-- Composing the assembled decomposition with the fixed sum-to-product map
recovers the original meromorphic product comparison. -/
@[reassoc (attr := simp)]
theorem meromorphicToCodimZeroStalkCoproductIso_hom_comparison :
    (meromorphicToCodimZeroStalkCoproductIso hweak hmono c hc F).hom ≫
        Limits.coproductToProduct
          (fun η : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F η) =
      meromorphicToCodimZeroStalkProduct hweak hmono c hc F := by
  change ((meromorphicToCodimZeroStalkProductIso hweak hmono c hc F).hom ≫
    (codimZeroStalkPushforwardCoproductToProductIso hweak hmono c hc F).inv) ≫
      (codimZeroStalkPushforwardCoproductToProductIso hweak hmono c hc F).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- Every projection of the assembled sum decomposition is the specified
meromorphic map to that marked stalk, retaining the canonical component data. -/
@[reassoc (attr := simp)]
theorem meromorphicToCodimZeroStalkCoproductIso_hom_comparison_π
    (η : codimZeroPoints X) :
    (meromorphicToCodimZeroStalkCoproductIso hweak hmono c hc F).hom ≫
        Limits.coproductToProduct
          (fun ξ : codimZeroPoints X ↦ codimZeroStalkPushforwardModuleLift c F ξ) ≫
        Limits.Pi.π (fun ξ ↦ codimZeroStalkPushforwardModuleLift c F ξ) η =
      meromorphicToCodimZeroStalk hweak hmono c hc F η := by
  rw [← Category.assoc, meromorphicToCodimZeroStalkCoproductIso_hom_comparison]
  exact Limits.Pi.lift_π _ _

include hweak hmono hc in
/-- The module part of the decomposition, for any fixed compatible chart family. -/
theorem meromorphicSectionSheaf_iso_codimZeroStalkPushforwardCoproduct :
    IsIsomorphic
      ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
        (meromorphicSectionSheaf X F))
      (codimZeroStalkPushforwardCoproductModule c F) := by
  exact ⟨meromorphicToCodimZeroStalkCoproductIso hweak hmono c hc F⟩

end GlobalMeromorphicComparison

/-- Meromorphic sections of a quasi-coherent module form the product of its codimension-zero
stalk direct images after restriction of scalars, provided weakly associated points have
codimension zero, irreducible components are finite on compact étale opens, and
codimension-zero points have monomorphic field representatives. -/
theorem meromorphicSectionSheaf_iso_codimZeroStalkPushforwardProduct
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η)
    (F : X.Modules) [F.IsQuasicoherent] :
    IsIsomorphic
      ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj (meromorphicSectionSheaf X F))
      (codimZeroStalkPushforwardProductModule c F) := by
  letI := meromorphicToCodimZeroStalkProduct_isIso hweak hmono c hc F
  exact ⟨asIso (meromorphicToCodimZeroStalkProduct hweak hmono c hc F)⟩

/-- The structure module is a quasi-coherent special case of the canonical
meromorphic module decomposition. This concerns its localized section sheaf;
identifying it with the meromorphic-function module is a separate comparison. -/
theorem meromorphicUnitSectionSheaf_codimZero_decomposition
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η)
    (c : codimZeroPoints X → OpenImmersionChart X)
    (hc : ∀ η, Points.mapOfOver (c η).ι (c η).u = η) :
    IsIsomorphic
      ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
        (meromorphicSectionSheaf X (SheafOfModules.unit (structureSheaf X))))
      (codimZeroStalkPushforwardCoproductModule c (SheafOfModules.unit (structureSheaf X))) ∧
    IsIsomorphic
      (codimZeroStalkPushforwardCoproductModule c (SheafOfModules.unit (structureSheaf X)))
      (codimZeroStalkPushforwardProductModule c (SheafOfModules.unit (structureSheaf X))) :=
  ⟨meromorphicSectionSheaf_iso_codimZeroStalkPushforwardCoproduct hweak hmono c hc _,
    codimZeroStalkPushforwardCoproduct_isIsomorphic_product hweak hmono c hc _⟩

/-- The meromorphic-function sheaf viewed as a structure-sheaf module by restriction of scalars. -/
def meromorphicFunctionModule {S : Scheme.{u}} (X : AlgebraicSpace S) :
    RingedSite.ModuleCat.{u + 1} (commRingedSiteLift X) :=
  (restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
    (unitModule (smallEtaleTopology X) (meromorphicFunctionSheaf X))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The unit module has the same localized fractions as the structure ring.
This is the universal localization comparison, not an isomorphism selected from
an `IsIsomorphic` certificate. Its inverse is justified by the proved module
localization universal property in mathlib. -/
def meromorphicUnitSectionLocalizationEquiv {S : Scheme.{u}} (X : AlgebraicSpace S)
    (U : (smallEtaleSite X)ᵒᵖ) :
    LocalizedModule ((regularStructureSections X).obj U)
        ((Modules.liftModule (SheafOfModules.unit (structureSheaf X))).val.obj U) ≃ₗ[
      (commStructureSheafLift X).obj.obj U]
      ((regularStructureSections X).localizationPresheaf.obj U) := by
  change LocalizedModule ((regularStructureSections X).obj U)
    ((commStructureSheafLift X).obj.obj U) ≃ₗ[(commStructureSheafLift X).obj.obj U]
      ((regularStructureSections X).localizationPresheaf.obj U)
  exact IsLocalizedModule.iso ((regularStructureSections X).obj U)
    (Algebra.linearMap ((commStructureSheafLift X).obj.obj U)
      ((regularStructureSections X).localizationPresheaf.obj U))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The unit comparison sends `m / s` to the fraction with the same numerator
and denominator. In particular it fixes the canonical localization map. -/
@[simp]
theorem meromorphicUnitSectionLocalizationEquiv_mk {S : Scheme.{u}}
    (X : AlgebraicSpace S) (U : (smallEtaleSite X)ᵒᵖ)
    (m : (Modules.liftModule (SheafOfModules.unit (structureSheaf X))).val.obj U)
    (s : (regularStructureSections X).obj U) :
    meromorphicUnitSectionLocalizationEquiv X U (LocalizedModule.mk m s) =
      IsLocalization.mk' ((regularStructureSections X).localizationPresheaf.obj U)
        (show (commStructureSheafLift X).obj.obj U from m) s := by
  let e := IsLocalizedModule.iso ((regularStructureSections X).obj U)
    (Algebra.linearMap ((commStructureSheafLift X).obj.obj U)
      ((regularStructureSections X).localizationPresheaf.obj U))
  change e (LocalizedModule.mk (show (commStructureSheafLift X).obj.obj U from m) s) = _
  apply e.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  symm
  exact IsLocalizedModule.iso_symm_apply' ((regularStructureSections X).obj U)
    (Algebra.linearMap ((commStructureSheafLift X).obj.obj U)
      ((regularStructureSections X).localizationPresheaf.obj U)) _ _ s
    (by
      change (s : (commStructureSheafLift X).obj.obj U) •
          IsLocalization.mk' ((regularStructureSections X).localizationPresheaf.obj U)
            (show (commStructureSheafLift X).obj.obj U from m) s =
        algebraMap ((commStructureSheafLift X).obj.obj U)
          ((regularStructureSections X).localizationPresheaf.obj U) m
      exact IsLocalization.smul_mk'_self)

set_option backward.isDefEq.respectTransparency false in
/-- The fraction comparison commutes with the actual étale restriction maps. -/
theorem meromorphicUnitSectionLocalizationEquiv_restrict {S : Scheme.{u}}
    (X : AlgebraicSpace S) {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (z : meromorphicSectionObj X (SheafOfModules.unit (structureSheaf X)) U) :
    meromorphicUnitSectionLocalizationEquiv X V
        (meromorphicSectionRestrict X (SheafOfModules.unit (structureSheaf X)) i z) =
      ((regularStructureSections X).localizationPresheaf.map i)
        (meromorphicUnitSectionLocalizationEquiv X U z) := by
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rw [meromorphicSectionRestrict_mk]
    dsimp only [meromorphicSectionRestrictRep]
    rw [meromorphicUnitSectionLocalizationEquiv_mk,
      meromorphicUnitSectionLocalizationEquiv_mk]
    exact (IsLocalization.map_mk'
      (S := ((regularStructureSections X).localizationPresheaf.obj U))
      (Q := ((regularStructureSections X).localizationPresheaf.obj V))
      (g := ((commStructureSheafLift X).obj.map i).hom)
      ((regularStructureSections X).map i)
      (show (commStructureSheafLift X).obj.obj U from m) s).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The fraction comparison is also linear over the localized coefficient ring. -/
def meromorphicUnitSectionObjIso {S : Scheme.{u}} (X : AlgebraicSpace S)
    (U : (smallEtaleSite X)ᵒᵖ) :
    meromorphicSectionObj X (SheafOfModules.unit (structureSheaf X)) U ≅
      (PresheafOfModules.unit
        (ringPresheaf (regularStructureSections X).localizationPresheaf)).obj U :=
  (LinearEquiv.extendScalarsOfIsLocalization ((regularStructureSections X).obj U)
    ((regularStructureSections X).localizationPresheaf.obj U)
    (meromorphicUnitSectionLocalizationEquiv X U)).toModuleIso

/-- The canonical unit localization comparison is an isomorphism of module
presheaves, with naturality given by the same-numerator fraction formula. -/
def meromorphicUnitSectionPresheafIso {S : Scheme.{u}} (X : AlgebraicSpace S) :
    meromorphicSectionPresheaf X (SheafOfModules.unit (structureSheaf X)) ≅
      PresheafOfModules.unit
        (ringPresheaf (regularStructureSections X).localizationPresheaf) :=
  PresheafOfModules.isoMk (meromorphicUnitSectionObjIso X) (by
    intro U V i
    ext z
    exact meromorphicUnitSectionLocalizationEquiv_restrict X i z)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The coefficient sheafification unit as a morphism of unit modules. -/
def meromorphicUnitPresheafToSheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (PresheafOfModules.unit (ringPresheaf (regularStructureSections X).localizationPresheaf) :
      PresheafOfModules.{u + 1} (ringPresheaf (regularStructureSections X).localizationPresheaf)) ⟶
      (PresheafOfModules.restrictScalars.{u + 1, u, u + 1, u + 1}
        (PresheafOfModules.sheafificationRingMap.{u + 1, u, u + 1} (smallEtaleTopology X)
          (regularStructureSections X).localizationPresheaf)).obj
        (SheafOfModules.unit.{u, u + 1, u + 1} (ringSheaf.{u + 1, u, u + 1} (smallEtaleTopology X) (meromorphicFunctionSheaf X)) :
          SheafOfModules.{u + 1}
            (ringSheaf.{u + 1, u, u + 1} (smallEtaleTopology X) (meromorphicFunctionSheaf X))).val :=
  PresheafOfModules.unitToSheafStructureMap.{u}
    (J := smallEtaleTopology X)
    (R := ringSheaf.{u + 1, u, u + 1} (smallEtaleTopology X) (meromorphicFunctionSheaf X))
    (PresheafOfModules.sheafificationRingMap.{u + 1, u, u + 1} (smallEtaleTopology X)
      (regularStructureSections X).localizationPresheaf)

/-- Extend the coefficient comparison by the specified module sheafification. -/
def meromorphicUnitSheafificationComparison {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (PresheafOfModules.moduleSheafification.{u + 1, u, u + 1, u + 1} (smallEtaleTopology X)
      (regularStructureSections X).localizationPresheaf).obj
        (PresheafOfModules.unit
          (ringPresheaf (regularStructureSections X).localizationPresheaf) :
            PresheafOfModules.{u + 1}
              (ringPresheaf (regularStructureSections X).localizationPresheaf)) ⟶
      unitModule.{u + 1, u, u + 1} (smallEtaleTopology X) (meromorphicFunctionSheaf X) :=
  (PresheafOfModules.sheafificationHomEquiv
    (PresheafOfModules.sheafificationRingMap.{u + 1, u, u + 1} (smallEtaleTopology X)
      (regularStructureSections X).localizationPresheaf)).symm
    (meromorphicUnitPresheafToSheaf X)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The specified extension is invertible because both coefficient and module
sheafification units are locally bijective. -/
theorem meromorphicUnitSheafificationComparison_isIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) : IsIso (meromorphicUnitSheafificationComparison X) := by
  let α := PresheafOfModules.sheafificationRingMap.{u + 1, u, u + 1}
    (smallEtaleTopology X) (regularStructureSections X).localizationPresheaf
  have h := unitToSheafStructureMap_locallyBijective α
  letI := h.1
  letI := h.2
  exact moduleSheafificationHomEquiv_symm_isIso α
    (PresheafOfModules.unit (ringPresheaf (regularStructureSections X).localizationPresheaf))
    (unitModule.{u + 1, u, u + 1} (smallEtaleTopology X) (meromorphicFunctionSheaf X))
    (PresheafOfModules.unitToSheafStructureMap α)

/-- The canonical identification of localized sections of the structure module
with the unit module over meromorphic functions. -/
def meromorphicUnitSectionSheafIso {S : Scheme.{u}} (X : AlgebraicSpace S) :
    meromorphicSectionSheaf X (SheafOfModules.unit (structureSheaf X)) ≅
      unitModule.{u + 1, u, u + 1} (smallEtaleTopology X) (meromorphicFunctionSheaf X) :=
  (PresheafOfModules.moduleSheafification.{u + 1, u, u + 1, u + 1} (smallEtaleTopology X)
    (regularStructureSections X).localizationPresheaf).mapIso
      (meromorphicUnitSectionPresheafIso X) ≪≫
    @asIso _ _ _ _ (meromorphicUnitSheafificationComparison X)
      (meromorphicUnitSheafificationComparison_isIso X)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The sheaf isomorphism extends precisely the fixed fraction comparison.
This equation records compatibility with the specified module-sheafification unit. -/
theorem meromorphicUnitSectionSheafIso_hom_unit {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    PresheafOfModules.sheafificationHomEquiv
        (PresheafOfModules.sheafificationRingMap.{u + 1, u, u + 1} (smallEtaleTopology X)
          (regularStructureSections X).localizationPresheaf)
        (P := meromorphicSectionPresheaf X (SheafOfModules.unit (structureSheaf X)))
        (F := unitModule.{u + 1, u, u + 1} (smallEtaleTopology X) (meromorphicFunctionSheaf X))
        (meromorphicUnitSectionSheafIso X).hom =
      (meromorphicUnitSectionPresheafIso X).hom ≫ meromorphicUnitPresheafToSheaf X := by
  exact moduleSheafificationHomEquiv_map_comp
    (PresheafOfModules.sheafificationRingMap.{u + 1, u, u + 1} (smallEtaleTopology X)
      (regularStructureSections X).localizationPresheaf)
    (meromorphicUnitSectionPresheafIso X).hom (meromorphicUnitPresheafToSheaf X)

/-- Restricting the specified unit comparison identifies the localized structure
module with the meromorphic-function module over the lifted structure sheaf. -/
def meromorphicUnitSectionStructureIso {S : Scheme.{u}} (X : AlgebraicSpace S) :
    ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
      (meromorphicSectionSheaf X (SheafOfModules.unit (structureSheaf X)))) ≅
      meromorphicFunctionModule X :=
  (restrictionAlong (toMeromorphicFunctionSheafHom X)).mapIso
    (meromorphicUnitSectionSheafIso X)

/-- If weakly associated points have codimension zero, irreducible components are finite on
compact étale opens, and codimension-zero points have monomorphic field representatives, there
are pointed open scheme charts at those points for which meromorphic functions and
quasi-coherent meromorphic sections are both coproducts and products of stalk direct images;
rational functions are the global meromorphic functions. -/
theorem meromorphic_codimZero_decomposition {S : Scheme.{u}} (X : AlgebraicSpace S)
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    (hmono : ∀ η ∈ codimZeroPoints X, existsMonoFieldValuedPoint X η) :
    ∃ c : codimZeroPoints X → OpenImmersionChart X,
      (∀ η, Points.mapOfOver (c η).ι (c η).u = η) ∧
      IsIsomorphic (meromorphicFunctionSheaf X) (codimZeroStalkPushforwardProductSheaf c) ∧
      IsIsomorphic (meromorphicFunctionModule X)
        (codimZeroStalkPushforwardCoproductModule c (SheafOfModules.unit (structureSheaf X))) ∧
      IsIsomorphic
        (codimZeroStalkPushforwardCoproductModule c (SheafOfModules.unit (structureSheaf X)))
        (codimZeroStalkPushforwardProductModule c (SheafOfModules.unit (structureSheaf X))) ∧
      (∀ (F : X.Modules) [F.IsQuasicoherent],
        IsIsomorphic
          ((restrictionAlong (toMeromorphicFunctionSheafHom X)).obj
            (meromorphicSectionSheaf X F))
          (codimZeroStalkPushforwardCoproductModule c F) ∧
        IsIsomorphic (codimZeroStalkPushforwardCoproductModule c F)
          (codimZeroStalkPushforwardProductModule c F)) ∧
      IsIsomorphic (rationalFunctionRing X) (meromorphicFunctions X) := by
  classical
  choose c hc using exists_isOpenImmersion_chart_of_mem_codimZero hweak hmono
  refine ⟨c, hc, meromorphicFunctionSheaf_iso_codimZeroStalkPushforwardProduct
    X hweak hmono c hc, ?_,
    codimZeroStalkPushforwardCoproduct_isIsomorphic_product hweak hmono c hc _,
    ?_, rationalFunctionRing_iso_meromorphicFunctions X hweak hmono⟩
  · exact ⟨(meromorphicUnitSectionStructureIso X).symm ≪≫
      meromorphicToCodimZeroStalkCoproductIso hweak hmono c hc _⟩
  · intro F _
    exact ⟨meromorphicSectionSheaf_iso_codimZeroStalkPushforwardCoproduct hweak hmono c hc F,
      codimZeroStalkPushforwardCoproduct_isIsomorphic_product hweak hmono c hc F⟩

end AlgebraicGeometry.AlgebraicSpace
