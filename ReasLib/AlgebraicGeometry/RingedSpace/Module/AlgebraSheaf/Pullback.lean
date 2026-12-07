module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Exterior
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Symmetric
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback comparisons for algebra sheaves

The tensor, exterior, and symmetric algebra sheaves are sheafifications of their sectionwise
counterparts.  For a morphism of ringed spaces, scalar change along the structure-sheaf map gives
an explicit map between the sectionwise algebras.  Transposing its sheafification across the
pullback-pushforward adjunction produces the canonical pullback comparison.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory CategoryTheory.MonoidalCategory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.RingedSpace.AlgebraSheafPullback

open scoped IsMulCommutative

/-- Use the fully proved locally small presheaf core.  The unrestricted ambient
pullback core still uses a deferred tensor-invertibility certificate. -/
@[implicit_reducible]
noncomputable def monoidal {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    (pullback f).Monoidal :=
  pullbackMonoidalOf f
    (PresheafOfModules.Pullback.pullbackCoreMonoidalOfLocallySmall
      (Opens.map f.hom.base) (commRingSheafPushforwardMap f).hom)

/-- Tensor comparison in the direction used to multiply pulled-back sections. -/
noncomputable def tensorMap {X Y : RingedSpace.{u}} (f : X ⟶ Y) (M N : Y.Modules) :
    (pullback f).obj M ⊗ (pullback f).obj N ⟶ (pullback f).obj (M ⊗ N) :=
  letI : (pullback f).Monoidal := monoidal f
  Functor.LaxMonoidal.μ (pullback f) M N

/-- The monoidal unit map from the same fully proved core. -/
noncomputable def unitMap {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    𝟙_ X.Modules ⟶ (pullback f).obj (𝟙_ Y.Modules) :=
  letI : (pullback f).Monoidal := monoidal f
  Functor.LaxMonoidal.ε (pullback f)

/-- Left multiplication by the image of a local generator.  Both the multiplication and
its input are actual module-sheaf morphisms; no algebra structure is chosen on the target. -/
noncomputable def leftAction {X : RingedSpace.{u}} {F A : X.Modules}
    (g : F ⟶ A) (m : A ⊗ A ⟶ A) (U : (Opens X)ᵒᵖ) :
    F.val.obj U →ₗ[X.presheaf.obj U] Module.End (X.presheaf.obj U) (A.val.obj U) :=
  let m' : (A ⊗ A).val.obj U →ₗ[X.presheaf.obj U] A.val.obj U := (m.val.app U).hom
  let g' : F.val.obj U →ₗ[X.presheaf.obj U] A.val.obj U := (g.val.app U).hom
  let b' : A.val.obj U →ₗ[X.presheaf.obj U]
      A.val.obj U →ₗ[X.presheaf.obj U] (A ⊗ A).val.obj U :=
    SheafOfModules.RingedSite.tensorSectionLinear X.sheaf A A U
  ((LinearMap.compRight (X.presheaf.obj U) m').comp b').comp g'

/-- The local unit value, using the canonical map from the structure module to the tensor unit. -/
noncomputable def unitValue {X : RingedSpace.{u}} {A : X.Modules}
    (e : 𝟙_ X.Modules ⟶ A) (U : (Opens X)ᵒᵖ) : A.val.obj U :=
  e.val.app U ((RingedSpace.unitModuleToTensorUnit X).val.app U (1 : X.ringCatSheaf.obj.obj U))

/-- Evaluate a linear endomorphism at a specified vector. -/
def evalAt {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (x : M) :
    Module.End R M →ₗ[R] M where
  toFun h := h x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Scalar words act by the original module scalar action. -/
theorem action_algebraMap {R M A : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [Ring A] [Algebra R A] (h : A →ₐ[R] Module.End R M) (r : R) (z : M) :
    h (algebraMap R A r) z = r • z := by
  rw [h.commutes]
  rfl

/-- Addition of words is pointwise addition of their actions. -/
theorem action_add {R M A : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [Ring A] [Algebra R A] (h : A →ₐ[R] Module.End R M) (a b : A) (z : M) :
    h (a + b) z = h a z + h b z :=
  congrArg (fun k : Module.End R M ↦ k z) (h.map_add a b)

/-- Multiplication of words is composition in the original order. -/
theorem action_mul {R M A : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [Ring A] [Algebra R A] (h : A →ₐ[R] Module.End R M) (a b : A) (z : M) :
    h (a * b) z = h a (h b z) :=
  congrArg (fun k : Module.End R M ↦ k z) (h.map_mul a b)

/-- The symmetric universal map into an algebra whose specified generators commute.
Its range is constructed inside their generated commutative subalgebra. -/
noncomputable def liftCommuting {R M A : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [Ring A] [Algebra R A] (g : M →ₗ[R] A)
    (hg : ∀ x y, Commute (g x) (g y)) : SymmetricAlgebra R M →ₐ[R] A :=
  let S := Algebra.adjoin R (Set.range g)
  letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin R (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact (hg x y).eq)
  let l : M →ₗ[R] S :=
    { toFun := fun x ↦ ⟨g x, Algebra.subset_adjoin ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (g.map_add x y)
      map_smul' := fun r x ↦ Subtype.ext (g.map_smul r x) }
  S.val.comp (SymmetricAlgebra.lift l)

/-- The commuting lift has the prescribed values on generators. -/
@[simp]
theorem liftCommuting_ι {R M A : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [Ring A] [Algebra R A] (g : M →ₗ[R] A)
    (hg : ∀ x y, Commute (g x) (g y)) (x : M) :
    liftCommuting g hg (SymmetricAlgebra.ι R M x) = g x := by
  letI : IsMulCommutative (Algebra.adjoin R (Set.range g)) :=
    Algebra.isMulCommutative_adjoin R (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact (hg x y).eq)
  dsimp only [liftCommuting, AlgHom.comp_apply]
  rw [SymmetricAlgebra.lift_ι_apply]
  rfl

/-- Left multiplication commutes with restricting both local input sections. -/
theorem leftAction_naturality {X : RingedSpace.{u}} {F A : X.Modules}
    (g : F ⟶ A) (m : A ⊗ A ⟶ A) {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (x : F.val.obj U) (z : A.val.obj U) :
    A.val.map i (leftAction g m U x z) =
      leftAction g m V (F.val.map i x) (A.val.map i z) := by
  change A.val.map i (m.val.app U (SheafOfModules.RingedSite.tensorSection X.sheaf U
      (g.val.app U x) z)) =
    m.val.app V (SheafOfModules.RingedSite.tensorSection X.sheaf V
      (g.val.app V (F.val.map i x)) (A.val.map i z))
  calc
    _ = m.val.app V ((A ⊗ A).val.map i
        (SheafOfModules.RingedSite.tensorSection X.sheaf U (g.val.app U x) z)) :=
      (PresheafOfModules.naturality_apply m.val i _).symm
    _ = m.val.app V (SheafOfModules.RingedSite.tensorSection X.sheaf V
        (A.val.map i (g.val.app U x)) (A.val.map i z)) :=
      congrArg (m.val.app V)
        (SheafOfModules.RingedSite.tensorSection_map X.sheaf (F := A) (G := A) i
          (g.val.app U x) z)
    _ = _ := congrArg
      (fun t : A.val.obj V ↦ m.val.app V
        (SheafOfModules.RingedSite.tensorSection X.sheaf V t (A.val.map i z)))
      (PresheafOfModules.naturality_apply g.val i x).symm

/-- The local multiplicative unit restricts to the local multiplicative unit. -/
theorem unitValue_naturality {X : RingedSpace.{u}} {A : X.Modules}
    (e : 𝟙_ X.Modules ⟶ A) {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    A.val.map i (unitValue e U) = unitValue e V := by
  change A.val.map i
      (((RingedSpace.unitModuleToTensorUnit X) ≫ e).val.app U
        (1 : X.ringCatSheaf.obj.obj U)) =
    (((RingedSpace.unitModuleToTensorUnit X) ≫ e).val.app V
      (1 : X.ringCatSheaf.obj.obj V))
  rw (config := { transparency := .all }) [← PresheafOfModules.naturality_apply]
  congr 1
  exact map_one (X.presheaf.map i).hom

end AlgebraicGeometry.RingedSpace.AlgebraSheafPullback

namespace AlgebraicGeometry.RingedSpace.TensorAlg.Pullback

variable {X Y : RingedSpace.{u}}

/-- The component on an open set of the adjoint tensor-algebra pullback comparison. -/
noncomputable def app (f : X ⟶ Y) (F : Y.Modules) (U : (Opens Y)ᵒᵖ) :
    (TensorAlg.presheaf F).obj U ⟶
      (((pushforward f).obj (TensorAlg.sheaf ((pullback f).obj F))).val.obj U) :=
  ModuleCat.tensorAlgebra.mapRestrictScalars
      ((RingedSpace.Hom.commRingSheafPushforwardMap f).hom.app U).hom
      (((RingedSpace.Hom.pullbackPushforwardAdjunction f).unit.app F).val.app U) ≫
    (ModuleCat.restrictScalars
      ((RingedSpace.Hom.commRingSheafPushforwardMap f).hom.app U).hom).map
      ((SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
        (TensorAlg.presheaf ((pullback f).obj F))).app
        (op ((Opens.map f.hom.base).obj U.unop)))

/-- The components of the adjoint tensor-algebra pullback comparison commute with restriction. -/
theorem app_naturality (f : X ⟶ Y) (F : Y.Modules)
    {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) :
    (TensorAlg.presheaf F).map i ≫
        (ModuleCat.restrictScalars (Y.presheaf.map i).hom).map (app f F V) =
      app f F U ≫ ((pushforward f).obj (TensorAlg.sheaf ((pullback f).obj F))).val.map i := sorry

/-- The presheaf morphism adjoint to the tensor-algebra pullback comparison before
sheafification. -/
noncomputable def presheaf (f : X ⟶ Y) (F : Y.Modules) :
    TensorAlg.presheaf F ⟶ ((pushforward f).obj (TensorAlg.sheaf ((pullback f).obj F))).val where
  app U := app f F U
  naturality := app_naturality f F

/-- The pushforward-side adjoint of the tensor-algebra pullback comparison. -/
noncomputable def adjoint (f : X ⟶ Y) (F : Y.Modules) :
    TensorAlg.sheaf F ⟶ (pushforward f).obj (TensorAlg.sheaf ((pullback f).obj F)) :=
  ((SheafOfModules.RingedSite.moduleSheafificationAdjunction Y.sheaf).homEquiv
    (TensorAlg.presheaf F) ((pushforward f).obj (TensorAlg.sheaf ((pullback f).obj F)))).symm
      (presheaf f F ≫
        (SheafOfModules.RingedSite.valRestrictionIso Y.sheaf
          ((pushforward f).obj (TensorAlg.sheaf ((pullback f).obj F)))).hom)

/-- Lemma 17.21.3 (01CI) (1), comparison morphism: the canonical map from the pullback of a
tensor-algebra sheaf to the tensor algebra of the pulled-back module sheaf. -/
@[stacks 01CI "(1), tensor-algebra comparison morphism"]
noncomputable def comparison (f : X ⟶ Y) (F : Y.Modules) :
    (pullback f).obj (TensorAlg.sheaf F) ⟶ TensorAlg.sheaf ((pullback f).obj F) :=
  ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _).symm (adjoint f F)

/-- Left multiplication by a pulled-back degree-one generator. -/
noncomputable def inverseGenerator (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    ((pullback f).obj F).val.obj U →ₗ[X.presheaf.obj U]
      Module.End (X.presheaf.obj U) (((pullback f).obj (TensorAlg.sheaf F)).val.obj U) :=
  AlgebraSheafPullback.leftAction ((pullback f).map (TensorAlg.ι F))
    (AlgebraSheafPullback.tensorMap f (TensorAlg.sheaf F) (TensorAlg.sheaf F) ≫
      (pullback f).map (TensorAlg.mul F)) U

/-- The explicit action of the sectionwise tensor algebra on its pulled-back sheaf. -/
noncomputable def inverseAction (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    TensorAlgebra (X.presheaf.obj U) (((pullback f).obj F).val.obj U) →ₐ[X.presheaf.obj U]
      Module.End (X.presheaf.obj U)
        (((pullback f).obj (TensorAlg.sheaf F)).val.obj U) :=
  TensorAlgebra.lift (X.presheaf.obj U) (inverseGenerator f F U)

/-- The action on a degree-one generator is the prescribed left multiplication. -/
@[simp]
theorem inverseAction_ι (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ)
    (x : ((pullback f).obj F).val.obj U) :
    inverseAction f F U (TensorAlgebra.ι (X.presheaf.obj U) x) = inverseGenerator f F U x := by
  exact TensorAlgebra.lift_ι_apply _ x

/-- Extend the generator action to words and evaluate at the pulled-back unit.  A word
`x₁ ⋯ xₙ` is sent to the product of its pulled-back generators in the same order. -/
noncomputable def inverseApp (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    (TensorAlg.presheaf ((pullback f).obj F)).obj U ⟶
      ((pullback f).obj (TensorAlg.sheaf F)).val.obj U :=
  ModuleCat.ofHom ((AlgebraSheafPullback.evalAt
    (AlgebraSheafPullback.unitValue
      (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (TensorAlg.one F)) U)).comp
    (inverseAction f F U).toLinearMap)

/-- The empty word evaluates to the actual pulled-back unit. -/
@[simp]
theorem inverseApp_one (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    inverseApp f F U (1 : TensorAlgebra (X.presheaf.obj U)
      (((pullback f).obj F).val.obj U)) = AlgebraSheafPullback.unitValue
      (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (TensorAlg.one F)) U := by
  change inverseAction f F U 1 _ = _
  rw [map_one]
  rfl

/-- Local computation of the inverse on a degree-one word. -/
theorem inverseApp_ι (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ)
    (x : ((pullback f).obj F).val.obj U) :
    inverseApp f F U (TensorAlgebra.ι (X.presheaf.obj U) x) = inverseGenerator f F U x
      (AlgebraSheafPullback.unitValue
        (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (TensorAlg.one F)) U) := by
  change inverseAction f F U (TensorAlgebra.ι (X.presheaf.obj U) x) _ = _
  rw [inverseAction_ι]

set_option maxHeartbeats 800000 in
/-- The word action intertwines the restriction maps, including on its argument. -/
theorem inverseAction_naturality (f : X ⟶ Y) (F : Y.Modules)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (a : TensorAlgebra (X.presheaf.obj U) (((pullback f).obj F).val.obj U))
    (z : ((pullback f).obj (TensorAlg.sheaf F)).val.obj U) :
    ((pullback f).obj (TensorAlg.sheaf F)).val.map i (inverseAction f F U a z) =
      inverseAction f F V (((TensorAlg.presheaf ((pullback f).obj F)).map i) a) (((pullback f).obj (TensorAlg.sheaf F)).val.map i z) := by
  let ρ : TensorAlgebra (X.presheaf.obj U) (((pullback f).obj F).val.obj U) →+* TensorAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) :=
    PresheafOfModules.TensorAlgebra.restrictionRingHom X.presheaf ((pullback f).obj F).val i
  change ((pullback f).obj (TensorAlg.sheaf F)).val.map i (inverseAction f F U a z) = inverseAction f F V (ρ a) (((pullback f).obj (TensorAlg.sheaf F)).val.map i z)
  induction a using TensorAlgebra.induction generalizing z with
  | algebraMap r =>
    calc
      _ = ((pullback f).obj (TensorAlg.sheaf F)).val.map i (r • z) :=
        congrArg (((pullback f).obj (TensorAlg.sheaf F)).val.map i) (AlgebraSheafPullback.action_algebraMap (inverseAction f F U) r z)
      _ = ((X.presheaf.map i).hom r) • (((pullback f).obj (TensorAlg.sheaf F)).val.map i z : ((pullback f).obj (TensorAlg.sheaf F)).val.obj V) :=
        ((pullback f).obj (TensorAlg.sheaf F)).val.map_smul i r z
      _ = _ := (AlgebraSheafPullback.action_algebraMap (inverseAction f F V)
        ((X.presheaf.map i).hom r) (((pullback f).obj (TensorAlg.sheaf F)).val.map i z)).symm
      _ = _ := congrArg (fun t : TensorAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (TensorAlg.sheaf F)).val.map i z))
        (PresheafOfModules.TensorAlgebra.restrictionRingHom_scalar X.presheaf ((pullback f).obj F).val i r).symm
  | ι x =>
    calc
      _ = ((pullback f).obj (TensorAlg.sheaf F)).val.map i (inverseGenerator f F U x z) :=
        congrArg (((pullback f).obj (TensorAlg.sheaf F)).val.map i)
          (congrArg (fun k : Module.End (X.presheaf.obj U) (((pullback f).obj (TensorAlg.sheaf F)).val.obj U) ↦ k z) (inverseAction_ι f F U x))
      _ = inverseGenerator f F V (((pullback f).obj F).val.map i x) (((pullback f).obj (TensorAlg.sheaf F)).val.map i z) :=
        AlgebraSheafPullback.leftAction_naturality ((pullback f).map (TensorAlg.ι F))
          (AlgebraSheafPullback.tensorMap f (TensorAlg.sheaf F) (TensorAlg.sheaf F) ≫
            (pullback f).map (TensorAlg.mul F)) i x z
      _ = _ := congrArg (fun k : Module.End (X.presheaf.obj V) (((pullback f).obj (TensorAlg.sheaf F)).val.obj V) ↦ k (((pullback f).obj (TensorAlg.sheaf F)).val.map i z))
        (inverseAction_ι f F V (((pullback f).obj F).val.map i x)).symm
      _ = _ := congrArg (fun t : TensorAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (TensorAlg.sheaf F)).val.map i z))
        (PresheafOfModules.TensorAlgebra.restrictionRingHom_ι X.presheaf ((pullback f).obj F).val i x).symm
  | mul a b ha hb =>
    calc
      _ = ((pullback f).obj (TensorAlg.sheaf F)).val.map i (inverseAction f F U a (inverseAction f F U b z)) :=
        congrArg (((pullback f).obj (TensorAlg.sheaf F)).val.map i) (AlgebraSheafPullback.action_mul (inverseAction f F U) a b z)
      _ = inverseAction f F V (ρ a) (((pullback f).obj (TensorAlg.sheaf F)).val.map i (inverseAction f F U b z)) := ha _
      _ = inverseAction f F V (ρ a) (inverseAction f F V (ρ b) (((pullback f).obj (TensorAlg.sheaf F)).val.map i z)) :=
        congrArg (inverseAction f F V (ρ a)) (hb z)
      _ = _ := (AlgebraSheafPullback.action_mul (inverseAction f F V) (ρ a) (ρ b) (((pullback f).obj (TensorAlg.sheaf F)).val.map i z)).symm
      _ = _ := congrArg (fun t : TensorAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (TensorAlg.sheaf F)).val.map i z)) (ρ.map_mul a b).symm
  | add a b ha hb =>
    calc
      _ = ((pullback f).obj (TensorAlg.sheaf F)).val.map i (inverseAction f F U a z + inverseAction f F U b z) :=
        congrArg (((pullback f).obj (TensorAlg.sheaf F)).val.map i) (AlgebraSheafPullback.action_add (inverseAction f F U) a b z)
      _ = ((pullback f).obj (TensorAlg.sheaf F)).val.map i (inverseAction f F U a z) + ((pullback f).obj (TensorAlg.sheaf F)).val.map i (inverseAction f F U b z) :=
        (((pullback f).obj (TensorAlg.sheaf F)).val.map i).hom.map_add _ _
      _ = inverseAction f F V (ρ a) (((pullback f).obj (TensorAlg.sheaf F)).val.map i z) + inverseAction f F V (ρ b) (((pullback f).obj (TensorAlg.sheaf F)).val.map i z) :=
        congrArg₂ (fun x y : ((pullback f).obj (TensorAlg.sheaf F)).val.obj V ↦ x + y) (ha z) (hb z)
      _ = _ := (AlgebraSheafPullback.action_add (inverseAction f F V) (ρ a) (ρ b) (((pullback f).obj (TensorAlg.sheaf F)).val.map i z)).symm
      _ = _ := congrArg (fun t : TensorAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (TensorAlg.sheaf F)).val.map i z)) (ρ.map_add a b).symm

/-- The word-evaluation maps commute with restriction to smaller opens. -/
theorem inverseApp_naturality (f : X ⟶ Y) (F : Y.Modules)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    (TensorAlg.presheaf ((pullback f).obj F)).map i ≫
        (ModuleCat.restrictScalars (X.presheaf.map i).hom).map (inverseApp f F V) =
      inverseApp f F U ≫ ((pullback f).obj (TensorAlg.sheaf F)).val.map i := by
  ext a
  change inverseAction f F V (((TensorAlg.presheaf ((pullback f).obj F)).map i) a)
      (AlgebraSheafPullback.unitValue
        (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (TensorAlg.one F)) V) =
    ((pullback f).obj (TensorAlg.sheaf F)).val.map i (inverseAction f F U a
      (AlgebraSheafPullback.unitValue
        (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (TensorAlg.one F)) U))
  rw (config := { transparency := .all })
    [inverseAction_naturality, AlgebraSheafPullback.unitValue_naturality]

/-- The presheaf map defined by multiplication of pulled-back words. -/
noncomputable def inversePresheaf (f : X ⟶ Y) (F : Y.Modules) :
    TensorAlg.presheaf ((pullback f).obj F) ⟶ ((pullback f).obj (TensorAlg.sheaf F)).val where
  app U := inverseApp f F U
  naturality := inverseApp_naturality f F

/-- The explicit inverse of the tensor-algebra pullback comparison, obtained by sheafifying
word evaluation in the pulled-back algebra. -/
@[stacks 01CI "tensor-algebra pullback comparison inverse"]
noncomputable def comparisonInv (f : X ⟶ Y) (F : Y.Modules) :
    TensorAlg.sheaf ((pullback f).obj F) ⟶ (pullback f).obj (TensorAlg.sheaf F) :=
  ((SheafOfModules.RingedSite.moduleSheafificationAdjunction X.sheaf).homEquiv _ _).symm
    (inversePresheaf f F ≫ (SheafOfModules.RingedSite.valRestrictionIso X.sheaf _).hom)

/-- Word evaluation and the adjoint comparison are inverse to one another. -/
theorem comparisonInv_inverse (f : X ⟶ Y) (F : Y.Modules) :
    comparison f F ≫ comparisonInv f F = 𝟙 _ ∧
      comparisonInv f F ≫ comparison f F = 𝟙 _ := sorry

/-- Lemma 17.21.3 (01CI) (1): pullback commutes with the tensor-algebra sheaf
construction.  The inverse is the explicit word-evaluation map. -/
@[stacks 01CI "(1), tensor algebra", instance]
instance comparison_isIso (f : X ⟶ Y) (F : Y.Modules) :
    IsIso (comparison f F) :=
  ⟨⟨comparisonInv f F, (comparisonInv_inverse f F).1, (comparisonInv_inverse f F).2⟩⟩

/-- The tensor-algebra pullback comparison followed by its named inverse is the identity. -/
@[simp, stacks 01CI "tensor-algebra comparison forward-inverse law"]
theorem comparison_hom_inv_id (f : X ⟶ Y) (F : Y.Modules) :
    comparison f F ≫ comparisonInv f F = 𝟙 _ := by
  exact (comparisonInv_inverse f F).1

/-- The named tensor-algebra inverse followed by the comparison is the identity. -/
@[simp, stacks 01CI "tensor-algebra comparison inverse-forward law"]
theorem comparison_inv_hom_id (f : X ⟶ Y) (F : Y.Modules) :
    comparisonInv f F ≫ comparison f F = 𝟙 _ := by
  exact (comparisonInv_inverse f F).2

/-- The canonical tensor-algebra pullback comparison as a literal isomorphism. -/
@[stacks 01CI "tensor-algebra pullback comparison isomorphism"]
noncomputable def comparisonIso (f : X ⟶ Y) (F : Y.Modules) :
    (pullback f).obj (TensorAlg.sheaf F) ≅ TensorAlg.sheaf ((pullback f).obj F) :=
  { hom := comparison f F
    inv := comparisonInv f F
    hom_inv_id := comparison_hom_inv_id f F
    inv_hom_id := comparison_inv_hom_id f F }

/-- The forward map of the tensor-algebra pullback comparison isomorphism. -/
@[simp]
theorem comparisonIso_hom (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonIso f F).hom = comparison f F := rfl

/-- The inverse projection of the tensor-algebra comparison isomorphism is the named owner. -/
@[simp, stacks 01CI "tensor-algebra comparison isomorphism inverse"]
theorem comparisonIso_inv (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonIso f F).inv = comparisonInv f F := rfl

/-- The tensor-algebra pullback comparisons are natural in the module sheaf. -/
@[stacks 01CI "(1), tensor-algebra comparison naturality"]
theorem comparison_naturality (f : X ⟶ Y) {F G : Y.Modules} (g : F ⟶ G) :
    (pullback f).map (TensorAlg.map g) ≫ comparison f G =
      comparison f F ≫ TensorAlg.map ((pullback f).map g) := sorry

/-- The tensor-algebra pullback comparison preserves the degree-one inclusion. -/
@[stacks 01CI "(1), tensor-algebra degree-one compatibility"]
theorem comparison_ι (f : X ⟶ Y) (F : Y.Modules) :
    (pullback f).map (TensorAlg.ι F) ≫ comparison f F = TensorAlg.ι ((pullback f).obj F) := sorry

/-- The tensor-algebra pullback comparison preserves the multiplicative unit. -/
@[reassoc, stacks 01CI "(1), tensor-algebra unit compatibility"]
theorem comparison_one (f : X ⟶ Y) (F : Y.Modules) :
    Functor.LaxMonoidal.ε (pullback f) ≫
        (pullback f).map (TensorAlg.one F) ≫ comparison f F =
      TensorAlg.one ((pullback f).obj F) := sorry

/-- The tensor-algebra pullback comparison preserves multiplication. -/
@[reassoc, stacks 01CI "(1), tensor-algebra multiplication compatibility"]
theorem comparison_mul (f : X ⟶ Y) (F : Y.Modules) :
    Functor.LaxMonoidal.μ (pullback f) (TensorAlg.sheaf F) (TensorAlg.sheaf F) ≫
        (pullback f).map (TensorAlg.mul F) ≫ comparison f F =
      tensorHom (comparison f F) (comparison f F) ≫
        TensorAlg.mul ((pullback f).obj F) := sorry

/-- Lemma 17.21.3 (01CI) (1): the natural transformation expressing compatibility of
tensor-algebra sheaves with pullback. Its components are isomorphisms by
`comparison_isIso`. -/
@[stacks 01CI "(1), tensor-algebra pullback natural transformation"]
noncomputable def natTrans (f : X ⟶ Y) :
    TensorAlg.functor Y ⋙ pullback f ⟶ pullback f ⋙ TensorAlg.functor X where
  app F := comparison f F
  naturality := fun {F G} g ↦ comparison_naturality f (F := F) (G := G) g

/-- Every component of the tensor-algebra pullback natural transformation is invertible. -/
@[stacks 01CI "(1), tensor-algebra pullback natural transformation is invertible"]
instance natTrans_isIso (f : X ⟶ Y) : IsIso (natTrans f) := by
  let e : TensorAlg.functor Y ⋙ pullback f ≅ pullback f ⋙ TensorAlg.functor X :=
    NatIso.ofComponents (comparisonIso f) (fun g ↦ comparison_naturality f g)
  exact e.isIso_hom

/-- The tensor-algebra pullback comparison isomorphism is natural in the module sheaf. -/
@[stacks 01CI "tensor-algebra pullback comparison isomorphism naturality"]
theorem comparisonIso_naturality (f : X ⟶ Y) {F G : Y.Modules} (g : F ⟶ G) :
    (TensorAlg.functor Y ⋙ pullback f).map g ≫ (comparisonIso f G).hom =
      (comparisonIso f F).hom ≫ (pullback f ⋙ TensorAlg.functor X).map g := by
  exact comparison_naturality f g

/-- The named inverse comparisons are natural in the module sheaf. -/
@[stacks 01CI "tensor-algebra inverse comparison naturality"]
theorem comparisonInv_naturality (f : X ⟶ Y) {F G : Y.Modules} (g : F ⟶ G) :
    (pullback f ⋙ TensorAlg.functor X).map g ≫ comparisonInv f G =
      comparisonInv f F ≫ (TensorAlg.functor Y ⋙ pullback f).map g := by
  apply (cancel_mono (comparison f G)).1
  change (TensorAlg.map ((pullback f).map g) ≫ comparisonInv f G) ≫ comparison f G =
    (comparisonInv f F ≫ (pullback f).map (TensorAlg.map g)) ≫ comparison f G
  rw (config := { transparency := .all })
    [Category.assoc, comparison_inv_hom_id, Category.comp_id, Category.assoc,
      comparison_naturality, ← Category.assoc, comparison_inv_hom_id, Category.id_comp]

/-- The inverse components of the tensor-algebra natural isomorphism form a named
  natural transformation. -/
@[stacks 01CI "tensor-algebra inverse pullback natural transformation"]
noncomputable def invNatTrans (f : X ⟶ Y) :
    pullback f ⋙ TensorAlg.functor X ⟶ TensorAlg.functor Y ⋙ pullback f where
  app F := comparisonInv f F
  naturality := fun {F G} g ↦ comparisonInv_naturality f g

/-- The tensor-algebra comparison and its inverse natural transformation compose to the identity. -/
@[simp, stacks 01CI "tensor-algebra natural transformation forward-inverse law"]
theorem natTrans_hom_inv_id (f : X ⟶ Y) :
    natTrans f ≫ invNatTrans f = 𝟙 _ := by
  refine NatTrans.ext (funext fun F ↦ ?_)
  exact comparison_hom_inv_id f F

/-- The inverse tensor-algebra natural transformation and comparison compose to the identity. -/
@[simp, stacks 01CI "tensor-algebra natural transformation inverse-forward law"]
theorem natTrans_inv_hom_id (f : X ⟶ Y) :
    invNatTrans f ≫ natTrans f = 𝟙 _ := by
  refine NatTrans.ext (funext fun F ↦ ?_)
  exact comparison_inv_hom_id f F

/-- The tensor-algebra pullback comparisons as a natural isomorphism. -/
@[stacks 01CI "tensor-algebra pullback natural isomorphism"]
noncomputable def comparisonNatIso (f : X ⟶ Y) :
    TensorAlg.functor Y ⋙ pullback f ≅ pullback f ⋙ TensorAlg.functor X where
  hom := natTrans f
  inv := invNatTrans f
  hom_inv_id := natTrans_hom_inv_id f
  inv_hom_id := natTrans_inv_hom_id f

/-- A component of the tensor-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "tensor-algebra pullback natural isomorphism component"]
theorem comparisonNatIso_app (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonNatIso f).app F = comparisonIso f F := by
  apply Iso.ext
  rfl

/-- The forward transformation of the tensor-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "tensor-algebra pullback natural isomorphism hom"]
theorem comparisonNatIso_hom (f : X ⟶ Y) :
    (comparisonNatIso f).hom = natTrans f := rfl

/-- The forward component of the tensor-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "tensor-algebra pullback natural isomorphism hom component"]
theorem comparisonNatIso_hom_app (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonNatIso f).hom.app F = comparison f F := rfl

/-- The inverse transformation of the tensor-algebra natural isomorphism is `invNatTrans`. -/
@[simp, stacks 01CI "tensor-algebra pullback natural isomorphism inverse"]
theorem comparisonNatIso_inv (f : X ⟶ Y) :
    (comparisonNatIso f).inv = invNatTrans f := rfl

/-- The inverse component of the tensor-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "tensor-algebra pullback natural isomorphism inverse component"]
theorem comparisonNatIso_inv_app (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonNatIso f).inv.app F = comparisonInv f F := rfl

end AlgebraicGeometry.RingedSpace.TensorAlg.Pullback

namespace AlgebraicGeometry.RingedSpace.ExteriorAlg.Pullback

variable {X Y : RingedSpace.{u}}

/-- The component on an open set of the adjoint exterior-algebra pullback comparison. -/
noncomputable def app (f : X ⟶ Y) (F : Y.Modules) (U : (Opens Y)ᵒᵖ) :
    (ExteriorAlg.presheaf F).obj U ⟶
      (((pushforward f).obj (ExteriorAlg.sheaf ((pullback f).obj F))).val.obj U) :=
  ModuleCat.exteriorAlgebra.mapRestrictScalars
      ((RingedSpace.Hom.commRingSheafPushforwardMap f).hom.app U).hom
      (((RingedSpace.Hom.pullbackPushforwardAdjunction f).unit.app F).val.app U) ≫
    (ModuleCat.restrictScalars
      ((RingedSpace.Hom.commRingSheafPushforwardMap f).hom.app U).hom).map
      ((SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
        (ExteriorAlg.presheaf ((pullback f).obj F))).app
        (op ((Opens.map f.hom.base).obj U.unop)))

/-- The components of the adjoint exterior-algebra pullback comparison commute with
restriction. -/
theorem app_naturality (f : X ⟶ Y) (F : Y.Modules)
    {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) :
    (ExteriorAlg.presheaf F).map i ≫
        (ModuleCat.restrictScalars (Y.presheaf.map i).hom).map (app f F V) =
      app f F U ≫ ((pushforward f).obj (ExteriorAlg.sheaf ((pullback f).obj F))).val.map i := sorry

/-- The presheaf morphism adjoint to the exterior-algebra pullback comparison before
sheafification. -/
noncomputable def presheaf (f : X ⟶ Y) (F : Y.Modules) :
    ExteriorAlg.presheaf F ⟶ ((pushforward f).obj (ExteriorAlg.sheaf ((pullback f).obj F))).val where
  app U := app f F U
  naturality := app_naturality f F

/-- The pushforward-side adjoint of the exterior-algebra pullback comparison. -/
noncomputable def adjoint (f : X ⟶ Y) (F : Y.Modules) :
    ExteriorAlg.sheaf F ⟶ (pushforward f).obj (ExteriorAlg.sheaf ((pullback f).obj F)) :=
  ((SheafOfModules.RingedSite.moduleSheafificationAdjunction Y.sheaf).homEquiv
    (ExteriorAlg.presheaf F) ((pushforward f).obj (ExteriorAlg.sheaf ((pullback f).obj F)))).symm
      (presheaf f F ≫
        (SheafOfModules.RingedSite.valRestrictionIso Y.sheaf
          ((pushforward f).obj (ExteriorAlg.sheaf ((pullback f).obj F)))).hom)

/-- Lemma 17.21.3 (01CI) (2), comparison morphism: the canonical map from the pullback of an
exterior-algebra sheaf to the exterior algebra of the pulled-back module sheaf. -/
@[stacks 01CI "(2), exterior-algebra comparison morphism"]
noncomputable def comparison (f : X ⟶ Y) (F : Y.Modules) :
    (pullback f).obj (ExteriorAlg.sheaf F) ⟶ ExteriorAlg.sheaf ((pullback f).obj F) :=
  ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _).symm (adjoint f F)

/-- Left multiplication by a pulled-back degree-one generator. -/
noncomputable def inverseGenerator (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    ((pullback f).obj F).val.obj U →ₗ[X.presheaf.obj U]
      Module.End (X.presheaf.obj U) (((pullback f).obj (ExteriorAlg.sheaf F)).val.obj U) :=
  AlgebraSheafPullback.leftAction ((pullback f).map (ExteriorAlg.ι F))
    (AlgebraSheafPullback.tensorMap f (ExteriorAlg.sheaf F) (ExteriorAlg.sheaf F) ≫
      (pullback f).map (ExteriorAlg.mul F)) U

/-- The left actions of pulled-back exterior generators satisfy the exterior relation. -/
theorem inverseGenerator_sq_zero (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ)
    (x : ((pullback f).obj F).val.obj U) :
    inverseGenerator f F U x * inverseGenerator f F U x = 0 := sorry

/-- The explicit action of the sectionwise exterior algebra on its pulled-back sheaf. -/
noncomputable def inverseAction (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    ExteriorAlgebra (X.presheaf.obj U) (((pullback f).obj F).val.obj U) →ₐ[X.presheaf.obj U]
      Module.End (X.presheaf.obj U)
        (((pullback f).obj (ExteriorAlg.sheaf F)).val.obj U) :=
  ExteriorAlgebra.lift (X.presheaf.obj U)
    ⟨inverseGenerator f F U, inverseGenerator_sq_zero f F U⟩

/-- The action on a degree-one generator is the prescribed left multiplication. -/
@[simp]
theorem inverseAction_ι (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ)
    (x : ((pullback f).obj F).val.obj U) :
    inverseAction f F U (ExteriorAlgebra.ι (X.presheaf.obj U) x) = inverseGenerator f F U x := by
  exact ExteriorAlgebra.lift_ι_apply _ _ _ x

/-- Extend the generator action to words and evaluate at the pulled-back unit.  A word
`x₁ ⋯ xₙ` is sent to the product of its pulled-back generators in the same order. -/
noncomputable def inverseApp (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    (ExteriorAlg.presheaf ((pullback f).obj F)).obj U ⟶
      ((pullback f).obj (ExteriorAlg.sheaf F)).val.obj U :=
  ModuleCat.ofHom ((AlgebraSheafPullback.evalAt
    (AlgebraSheafPullback.unitValue
      (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (ExteriorAlg.one F)) U)).comp
    (inverseAction f F U).toLinearMap)

/-- The empty word evaluates to the actual pulled-back unit. -/
@[simp]
theorem inverseApp_one (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    inverseApp f F U (1 : ExteriorAlgebra (X.presheaf.obj U)
      (((pullback f).obj F).val.obj U)) = AlgebraSheafPullback.unitValue
      (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (ExteriorAlg.one F)) U := by
  change inverseAction f F U 1 _ = _
  rw [map_one]
  rfl

/-- Local computation of the inverse on a degree-one word. -/
theorem inverseApp_ι (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ)
    (x : ((pullback f).obj F).val.obj U) :
    inverseApp f F U (ExteriorAlgebra.ι (X.presheaf.obj U) x) = inverseGenerator f F U x
      (AlgebraSheafPullback.unitValue
        (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (ExteriorAlg.one F)) U) := by
  change inverseAction f F U (ExteriorAlgebra.ι (X.presheaf.obj U) x) _ = _
  rw [inverseAction_ι]

set_option maxHeartbeats 800000 in
/-- The word action intertwines the restriction maps, including on its argument. -/
theorem inverseAction_naturality (f : X ⟶ Y) (F : Y.Modules)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (a : ExteriorAlgebra (X.presheaf.obj U) (((pullback f).obj F).val.obj U))
    (z : ((pullback f).obj (ExteriorAlg.sheaf F)).val.obj U) :
    ((pullback f).obj (ExteriorAlg.sheaf F)).val.map i (inverseAction f F U a z) =
      inverseAction f F V (((ExteriorAlg.presheaf ((pullback f).obj F)).map i) a) (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z) := by
  let ρ : ExteriorAlgebra (X.presheaf.obj U) (((pullback f).obj F).val.obj U) →+* ExteriorAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) :=
    ModuleCat.exteriorAlgebra.mapRestrictScalarsRingHom (X.presheaf.map i).hom
      (((pullback f).obj F).val.map i)
  change ((pullback f).obj (ExteriorAlg.sheaf F)).val.map i (inverseAction f F U a z) = inverseAction f F V (ρ a) (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z)
  induction a using ExteriorAlgebra.induction generalizing z with
  | algebraMap r =>
    calc
      _ = ((pullback f).obj (ExteriorAlg.sheaf F)).val.map i (r • z) :=
        congrArg (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i) (AlgebraSheafPullback.action_algebraMap (inverseAction f F U) r z)
      _ = ((X.presheaf.map i).hom r) • (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z : ((pullback f).obj (ExteriorAlg.sheaf F)).val.obj V) :=
        ((pullback f).obj (ExteriorAlg.sheaf F)).val.map_smul i r z
      _ = _ := (AlgebraSheafPullback.action_algebraMap (inverseAction f F V)
        ((X.presheaf.map i).hom r) (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z)).symm
      _ = _ := congrArg (fun t : ExteriorAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z))
        (ModuleCat.exteriorAlgebra.mapRestrictScalarsRingHom_algebraMap
          (X.presheaf.map i).hom (((pullback f).obj F).val.map i) r).symm
  | ι x =>
    calc
      _ = ((pullback f).obj (ExteriorAlg.sheaf F)).val.map i (inverseGenerator f F U x z) :=
        congrArg (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i)
          (congrArg (fun k : Module.End (X.presheaf.obj U) (((pullback f).obj (ExteriorAlg.sheaf F)).val.obj U) ↦ k z) (inverseAction_ι f F U x))
      _ = inverseGenerator f F V (((pullback f).obj F).val.map i x) (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z) :=
        AlgebraSheafPullback.leftAction_naturality ((pullback f).map (ExteriorAlg.ι F))
          (AlgebraSheafPullback.tensorMap f (ExteriorAlg.sheaf F) (ExteriorAlg.sheaf F) ≫
            (pullback f).map (ExteriorAlg.mul F)) i x z
      _ = _ := congrArg (fun k : Module.End (X.presheaf.obj V) (((pullback f).obj (ExteriorAlg.sheaf F)).val.obj V) ↦ k (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z))
        (inverseAction_ι f F V (((pullback f).obj F).val.map i x)).symm
      _ = _ := congrArg (fun t : ExteriorAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z))
        (ModuleCat.exteriorAlgebra.mapRestrictScalarsRingHom_ι
          (X.presheaf.map i).hom (((pullback f).obj F).val.map i) x).symm
  | mul a b ha hb =>
    calc
      _ = ((pullback f).obj (ExteriorAlg.sheaf F)).val.map i (inverseAction f F U a (inverseAction f F U b z)) :=
        congrArg (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i) (AlgebraSheafPullback.action_mul (inverseAction f F U) a b z)
      _ = inverseAction f F V (ρ a) (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i (inverseAction f F U b z)) := ha _
      _ = inverseAction f F V (ρ a) (inverseAction f F V (ρ b) (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z)) :=
        congrArg (inverseAction f F V (ρ a)) (hb z)
      _ = _ := (AlgebraSheafPullback.action_mul (inverseAction f F V) (ρ a) (ρ b) (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z)).symm
      _ = _ := congrArg (fun t : ExteriorAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z)) (ρ.map_mul a b).symm
  | add a b ha hb =>
    calc
      _ = ((pullback f).obj (ExteriorAlg.sheaf F)).val.map i (inverseAction f F U a z + inverseAction f F U b z) :=
        congrArg (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i) (AlgebraSheafPullback.action_add (inverseAction f F U) a b z)
      _ = ((pullback f).obj (ExteriorAlg.sheaf F)).val.map i (inverseAction f F U a z) + ((pullback f).obj (ExteriorAlg.sheaf F)).val.map i (inverseAction f F U b z) :=
        (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i).hom.map_add _ _
      _ = inverseAction f F V (ρ a) (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z) + inverseAction f F V (ρ b) (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z) :=
        congrArg₂ (fun x y : ((pullback f).obj (ExteriorAlg.sheaf F)).val.obj V ↦ x + y) (ha z) (hb z)
      _ = _ := (AlgebraSheafPullback.action_add (inverseAction f F V) (ρ a) (ρ b) (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z)).symm
      _ = _ := congrArg (fun t : ExteriorAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (ExteriorAlg.sheaf F)).val.map i z)) (ρ.map_add a b).symm

/-- The word-evaluation maps commute with restriction to smaller opens. -/
theorem inverseApp_naturality (f : X ⟶ Y) (F : Y.Modules)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    (ExteriorAlg.presheaf ((pullback f).obj F)).map i ≫
        (ModuleCat.restrictScalars (X.presheaf.map i).hom).map (inverseApp f F V) =
      inverseApp f F U ≫ ((pullback f).obj (ExteriorAlg.sheaf F)).val.map i := by
  ext a
  change inverseAction f F V (((ExteriorAlg.presheaf ((pullback f).obj F)).map i) a)
      (AlgebraSheafPullback.unitValue
        (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (ExteriorAlg.one F)) V) =
    ((pullback f).obj (ExteriorAlg.sheaf F)).val.map i (inverseAction f F U a
      (AlgebraSheafPullback.unitValue
        (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (ExteriorAlg.one F)) U))
  rw (config := { transparency := .all })
    [inverseAction_naturality, AlgebraSheafPullback.unitValue_naturality]

/-- The presheaf map defined by multiplication of pulled-back words. -/
noncomputable def inversePresheaf (f : X ⟶ Y) (F : Y.Modules) :
    ExteriorAlg.presheaf ((pullback f).obj F) ⟶ ((pullback f).obj (ExteriorAlg.sheaf F)).val where
  app U := inverseApp f F U
  naturality := inverseApp_naturality f F

/-- The explicit inverse of the exterior-algebra pullback comparison, obtained by sheafifying
word evaluation in the pulled-back algebra. -/
@[stacks 01CI "exterior-algebra pullback comparison inverse"]
noncomputable def comparisonInv (f : X ⟶ Y) (F : Y.Modules) :
    ExteriorAlg.sheaf ((pullback f).obj F) ⟶ (pullback f).obj (ExteriorAlg.sheaf F) :=
  ((SheafOfModules.RingedSite.moduleSheafificationAdjunction X.sheaf).homEquiv _ _).symm
    (inversePresheaf f F ≫ (SheafOfModules.RingedSite.valRestrictionIso X.sheaf _).hom)

/-- Word evaluation and the adjoint comparison are inverse to one another. -/
theorem comparisonInv_inverse (f : X ⟶ Y) (F : Y.Modules) :
    comparison f F ≫ comparisonInv f F = 𝟙 _ ∧
      comparisonInv f F ≫ comparison f F = 𝟙 _ := sorry

/-- Lemma 17.21.3 (01CI) (2): pullback commutes with the exterior-algebra sheaf
construction.  The inverse is the explicit word-evaluation map. -/
@[stacks 01CI "(2), exterior algebra", instance]
instance comparison_isIso (f : X ⟶ Y) (F : Y.Modules) :
    IsIso (comparison f F) :=
  ⟨⟨comparisonInv f F, (comparisonInv_inverse f F).1, (comparisonInv_inverse f F).2⟩⟩

/-- The exterior-algebra pullback comparison followed by its named inverse is the identity. -/
@[simp, stacks 01CI "exterior-algebra comparison forward-inverse law"]
theorem comparison_hom_inv_id (f : X ⟶ Y) (F : Y.Modules) :
    comparison f F ≫ comparisonInv f F = 𝟙 _ := by
  exact (comparisonInv_inverse f F).1

/-- The named exterior-algebra inverse followed by the comparison is the identity. -/
@[simp, stacks 01CI "exterior-algebra comparison inverse-forward law"]
theorem comparison_inv_hom_id (f : X ⟶ Y) (F : Y.Modules) :
    comparisonInv f F ≫ comparison f F = 𝟙 _ := by
  exact (comparisonInv_inverse f F).2

/-- The canonical exterior-algebra pullback comparison as a literal isomorphism. -/
@[stacks 01CI "exterior-algebra pullback comparison isomorphism"]
noncomputable def comparisonIso (f : X ⟶ Y) (F : Y.Modules) :
    (pullback f).obj (ExteriorAlg.sheaf F) ≅ ExteriorAlg.sheaf ((pullback f).obj F) :=
  { hom := comparison f F
    inv := comparisonInv f F
    hom_inv_id := comparison_hom_inv_id f F
    inv_hom_id := comparison_inv_hom_id f F }

/-- The forward map of the exterior-algebra pullback comparison isomorphism. -/
@[simp]
theorem comparisonIso_hom (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonIso f F).hom = comparison f F := rfl

/-- The inverse projection of the exterior-algebra comparison isomorphism is the named owner. -/
@[simp, stacks 01CI "exterior-algebra comparison isomorphism inverse"]
theorem comparisonIso_inv (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonIso f F).inv = comparisonInv f F := rfl

/-- The exterior-algebra pullback comparisons are natural in the module sheaf. -/
@[stacks 01CI "(2), exterior-algebra comparison naturality"]
theorem comparison_naturality (f : X ⟶ Y) {F G : Y.Modules} (g : F ⟶ G) :
    (pullback f).map (ExteriorAlg.map g) ≫ comparison f G =
      comparison f F ≫ ExteriorAlg.map ((pullback f).map g) := sorry

/-- The exterior-algebra pullback comparison preserves the degree-one inclusion. -/
@[stacks 01CI "(2), exterior-algebra degree-one compatibility"]
theorem comparison_ι (f : X ⟶ Y) (F : Y.Modules) :
    (pullback f).map (ExteriorAlg.ι F) ≫ comparison f F = ExteriorAlg.ι ((pullback f).obj F) := sorry

/-- The exterior-algebra pullback comparison preserves the multiplicative unit. -/
@[reassoc, stacks 01CI "(2), exterior-algebra unit compatibility"]
theorem comparison_one (f : X ⟶ Y) (F : Y.Modules) :
    Functor.LaxMonoidal.ε (pullback f) ≫
        (pullback f).map (ExteriorAlg.one F) ≫ comparison f F =
      ExteriorAlg.one ((pullback f).obj F) := sorry

/-- The exterior-algebra pullback comparison preserves multiplication. -/
@[reassoc, stacks 01CI "(2), exterior-algebra multiplication compatibility"]
theorem comparison_mul (f : X ⟶ Y) (F : Y.Modules) :
    Functor.LaxMonoidal.μ (pullback f) (ExteriorAlg.sheaf F) (ExteriorAlg.sheaf F) ≫
        (pullback f).map (ExteriorAlg.mul F) ≫ comparison f F =
      tensorHom (comparison f F) (comparison f F) ≫
        ExteriorAlg.mul ((pullback f).obj F) := sorry

/-- Lemma 17.21.3 (01CI) (2): the natural transformation expressing compatibility of
exterior-algebra sheaves with pullback. Its components are isomorphisms by
`comparison_isIso`. -/
@[stacks 01CI "(2), exterior-algebra pullback natural transformation"]
noncomputable def natTrans (f : X ⟶ Y) :
    ExteriorAlg.functor Y ⋙ pullback f ⟶ pullback f ⋙ ExteriorAlg.functor X where
  app F := comparison f F
  naturality := fun {F G} g ↦ comparison_naturality f (F := F) (G := G) g

/-- Every component of the exterior-algebra pullback natural transformation is invertible. -/
@[stacks 01CI "(2), exterior-algebra pullback natural transformation is invertible"]
instance natTrans_isIso (f : X ⟶ Y) : IsIso (natTrans f) := by
  let e : ExteriorAlg.functor Y ⋙ pullback f ≅ pullback f ⋙ ExteriorAlg.functor X :=
    NatIso.ofComponents (comparisonIso f) (fun g ↦ comparison_naturality f g)
  exact e.isIso_hom

/-- The exterior-algebra pullback comparison isomorphism is natural in the module sheaf. -/
@[stacks 01CI "exterior-algebra pullback comparison isomorphism naturality"]
theorem comparisonIso_naturality (f : X ⟶ Y) {F G : Y.Modules} (g : F ⟶ G) :
    (ExteriorAlg.functor Y ⋙ pullback f).map g ≫ (comparisonIso f G).hom =
      (comparisonIso f F).hom ≫
        (pullback f ⋙ ExteriorAlg.functor X).map g := by
  exact comparison_naturality f g

/-- The named inverse comparisons are natural in the module sheaf. -/
@[stacks 01CI "exterior-algebra inverse comparison naturality"]
theorem comparisonInv_naturality (f : X ⟶ Y) {F G : Y.Modules} (g : F ⟶ G) :
    (pullback f ⋙ ExteriorAlg.functor X).map g ≫ comparisonInv f G =
      comparisonInv f F ≫ (ExteriorAlg.functor Y ⋙ pullback f).map g := by
  apply (cancel_mono (comparison f G)).1
  change (ExteriorAlg.map ((pullback f).map g) ≫ comparisonInv f G) ≫ comparison f G =
    (comparisonInv f F ≫ (pullback f).map (ExteriorAlg.map g)) ≫ comparison f G
  rw (config := { transparency := .all })
    [Category.assoc, comparison_inv_hom_id, Category.comp_id, Category.assoc,
      comparison_naturality, ← Category.assoc, comparison_inv_hom_id, Category.id_comp]

/-- The inverse components of the exterior-algebra natural isomorphism form a named
  natural transformation. -/
@[stacks 01CI "exterior-algebra inverse pullback natural transformation"]
noncomputable def invNatTrans (f : X ⟶ Y) :
    pullback f ⋙ ExteriorAlg.functor X ⟶ ExteriorAlg.functor Y ⋙ pullback f where
  app F := comparisonInv f F
  naturality := fun {F G} g ↦ comparisonInv_naturality f g

/-- The exterior-algebra comparison and its inverse natural transformation compose to the identity. -/
@[simp, stacks 01CI "exterior-algebra natural transformation forward-inverse law"]
theorem natTrans_hom_inv_id (f : X ⟶ Y) :
    natTrans f ≫ invNatTrans f = 𝟙 _ := by
  refine NatTrans.ext (funext fun F ↦ ?_)
  exact comparison_hom_inv_id f F

/-- The inverse exterior-algebra natural transformation and comparison compose to the identity. -/
@[simp, stacks 01CI "exterior-algebra natural transformation inverse-forward law"]
theorem natTrans_inv_hom_id (f : X ⟶ Y) :
    invNatTrans f ≫ natTrans f = 𝟙 _ := by
  refine NatTrans.ext (funext fun F ↦ ?_)
  exact comparison_inv_hom_id f F

/-- The exterior-algebra pullback comparisons as a natural isomorphism. -/
@[stacks 01CI "exterior-algebra pullback natural isomorphism"]
noncomputable def comparisonNatIso (f : X ⟶ Y) :
    ExteriorAlg.functor Y ⋙ pullback f ≅ pullback f ⋙ ExteriorAlg.functor X where
  hom := natTrans f
  inv := invNatTrans f
  hom_inv_id := natTrans_hom_inv_id f
  inv_hom_id := natTrans_inv_hom_id f

/-- A component of the exterior-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "exterior-algebra pullback natural isomorphism component"]
theorem comparisonNatIso_app (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonNatIso f).app F = comparisonIso f F := by
  apply Iso.ext
  rfl

/-- The forward transformation of the exterior-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "exterior-algebra pullback natural isomorphism hom"]
theorem comparisonNatIso_hom (f : X ⟶ Y) :
    (comparisonNatIso f).hom = natTrans f := rfl

/-- The forward component of the exterior-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "exterior-algebra pullback natural isomorphism hom component"]
theorem comparisonNatIso_hom_app (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonNatIso f).hom.app F = comparison f F := rfl

/-- The inverse transformation of the exterior-algebra natural isomorphism is `invNatTrans`. -/
@[simp, stacks 01CI "exterior-algebra pullback natural isomorphism inverse"]
theorem comparisonNatIso_inv (f : X ⟶ Y) :
    (comparisonNatIso f).inv = invNatTrans f := rfl

/-- The inverse component of the exterior-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "exterior-algebra pullback natural isomorphism inverse component"]
theorem comparisonNatIso_inv_app (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonNatIso f).inv.app F = comparisonInv f F := rfl

end AlgebraicGeometry.RingedSpace.ExteriorAlg.Pullback

namespace AlgebraicGeometry.RingedSpace.SymmetricAlg.Pullback

variable {X Y : RingedSpace.{u}}

/-- The component on an open set of the adjoint symmetric-algebra pullback comparison. -/
noncomputable def app (f : X ⟶ Y) (F : Y.Modules) (U : (Opens Y)ᵒᵖ) :
    (SymmetricAlg.presheaf F).obj U ⟶
      (((pushforward f).obj (SymmetricAlg.sheaf ((pullback f).obj F))).val.obj U) :=
  ModuleCat.symmetricAlgebra.mapRestrictScalars
      ((RingedSpace.Hom.commRingSheafPushforwardMap f).hom.app U).hom
      (((RingedSpace.Hom.pullbackPushforwardAdjunction f).unit.app F).val.app U) ≫
    (ModuleCat.restrictScalars
      ((RingedSpace.Hom.commRingSheafPushforwardMap f).hom.app U).hom).map
      ((SheafOfModules.RingedSite.moduleSheafificationUnitToVal X.sheaf
        (SymmetricAlg.presheaf ((pullback f).obj F))).app
        (op ((Opens.map f.hom.base).obj U.unop)))

/-- The components of the adjoint symmetric-algebra pullback comparison commute with
restriction. -/
theorem app_naturality (f : X ⟶ Y) (F : Y.Modules)
    {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) :
    (SymmetricAlg.presheaf F).map i ≫
        (ModuleCat.restrictScalars (Y.presheaf.map i).hom).map (app f F V) =
      app f F U ≫
        ((pushforward f).obj (SymmetricAlg.sheaf ((pullback f).obj F))).val.map i := sorry

/-- The presheaf morphism adjoint to the symmetric-algebra pullback comparison before
sheafification. -/
noncomputable def presheaf (f : X ⟶ Y) (F : Y.Modules) :
    SymmetricAlg.presheaf F ⟶
      ((pushforward f).obj (SymmetricAlg.sheaf ((pullback f).obj F))).val where
  app U := app f F U
  naturality := app_naturality f F

/-- The pushforward-side adjoint of the symmetric-algebra pullback comparison. -/
noncomputable def adjoint (f : X ⟶ Y) (F : Y.Modules) :
    SymmetricAlg.sheaf F ⟶
      (pushforward f).obj (SymmetricAlg.sheaf ((pullback f).obj F)) :=
  ((SheafOfModules.RingedSite.moduleSheafificationAdjunction Y.sheaf).homEquiv
    (SymmetricAlg.presheaf F)
    ((pushforward f).obj (SymmetricAlg.sheaf ((pullback f).obj F)))).symm
      (presheaf f F ≫
        (SheafOfModules.RingedSite.valRestrictionIso Y.sheaf
          ((pushforward f).obj (SymmetricAlg.sheaf ((pullback f).obj F)))).hom)

/-- Lemma 17.21.3 (01CI) (3), comparison morphism: the canonical map from the pullback of a
symmetric-algebra sheaf to the symmetric algebra of the pulled-back module sheaf. -/
@[stacks 01CI "(3), symmetric-algebra comparison morphism"]
noncomputable def comparison (f : X ⟶ Y) (F : Y.Modules) :
    (pullback f).obj (SymmetricAlg.sheaf F) ⟶ SymmetricAlg.sheaf ((pullback f).obj F) :=
  ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _).symm (adjoint f F)

/-- Left multiplication by a pulled-back degree-one generator. -/
noncomputable def inverseGenerator (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    ((pullback f).obj F).val.obj U →ₗ[X.presheaf.obj U]
      Module.End (X.presheaf.obj U) (((pullback f).obj (SymmetricAlg.sheaf F)).val.obj U) :=
  AlgebraSheafPullback.leftAction ((pullback f).map (SymmetricAlg.ι F))
    (AlgebraSheafPullback.tensorMap f (SymmetricAlg.sheaf F) (SymmetricAlg.sheaf F) ≫
      (pullback f).map (SymmetricAlg.mul F)) U

/-- The left actions of pulled-back symmetric generators commute. -/
theorem inverseGenerator_commute (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ)
    (x y : ((pullback f).obj F).val.obj U) :
    Commute (inverseGenerator f F U x) (inverseGenerator f F U y) := sorry

/-- Descend the explicit word action through the symmetric relations. -/
noncomputable def inverseAction (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    SymmetricAlgebra (X.presheaf.obj U) (((pullback f).obj F).val.obj U) →ₐ[X.presheaf.obj U]
      Module.End (X.presheaf.obj U)
        (((pullback f).obj (SymmetricAlg.sheaf F)).val.obj U) :=
  AlgebraSheafPullback.liftCommuting (inverseGenerator f F U) (inverseGenerator_commute f F U)

/-- The action on a degree-one generator is the prescribed left multiplication. -/
@[simp]
theorem inverseAction_ι (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ)
    (x : ((pullback f).obj F).val.obj U) :
    inverseAction f F U (SymmetricAlgebra.ι (X.presheaf.obj U) _ x) = inverseGenerator f F U x := by
  exact AlgebraSheafPullback.liftCommuting_ι _ _ x

/-- Extend the generator action to words and evaluate at the pulled-back unit.  A word
`x₁ ⋯ xₙ` is sent to the product of its pulled-back generators in the same order. -/
noncomputable def inverseApp (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    (SymmetricAlg.presheaf ((pullback f).obj F)).obj U ⟶
      ((pullback f).obj (SymmetricAlg.sheaf F)).val.obj U :=
  ModuleCat.ofHom ((AlgebraSheafPullback.evalAt
    (AlgebraSheafPullback.unitValue
      (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (SymmetricAlg.one F)) U)).comp
    (inverseAction f F U).toLinearMap)

/-- The empty word evaluates to the actual pulled-back unit. -/
@[simp]
theorem inverseApp_one (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ) :
    inverseApp f F U (1 : SymmetricAlgebra (X.presheaf.obj U)
      (((pullback f).obj F).val.obj U)) = AlgebraSheafPullback.unitValue
      (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (SymmetricAlg.one F)) U := by
  change inverseAction f F U 1 _ = _
  rw [map_one]
  rfl

/-- Local computation of the inverse on a degree-one word. -/
theorem inverseApp_ι (f : X ⟶ Y) (F : Y.Modules) (U : (Opens X)ᵒᵖ)
    (x : ((pullback f).obj F).val.obj U) :
    inverseApp f F U (SymmetricAlgebra.ι (X.presheaf.obj U) _ x) = inverseGenerator f F U x
      (AlgebraSheafPullback.unitValue
        (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (SymmetricAlg.one F)) U) := by
  change inverseAction f F U (SymmetricAlgebra.ι (X.presheaf.obj U) _ x) _ = _
  rw [inverseAction_ι]

set_option maxHeartbeats 800000 in
/-- The word action intertwines the restriction maps, including on its argument. -/
theorem inverseAction_naturality (f : X ⟶ Y) (F : Y.Modules)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (a : SymmetricAlgebra (X.presheaf.obj U) (((pullback f).obj F).val.obj U))
    (z : ((pullback f).obj (SymmetricAlg.sheaf F)).val.obj U) :
    ((pullback f).obj (SymmetricAlg.sheaf F)).val.map i (inverseAction f F U a z) =
      inverseAction f F V (((SymmetricAlg.presheaf ((pullback f).obj F)).map i) a) (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z) := by
  let ρ : SymmetricAlgebra (X.presheaf.obj U) (((pullback f).obj F).val.obj U) →+* SymmetricAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) :=
    PresheafOfModules.SymmetricAlgebra.restrictionRingHom X.presheaf ((pullback f).obj F).val i
  change ((pullback f).obj (SymmetricAlg.sheaf F)).val.map i (inverseAction f F U a z) = inverseAction f F V (ρ a) (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z)
  induction a using SymmetricAlgebra.induction generalizing z with
  | algebraMap r =>
    calc
      _ = ((pullback f).obj (SymmetricAlg.sheaf F)).val.map i (r • z) :=
        congrArg (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i) (AlgebraSheafPullback.action_algebraMap (inverseAction f F U) r z)
      _ = ((X.presheaf.map i).hom r) • (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z : ((pullback f).obj (SymmetricAlg.sheaf F)).val.obj V) :=
        ((pullback f).obj (SymmetricAlg.sheaf F)).val.map_smul i r z
      _ = _ := (AlgebraSheafPullback.action_algebraMap (inverseAction f F V)
        ((X.presheaf.map i).hom r) (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z)).symm
      _ = _ := congrArg (fun t : SymmetricAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z))
        (PresheafOfModules.SymmetricAlgebra.restrictionRingHom_onScalar X.presheaf ((pullback f).obj F).val i r).symm
  | ι x =>
    calc
      _ = ((pullback f).obj (SymmetricAlg.sheaf F)).val.map i (inverseGenerator f F U x z) :=
        congrArg (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i)
          (congrArg (fun k : Module.End (X.presheaf.obj U) (((pullback f).obj (SymmetricAlg.sheaf F)).val.obj U) ↦ k z) (inverseAction_ι f F U x))
      _ = inverseGenerator f F V (((pullback f).obj F).val.map i x) (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z) :=
        AlgebraSheafPullback.leftAction_naturality ((pullback f).map (SymmetricAlg.ι F))
          (AlgebraSheafPullback.tensorMap f (SymmetricAlg.sheaf F) (SymmetricAlg.sheaf F) ≫
            (pullback f).map (SymmetricAlg.mul F)) i x z
      _ = _ := congrArg (fun k : Module.End (X.presheaf.obj V) (((pullback f).obj (SymmetricAlg.sheaf F)).val.obj V) ↦ k (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z))
        (inverseAction_ι f F V (((pullback f).obj F).val.map i x)).symm
      _ = _ := congrArg (fun t : SymmetricAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z))
        (PresheafOfModules.SymmetricAlgebra.restrictionRingHom_onGenerator X.presheaf ((pullback f).obj F).val i x).symm
  | mul a b ha hb =>
    calc
      _ = ((pullback f).obj (SymmetricAlg.sheaf F)).val.map i (inverseAction f F U a (inverseAction f F U b z)) :=
        congrArg (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i) (AlgebraSheafPullback.action_mul (inverseAction f F U) a b z)
      _ = inverseAction f F V (ρ a) (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i (inverseAction f F U b z)) := ha _
      _ = inverseAction f F V (ρ a) (inverseAction f F V (ρ b) (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z)) :=
        congrArg (inverseAction f F V (ρ a)) (hb z)
      _ = _ := (AlgebraSheafPullback.action_mul (inverseAction f F V) (ρ a) (ρ b) (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z)).symm
      _ = _ := congrArg (fun t : SymmetricAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z)) (ρ.map_mul a b).symm
  | add a b ha hb =>
    calc
      _ = ((pullback f).obj (SymmetricAlg.sheaf F)).val.map i (inverseAction f F U a z + inverseAction f F U b z) :=
        congrArg (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i) (AlgebraSheafPullback.action_add (inverseAction f F U) a b z)
      _ = ((pullback f).obj (SymmetricAlg.sheaf F)).val.map i (inverseAction f F U a z) + ((pullback f).obj (SymmetricAlg.sheaf F)).val.map i (inverseAction f F U b z) :=
        (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i).hom.map_add _ _
      _ = inverseAction f F V (ρ a) (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z) + inverseAction f F V (ρ b) (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z) :=
        congrArg₂ (fun x y : ((pullback f).obj (SymmetricAlg.sheaf F)).val.obj V ↦ x + y) (ha z) (hb z)
      _ = _ := (AlgebraSheafPullback.action_add (inverseAction f F V) (ρ a) (ρ b) (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z)).symm
      _ = _ := congrArg (fun t : SymmetricAlgebra (X.presheaf.obj V) (((pullback f).obj F).val.obj V) ↦ inverseAction f F V t (((pullback f).obj (SymmetricAlg.sheaf F)).val.map i z)) (ρ.map_add a b).symm

/-- The word-evaluation maps commute with restriction to smaller opens. -/
theorem inverseApp_naturality (f : X ⟶ Y) (F : Y.Modules)
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) :
    (SymmetricAlg.presheaf ((pullback f).obj F)).map i ≫
        (ModuleCat.restrictScalars (X.presheaf.map i).hom).map (inverseApp f F V) =
      inverseApp f F U ≫ ((pullback f).obj (SymmetricAlg.sheaf F)).val.map i := by
  ext a
  change inverseAction f F V (((SymmetricAlg.presheaf ((pullback f).obj F)).map i) a)
      (AlgebraSheafPullback.unitValue
        (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (SymmetricAlg.one F)) V) =
    ((pullback f).obj (SymmetricAlg.sheaf F)).val.map i (inverseAction f F U a
      (AlgebraSheafPullback.unitValue
        (AlgebraSheafPullback.unitMap f ≫ (pullback f).map (SymmetricAlg.one F)) U))
  rw (config := { transparency := .all })
    [inverseAction_naturality, AlgebraSheafPullback.unitValue_naturality]

/-- The presheaf map defined by multiplication of pulled-back words. -/
noncomputable def inversePresheaf (f : X ⟶ Y) (F : Y.Modules) :
    SymmetricAlg.presheaf ((pullback f).obj F) ⟶ ((pullback f).obj (SymmetricAlg.sheaf F)).val where
  app U := inverseApp f F U
  naturality := inverseApp_naturality f F

/-- The explicit inverse of the symmetric-algebra pullback comparison, obtained by sheafifying
word evaluation in the pulled-back algebra. -/
@[stacks 01CI "symmetric-algebra pullback comparison inverse"]
noncomputable def comparisonInv (f : X ⟶ Y) (F : Y.Modules) :
    SymmetricAlg.sheaf ((pullback f).obj F) ⟶ (pullback f).obj (SymmetricAlg.sheaf F) :=
  ((SheafOfModules.RingedSite.moduleSheafificationAdjunction X.sheaf).homEquiv _ _).symm
    (inversePresheaf f F ≫ (SheafOfModules.RingedSite.valRestrictionIso X.sheaf _).hom)

/-- Word evaluation and the adjoint comparison are inverse to one another. -/
theorem comparisonInv_inverse (f : X ⟶ Y) (F : Y.Modules) :
    comparison f F ≫ comparisonInv f F = 𝟙 _ ∧
      comparisonInv f F ≫ comparison f F = 𝟙 _ := sorry

/-- Lemma 17.21.3 (01CI) (3): pullback commutes with the symmetric-algebra sheaf
construction.  The inverse is the explicit word-evaluation map. -/
@[stacks 01CI "(3), symmetric algebra", instance]
instance comparison_isIso (f : X ⟶ Y) (F : Y.Modules) :
    IsIso (comparison f F) :=
  ⟨⟨comparisonInv f F, (comparisonInv_inverse f F).1, (comparisonInv_inverse f F).2⟩⟩

/-- The symmetric-algebra pullback comparison followed by its named inverse is the identity. -/
@[simp, stacks 01CI "symmetric-algebra comparison forward-inverse law"]
theorem comparison_hom_inv_id (f : X ⟶ Y) (F : Y.Modules) :
    comparison f F ≫ comparisonInv f F = 𝟙 _ := by
  exact (comparisonInv_inverse f F).1

/-- The named symmetric-algebra inverse followed by the comparison is the identity. -/
@[simp, stacks 01CI "symmetric-algebra comparison inverse-forward law"]
theorem comparison_inv_hom_id (f : X ⟶ Y) (F : Y.Modules) :
    comparisonInv f F ≫ comparison f F = 𝟙 _ := by
  exact (comparisonInv_inverse f F).2

/-- The canonical symmetric-algebra pullback comparison as a literal isomorphism. -/
@[stacks 01CI "symmetric-algebra pullback comparison isomorphism"]
noncomputable def comparisonIso (f : X ⟶ Y) (F : Y.Modules) :
    (pullback f).obj (SymmetricAlg.sheaf F) ≅ SymmetricAlg.sheaf ((pullback f).obj F) :=
  { hom := comparison f F
    inv := comparisonInv f F
    hom_inv_id := comparison_hom_inv_id f F
    inv_hom_id := comparison_inv_hom_id f F }

/-- The forward map of the symmetric-algebra pullback comparison isomorphism. -/
@[simp]
theorem comparisonIso_hom (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonIso f F).hom = comparison f F := rfl

/-- The inverse projection of the symmetric-algebra comparison isomorphism is the named owner. -/
@[simp, stacks 01CI "symmetric-algebra comparison isomorphism inverse"]
theorem comparisonIso_inv (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonIso f F).inv = comparisonInv f F := rfl

/-- The symmetric-algebra pullback comparisons are natural in the module sheaf. -/
@[stacks 01CI "(3), symmetric-algebra comparison naturality"]
theorem comparison_naturality (f : X ⟶ Y) {F G : Y.Modules} (g : F ⟶ G) :
    (pullback f).map (SymmetricAlg.map g) ≫ comparison f G =
      comparison f F ≫ SymmetricAlg.map ((pullback f).map g) := sorry

/-- The symmetric-algebra pullback comparison preserves the degree-one inclusion. -/
@[stacks 01CI "(3), symmetric-algebra degree-one compatibility"]
theorem comparison_ι (f : X ⟶ Y) (F : Y.Modules) :
    (pullback f).map (SymmetricAlg.ι F) ≫ comparison f F =
      SymmetricAlg.ι ((pullback f).obj F) := sorry

/-- The symmetric-algebra pullback comparison preserves the multiplicative unit. -/
@[reassoc, stacks 01CI "(3), symmetric-algebra unit compatibility"]
theorem comparison_one (f : X ⟶ Y) (F : Y.Modules) :
    Functor.LaxMonoidal.ε (pullback f) ≫
        (pullback f).map (SymmetricAlg.one F) ≫ comparison f F =
      SymmetricAlg.one ((pullback f).obj F) := sorry

/-- The symmetric-algebra pullback comparison preserves multiplication. -/
@[reassoc, stacks 01CI "(3), symmetric-algebra multiplication compatibility"]
theorem comparison_mul (f : X ⟶ Y) (F : Y.Modules) :
    Functor.LaxMonoidal.μ (pullback f) (SymmetricAlg.sheaf F) (SymmetricAlg.sheaf F) ≫
        (pullback f).map (SymmetricAlg.mul F) ≫ comparison f F =
      tensorHom (comparison f F) (comparison f F) ≫
        SymmetricAlg.mul ((pullback f).obj F) := sorry

/-- Lemma 17.21.3 (01CI) (3): the natural transformation expressing compatibility of
symmetric-algebra sheaves with pullback. Its components are isomorphisms by
`comparison_isIso`. -/
@[stacks 01CI "(3), symmetric-algebra pullback natural transformation"]
noncomputable def natTrans (f : X ⟶ Y) :
    SymmetricAlg.functor Y ⋙ pullback f ⟶ pullback f ⋙ SymmetricAlg.functor X where
  app F := comparison f F
  naturality := fun {F G} g ↦ comparison_naturality f (F := F) (G := G) g

/-- Every component of the symmetric-algebra pullback natural transformation is invertible. -/
@[stacks 01CI "(3), symmetric-algebra pullback natural transformation is invertible"]
instance natTrans_isIso (f : X ⟶ Y) : IsIso (natTrans f) := by
  let e : SymmetricAlg.functor Y ⋙ pullback f ≅ pullback f ⋙ SymmetricAlg.functor X :=
    NatIso.ofComponents (comparisonIso f) (fun g ↦ comparison_naturality f g)
  exact e.isIso_hom

/-- The symmetric-algebra pullback comparison isomorphism is natural in the module sheaf. -/
@[stacks 01CI "symmetric-algebra pullback comparison isomorphism naturality"]
theorem comparisonIso_naturality (f : X ⟶ Y) {F G : Y.Modules} (g : F ⟶ G) :
    (SymmetricAlg.functor Y ⋙ pullback f).map g ≫ (comparisonIso f G).hom =
      (comparisonIso f F).hom ≫
        (pullback f ⋙ SymmetricAlg.functor X).map g := by
  exact comparison_naturality f g

/-- The named inverse comparisons are natural in the module sheaf. -/
@[stacks 01CI "symmetric-algebra inverse comparison naturality"]
theorem comparisonInv_naturality (f : X ⟶ Y) {F G : Y.Modules} (g : F ⟶ G) :
    (pullback f ⋙ SymmetricAlg.functor X).map g ≫ comparisonInv f G =
      comparisonInv f F ≫ (SymmetricAlg.functor Y ⋙ pullback f).map g := by
  apply (cancel_mono (comparison f G)).1
  change (SymmetricAlg.map ((pullback f).map g) ≫ comparisonInv f G) ≫ comparison f G =
    (comparisonInv f F ≫ (pullback f).map (SymmetricAlg.map g)) ≫ comparison f G
  rw (config := { transparency := .all })
    [Category.assoc, comparison_inv_hom_id, Category.comp_id, Category.assoc,
      comparison_naturality, ← Category.assoc, comparison_inv_hom_id, Category.id_comp]

/-- The inverse components of the symmetric-algebra natural isomorphism form a named
  natural transformation. -/
@[stacks 01CI "symmetric-algebra inverse pullback natural transformation"]
noncomputable def invNatTrans (f : X ⟶ Y) :
    pullback f ⋙ SymmetricAlg.functor X ⟶ SymmetricAlg.functor Y ⋙ pullback f where
  app F := comparisonInv f F
  naturality := fun {F G} g ↦ comparisonInv_naturality f g

/-- The symmetric-algebra comparison and its inverse natural transformation compose to the identity. -/
@[simp, stacks 01CI "symmetric-algebra natural transformation forward-inverse law"]
theorem natTrans_hom_inv_id (f : X ⟶ Y) :
    natTrans f ≫ invNatTrans f = 𝟙 _ := by
  refine NatTrans.ext (funext fun F ↦ ?_)
  exact comparison_hom_inv_id f F

/-- The inverse symmetric-algebra natural transformation and comparison compose to the identity. -/
@[simp, stacks 01CI "symmetric-algebra natural transformation inverse-forward law"]
theorem natTrans_inv_hom_id (f : X ⟶ Y) :
    invNatTrans f ≫ natTrans f = 𝟙 _ := by
  refine NatTrans.ext (funext fun F ↦ ?_)
  exact comparison_inv_hom_id f F

/-- The symmetric-algebra pullback comparisons as a natural isomorphism. -/
@[stacks 01CI "symmetric-algebra pullback natural isomorphism"]
noncomputable def comparisonNatIso (f : X ⟶ Y) :
    SymmetricAlg.functor Y ⋙ pullback f ≅ pullback f ⋙ SymmetricAlg.functor X where
  hom := natTrans f
  inv := invNatTrans f
  hom_inv_id := natTrans_hom_inv_id f
  inv_hom_id := natTrans_inv_hom_id f

/-- A component of the symmetric-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "symmetric-algebra pullback natural isomorphism component"]
theorem comparisonNatIso_app (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonNatIso f).app F = comparisonIso f F := by
  apply Iso.ext
  rfl

/-- The forward transformation of the symmetric-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "symmetric-algebra pullback natural isomorphism hom"]
theorem comparisonNatIso_hom (f : X ⟶ Y) :
    (comparisonNatIso f).hom = natTrans f := rfl

/-- The forward component of the symmetric-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "symmetric-algebra pullback natural isomorphism hom component"]
theorem comparisonNatIso_hom_app (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonNatIso f).hom.app F = comparison f F := rfl

/-- The inverse transformation of the symmetric-algebra natural isomorphism is `invNatTrans`. -/
@[simp, stacks 01CI "symmetric-algebra pullback natural isomorphism inverse"]
theorem comparisonNatIso_inv (f : X ⟶ Y) :
    (comparisonNatIso f).inv = invNatTrans f := rfl

/-- The inverse component of the symmetric-algebra pullback natural isomorphism. -/
@[simp, stacks 01CI "symmetric-algebra pullback natural isomorphism inverse component"]
theorem comparisonNatIso_inv_app (f : X ⟶ Y) (F : Y.Modules) :
    (comparisonNatIso f).inv.app F = comparisonInv f F := rfl

end AlgebraicGeometry.RingedSpace.SymmetricAlg.Pullback
