module

public import ReasLib.Algebra.Category.CommAlgCat.FilteredColimit.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Module.ULift
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor representatives in filtered colimits of algebras

All maps below are tensor products of the specified cocone legs. We lift the
auxiliary module diagram to accommodate the indexing universes; the statements
about tensors retain the original carriers and require no universe bound.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Limits
open scoped TensorProduct

universe u uJ vJ l

namespace CommAlgCat.FilteredColimit.Tensor

variable {A : Type u} [CommRing A]
variable {J : Type vJ} [Category.{uJ} J]
variable (F : J ⥤ CommAlgCat.{u} A) (c : Cocone F)

/-- The canonical tensor map induced by a specified cocone leg. -/
def stageMap (X : Type u) [AddCommGroup X] [Module A X] (j : J) :
    F.obj j ⊗[A] X →ₗ[A] c.pt ⊗[A] X :=
  (c.ι.app j).hom.toLinearMap.rTensor X

@[simp]
theorem stageMap_tmul (X : Type u) [AddCommGroup X] [Module A X]
    (j : J) (r : F.obj j) (x : X) :
    stageMap F c X j (r ⊗ₜ[A] x) = c.ι.app j r ⊗ₜ[A] x := rfl

/-- The tensor map associated to a diagram transition. -/
def transitionMap (X : Type u) [AddCommGroup X] [Module A X]
    {i j : J} (f : i ⟶ j) : F.obj i ⊗[A] X →ₗ[A] F.obj j ⊗[A] X :=
  (F.map f).hom.toLinearMap.rTensor X

@[simp]
theorem transitionMap_tmul (X : Type u) [AddCommGroup X] [Module A X]
    {i j : J} (f : i ⟶ j) (r : F.obj i) (x : X) :
    transitionMap F X f (r ⊗ₜ[A] x) = F.map f r ⊗ₜ[A] x := rfl

/-- Composition of tensor transitions agrees with composition in the diagram. -/
theorem transitionMap_comp (X : Type u) [AddCommGroup X] [Module A X]
    {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (z : F.obj i ⊗[A] X) :
    transitionMap F X (f ≫ g) z = transitionMap F X g (transitionMap F X f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    simp only [transitionMap_tmul]
    exact congrArg (fun h : F.obj i ⟶ F.obj k ↦ h r ⊗ₜ[A] x) (F.map_comp f g)
  | add z z' hz hz' => simp [hz, hz']

/-- Tensor maps commute with transitions in the given diagram. -/
theorem stageMap_transition (X : Type u) [AddCommGroup X] [Module A X]
    {i j : J} (f : i ⟶ j) (z : F.obj i ⊗[A] X) :
    stageMap F c X j ((F.map f).hom.toLinearMap.rTensor X z) =
      stageMap F c X i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    simp only [LinearMap.rTensor_tmul, stageMap_tmul]
    exact congrArg (fun r : c.pt ↦ r ⊗ₜ[A] x)
      (congrArg (fun g : F.obj i ⟶ c.pt ↦ g r) (c.w f))
  | add z z' hz hz' => simp [hz, hz']

/-- Tensor the fixed algebra on the left with the given diagram. The
transition maps are precisely `id B ⊗ F.map f`. -/
def diagram (B : Type u) [CommRing B] [Algebra A B] : J ⥤ CommAlgCat.{u} A where
  obj j := CommAlgCat.of A (B ⊗[A] F.obj j)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A B) (F.map f).hom)
  map_id j := by ext z <;> simp
  map_comp f g := by ext z <;> simp

/-- The specified cocone on `B ⊗ F`, with legs `id B ⊗ c.ι.app j`. -/
def cocone (B : Type u) [CommRing B] [Algebra A B] : Cocone (diagram F B) where
  pt := CommAlgCat.of A (B ⊗[A] c.pt)
  ι :=
    { app j := CommAlgCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id A B) (c.ι.app j).hom)
      naturality i j f := by
        apply CommAlgCat.hom_ext
        apply Algebra.TensorProduct.ext'
        intro b r
        change b ⊗ₜ[A] c.ι.app j (F.map f r) = b ⊗ₜ[A] c.ι.app i r
        exact congrArg (fun x : c.pt ↦ b ⊗ₜ[A] x)
          (congrArg (fun g : F.obj i ⟶ c.pt ↦ g r) (c.w f)) }

@[simp]
theorem cocone_ι_tmul (B : Type u) [CommRing B] [Algebra A B]
    (j : J) (b : B) (r : F.obj j) :
    (cocone F c B).ι.app j (b ⊗ₜ[A] r) = b ⊗ₜ[A] c.ι.app j r := rfl

/-- The universal carrier comparison from the explicit quotient construction
of the colimit of `B ⊗ F`. It maps each stage class by the specified tensor leg. -/
def carrierComparison (B : Type u) [CommRing B] [Algebra A B] :
    (diagram F B ⋙ forget (CommAlgCat.{u} A)).ColimitType → B ⊗[A] c.pt :=
  (diagram F B ⋙ forget (CommAlgCat.{u} A)).descColimitType
    ((diagram F B ⋙ forget (CommAlgCat.{u} A)).coconeTypesEquiv.symm
      ((forget (CommAlgCat.{u} A)).mapCocone (cocone F c B)))

@[simp]
theorem carrierComparison_ι (B : Type u) [CommRing B] [Algebra A B]
    (j : J) (z : B ⊗[A] F.obj j) :
    carrierComparison F c B
      ((diagram F B ⋙ forget (CommAlgCat.{u} A)).ιColimitType j z) =
        (cocone F c B).ι.app j z := rfl

private def liftedDiagram : J ⥤ ModuleCat.{max u uJ vJ} A where
  obj j := ModuleCat.of A (ULift.{max uJ vJ} (F.obj j))
  map f := ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((F.map f).hom.toLinearMap.comp ULift.moduleEquiv.toLinearMap)
  map_id j := by ext x; simp
  map_comp f g := by ext x; simp

private def liftedCocone : Cocone (liftedDiagram F) where
  pt := ModuleCat.of A (ULift.{max uJ vJ} c.pt)
  ι :=
    { app j := ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
        ((c.ι.app j).hom.toLinearMap.comp ULift.moduleEquiv.toLinearMap)
      naturality i j f := by
        ext x
        apply ULift.ext
        exact congrArg (fun g : F.obj i ⟶ c.pt ↦ g x.down) (c.w f) }

private def tensorRight (X : ModuleCat.{l} A) :
    ModuleCat.{l} A ⥤ ModuleCat.{l} A where
  obj M := ModuleCat.of A (M ⊗[A] X)
  map f := ModuleCat.ofHom (f.hom.rTensor X)
  map_id M := by ext m x; rfl
  map_comp f g := by ext m x; rfl

private def tensorCocone (X : Type u) [AddCommGroup X] [Module A X] :=
  (tensorRight (ModuleCat.of A (ULift.{max uJ vJ} X))).mapCocone (liftedCocone F c)

private def tensorDiagram (X : Type u) [AddCommGroup X] [Module A X] :=
  liftedDiagram F ⋙ tensorRight (ModuleCat.of A (ULift.{max uJ vJ} X))

private def tensorLiftEquiv (M X : Type u) [AddCommGroup M] [Module A M]
    [AddCommGroup X] [Module A X] :
    ULift.{l} M ⊗[A] ULift.{l} X ≃ₗ[A] M ⊗[A] X :=
  TensorProduct.congr ULift.moduleEquiv ULift.moduleEquiv

private theorem tensorLiftEquiv_naturality
    {M N X : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup X] [Module A X] (f : M →ₗ[A] N)
    (z : ULift.{l} M ⊗[A] ULift.{l} X) :
    tensorLiftEquiv.{u, l} N X ((ULift.moduleEquiv.symm.toLinearMap.comp
      (f.comp ULift.moduleEquiv.toLinearMap)).rTensor (ULift.{l} X) z) =
      f.rTensor X (tensorLiftEquiv.{u, l} M X z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m x => rfl
  | add z z' hz hz' => simp [hz, hz']

/-- The explicit filtered module-colimit construction also applies when the
module universe is larger than the coefficient-ring universe. -/
private theorem moduleForgetPreservesBig :
    PreservesFilteredColimitsOfSize.{max u l, max u l}
      (forget (ModuleCat.{max u l} A)) := by
  haveI : PreservesFilteredColimitsOfSize.{max u l, max u l}
      (forget₂ (ModuleCat.{max u l} A) AddCommGrpCat.{max u l}) :=
    { preserves_filtered_colimits := fun K _ _ ↦
      { preservesColimit := fun {G} ↦
          preservesColimit_of_preserves_colimit_cocone
            (ModuleCat.FilteredColimits.colimitCoconeIsColimit G)
            (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit
              (G ⋙ forget₂ (ModuleCat.{max u l} A) AddCommGrpCat.{max u l})) } }
  exact comp_preservesFilteredColimits
    (forget₂ (ModuleCat.{max u l} A) AddCommGrpCat.{max u l})
    (forget AddCommGrpCat.{max u l})

variable [IsFiltered J]
variable [PreservesColimit F (forget (CommAlgCat.{u} A))]

private def liftedCoconeIsColimit (hc : IsColimit c) :
    IsColimit (liftedCocone F c) := by
  have hc' := isColimitOfPreserves (forget (CommAlgCat.{u} A)) hc
  haveI := moduleForgetPreservesBig.{u, max uJ vJ} (A := A)
  haveI : PreservesFilteredColimitsOfSize.{uJ, vJ}
      (forget (ModuleCat.{max u uJ vJ} A)) :=
    preservesFilteredColimitsOfSize_of_univLE.{max u uJ vJ, max u uJ vJ, uJ, vJ} _
  haveI : ReflectsColimit (liftedDiagram F) (forget (ModuleCat.{max u uJ vJ} A)) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget (ModuleCat.{max u uJ vJ} A))
  apply Types.FilteredColimit.isColimitOf
  · intro x
    obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc' x.down
    exact ⟨j, ULift.up y, ULift.ext _ _ hy.symm⟩
  · intro i j x y h
    obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc').mp
      (congrArg ULift.down h)
    exact ⟨k, f, g, ULift.ext _ _ hfg⟩

/-- Tensoring the auxiliary module colimit preserves its universal property.
This is proved directly by currying, without a same-universe monoidal unit. -/
private def tensorCoconeIsColimit (hc : IsColimit c)
    (X : Type u) [AddCommGroup X] [Module A X] :
    IsColimit (tensorCocone F c X) := by
  let h := liftedCoconeIsColimit F c hc
  let curryCocone (s : Cocone (tensorDiagram F X)) : Cocone (liftedDiagram F) :=
    { pt := ModuleCat.of A (ULift.{max uJ vJ} X →ₗ[A] s.pt)
      ι :=
        { app j := ModuleCat.ofHom (TensorProduct.curry (s.ι.app j).hom)
          naturality i j f := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro m
            apply LinearMap.ext
            intro x
            exact congrArg (fun g ↦ g (m ⊗ₜ[A] x)) (s.w f) } }
  refine
    { desc := fun s ↦ ModuleCat.ofHom (TensorProduct.lift (h.desc (curryCocone s)).hom)
      fac := ?_
      uniq := ?_ }
  · intro s j
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m x
    exact congrArg (fun g ↦ (g m) x) (h.fac (curryCocone s) j)
  · intro s m hm
    have he : ModuleCat.ofHom (TensorProduct.curry m.hom) = h.desc (curryCocone s) := by
      change (ModuleCat.ofHom (TensorProduct.curry m.hom) :
        (liftedCocone F c).pt ⟶ (curryCocone s).pt) = _
      refine h.uniq (curryCocone s) (ModuleCat.ofHom (TensorProduct.curry m.hom)) ?_
      intro j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      apply LinearMap.ext
      intro x
      exact congrArg (fun g ↦ g (r ⊗ₜ[A] x)) (hm j)
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro r x
    exact congrArg (fun g ↦ (g r) x) he

private def tensorTypeCoconeIsColimit (hc : IsColimit c)
    (X : Type u) [AddCommGroup X] [Module A X] :
    IsColimit ((forget (ModuleCat.{max u uJ vJ} A)).mapCocone (tensorCocone F c X)) := by
  haveI := moduleForgetPreservesBig.{u, max uJ vJ} (A := A)
  haveI : PreservesFilteredColimitsOfSize.{uJ, vJ}
      (forget (ModuleCat.{max u uJ vJ} A)) :=
    preservesFilteredColimitsOfSize_of_univLE.{max u uJ vJ, max u uJ vJ, uJ, vJ} _
  exact isColimitOfPreserves _ (tensorCoconeIsColimit F c hc X)

/-- Every tensor is represented at one diagram object. -/
theorem exists_rep (hc : IsColimit c) (X : Type u) [AddCommGroup X] [Module A X]
    (z : c.pt ⊗[A] X) :
    ∃ (j : J) (z_j : F.obj j ⊗[A] X), stageMap F c X j z_j = z := by
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (tensorTypeCoconeIsColimit F c hc X) ((tensorLiftEquiv.{u, max uJ vJ} (A := A) c.pt X).symm z)
  refine ⟨j, tensorLiftEquiv.{u, max uJ vJ} (A := A) (F.obj j) X y, ?_⟩
  have h := congrArg (tensorLiftEquiv.{u, max uJ vJ} (A := A) c.pt X) hy
  simpa [tensorCocone, tensorRight, liftedCocone, tensorDiagram, liftedDiagram,
    tensorLiftEquiv_naturality, stageMap] using h

/-- Equality of stage tensors holds after a single transition, for an arbitrary
filtered diagram whose given algebra colimit is preserved on carriers. -/
theorem eventually_eq (hc : IsColimit c) (X : Type u) [AddCommGroup X] [Module A X]
    {i : J} (x y : F.obj i ⊗[A] X)
    (hxy : stageMap F c X i x = stageMap F c X i y) :
    ∃ (j : J) (f : i ⟶ j),
      (F.map f).hom.toLinearMap.rTensor X x = (F.map f).hom.toLinearMap.rTensor X y := by
  let e := tensorLiftEquiv.{u, max uJ vJ} (A := A) (F.obj i) X
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (tensorTypeCoconeIsColimit F c hc X) (e.symm x) (e.symm y)).mp (by
      apply (tensorLiftEquiv.{u, max uJ vJ} (A := A) c.pt X).injective
      simpa [tensorCocone, tensorRight, liftedCocone, tensorDiagram, liftedDiagram,
        tensorLiftEquiv_naturality, stageMap, e] using hxy)
  refine ⟨j, f, ?_⟩
  have h := congrArg (tensorLiftEquiv.{u, max uJ vJ} (A := A) (F.obj j) X) hf
  simpa [tensorCocone, tensorRight, liftedCocone, tensorDiagram, liftedDiagram,
    tensorLiftEquiv_naturality, stageMap, e] using h

/-- A finite family of tensors has representatives at one common stage.
This includes the empty family. -/
theorem exists_reps (hc : IsColimit c) (X : Type u) [AddCommGroup X] [Module A X]
    {α : Type*} [Finite α] (z : α → c.pt ⊗[A] X) :
    ∃ (j : J) (y : α → F.obj j ⊗[A] X), ∀ a, stageMap F c X j (y a) = z a := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  choose j y hy using fun a ↦ exists_rep F c hc X (z a)
  obtain ⟨i, hi⟩ : ∃ i, ∀ a, Nonempty (j a ⟶ i) := by
    simpa using! IsFiltered.sup_objs_exists (Finset.univ.image j)
  let f : ∀ a, j a ⟶ i := fun a ↦ Classical.choice (hi a)
  refine ⟨i, fun a ↦ transitionMap F X (f a) (y a), fun a ↦ ?_⟩
  exact (stageMap_transition F c X (f a) (y a)).trans (hy a)

/-- Finitely many equalities of tensors from a fixed stage hold after one
common transition. No finite generation assumption on the module is needed. -/
theorem eventually_eqs (hc : IsColimit c) (X : Type u) [AddCommGroup X] [Module A X]
    {α : Type*} [Finite α] {i : J} (x y : α → F.obj i ⊗[A] X)
    (hxy : ∀ a, stageMap F c X i (x a) = stageMap F c X i (y a)) :
    ∃ (j : J) (f : i ⟶ j), ∀ a, transitionMap F X f (x a) =
      transitionMap F X f (y a) := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  choose j f hf using fun a ↦ eventually_eq F c hc X (x a) (y a) (hxy a)
  obtain ⟨d⟩ := IsFiltered.cocone_nonempty (WidePushoutShape.wideSpan i j f)
  refine ⟨d.pt, d.ι.app none, fun a ↦ ?_⟩
  have hd : f a ≫ d.ι.app (some a) = d.ι.app none := d.w (.init a)
  rw [← hd, transitionMap_comp, transitionMap_comp]
  exact congrArg (transitionMap F X (d.ι.app (some a))) (hf a)

omit [IsFiltered J] [PreservesColimit F (forget (CommAlgCat.{u} A))] in
/-- The stage comparison commutes with a linear map in the fixed tensor factor. -/
theorem stageMap_naturality {X Y : Type u} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (g : X →ₗ[A] Y) (i : J) (z : F.obj i ⊗[A] X) :
    stageMap F c Y i (g.lTensor (F.obj i) z) =
      g.lTensor c.pt (stageMap F c X i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r x => rfl
  | add z z' hz hz' => simp [hz, hz']

/-- The carrier of the specified cocone `B ⊗ F` is a colimit. The proof
transports the established tensor representative and eventual equality lemmas
through tensor symmetry, without a size bound on either indexing universe. -/
def carrierCoconeIsColimit (hc : IsColimit c)
    (B : Type u) [CommRing B] [Algebra A B] :
    IsColimit ((forget (CommAlgCat.{u} A)).mapCocone (cocone F c B)) := by
  have hn (j : J) (z : B ⊗[A] F.obj j) :
      stageMap F c B j ((TensorProduct.comm A B (F.obj j)) z) =
        (TensorProduct.comm A B c.pt)
          (Algebra.TensorProduct.map (AlgHom.id A B) (c.ι.app j).hom z) := by
    have he :
        (stageMap F c B j).comp (TensorProduct.comm A B (F.obj j)).toLinearMap =
          (TensorProduct.comm A B c.pt).toLinearMap.comp
            (Algebra.TensorProduct.map (AlgHom.id A B) (c.ι.app j).hom).toLinearMap := by
      apply TensorProduct.ext'
      intro b r
      rfl
    exact LinearMap.congr_fun he z
  apply Types.FilteredColimit.isColimitOf'
  · intro z
    obtain ⟨j, y, hy⟩ := exists_rep F c hc B ((TensorProduct.comm A B c.pt) z)
    refine ⟨j, (TensorProduct.comm A B (F.obj j)).symm y, ?_⟩
    change z = Algebra.TensorProduct.map (AlgHom.id A B) (c.ι.app j).hom _
    apply (TensorProduct.comm A B c.pt).injective
    rw [← hn, LinearEquiv.apply_symm_apply]
    exact hy.symm
  · intro i x y hxy
    change Algebra.TensorProduct.map (AlgHom.id A B) (c.ι.app i).hom x =
      Algebra.TensorProduct.map (AlgHom.id A B) (c.ι.app i).hom y at hxy
    obtain ⟨j, f, hf⟩ := eventually_eq F c hc B
      ((TensorProduct.comm A B (F.obj i)) x)
      ((TensorProduct.comm A B (F.obj i)) y) (by rw [hn, hn, hxy])
    refine ⟨j, f, ?_⟩
    change Algebra.TensorProduct.map (AlgHom.id A B) (F.map f).hom x =
      Algebra.TensorProduct.map (AlgHom.id A B) (F.map f).hom y
    apply (TensorProduct.comm A B (F.obj j)).injective
    have ht (z : B ⊗[A] F.obj i) :
        (TensorProduct.comm A B (F.obj j))
          (Algebra.TensorProduct.map (AlgHom.id A B) (F.map f).hom z) =
          transitionMap F B f ((TensorProduct.comm A B (F.obj i)) z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b r => rfl
      | add x y hx hy => simp [hx, hy]
    exact (ht x).trans (hf.trans (ht y).symm)

/-- The algebra map induced by the carrier-colimit universal property. All
ring and scalar compatibility follows by using common-stage representatives. -/
def coconeDesc (hc : IsColimit c)
    (B : Type u) [CommRing B] [Algebra A B] (s : Cocone (diagram F B)) :
    (cocone F c B).pt ⟶ s.pt := by
  let h := carrierCoconeIsColimit F c hc B
  let d : (cocone F c B).pt → s.pt :=
    fun x ↦ h.desc ((forget (CommAlgCat.{u} A)).mapCocone s) x
  have hd (j : J) (z : (diagram F B).obj j) :
      d ((cocone F c B).ι.app j z) = s.ι.app j z :=
    congrArg (fun f ↦ f z) (h.fac ((forget (CommAlgCat.{u} A)).mapCocone s) j)
  apply CommAlgCat.ofHom
  refine
    { toFun := d
      map_zero' := ?zero
      map_one' := ?one
      map_add' := ?add
      map_mul' := ?mul
      commutes' := ?scalar }
  case zero =>
    obtain ⟨j⟩ := (show Nonempty J from IsFiltered.nonempty)
    simpa only [map_zero] using hd j 0
  case one =>
    obtain ⟨j⟩ := (show Nonempty J from IsFiltered.nonempty)
    simpa only [map_one] using hd j 1
  case add =>
    intro x y
    obtain ⟨j, xj, yj, hx, hy⟩ :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂ h x y
    let xj' : (diagram F B).obj j := xj
    let yj' : (diagram F B).obj j := yj
    change (cocone F c B).ι.app j xj' = x at hx
    change (cocone F c B).ι.app j yj' = y at hy
    calc
      d (x + y) = d ((cocone F c B).ι.app j (xj' + yj')) := by rw [map_add, hx, hy]
      _ = s.ι.app j (xj' + yj') := hd j _
      _ = d x + d y := by rw [map_add, ← hd, ← hd, hx, hy]
  case mul =>
    intro x y
    obtain ⟨j, xj, yj, hx, hy⟩ :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂ h x y
    let xj' : (diagram F B).obj j := xj
    let yj' : (diagram F B).obj j := yj
    change (cocone F c B).ι.app j xj' = x at hx
    change (cocone F c B).ι.app j yj' = y at hy
    calc
      d (x * y) = d ((cocone F c B).ι.app j (xj' * yj')) := by rw [map_mul, hx, hy]
      _ = s.ι.app j (xj' * yj') := hd j _
      _ = d x * d y := by rw [map_mul, ← hd, ← hd, hx, hy]
  case scalar =>
    intro a
    obtain ⟨j⟩ := (show Nonempty J from IsFiltered.nonempty)
    let f : (diagram F B).obj j →ₐ[A] (cocone F c B).pt :=
      ((cocone F c B).ι.app j).hom
    let g : (diagram F B).obj j →ₐ[A] s.pt := (s.ι.app j).hom
    have he : d (f (algebraMap A ((diagram F B).obj j) a)) =
        g (algebraMap A ((diagram F B).obj j) a) := hd j _
    rw [f.commutes, g.commutes] at he
    exact he

/-- The specified tensor cocone is also a colimit of algebras. Its descent
map is the unique function supplied by the proven carrier universal property. -/
def coconeIsColimit (hc : IsColimit c)
    (B : Type u) [CommRing B] [Algebra A B] : IsColimit (cocone F c B) where
  desc s := coconeDesc F c hc B s
  fac s j := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    exact congrArg (fun f ↦ f z)
      ((carrierCoconeIsColimit F c hc B).fac
        ((forget (CommAlgCat.{u} A)).mapCocone s) j)
  uniq s m hm := by
    apply (forget (CommAlgCat.{u} A)).map_injective
    change (forget (CommAlgCat.{u} A)).map m =
      (carrierCoconeIsColimit F c hc B).desc ((forget (CommAlgCat.{u} A)).mapCocone s)
    refine (carrierCoconeIsColimit F c hc B).uniq
      ((forget (CommAlgCat.{u} A)).mapCocone s)
      ((forget (CommAlgCat.{u} A)).map m) ?_
    intro j
    ext z
    change m ((cocone F c B).ι.app j z) = s.ι.app j z
    exact congrArg (fun g : (diagram F B).obj j ⟶ s.pt ↦ g z) (hm j)

/-- The original carrier-preservation hypothesis suffices for the tensor
 diagram as well. This is an explicit theorem, so it introduces no competing
 global instance depending on a choice of cocone. -/
theorem preservesCarrier (hc : IsColimit c)
    (B : Type u) [CommRing B] [Algebra A B] :
    PreservesColimit (diagram F B) (forget (CommAlgCat.{u} A)) :=
  preservesColimit_of_preserves_colimit_cocone (coconeIsColimit F c hc B)
    (carrierCoconeIsColimit F c hc B)

/-- The canonical comparison from the quotient carrier colimit is bijective. -/
theorem carrierComparison_bijective (hc : IsColimit c)
    (B : Type u) [CommRing B] [Algebra A B] :
    Function.Bijective (carrierComparison F c B) :=
  (Types.isColimit_iff_coconeTypesIsColimit _ |>.mp
    ⟨carrierCoconeIsColimit F c hc B⟩).bijective

/-- The carrier colimit comparison, with its proven inverse. Its forward
map is exactly `carrierComparison`, not an unspecified equivalence. -/
def carrierComparisonEquiv (hc : IsColimit c)
    (B : Type u) [CommRing B] [Algebra A B] :
    (diagram F B ⋙ forget (CommAlgCat.{u} A)).ColimitType ≃ B ⊗[A] c.pt :=
  Equiv.ofBijective (carrierComparison F c B) (carrierComparison_bijective F c hc B)

@[simp]
theorem carrierComparisonEquiv_ι (hc : IsColimit c)
    (B : Type u) [CommRing B] [Algebra A B] (j : J) (z : B ⊗[A] F.obj j) :
    carrierComparisonEquiv F c hc B
      ((diagram F B ⋙ forget (CommAlgCat.{u} A)).ιColimitType j z) =
        (cocone F c B).ι.app j z := rfl

end CommAlgCat.FilteredColimit.Tensor
