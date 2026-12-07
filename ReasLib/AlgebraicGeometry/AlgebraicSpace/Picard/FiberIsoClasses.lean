module

public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard.Relative

/-!
# Fibrewise isomorphism classes of the Picard stack over `(Sch/B)`

The projection `Picard.Obj f ⥤ SchemesOver B` displays the Picard stack on
schemes over `B`. Its fibrewise isomorphism-class presheaf compares canonically
with `T ↦ Pic(X_T)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.AlgebraicSpace.CohStack (SchemesOver fiber)
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Picard

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The base map of an identity in the Picard category is the identity of its
scheme over the base. -/
theorem toSchemesOverMapId {f : X ⟶ B} (x : Obj f) :
    (𝟙 x : x ⟶ x).base = 𝟙 x.σ := rfl

/-- The base map of a composite in the Picard category is the composite of its
maps of schemes over the base. -/
theorem toSchemesOverMapComp {f : X ⟶ B} {x y z : Obj f}
    (α : x ⟶ y) (β : y ⟶ z) :
    (α ≫ β).base = α.base ≫ β.base := rfl

/-- The projection `(T, g, L) ↦ T` from the Picard category of `f` to schemes
over `B`. -/
def toSchemesOver (f : X ⟶ B) : Obj f ⥤ SchemesOver B where
  obj x := x.σ
  map α := α.base
  map_id := toSchemesOverMapId
  map_comp := fun α β ↦ toSchemesOverMapComp α β

/-- The object part of `toSchemesOver` is the test scheme of a Picard object. -/
theorem toSchemesOver_obj (f : X ⟶ B) (x : Obj f) :
    (toSchemesOver f).obj x = x.σ := rfl

/-- The morphism part of `toSchemesOver` is the underlying map of schemes over
`B`. -/
theorem toSchemesOver_map {f : X ⟶ B} {x y : Obj f} (α : x ⟶ y) :
    (toSchemesOver f).map α = α.base := rfl

/-- Forgetting the structure map of a scheme over `B` recovers the Picard
projection to `Over S`. -/
theorem toSchemesOver_comp_proj (f : X ⟶ B) :
    toSchemesOver f ⋙ CostructuredArrow.proj (ofOverFunctor S) B = p f := rfl

/-- The Picard projection to schemes over `B` is fibered in groupoids. -/
instance toSchemesOver_isFiberedInGroupoids (f : X ⟶ B) :
    Functor.IsFibered.InGroupoids (toSchemesOver f) := by
  have strong : ∀ {a b : Obj f} (α : a ⟶ b),
      (toSchemesOver f).IsStronglyCartesian α.base α := by
    intro a b α
    letI : (p f).IsStronglyCartesian α.base.left α :=
      Functor.IsFibered.InGroupoids.all_isStronglyCartesian α
    refine { toIsHomLift := ?_, universal_property' := ?_ }
    · exact Functor.IsHomLift.map α
    · intro a' g τ hτ
      letI : (toSchemesOver f).IsHomLift (g ≫ α.base) τ := hτ
      have hτp : (p f).IsHomLift (g.left ≫ α.base.left) τ := by
        apply IsHomLift.of_fac' (p f) (g.left ≫ α.base.left) τ rfl rfl
        change τ.base.left = g.left ≫ α.base.left
        simpa [toSchemesOver, p] using
          congrArg (fun k => k.left)
            (@IsHomLift.eq_of_isHomLift _ _ _ _ (toSchemesOver f) _ _
              (g ≫ α.base) τ hτ).symm
      obtain ⟨χ, ⟨hχ, hcomp⟩, huniq⟩ :=
        Functor.IsStronglyCartesian.universal_property (p f) α.base.left α
          g.left (g.left ≫ α.base.left) rfl τ
      letI : (p f).IsHomLift g.left χ := hχ
      have hχbase : χ.base.left = g.left := by
        simpa [p] using
          (@IsHomLift.eq_of_isHomLift _ _ _ _ (p f) _ _ g.left χ hχ).symm
      have hχbase' : χ.base = g := CostructuredArrow.hom_ext χ.base g hχbase
      refine ⟨χ, ?_, ?_⟩
      · refine ⟨?_, hcomp⟩
        apply IsHomLift.of_fac' (toSchemesOver f) g χ rfl rfl
        change χ.base = g
        exact hχbase'
      · intro ψ hψ
        letI : (toSchemesOver f).IsHomLift g ψ := hψ.1
        have hψbase : ψ.base.left = g.left := by
          simpa [toSchemesOver, p] using
            (@IsHomLift.eq_of_isHomLift _ _ _ _ (toSchemesOver f) _ _ g ψ hψ.1).symm
        letI : (p f).IsHomLift g.left ψ := by
          apply IsHomLift.of_fac' (p f) g.left ψ rfl rfl
          change ψ.base.left = g.left
          exact hψbase
        exact huniq ψ ⟨inferInstance, hψ.2⟩
  refine (Functor.IsFibered.InGroupoids.iff_isFibered_allStronglyCartesian
    (toSchemesOver f)).2
    ⟨Functor.IsFibered.of_exists_isStronglyCartesian ?_, ?_⟩
  · intro b R h
    change R ⟶ b.σ at h
    letI : isInvertibleObject b.line := b.invertible
    letI := Modules.isInvertibleObject_pullback (CohStack.fiberMap f h) b.line
    let a : Obj f := ofLine R ((Modules.pullback (CohStack.fiberMap f h)).obj b.line)
    let α : a ⟶ b := homMk h (Iso.refl _)
    refine ⟨a, α, ?_⟩
    exact strong α
  · intro a b α
    exact strong α

/-- The invertible module on `X_T` obtained by transporting the line of a fibre
object along the equality of test schemes. -/
def fiberLine {f : X ⟶ B} {σ : SchemesOver B} (x : (toSchemesOver f).Fiber σ) :
    (fiber f σ).Modules :=
  (Modules.pullback (eqToHom (congrArg (fiber f) x.property.symm))).obj x.val.line

/-- Transport of a fibre object's line along the equality of bases preserves
tensor-invertibility. -/
instance fiberLine_isInvertible {f : X ⟶ B} {σ : SchemesOver B}
    (x : (toSchemesOver f).Fiber σ) : isInvertibleObject (fiberLine x) := by
  change isInvertibleObject
    ((Modules.pullback (eqToHom (congrArg (fiber f) x.property.symm))).obj x.val.line)
  letI : isInvertibleObject x.val.line := x.val.invertible
  let Linv := @isInvertibleObject.inverse _ _ _ x.val.line x.val.invertible
  let tIso := @isInvertibleObject.tensorInverseIso _ _ _ x.val.line x.val.invertible
  let iIso := @isInvertibleObject.inverseTensorIso _ _ _ x.val.line x.val.invertible
  refine (isInvertibleObject.iff_exists_tensorInverse _).mpr ?_
  refine ⟨(Modules.pullback (eqToHom (congrArg (fiber f) x.property.symm))).obj Linv,
    ⟨?_⟩, ⟨?_⟩⟩
  · exact (Modules.PullbackTensor.tensorIso _ _ _).symm ≪≫
      (Modules.pullback _).mapIso tIso ≪≫ Modules.PullbackTensor.unitIso _
  · exact (Modules.PullbackTensor.tensorIso _ _ _).symm ≪≫
      (Modules.pullback _).mapIso iIso ≪≫ Modules.PullbackTensor.unitIso _

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic objects in a Picard fibre determine the same Picard class. -/
theorem fiberLine_picardClass_iso {f : X ⟶ B} {σ : SchemesOver B}
    {x y : (toSchemesOver f).Fiber σ} (h : Nonempty (x ≅ y)) :
    Modules.picardClass (fiberLine x) = Modules.picardClass (fiberLine y) := by
  rcases x with ⟨⟨σ, L, hL⟩, rfl⟩
  rcases y with ⟨⟨τ, N, hN⟩, hy⟩
  change τ = σ at hy
  subst τ
  rcases h with ⟨e⟩
  let α := e.hom.val
  letI : (toSchemesOver f).IsHomLift (𝟙 σ) α := e.hom.property
  have hb : α.base = 𝟙 σ := by
    simpa [toSchemesOver] using IsHomLift.fac' (toSchemesOver f) (𝟙 σ) α
  have ei := α.iso
  rw [hb] at ei
  change (Modules.pullback (SchemeOver.fiberMap f (𝟙 σ))).obj N ≅ L at ei
  rw [SchemeOver.fiberMap_id_eq] at ei
  apply Additive.ext
  apply Units.ext
  exact congr_toSkeleton_of_iso
    ((Modules.pullbackIdIso (fiber f σ)).app L ≪≫ ei.symm)

/-- The Picard class of a fibre object, after transporting its line to `X_T`. -/
def fiberObjPicardClass {f : X ⟶ B} {σ : SchemesOver B}
    (x : (toSchemesOver f).Fiber σ) : (fiber f σ).PicardGroup :=
  Modules.picardClass (fiberLine x)

/-- The Picard class of a fibre object is the class of its transported line. -/
theorem fiberObjPicardClass_eq {f : X ⟶ B} {σ : SchemesOver B}
    (x : (toSchemesOver f).Fiber σ) :
    fiberObjPicardClass x = Modules.picardClass (fiberLine x) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The line isomorphism of a lifted Picard arrow induces Picard pullback on
the transported fibre classes. -/
theorem fiberObjPicardClass_eq_pullback_of_lift {f : X ⟶ B}
    {σ τ : SchemesOver B} (x : (toSchemesOver f).Fiber σ)
    (y : (toSchemesOver f).Fiber τ) (h : σ ⟶ τ) (α : x.val ⟶ y.val)
    (hα : (toSchemesOver f).IsHomLift h α) :
    fiberObjPicardClass x = picardPullback (CohStack.fiberMap f h)
      (fiberObjPicardClass y) := by
  rcases x with ⟨⟨σ, L, hL⟩, rfl⟩
  rcases y with ⟨⟨τ, N, hN⟩, rfl⟩
  letI := hα
  have hb : α.base = h := by
    simpa [toSchemesOver] using IsHomLift.fac' (toSchemesOver f) h α
  have ei := α.iso
  rw [hb] at ei
  apply Additive.ext
  apply Units.ext
  exact congr_toSkeleton_of_iso
    ((Modules.pullbackIdIso (fiber f σ)).app L ≪≫ ei.symm ≪≫
      (Modules.pullback (CohStack.fiberMap f h)).mapIso
        ((fromSkeletonToSkeletonIso
          ((Modules.pullback (𝟙 (fiber f τ))).obj N)) ≪≫
            (Modules.pullbackIdIso (fiber f τ)).app N).symm)

/-- The canonical map sending a fibrewise isomorphism class of invertible sheaves
on `X_T` to the corresponding class in `Pic(X_T)`. -/
def fiberIsoClassToPresheaf (f : X ⟶ B) :
    Functor.fiberIsoClassPresheaf (toSchemesOver f) ⟶ RelativePicard.presheaf f where
  app σ :=
    TypeCat.ofHom <|
      Quotient.lift (fun x ↦ fiberObjPicardClass x)
        (fun x y h ↦ fiberLine_picardClass_iso h)
  naturality := by
    intro σ τ h
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    let χ := Functor.Cleavage.ofIsFibered (toSchemesOver f)
    change fiberObjPicardClass (χ.reindexObj h.unop x) =
      picardPullback (CohStack.fiberMap f h.unop) (fiberObjPicardClass x)
    exact fiberObjPicardClass_eq_pullback_of_lift _ _ h.unop
      (χ.cartesianHom h.unop x) (χ.reindexLift h.unop x).isStronglyCartesian.toIsHomLift

/-- The inverse comparison sending a Picard class on `X_T` to the isomorphism
class of a chosen invertible representative, viewed in the fibre over `T`. -/
def presheafToFiberIsoClass (f : X ⟶ B) :
    RelativePicard.presheaf f ⟶ Functor.fiberIsoClassPresheaf (toSchemesOver f) where
  app σ :=
    TypeCat.ofHom fun x ↦
      Quotient.mk''
        (⟨ofLine σ.unop (PicardGroup.repr x), rfl⟩ : (toSchemesOver f).Fiber σ.unop)
  naturality := by
    intro σ τ h
    apply ConcreteCategory.hom_ext
    intro x
    let a : Obj f := ofLine σ.unop (PicardGroup.repr x)
    let b : Obj f := ofLine τ.unop
      (PicardGroup.repr (picardPullback (CohStack.fiberMap f h.unop) x))
    let α : b ⟶ a := homMk h.unop
      (fromSkeletonToSkeletonIso
        ((Modules.pullback (CohStack.fiberMap f h.unop)).obj
          (PicardGroup.repr x))).symm
    exact (Functor.fiberIsoClassPresheaf.tautologicalSection.naturality
      (toSchemesOver f) α.op).symm

/-- On a represented fibre object, `fiberIsoClassToPresheaf` evaluates to the
Picard class of the transported line. -/
theorem fiberIsoClassToPresheaf_app_mk (f : X ⟶ B) {σ : SchemesOver B}
    (x : (toSchemesOver f).Fiber σ) :
    (fiberIsoClassToPresheaf f).app (op σ) (Quotient.mk'' x) =
      fiberObjPicardClass x := rfl

/-- `presheafToFiberIsoClass` sends a Picard class to the fibrewise isomorphism
class of `ofLine` of its chosen representative. -/
theorem presheafToFiberIsoClass_app (f : X ⟶ B) (σ : SchemesOver B)
    (x : (fiber f σ).PicardGroup) :
    (presheafToFiberIsoClass f).app (op σ) x =
      Quotient.mk'' ⟨ofLine σ (PicardGroup.repr x), rfl⟩ := rfl

/-- The comparison `Ob(fibre)/≅ → Pic(X_T)` is inverse to the representative
class map. -/
theorem fiberIsoClassToPresheaf_comp_inv (f : X ⟶ B) :
    fiberIsoClassToPresheaf f ≫ presheafToFiberIsoClass f = 𝟙 _ := by
  apply NatTrans.ext
  funext σ
  rcases σ with ⟨σ⟩
  apply ConcreteCategory.hom_ext
  intro q
  refine Quotient.inductionOn q ?_
  clear q
  rintro ⟨x, hx⟩
  change x.σ = σ at hx
  subst σ
  let a : (toSchemesOver f).Fiber x.σ := ⟨x, rfl⟩
  let b : (toSchemesOver f).Fiber x.σ :=
    ⟨ofLine x.σ (PicardGroup.repr (fiberObjPicardClass a)), rfl⟩
  let α : a ⟶ b := ⟨homMk (𝟙 x.σ)
    ((CohStack.pullbackFiberMapIdIso f x.σ).app b.val.line ≪≫
      (Modules.pullbackIdIso (fiber f x.σ)).app b.val.line ≪≫
      MonoidalCategory.PicardGroup.reprMkIso (fiberLine a) ≪≫
      (Modules.pullbackIdIso (fiber f x.σ)).app x.line), by
        apply IsHomLift.of_fac' (toSchemesOver f) (𝟙 x.σ) _ a.property b.property
        change 𝟙 x.σ = 𝟙 x.σ ≫ 𝟙 x.σ ≫ 𝟙 x.σ
        simp⟩
  letI : IsIso α := Functor.IsFibered.InGroupoids.hom_isIso x.σ α
  exact Quotient.sound ⟨(asIso α).symm⟩

/-- The representative class map is inverse to `Ob(fibre)/≅ → Pic(X_T)`. -/
theorem fiberIsoClassInv_comp_toPresheaf (f : X ⟶ B) :
    presheafToFiberIsoClass f ≫ fiberIsoClassToPresheaf f = 𝟙 _ := by
  apply NatTrans.ext
  funext σ
  apply ConcreteCategory.hom_ext
  intro x
  apply Additive.ext
  apply Units.ext
  change toSkeleton ((Modules.pullback (𝟙 (fiber f σ.unop))).obj
    (PicardGroup.repr x)) = (Additive.toMul x).val
  exact (congr_toSkeleton_of_iso
    ((Modules.pullbackIdIso (fiber f σ.unop)).app (PicardGroup.repr x))).trans
      (toSkeleton_fromSkeleton_obj (Additive.toMul x).val)

end AlgebraicGeometry.AlgebraicSpace.Picard

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The canonical comparison from fibrewise isomorphism classes of the Picard
category to the relative Picard presheaf becomes an isomorphism after fppf
sheafification. -/
instance picardFunctor_sheafify_fiberIsoClasses (f : X ⟶ B) :
    IsIso ((presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).map
      (Picard.fiberIsoClassToPresheaf f)) := by
  let e : Functor.fiberIsoClassPresheaf (Picard.toSchemesOver f) ≅
      RelativePicard.presheaf f :=
    { hom := Picard.fiberIsoClassToPresheaf f
      inv := Picard.presheafToFiberIsoClass f
      hom_inv_id := Picard.fiberIsoClassToPresheaf_comp_inv f
      inv_hom_id := Picard.fiberIsoClassInv_comp_toPresheaf f }
  exact ((presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).mapIso e).isIso_hom

end AlgebraicGeometry.AlgebraicSpace
