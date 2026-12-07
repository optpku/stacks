module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.Assembly
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.LocalEquivalence
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Local models of the completed stack

Each completed object is compared on its stored cover with its stored local
objects. Hom preimages in the completion use the original prestack descent
preimage on the representative's actual cover.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology
open scoped CategoryTheory.Bicategory

noncomputable section

universe u v uF vF uX vX

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})

set_option backward.isDefEq.respectTransparency false in
/-- A local model is compared to the restricted datum on its actual pullback cover. -/
def localComparisonRaw {U : C} (a : Object J F U) (I : a.cover.Arrow) :
    RawHom J F (ofObject J F (a.datum.obj I)) (pullbackObject J F I.f a) where
  cover := a.cover.pullback I.f
  left := le_top
  right := le_rfl
  arrow :=
    { hom L := a.datum.hom (L.f ≫ I.f) (i₁ := I) (i₂ := L.base)
        L.f (𝟙 L.Y) rfl (Category.id_comp _)
        ≫ (F.mapId (.mk (op L.Y))).hom.toNatTrans.app (a.datum.obj L.base)
      comm := by
        intro T q L M k l hk hl
        let δ (N : (a.cover.pullback I.f).Arrow) :=
          a.datum.hom (N.f ≫ I.f) (i₁ := I) (i₂ := N.base)
            N.f (𝟙 N.Y) rfl (Category.id_comp _)
        change (F.map k.op.toLoc).toFunctor.map
            (δ L ≫ (F.mapId (.mk (op L.Y))).hom.toNatTrans.app _) ≫
            a.datum.hom (q ≫ I.f) (i₁ := L.base) (i₂ := M.base) k l _ _ =
          ((F.mapComp' L.f.op.toLoc k.op.toLoc q.op.toLoc (congrArg (fun f : T ⟶ I.Y ↦ f.op.toLoc) hk)).inv.toNatTrans.app _ ≫
            (F.mapComp' M.f.op.toLoc l.op.toLoc q.op.toLoc (congrArg (fun f : T ⟶ I.Y ↦ f.op.toLoc) hl)).hom.toNatTrans.app _) ≫
              (F.map l.op.toLoc).toFunctor.map
                (δ M ≫ (F.mapId (.mk (op M.Y))).hom.toNatTrans.app _)
        rw [Functor.map_comp, Functor.map_comp,
          Pseudofunctor.LocallyDiscreteOpToCat.map_eq_pullHom (δ L) k q k hk (Category.comp_id k),
          Pseudofunctor.LocallyDiscreteOpToCat.map_eq_pullHom (δ M) l q l hl (Category.comp_id l)]
        dsimp only [δ]
        rw [a.datum.pullHom_hom k (L.f ≫ I.f) (q ≫ I.f)
            (by rw [← Category.assoc, hk]) (i₁ := I) (i₂ := L.base) L.f (𝟙 L.Y) rfl (Category.id_comp _)
            q k hk (Category.comp_id k),
          a.datum.pullHom_hom l (M.f ≫ I.f) (q ≫ I.f)
            (by rw [← Category.assoc, hl]) (i₁ := I) (i₂ := M.base) M.f (𝟙 M.Y) rfl (Category.id_comp _)
            q l hl (Category.comp_id l)]
        have unit (N : (a.cover.pullback I.f).Arrow) (f : T ⟶ N.Y) :
            (F.mapComp' (𝟙 N.Y).op.toLoc f.op.toLoc f.op.toLoc
              (congrArg (fun g : T ⟶ N.Y ↦ g.op.toLoc) (Category.comp_id f))).hom.toNatTrans.app
                (a.datum.obj N.base) =
              (F.map f.op.toLoc).toFunctor.map
                ((F.mapId (.mk (op N.Y))).inv.toNatTrans.app (a.datum.obj N.base)) := by
          simpa using F.mapComp'_id_comp_hom_app f.op.toLoc (a.datum.obj N.base)
        rw [unit L k, unit M l]
        simp [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc] }

set_option backward.isDefEq.respectTransparency false in
/-- The reverse local comparison uses the reverse original descent arrow. -/
def localComparisonInverseRaw {U : C} (a : Object J F U) (I : a.cover.Arrow) :
    RawHom J F (pullbackObject J F I.f a) (ofObject J F (a.datum.obj I)) where
  cover := a.cover.pullback I.f
  left := le_rfl
  right := le_top
  arrow :=
    { hom L := (F.mapId (.mk (op L.Y))).inv.toNatTrans.app (a.datum.obj L.base)
        ≫ a.datum.hom (L.f ≫ I.f) (i₁ := L.base) (i₂ := I)
          (𝟙 L.Y) L.f (Category.id_comp _) rfl
      comm := by
        let e : restrictDatum J F (ofObject J F (a.datum.obj I)).datum
              (R := a.cover.pullback I.f) le_top ≅
            restrictDatum J F (pullbackObject J F I.f a).datum le_rfl :=
          Pseudofunctor.DescentData.isoMk
            (fun L ↦ a.datum.iso (L.f ≫ I.f) (i₁ := I) (i₂ := L.base)
              L.f (𝟙 L.Y) rfl (Category.id_comp _) ≪≫
                (Cat.Hom.toNatIso (F.mapId (.mk (op L.Y)))).app (a.datum.obj L.base))
            (fun {T} q {L M} k l hk hl ↦ (localComparisonRaw J F a I).arrow.comm q k l hk hl)
        exact e.inv.comm }

set_option backward.isDefEq.respectTransparency false in
/-- The stored local object and the restricted completion are explicitly isomorphic. -/
def localComparisonIso {U : C} (a : Object J F U) (I : a.cover.Arrow) :
    ofObject J F (a.datum.obj I) ≅ pullbackObject J F I.f a where
  hom := _root_.Quotient.mk'' (localComparisonRaw J F a I)
  inv := _root_.Quotient.mk'' (localComparisonInverseRaw J F a I)
  hom_inv_id := by
    apply _root_.Quotient.sound
    refine ⟨a.cover.pullback I.f, le_inf le_rfl le_rfl, le_top, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro L
    change (a.datum.hom (L.f ≫ I.f) (i₁ := I) (i₂ := L.base) L.f (𝟙 L.Y) rfl (Category.id_comp _) ≫
        (F.mapId (.mk (op L.Y))).hom.toNatTrans.app (a.datum.obj L.base)) ≫
        ((F.mapId (.mk (op L.Y))).inv.toNatTrans.app (a.datum.obj L.base) ≫
          a.datum.hom (L.f ≫ I.f) (i₁ := L.base) (i₂ := I) (𝟙 L.Y) L.f (Category.id_comp _) rfl) = 𝟙 _
    simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc,
      Pseudofunctor.DescentData.hom_comp]
    exact a.datum.hom_self (L.f ≫ I.f) (i := I) L.f rfl
  inv_hom_id := by
    apply _root_.Quotient.sound
    refine ⟨a.cover.pullback I.f, le_inf le_rfl le_rfl, le_rfl, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro L
    change ((F.mapId (.mk (op L.Y))).inv.toNatTrans.app (a.datum.obj L.base) ≫
          a.datum.hom (L.f ≫ I.f) (i₁ := L.base) (i₂ := I) (𝟙 L.Y) L.f (Category.id_comp _) rfl) ≫
        (a.datum.hom (L.f ≫ I.f) (i₁ := I) (i₂ := L.base) L.f (𝟙 L.Y) rfl (Category.id_comp _) ≫
          (F.mapId (.mk (op L.Y))).hom.toNatTrans.app (a.datum.obj L.base)) = 𝟙 _
    simp only [Category.assoc, Pseudofunctor.DescentData.hom_comp_assoc]
    rw [a.datum.hom_self (L.f ≫ I.f) (i := L.base) (𝟙 L.Y) (Category.id_comp _)]
    simp

/-- The arrows stored by an actual cover form a covering family. -/
theorem coverArrows_mem {U : C} (R : J.Cover U) :
    Sieve.ofArrows (fun I : R.Arrow ↦ I.Y) (fun I ↦ I.f) ∈ J U :=
  J.superset_covering
    (fun V f hf ↦ Sieve.ofArrows_mk _ _ (⟨V, f, hf⟩ : R.Arrow)) R.2

/-- A representative between maximal-cover objects is an original descent morphism. -/
def unitRepresentativeDatum {U : C} {x y : F.obj (.mk (op U))}
    (φ : RawHom J F (ofObject J F x) (ofObject J F y)) :
    (F.toDescentData (fun I : φ.cover.Arrow ↦ I.f)).obj x ⟶
      (F.toDescentData (fun I : φ.cover.Arrow ↦ I.f)).obj y where
  hom I := φ.arrow.hom I
  comm := by
    intro T q I L k l hk hl
    exact φ.arrow.comm q k l hk hl

/-- The original prestack supplies the actual global preimage of the stored
descent morphism, on the representative's original cover. -/
def unitPreimage (hF : F.IsPrestack J) {U : C} {x y : F.obj (.mk (op U))}
    (φ : (unitFunctor J F U).obj x ⟶ (unitFunctor J F U).obj y) : x ⟶ y := by
  letI := hF
  let raw := Quotient.out φ
  exact (F.fullyFaithfulToDescentData (fun I : raw.cover.Arrow ↦ I.f)
    (coverArrows_mem J raw.cover)).preimage (unitRepresentativeDatum J F raw)

/-- Descent on a covering sieve detects original arrows of a prestack. -/
theorem unitFunctor_map_injective (hF : F.IsPrestack J) {U : C}
    {x y : F.obj (.mk (op U))} :
    Function.Injective ((unitFunctor J F U).map : (x ⟶ y) → _) := by
  intro f g h
  obtain ⟨R, hR₁, hR₂, hR⟩ := _root_.Quotient.exact h
  letI := hF
  apply (F.fullyFaithfulToDescentData (fun I : R.Arrow ↦ I.f)
    (coverArrows_mem J R)).map_injective
  apply Pseudofunctor.DescentData.hom_ext
  intro I
  exact congrArg (fun d ↦ d.hom I) hR

/-- Mapping the explicit descent preimage recovers the completion arrow on its stored cover. -/
theorem unitPreimage_map_preimage (hF : F.IsPrestack J) {U : C}
    {x y : F.obj (.mk (op U))}
    (φ : (unitFunctor J F U).obj x ⟶ (unitFunctor J F U).obj y) :
    (unitFunctor J F U).map (unitPreimage J F hF φ) = φ := by
  letI := hF
  let raw := _root_.Quotient.out φ
  have h := (F.fullyFaithfulToDescentData (fun I : raw.cover.Arrow ↦ I.f)
    (coverArrows_mem J raw.cover)).map_preimage (unitRepresentativeDatum J F raw)
  conv_rhs => rw [← _root_.Quotient.out_eq φ]
  apply _root_.Quotient.sound
  refine ⟨raw.cover, le_top, le_rfl, ?_⟩
  apply Pseudofunctor.DescentData.hom_ext
  intro I
  exact congrArg (fun d ↦ d.hom I) h

/-- The same explicit preimage is a left inverse on original arrows. -/
theorem unitPreimage_preimage_map (hF : F.IsPrestack J) {U : C}
    {x y : F.obj (.mk (op U))} (φ : x ⟶ y) :
    unitPreimage J F hF ((unitFunctor J F U).map φ) = φ :=
  unitFunctor_map_injective J F hF
    (unitPreimage_map_preimage J F hF ((unitFunctor J F U).map φ))

/-- The unit on a prestack has actual inverse functions on Hom types. -/
def unitFullyFaithful (hF : F.IsPrestack J) (U : C) : (unitFunctor J F U).FullyFaithful where
  preimage := unitPreimage J F hF
  map_preimage := unitPreimage_map_preimage J F hF
  preimage_map := unitPreimage_preimage_map J F hF

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)

/-- A stored local fibre object is an actual original object over that same base. -/
def originalModel {U : C} (a : DescentCompletion.Object J (localFibers J p χ) U)
    (I : a.cover.Arrow) : p.Fiber I.Y :=
  ⟨(a.datum.obj I).1.obj.obj, (a.datum.obj I).2⟩

/-- Both representations have the same original object and maximal-cover
datum, after transporting its stored fibre-index equality. -/
theorem originalModel_image {U : C}
    (a : DescentCompletion.Object J (localFibers J p χ) U) (I : a.cover.Arrow) :
    ((comparison J p χ).fiberFunctor I.Y).obj (originalModel J p χ a I) =
      (Pseudofunctor.CoGrothendieck.standardFiber
        (completedPresheaf J p χ).toPseudofunctor' I.Y).obj
          (DescentCompletion.ofObject J (localFibers J p χ) (a.datum.obj I)) := by
  have h (V : C) (x : (Localized.projection J p χ).Fiber V) :
      ((comparison J p χ).fiberFunctor V).obj (⟨x.1.obj.obj, x.2⟩ : p.Fiber V) =
        (Pseudofunctor.CoGrothendieck.standardFiber
          (completedPresheaf J p χ).toPseudofunctor' V).obj
          (DescentCompletion.ofObject J (localFibers J p χ) x) := by
    rcases x with ⟨⟨⟨x⟩⟩, rfl⟩
    rfl
  exact h I.Y (a.datum.obj I)

/-- The local model's image is compared to the native chosen restriction by
the explicit local descent isomorphism and two actual Cartesian factors. -/
def modelComparisonIso {U : C}
    (a : DescentCompletion.Object J (localFibers J p χ) U) (I : a.cover.Arrow) :
    ((comparison J p χ).fiberFunctor I.Y).obj (originalModel J p χ a I) ≅
      I.f⁎[Functor.Cleavage.ofIsFibered (targetProjection J p χ)]
        ((Pseudofunctor.CoGrothendieck.standardFiber
          (completedPresheaf J p χ).toPseudofunctor' U).obj a) :=
  eqToIso (originalModel_image J p χ a I) ≪≫
  (Pseudofunctor.CoGrothendieck.standardFiber
    (completedPresheaf J p χ).toPseudofunctor' I.Y).mapIso
      (DescentCompletion.localComparisonIso J (localFibers J p χ) a I) ≪≫
    Pseudofunctor.CoGrothendieck.restrictionIso
      (completedPresheaf J p χ).toPseudofunctor' I.f a

/-- Every target object is locally in the image on its own stored cover,
with its stored original local models and explicit comparison isomorphisms. -/
theorem comparisonLocallyEssentiallySurjective [p.IsFibered] :
    CartesianBasedFunctor.LocallyEssentiallySurjective J (comparison J p χ) := by
  intro U y
  rcases y with ⟨⟨V, a⟩, h⟩
  change V = U at h
  subst U
  apply J.superset_covering (S := (a.cover : Sieve V)) _ a.cover.2
  intro W f hf
  let I : a.cover.Arrow := ⟨W, f, hf⟩
  exact ⟨originalModel J p χ a I, ⟨modelComparisonIso J p χ a I⟩⟩

/-- The comparison of an original fibre object is its maximal-cover local datum. -/
theorem comparisonFiber_image {V : C} (x : p.Fiber V) :
    ((comparison J p χ).fiberFunctor V).obj x =
      (Pseudofunctor.CoGrothendieck.standardFiber
        (completedPresheaf J p χ).toPseudofunctor' V).obj
        (DescentCompletion.ofObject J (localFibers J p χ)
          (((Localized.comparison J p χ).fiberFunctor V).obj x)) := by
  rcases x with ⟨x, rfl⟩
  rfl

/-- Recover an actual local-arrow fibre morphism from a completed comparison
morphism, through native realization fullness and original prestack descent. -/
def localizedPreimage {V : C} (x y : p.Fiber V)
    (τ : ((comparison J p χ).fiberFunctor V).obj x ⟶
      ((comparison J p χ).fiberFunctor V).obj y) :
    ((Localized.comparison J p χ).fiberFunctor V).obj x ⟶
      ((Localized.comparison J p χ).fiberFunctor V).obj y := by
  let F := (completedPresheaf J p χ).toPseudofunctor'
  let realized := eqToHom (comparisonFiber_image J p χ x).symm ≫ τ ≫
    eqToHom (comparisonFiber_image J p χ y)
  let original := (Functor.FullyFaithful.ofFullyFaithful
    (Functor.Fiber.inducedFunctor (Pseudofunctor.CoGrothendieck.comp_const F V))).preimage realized
  exact DescentCompletion.unitPreimage J (localFibers J p χ)
    (Localized.isPrestack J p χ (localCleavage J p χ)) original

/-- A local-arrow morphism retains its native covering representative. -/
def homLocalRepresentative {V : C} {x y : p.Fiber V}
    (τ : ((Localized.comparison J p χ).fiberFunctor V).obj x ⟶
      ((Localized.comparison J p χ).fiberFunctor V).obj y) :
    LocalArrow J p χ (⟨x.1⟩ : Separated J p χ) (⟨y.1⟩ : Separated J p χ) :=
  Quotient.out τ.1

/-- The representative cover is transported to the original common fibre index. -/
def homLocalCover {V : C} {x y : p.Fiber V}
    (τ : ((Localized.comparison J p χ).fiberFunctor V).obj x ⟶
      ((Localized.comparison J p χ).fiberFunctor V).obj y) : J.Cover V :=
  (homLocalRepresentative J p χ τ).cover.pullback (eqToHom x.2.symm)

/-- Endpoint transport identifies the two original selected source lifts. -/
theorem homLocalSource_eq {V : C} {x y : p.Fiber V}
    (τ : ((Localized.comparison J p χ).fiberFunctor V).obj x ⟶
      ((Localized.comparison J p χ).fiberFunctor V).obj y)
    (I : (homLocalCover J p χ τ).Arrow) :
    (I.f⁎[χ] x).1 = sourceRestriction J p χ (⟨x.1⟩ : Separated J p χ) I.base.f := by
  rcases x with ⟨x, rfl⟩
  change (χ.reindexLift I.f ⟨x, rfl⟩).source =
    (χ.reindexLift I.base.f ⟨x, rfl⟩).source
  apply congrArg (fun f : I.Y ⟶ p.obj x ↦ (χ.reindexLift f ⟨x, rfl⟩).source)
  change I.f = I.f ≫ 𝟙 (p.obj x)
  exact (Category.comp_id I.f).symm

/-- The native original representative has its actual displayed restriction base. -/
theorem homLocalOriginal_isHomLift {V : C} {x y : p.Fiber V}
    (τ : ((Localized.comparison J p χ).fiberFunctor V).obj x ⟶
      ((Localized.comparison J p χ).fiberFunctor V).obj y)
    (I : (homLocalCover J p χ τ).Arrow) :
    p.IsHomLift I.f (Quotient.out ((homLocalRepresentative J p χ τ).component I.base)) := by
  let φ := homLocalRepresentative J p χ τ
  have hbase : φ.base = eqToHom x.2 ≫ eqToHom y.2.symm :=
    fiberRepresentative_base J p χ τ
  have h := separatedRepresentativeLift J p χ (I.base.f ≫ φ.base)
    (φ.component I.base) (φ.isHomLift I.base)
  have hb : I.base.f ≫ φ.base = I.f ≫ eqToHom y.2.symm := by
    rw [hbase]
    change (I.f ≫ eqToHom x.2.symm) ≫ (eqToHom x.2 ≫ eqToHom y.2.symm) = _
    have hc : eqToHom x.2.symm ≫ eqToHom x.2 ≫ eqToHom y.2.symm =
        eqToHom y.2.symm := by
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (Category.assoc I.f _ _).trans (congrArg (fun t ↦ I.f ≫ t) hc)
  rw [hb] at h
  exact (IsHomLift.lift_comp_eqToHom_iff p I.f _ y.2.symm).1 h

/-- Each local preimage is the actual original representative factored through
the actual target lift; its source uses only the stored endpoint transport. -/
def homLocalPreimage {V : C} {x y : p.Fiber V}
    (τ : ((Localized.comparison J p χ).fiberFunctor V).obj x ⟶
      ((Localized.comparison J p χ).fiberFunctor V).obj y)
    (I : (homLocalCover J p χ τ).Arrow) : I.f⁎[χ] x ⟶ I.f⁎[χ] y := by
  let raw := Quotient.out ((homLocalRepresentative J p χ τ).component I.base)
  let target := χ.reindexLift I.f y
  let factor := @Functor.IsStronglyCartesian.map C X _ _ p
    I.Y V target.source y.1 I.f target.hom target.isStronglyCartesian
    I.Y (sourceRestriction J p χ (⟨x.1⟩ : Separated J p χ) I.base.f)
    (𝟙 I.Y) I.f (Category.id_comp I.f).symm raw
    (homLocalOriginal_isHomLift J p χ τ I)
  have factorLift : p.IsHomLift (𝟙 I.Y) factor :=
    @Functor.IsStronglyCartesian.map_isHomLift C X _ _ p
      I.Y V target.source y.1 I.f target.hom target.isStronglyCartesian
      I.Y (sourceRestriction J p χ (⟨x.1⟩ : Separated J p χ) I.base.f)
      (𝟙 I.Y) I.f (Category.id_comp I.f).symm raw
      (homLocalOriginal_isHomLift J p χ τ I)
  exact ⟨eqToHom (homLocalSource_eq J p χ τ I) ≫ factor, by
    exact (IsHomLift.comp_eqToHom_lift_iff p (𝟙 I.Y) _ _).2 factorLift⟩

/-- Local preimages may use any caller cleavage. Both changes of selected
lifts are implemented by actual native Cartesian factor maps. -/
def homLocalPreimageWith (ξ : p.Cleavage) {V : C} {x y : p.Fiber V}
    (τ : ((Localized.comparison J p χ).fiberFunctor V).obj x ⟶
      ((Localized.comparison J p χ).fiberFunctor V).obj y)
    (I : (homLocalCover J p χ τ).Arrow) : I.f⁎[ξ] x ⟶ I.f⁎[ξ] y := by
  let source := χ.reindexLift I.f x
  let selected := ξ.reindexLift I.f x
  let raw := Quotient.out ((homLocalRepresentative J p χ τ).component I.base)
  let target := ξ.reindexLift I.f y
  let sourceFactor := @Functor.IsStronglyCartesian.map C X _ _ p
    I.Y V source.source x.1 I.f source.hom source.isStronglyCartesian
    I.Y selected.source (𝟙 I.Y) I.f (Category.id_comp I.f).symm
    selected.hom selected.isStronglyCartesian.toIsHomLift
  let targetFactor := @Functor.IsStronglyCartesian.map C X _ _ p
    I.Y V target.source y.1 I.f target.hom target.isStronglyCartesian
    I.Y (sourceRestriction J p χ (⟨x.1⟩ : Separated J p χ) I.base.f)
    (𝟙 I.Y) I.f (Category.id_comp I.f).symm raw
    (homLocalOriginal_isHomLift J p χ τ I)
  have sourceLift : p.IsHomLift (𝟙 I.Y) sourceFactor :=
    @Functor.IsStronglyCartesian.map_isHomLift C X _ _ p
      I.Y V source.source x.1 I.f source.hom source.isStronglyCartesian
      I.Y selected.source (𝟙 I.Y) I.f (Category.id_comp I.f).symm
      selected.hom selected.isStronglyCartesian.toIsHomLift
  have targetLift : p.IsHomLift (𝟙 I.Y) targetFactor :=
    @Functor.IsStronglyCartesian.map_isHomLift C X _ _ p
      I.Y V target.source y.1 I.f target.hom target.isStronglyCartesian
      I.Y (sourceRestriction J p χ (⟨x.1⟩ : Separated J p χ) I.base.f)
      (𝟙 I.Y) I.f (Category.id_comp I.f).symm raw
      (homLocalOriginal_isHomLift J p χ τ I)
  exact ⟨sourceFactor ≫ eqToHom (homLocalSource_eq J p χ τ I) ≫ targetFactor, by
    have hcast : p.IsHomLift (𝟙 I.Y)
        (eqToHom (homLocalSource_eq J p χ τ I) ≫ targetFactor) :=
      (IsHomLift.comp_eqToHom_lift_iff p (𝟙 I.Y) _ _).2 targetLift
    exact @IsHomLift.comp_of_lift_id C X _ _ p I.Y _ _ _
      sourceFactor _ sourceLift hcast⟩

section RealizationHoms

set_option backward.isDefEq.respectTransparency false

/-- Recover a local-arrow morphism from its completed realization using the
actual prestack unit preimage and the selected Cartesian arrow. -/
def realizationPreimage {a b : Localized J p χ}
    (φ : (realizationFunctor J p χ).obj a ⟶ (realizationFunctor J p χ).obj b) : a ⟶ b :=
  (DescentCompletion.unitPreimage J (localFibers J p χ)
    (Localized.isPrestack J p χ (localCleavage J p χ))
    (φ.fiber ≫ (DescentCompletion.unitReindexIso J (localFibers J p χ)
      φ.base (localFiberObject J p χ b)).inv)).1 ≫
    (localCleavage J p χ).cartesianHom φ.base (localFiberObject J p χ b)

theorem realizationPreimage_preimage_map {a b : Localized J p χ} (φ : a ⟶ b) :
    realizationPreimage J p χ ((realizationFunctor J p χ).map φ) = φ := by
  dsimp only [realizationPreimage, realizationFunctor]
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [DescentCompletion.unitPreimage_preimage_map]
  exact Functor.Cleavage.verticalFactor.fac (localCleavage J p χ) φ


/-- Cartesian arrows commute with transport of their displayed base map. -/
theorem reindex_cartesian_congr {V W : C} (x : (Localized.projection J p χ).Fiber W)
    (k l : V ⟶ W) (h : k = l) :
    (eqToHom (congrArg (fun f : V ⟶ W ↦ (localCleavage J p χ).reindexObj f x) h)).1 ≫
        (localCleavage J p χ).cartesianHom l x =
      (localCleavage J p χ).cartesianHom k x := by
  cases h
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

/-- Transporting the displayed base transports the completion restriction comparison. -/
theorem unitReindex_congr {V W : C} (x : (Localized.projection J p χ).Fiber W)
    (k l : V ⟶ W) (h : k = l) :
    (DescentCompletion.unitFunctor J (localFibers J p χ) V).map
        (eqToHom (congrArg (fun f : V ⟶ W ↦ (localCleavage J p χ).reindexObj f x) h)) ≫
      (DescentCompletion.unitReindexIso J (localFibers J p χ) l x).hom =
    (DescentCompletion.unitReindexIso J (localFibers J p χ) k x).hom ≫
      eqToHom (congrArg (fun f : V ⟶ W ↦ DescentCompletion.pullbackObject J
        (localFibers J p χ) f (DescentCompletion.ofObject J (localFibers J p χ) x)) h) := by
  cases h
  simp only [eqToHom_refl, Functor.map_id, Category.id_comp, Category.comp_id]

/-- Factoring a fibre morphism followed by its chosen Cartesian arrow recovers that fibre morphism. -/
theorem realization_verticalFactor {a b : Localized J p χ}
    (k : (Localized.projection J p χ).obj a ⟶ (Localized.projection J p χ).obj b)
    (δ : localFiberObject J p χ a ⟶
      (localCleavage J p χ).reindexObj k (localFiberObject J p χ b))
    (hb : (Localized.projection J p χ).map
        (δ.1 ≫ (localCleavage J p χ).cartesianHom k (localFiberObject J p χ b)) = k) :
    (localCleavage J p χ).verticalFactor
        (δ.1 ≫ (localCleavage J p χ).cartesianHom k (localFiberObject J p χ b)) ≫
      eqToHom (congrArg (fun f ↦ (localCleavage J p χ).reindexObj f
        (localFiberObject J p χ b)) hb) = δ := by
  let q := Localized.projection J p χ
  let ξ := localCleavage J p χ
  let x := localFiberObject J p χ b
  let τ := δ.1 ≫ ξ.cartesianHom k x
  let ε := ξ.verticalFactor τ ≫ eqToHom (congrArg (fun f ↦ ξ.reindexObj f x) hb)
  have hε : q.IsHomLift (𝟙 (q.obj a)) ε.1 := ε.2
  letI := hε
  letI := δ.2
  letI : q.IsStronglyCartesian k (ξ.cartesianHom k x) := (ξ.reindexLift k x).isStronglyCartesian
  apply Functor.Fiber.hom_ext
  change ε.1 = δ.1
  apply Functor.IsStronglyCartesian.ext q k (ξ.cartesianHom k x) (𝟙 (q.obj a))
  change ((ξ.verticalFactor τ).1 ≫
      (eqToHom (congrArg (fun f ↦ ξ.reindexObj f x) hb)).1) ≫ ξ.cartesianHom k x = τ
  rw [Category.assoc, reindex_cartesian_congr J p χ x (q.map τ) k hb]
  exact Functor.Cleavage.verticalFactor.fac ξ τ

/-- Mapping the native completion preimage returns the supplied arrow. -/
theorem realizationPreimage_map_preimage {a b : Localized J p χ}
    (φ : (realizationFunctor J p χ).obj a ⟶ (realizationFunctor J p χ).obj b) :
    (realizationFunctor J p χ).map (realizationPreimage J p χ φ) = φ := by
  let q := Localized.projection J p χ
  let ξ := localCleavage J p χ
  let F := localFibers J p χ
  let k : q.obj a ⟶ q.obj b := φ.base
  let x := localFiberObject J p χ b
  let δ : localFiberObject J p χ a ⟶ ξ.reindexObj k x := DescentCompletion.unitPreimage J F (Localized.isPrestack J p χ ξ)
    (φ.fiber ≫ (DescentCompletion.unitReindexIso J F k x).inv)
  let τ := δ.1 ≫ ξ.cartesianHom k x
  have ht : q.IsHomLift k τ := by
    letI : q.IsHomLift (𝟙 (q.obj a)) δ.1 := δ.2
    letI : q.IsHomLift k (ξ.cartesianHom k x) := (ξ.reindexLift k x).isStronglyCartesian.toIsHomLift
    exact IsHomLift.comp_lift_id_left q k (ξ.cartesianHom k x) δ.1
  letI := ht
  have hb : q.map τ = k := by
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using IsHomLift.fac' q k τ
  change (realizationFunctor J p χ).map τ = φ
  refine CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.ext
    ((realizationFunctor J p χ).map τ) φ hb ?_
  let hc := congrArg (fun f ↦ DescentCompletion.pullbackObject J F f
    (DescentCompletion.ofObject J F x)) hb
  apply (cancel_mono (eqToHom hc)).mp
  change ((DescentCompletion.unitFunctor J F (q.obj a)).map (ξ.verticalFactor τ) ≫
      (DescentCompletion.unitReindexIso J F (q.map τ) x).hom) ≫ eqToHom hc =
    (φ.fiber ≫ eqToHom _) ≫ eqToHom hc
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← unitReindex_congr J p χ x (q.map τ) k hb, ← Category.assoc]
  calc
    _ = (DescentCompletion.unitFunctor J F (q.obj a)).map
        (ξ.verticalFactor τ ≫ eqToHom (congrArg (fun f ↦ ξ.reindexObj f x) hb)) ≫
        (DescentCompletion.unitReindexIso J F k x).hom :=
      congrArg (fun t ↦ t ≫ (DescentCompletion.unitReindexIso J F k x).hom)
        ((DescentCompletion.unitFunctor J F (q.obj a)).map_comp _ _).symm
    _ = (DescentCompletion.unitFunctor J F (q.obj a)).map δ ≫
        (DescentCompletion.unitReindexIso J F k x).hom :=
      congrArg (fun t ↦ (DescentCompletion.unitFunctor J F (q.obj a)).map t ≫
        (DescentCompletion.unitReindexIso J F k x).hom)
        (realization_verticalFactor J p χ k δ hb)
    _ = (φ.fiber ≫ (DescentCompletion.unitReindexIso J F k x).inv) ≫
        (DescentCompletion.unitReindexIso J F k x).hom :=
      congrArg (fun t ↦ t ≫ (DescentCompletion.unitReindexIso J F k x).hom)
        (DescentCompletion.unitPreimage_map_preimage J F (Localized.isPrestack J p χ ξ) _)
    _ = φ.fiber := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]


theorem realization_map_bijective (a b : Localized J p χ) :
    Function.Bijective ((realizationFunctor J p χ).map : (a ⟶ b) → _) := by
  constructor
  · intro f g h
    have hh := congrArg (realizationPreimage J p χ) h
    rw [realizationPreimage_preimage_map, realizationPreimage_preimage_map] at hh
    exact hh
  · intro f
    exact ⟨realizationPreimage J p χ f, realizationPreimage_map_preimage J p χ f⟩

end RealizationHoms

end CategoryTheory.Functor.StackificationConstruction
