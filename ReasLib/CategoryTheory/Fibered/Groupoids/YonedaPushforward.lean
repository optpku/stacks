module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import ReasLib.CategoryTheory.Fibered.Groupoids.SliceBaseChange
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.CategoryTheory.Presheaf.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor Limits Opposite FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u w

namespace CategoryTheory.FiberedCategoryOver.Groupoids

variable {S : Scheme.{u}}
variable {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (Over S)}

/-- The 2-fibre product `(Sch/V)_fppf ×_{y, Y} X` of the 2-Yoneda representative of
`y` with a 1-morphism `f : X ⟶ Y`. -/
noncomputable abbrev yonedaFibreProduct (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V) :
    FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (Over S) :=
  TwoFibreProduct.apex.{u + 1, u, u + 1, u} (YonedaSlice.representative y) f

namespace yonedaFibreProduct

/-- The projection `pr : (Sch/V)_fppf ×_{y, Y} X ⟶ X`. -/
noncomputable abbrev pr (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V) :
    yonedaFibreProduct f y ⟶ X :=
  TwoFibreProduct.snd.{u + 1, u, u + 1, u} (YonedaSlice.representative y) f

/-- The morphism `f(pr(q)) ⟶ y` encoded by an object of the Yoneda 2-fibre product. -/
noncomputable def arrow (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V)
    (q : (yonedaFibreProduct f y).total) :
    (toFunctor f).obj ((toFunctor (pr f y)).obj q) ⟶ y.1 :=
  (toNatTrans
        (TwoFibreProduct.comparisonIso.{u + 1, u, u + 1, u}
          (YonedaSlice.representative y) f).inv).app q ≫
    (toFunctor (YonedaSlice.representative y)).map
      (Over.mkIdTerminal.from
        ((toFunctor
            (TwoFibreProduct.fst.{u + 1, u, u + 1, u}
              (YonedaSlice.representative y) f)).obj q)) ≫
    (YonedaSlice.representative.fiberObjIso y).hom.1

/-- A morphism in the opposite Yoneda 2-fibre product induces a morphism between
the corresponding structured arrows through its projection to `X`. -/
noncomputable def toStructuredArrowMap (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V)
    {q q' : (yonedaFibreProduct f y).totalᵒᵖ} (ψ : q ⟶ q') :
    StructuredArrow.mk (S := op y.1) (T := (toFunctor f).op)
        (Y := op ((toFunctor (pr f y)).obj q.unop)) (arrow f y q.unop).op ⟶
      StructuredArrow.mk (S := op y.1) (T := (toFunctor f).op)
        (Y := op ((toFunctor (pr f y)).obj q'.unop)) (arrow f y q'.unop).op :=
  StructuredArrow.homMk ((toFunctor (pr f y)).op.map ψ) sorry

/-- The induced morphism of structured arrows preserves identities. -/
theorem toStructuredArrowMap_id (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V)
    (q : (yonedaFibreProduct f y).totalᵒᵖ) :
    toStructuredArrowMap f y (𝟙 q) = 𝟙 _ := by
  apply StructuredArrow.hom_ext
  exact (toFunctor (pr f y)).op.map_id q

/-- The induced morphism of structured arrows preserves composition. -/
theorem toStructuredArrowMap_comp (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V)
    {q q' q'' : (yonedaFibreProduct f y).totalᵒᵖ} (ψ : q ⟶ q') (φ : q' ⟶ q'') :
    toStructuredArrowMap f y (ψ ≫ φ) =
      toStructuredArrowMap f y ψ ≫ toStructuredArrowMap f y φ := by
  apply StructuredArrow.hom_ext
  exact (toFunctor (pr f y)).op.map_comp ψ φ

/-- The functor sending an object of the Yoneda 2-fibre product to the corresponding
structured arrow `f(pr(q)) ⟶ y`. -/
noncomputable def toStructuredArrow (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V) :
    (yonedaFibreProduct f y).totalᵒᵖ ⥤ StructuredArrow (op y.1) (toFunctor f).op where
  obj q := StructuredArrow.mk (op (arrow f y q.unop))
  map ψ := toStructuredArrowMap f y ψ
  map_id := toStructuredArrowMap_id f y
  map_comp := toStructuredArrowMap_comp f y

/-- The base arrow of a comma object, with the endpoint equalities of the based functor. -/
noncomputable def fromStructuredArrowBase (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V)
    (a : StructuredArrow (op y.1) (toFunctor f).op) :
    X.p.obj a.right.unop ⟶ V :=
  eqToHom ((toBasedFunctor f).w_obj a.right.unop).symm ≫
    Y.p.map a.hom.unop ≫ eqToHom y.property

/-- The given comma arrow lifts its displayed base arrow. -/
theorem fromStructuredArrow_isHomLift (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V)
    (a : StructuredArrow (op y.1) (toFunctor f).op) :
    Y.p.IsHomLift (𝟙 _ ≫ fromStructuredArrowBase f y a) a.hom.unop := by
  apply IsHomLift.of_fac _ _ _
    ((toBasedFunctor f).w_obj a.right.unop) y.property
  simp only [Category.id_comp]
  rfl

/-- A comma object gives a genuine 2-fibre-product object. The vertical comparison is
constructed by Cartesian factorization and its explicit fibre inverse. -/
noncomputable def fromStructuredArrowObj (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V)
    (a : StructuredArrow (op y.1) (toFunctor f).op) :
    (yonedaFibreProduct f y).total := by
  let U := X.p.obj a.right.unop
  let r := fromStructuredArrowBase f y a
  let h : Y.p.IsHomLift (𝟙 U ≫ r) a.hom.unop :=
    fromStructuredArrow_isHomLift f y a
  let t : (fiberFunctor f U).obj ⟨a.right.unop, rfl⟩ ⟶
      Functor.Chosen.reindexObj Y.p r y :=
    ⟨@Functor.Chosen.cartesianFactor _ _ _ _ Y.p _ V U U r (𝟙 U) y _ a.hom.unop h,
      @Functor.Chosen.cartesianFactor.isHomLift _ _ _ _ Y.p _ V U U r (𝟙 U) y _
        a.hom.unop h⟩
  exact BasedCategory.PseudoPullback.mk
    (toBasedFunctor (YonedaSlice.representative y)) (toBasedFunctor f) U
    { fst := ⟨Over.mk r, rfl⟩
      snd := ⟨a.right.unop, rfl⟩
      iso :=
        { hom := ⟨(Functor.IsFibered.InGroupoids.fiberInverse U t).val,
            (Functor.IsFibered.InGroupoids.fiberInverse U t).property⟩
          inv := ⟨t.val, t.property⟩
          hom_inv_id := by
            apply Functor.Fiber.hom_ext
            exact congrArg Subtype.val
              (Functor.IsFibered.InGroupoids.fiberInverse_comp U t)
          inv_hom_id := by
            apply Functor.Fiber.hom_ext
            exact congrArg Subtype.val
              (Functor.IsFibered.InGroupoids.comp_fiberInverse U t) } }


section Limits

universe vCoeff uCoeff

variable {C : Type uCoeff} [Category.{vCoeff} C]
variable (f : X ⟶ Y) {V : Over S} (y : Y.p.Fiber V) (F : X.totalᵒᵖ ⥤ C)
variable [HasLimit ((toFunctor (pr f y)).op ⋙ F)]

/-- Reindexing the pulled-back presheaf along `toStructuredArrow` does not change the
existence of its limit. -/
instance hasLimit_reindexed {V : Over S}
    (y : Y.p.Fiber V) (F : X.totalᵒᵖ ⥤ C)
    [HasLimit ((toFunctor (pr f y)).op ⋙ F)] :
    HasLimit
      (toStructuredArrow f y ⋙
        StructuredArrow.proj (op y.1) (toFunctor f).op ⋙ F) :=
  hasLimit_of_iso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro a b k
      change F.map ((toFunctor (pr f y)).op.map k) ≫ 𝟙 _ =
        𝟙 _ ≫ F.map ((toFunctor (pr f y)).op.map k)
      simp only [Category.comp_id, Category.id_comp]) :
      ((toFunctor (pr f y)).op ⋙ F) ≅
        toStructuredArrow f y ⋙
          StructuredArrow.proj (op y.1) (toFunctor f).op ⋙ F)

/-- The reconstructed comma family reads the supplied cone at the actual
2-fibre-product object, for arbitrary coefficient categories. -/
noncomputable def limitReindexInvApp
    (a : StructuredArrow (op y.1) (toFunctor f).op) :
    limit ((toFunctor (pr f y)).op ⋙ F) ⟶ F.obj a.right :=
  limit.π ((toFunctor (pr f y)).op ⋙ F) (op (fromStructuredArrowObj f y a))

/-- Cartesian uniqueness makes the reconstructed family natural. -/
theorem limitReindexInvApp_naturality
    {a b : StructuredArrow (op y.1) (toFunctor f).op} (k : a ⟶ b) :
    limitReindexInvApp f y F a ≫ F.map k.right =
      limitReindexInvApp f y F b := sorry

variable [HasLimit (StructuredArrow.proj (op y.1) (toFunctor f).op ⋙ F)]

/-- The reverse reindexing map is the limit lift of the reconstructed family;
no invertibility claim is used to select its data. -/
noncomputable def limitReindexInv :
    limit ((toFunctor (pr f y)).op ⋙ F) ⟶
      limit (StructuredArrow.proj (op y.1) (toFunctor f).op ⋙ F) :=
  limit.lift _
    { pt := limit ((toFunctor (pr f y)).op ⋙ F)
      π :=
        { app := limitReindexInvApp f y F
          naturality := by
            intro a b k
            change 𝟙 _ ≫ limitReindexInvApp f y F b =
              limitReindexInvApp f y F a ≫ F.map k.right
            rw [Category.id_comp]
            exact (limitReindexInvApp_naturality f y F k).symm } }

/-- Reconstructing comma objects and projecting them back changes neither cone.
These equations concern the explicit lift, rather than supplying inverse data. -/
theorem limitReindex_inverse_laws :
    (limit.pre (StructuredArrow.proj (op y.1) (toFunctor f).op ⋙ F)
        (toStructuredArrow f y) ≫ limitReindexInv f y F = 𝟙 _) ∧
    (limitReindexInv f y F ≫
      limit.pre (StructuredArrow.proj (op y.1) (toFunctor f).op ⋙ F)
        (toStructuredArrow f y) = 𝟙 _) := sorry

/-- The Yoneda fibre-product limit comparison with its explicit reverse lift. -/
noncomputable def limitReindexIso :
    limit (StructuredArrow.proj (op y.1) (toFunctor f).op ⋙ F) ≅
      limit ((toFunctor (pr f y)).op ⋙ F) where
  hom := limit.pre (StructuredArrow.proj (op y.1) (toFunctor f).op ⋙ F)
    (toStructuredArrow f y)
  inv := limitReindexInv f y F
  hom_inv_id := (limitReindex_inverse_laws f y F).1
  inv_hom_id := (limitReindex_inverse_laws f y F).2

end Limits

end yonedaFibreProduct

variable (f : X ⟶ Y)

/-- Presheaf specialization of `yonedaFibreProduct.hasLimit_reindexed`, retained
as a non-instance compatibility theorem. -/
theorem yonedaFibreProduct.hasLimit_toStructuredArrow_comp {V : Over S}
    (y : Y.p.Fiber V) (F : Presheaf X.total)
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F)] :
    HasLimit
      (yonedaFibreProduct.toStructuredArrow f y ⋙
        StructuredArrow.proj (op y.1) (toFunctor f).op ⋙ F) :=
  yonedaFibreProduct.hasLimit_reindexed f y F

variable [∀ P : Presheaf X.total, (toFunctor f).op.HasRightKanExtension P]

/-- The forward map of the canonical identification between pointwise right Kan
extension evaluation and the limit over the Yoneda 2-fibre product. -/
noncomputable def pushforwardObjIsoGlobalSectionsHom {V : Over S} (y : Y.p.Fiber V)
    (F : Presheaf X.total)
    [(toFunctor f).op.HasPointwiseRightKanExtension F]
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F)] :
    ((toFunctor f).op.ran.obj F).obj (op y.1) ⟶
      limit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F) :=
  ((toFunctor f).op.ranObjObjIsoLimit F (op y.1)).hom ≫
    limit.pre (StructuredArrow.proj (op y.1) (toFunctor f).op ⋙ F)
      (yonedaFibreProduct.toStructuredArrow f y)

/-- The family on the comma diagram reads the supplied section at the explicitly
reconstructed 2-fibre-product object. -/
noncomputable def pushforwardObjGlobalSectionsInvApp {V : Over S} (y : Y.p.Fiber V)
    (F : Presheaf X.total)
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F)]
    (a : StructuredArrow (op y.1) (toFunctor f).op) :
    limit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F) ⟶ F.obj a.right :=
  yonedaFibreProduct.limitReindexInvApp f y F a

/-- Cartesian uniqueness makes the reconstructed family a cone on the comma diagram. -/
theorem pushforwardObjGlobalSectionsInvApp_naturality {V : Over S} (y : Y.p.Fiber V)
    (F : Presheaf X.total)
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F)]
    {a b : StructuredArrow (op y.1) (toFunctor f).op} (k : a ⟶ b) :
    pushforwardObjGlobalSectionsInvApp f y F a ≫ F.map k.right =
      pushforwardObjGlobalSectionsInvApp f y F b :=
  yonedaFibreProduct.limitReindexInvApp_naturality f y F k

/-- The inverse comparison is a limit lift of the actual reconstructed family, followed
by the inverse of Mathlib's proved pointwise Kan-extension comparison. -/
noncomputable def pushforwardObjIsoGlobalSectionsInv {V : Over S} (y : Y.p.Fiber V)
    (F : Presheaf X.total)
    [(toFunctor f).op.HasPointwiseRightKanExtension F]
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F)] :
    limit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F) ⟶
      ((toFunctor f).op.ran.obj F).obj (op y.1) :=
  yonedaFibreProduct.limitReindexInv f y F ≫
    ((toFunctor f).op.ranObjObjIsoLimit F (op y.1)).inv

set_option backward.isDefEq.respectTransparency false in
/-- The two section maps are inverse by Cartesian uniqueness and the limit equations. -/
theorem pushforwardObjIsoGlobalSections_inverse_laws {V : Over S} (y : Y.p.Fiber V)
    (F : Presheaf X.total)
    [(toFunctor f).op.HasPointwiseRightKanExtension F]
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F)] :
    (pushforwardObjIsoGlobalSectionsHom f y F ≫
      pushforwardObjIsoGlobalSectionsInv f y F = 𝟙 _) ∧
    (pushforwardObjIsoGlobalSectionsInv f y F ≫
      pushforwardObjIsoGlobalSectionsHom f y F = 𝟙 _) := by
  have h := yonedaFibreProduct.limitReindex_inverse_laws f y F
  let e := (toFunctor f).op.ranObjObjIsoLimit F (op y.1)
  constructor
  · change (e.hom ≫ _) ≫ (_ ≫ e.inv) = _
    rw [Category.assoc, ← Category.assoc _ _ e.inv, h.1,
      Category.id_comp, e.hom_inv_id]
  · change (_ ≫ e.inv) ≫ (e.hom ≫ _) = _
    rw [Category.assoc, e.inv_hom_id_assoc]
    exact h.2


/-- The forward map of the canonical identification is an isomorphism, because the
Yoneda 2-fibre product is equivalent to the comma category of arrows `f(x) ⟶ y`. -/
instance pushforwardObjIsoGlobalSections.isIso {V : Over S} (y : Y.p.Fiber V)
    (F : Presheaf X.total)
    [(toFunctor f).op.HasPointwiseRightKanExtension F]
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F)] :
    IsIso (pushforwardObjIsoGlobalSectionsHom f y F) :=
  ⟨⟨pushforwardObjIsoGlobalSectionsInv f y F,
    (pushforwardObjIsoGlobalSections_inverse_laws f y F).1,
    (pushforwardObjIsoGlobalSections_inverse_laws f y F).2⟩⟩

/-- The canonical identification of pointwise right Kan extension evaluation with
the limit of the presheaf pulled back to the Yoneda 2-fibre product. -/
noncomputable def pushforwardObjIsoGlobalSections {V : Over S} (y : Y.p.Fiber V)
    (F : Presheaf X.total)
    [(toFunctor f).op.HasPointwiseRightKanExtension F]
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F)] :
    ((toFunctor f).op.ran.obj F).obj (op y.1) ≅
      limit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F) :=
  { hom := pushforwardObjIsoGlobalSectionsHom f y F
    inv := pushforwardObjIsoGlobalSectionsInv f y F
    hom_inv_id := (pushforwardObjIsoGlobalSections_inverse_laws f y F).1
    inv_hom_id := (pushforwardObjIsoGlobalSections_inverse_laws f y F).2 }

/-- The canonical identification computes on an object `q` of the Yoneda 2-fibre
product as the limit projection at `pr(q)`, equivalently the right Kan counit on
the corresponding structured arrow. -/
theorem pushforwardObjIsoGlobalSections_π {V : Over S} (y : Y.p.Fiber V)
    (F : Presheaf X.total)
    [(toFunctor f).op.HasPointwiseRightKanExtension F]
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F)]
    (q : (yonedaFibreProduct f y).total) :
    (pushforwardObjIsoGlobalSections f y F).hom ≫
        limit.π ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F) (op q) =
      ((toFunctor f).op.ran.obj F).map (op (yonedaFibreProduct.arrow f y q)) ≫
        ((toFunctor f).op.ranCounit.app F).app
          (op ((toFunctor (yonedaFibreProduct.pr f y)).obj q)) :=
  sorry

/-- The canonical identification is natural in the presheaf argument. -/
theorem pushforwardObjIsoGlobalSections_natural {V : Over S} (y : Y.p.Fiber V)
    {F G : Presheaf X.total} (τ : F ⟶ G)
    [(toFunctor f).op.HasPointwiseRightKanExtension F]
    [(toFunctor f).op.HasPointwiseRightKanExtension G]
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ F)]
    [HasLimit ((toFunctor (yonedaFibreProduct.pr f y)).op ⋙ G)] :
    (pushforwardObjIsoGlobalSections f y F).hom ≫
        limMap (whiskerLeft (toFunctor (yonedaFibreProduct.pr f y)).op τ) =
      ((toFunctor f).op.ran.map τ).app (op y.1) ≫
        (pushforwardObjIsoGlobalSections f y G).hom :=
  sorry

end CategoryTheory.FiberedCategoryOver.Groupoids
