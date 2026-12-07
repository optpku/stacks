module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift.Comparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.UniverseLift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Invertible
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Descent of pointwise small modules over the lifted structure sheaf

Tensor-invertibility supplies sectionwise smallness: local finite tensor
expressions give injective finite coordinate maps, and a covering indexed by
points of a scheme chart reduces global smallness to sheaf separatedness.
Coefficients descend along the actual `ULift.up` ring map, and section carriers
descend by `Shrink` only after this smallness has been proved.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry
open SheafOfModules.RingedSite
open CategoryTheory.Limits

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.UniverseDescent

variable {S : Scheme.{u}} {Y : AlgebraicSpace S}

abbrev Upper (Y : AlgebraicSpace S) :=
  RingedSite.ModuleCat.{u + 1} (commRingedSiteLift Y)

/-- Restrict the lifted coefficient action along the literal inclusion of rings. -/
abbrev scalarAction (M : Upper Y) (U : (smallEtaleSite Y)ᵒᵖ) :
    Module ((commStructureSheaf Y).obj.obj U) (M.val.obj U) :=
  Module.compHom (M.val.obj U)
    (ULift.ringEquiv.symm.toRingHom :
      (commStructureSheaf Y).obj.obj U →+* (commStructureSheafLift Y).obj.obj U)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of coefficients changes no additive section or restriction map. -/
def restrictPresheaf (M : Upper Y) :
    PresheafOfModules.{u + 1} (ringSheaf.{u + 1, u, u} (smallEtaleTopology Y)
      (commStructureSheaf Y)).obj := by
  letI := scalarAction M
  exact
    { obj U := ModuleCat.of ((commStructureSheaf Y).obj.obj U) (M.val.obj U)
      map {U V} f := ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars
          ((ringSheaf.{u + 1, u, u} (smallEtaleTopology Y) (commStructureSheaf Y)).obj.map f).hom).obj
            (ModuleCat.of ((commStructureSheaf Y).obj.obj V) (M.val.obj V)))
        { toFun := M.val.map f
          map_add' := (M.val.map f).hom.map_add
          map_smul' := fun r x ↦ M.val.map_smul f (ULift.up r) x }
      map_id U := by ext x; exact ConcreteCategory.congr_hom (M.val.presheaf.map_id U) x
      map_comp f g := by ext x; exact M.val.map_comp_apply f g x }

/-- The additive presheaf is unchanged, so its sheaf condition is inherited. -/
def restrictObj (M : Upper Y) :
    SheafOfModules.{u + 1} (ringSheaf.{u + 1, u, u} (smallEtaleTopology Y) (commStructureSheaf Y)) :=
  ⟨restrictPresheaf M, M.isSheaf⟩

local instance restrictObj_small (M : Upper Y) [∀ U, Small.{u} (M.val.obj U)] :
    ∀ U, Small.{u} ((restrictObj M).val.obj U) :=
  fun U ↦ inferInstanceAs (Small.{u} (M.val.obj U))

set_option backward.isDefEq.respectTransparency false in
/-- A finite expression for the inverse image of `1` makes the pairing coordinates injective.
The coordinates lie in the original small coefficient ring. -/
theorem small_sections_of_tensor_expression (M N : Upper Y)
    (e : tensorObj M N ≅ unitModule (smallEtaleTopology Y) (commStructureSheafLift Y))
    (U : (smallEtaleSite Y)ᵒᵖ) (n : ℕ)
    (x : Fin n → M.val.obj U) (y : Fin n → N.val.obj U)
    (h : (∑ j, tensorSection (commStructureSheafLift Y) U (x j) (y j)) =
      e.inv.val.app U (1 : (commStructureSheafLift Y).obj.obj U)) :
    Small.{u} (M.val.obj U) := by
  let coordinates : M.val.obj U → (Fin n → (commStructureSheaf Y).obj.obj U) :=
    fun z j ↦ (e.hom.val.app U
      (tensorSection (commStructureSheafLift Y) U z (y j))).down
  apply small_of_injective (f := coordinates)
  intro a b hab
  let A := FiniteFreeRetract.tensorInverseAutomorphism.{u + 1, u, u + 1} M N e
  have hA : A.hom.val.app U a = A.hom.val.app U b := by
    rw [FiniteFreeRetract.tensorInverseAutomorphism_apply.{u + 1, u, u + 1} M N e U n x y h a,
      FiniteFreeRetract.tensorInverseAutomorphism_apply.{u + 1, u, u + 1} M N e U n x y h b]
    apply Finset.sum_congr rfl
    intro j hj
    have hc : e.hom.val.app U (tensorSection (commStructureSheafLift Y) U a (y j)) =
        e.hom.val.app U (tensorSection (commStructureSheafLift Y) U b (y j)) := by
      apply ULift.ext
      exact congrFun hab j
    rw [hc]
  let AU := (SheafOfModules.evaluation
    (ringSheaf.{u + 1, u, u + 1} (smallEtaleTopology Y) (commStructureSheafLift Y)) U).mapIso A
  exact (ModuleCat.mono_iff_injective AU.hom).mp inferInstance hA

set_option backward.isDefEq.respectTransparency false in
/-- A generating covering presieve has an étale refinement through every point after base change. -/
theorem precoverage_point
    {T : smallEtaleSite Y} {R : Presieve T} (hR : R ∈ smallEtalePrecoverage Y T)
    (U : smallEtaleSite Y) (q : U ⟶ T) (x : U.left.left) :
    ∃ (V : smallEtaleSite Y) (f : V ⟶ U),
      AlgebraicGeometry.Etale f.left.left ∧ (Sieve.generate R) (f ≫ q) ∧
        ∃ y : V.left.left, f.left.left y = x := by
  obtain ⟨V, g, hg, y, hy⟩ := smallEtalePrecoverage.point_covered hR (q.left.left x)
  letI := smallEtalePrecoverage.etale_of_mem hR hg
  let P := pullback q.left g.left
  let p₁ := pullback.fst q.left g.left
  let p₂ := pullback.snd q.left g.left
  have square := (IsPullback.of_hasPullback q.left g.left).map (Over.forget S)
  letI : AlgebraicGeometry.Etale p₁.left :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) square.flip
      (inferInstanceAs (AlgebraicGeometry.Etale g.left.left))
  obtain ⟨p, hp₁, hp₂⟩ := Scheme.exists_preimage_of_isPullback square x y hy.symm
  letI : AlgebraicSpace.Etale U.hom := U.prop
  let W := smallEtaleSite.mk ((ofOverFunctor S).map p₁ ≫ U.hom)
    (smallEtaleSite.etale_precomp p₁ U.hom)
  let f : W ⟶ U := MorphismProperty.CostructuredArrow.homMk p₁ trivial rfl
  let b : W ⟶ V := MorphismProperty.CostructuredArrow.homMk p₂ trivial (by
    have gw : yoneda.map g.left ≫ T.hom = V.hom := g.w
    have qw : yoneda.map q.left ≫ T.hom = U.hom := q.w
    change yoneda.map p₂ ≫ V.hom = yoneda.map p₁ ≫ U.hom
    rw [← gw, ← qw, ← Category.assoc, ← Category.assoc,
      ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])
  have fac : f ≫ q = b ≫ g :=
    MorphismProperty.CostructuredArrow.Hom.ext (pullback.condition (f := q.left) (g := g.left))
  refine ⟨W, f, inferInstanceAs (AlgebraicGeometry.Etale p₁.left), ?_, p, hp₁⟩
  rw [fac]
  exact (Sieve.generate R).downward_closed (Sieve.le_generate _ _ _ hg) b

set_option backward.isDefEq.respectTransparency false in
/-- Every covering sieve has étale arrows through every point after arbitrary chart base change. -/
theorem cover_pointwise {T : smallEtaleSite Y} {R : Sieve T}
    (hR : R ∈ smallEtaleTopology Y T) :
    ∀ (U : smallEtaleSite Y) (q : U ⟶ T) (x : U.left.left),
      ∃ (V : smallEtaleSite Y) (f : V ⟶ U),
        AlgebraicGeometry.Etale f.left.left ∧ R (f ≫ q) ∧
          ∃ y : V.left.left, f.left.left y = x := by
  induction hR with
  | of T R hR => exact precoverage_point hR
  | top T =>
    intro U q x
    exact ⟨U, 𝟙 U, inferInstanceAs (AlgebraicGeometry.Etale (𝟙 U.left.left)),
      trivial, x, rfl⟩
  | pullback T R hR T' a ih =>
    intro U q x
    simpa only [Sieve.pullback_apply, Category.assoc] using ih U (q ≫ a) x
  | transitive T R Q hR hQ ihR ihQ =>
    intro U q x
    obtain ⟨V, f, hf, hRf, y, hy⟩ := ihR U q x
    obtain ⟨W, g, hg, hQg, z, hz⟩ := ihQ hRf V (𝟙 V) y
    letI := hf
    letI := hg
    refine ⟨W, g ≫ f, ?_, ?_, z, ?_⟩
    · exact inferInstanceAs (AlgebraicGeometry.Etale (g.left.left ≫ f.left.left))
    · simpa only [Sieve.pullback_apply, Category.comp_id, Category.assoc] using hQg
    · change f.left.left (g.left.left z) = x
      rw [hz, hy]

set_option backward.isDefEq.respectTransparency false in
/-- Every covering sieve contains a covering family indexed in universe `u`.
The index is the point type of the target scheme chart; the family need not be finite. -/
theorem exists_small_cover {U : smallEtaleSite Y} {R : Sieve U}
    (hR : R ∈ smallEtaleTopology Y U) :
    ∃ (I : Type u) (V : I → smallEtaleSite Y) (f : ∀ i, V i ⟶ U),
      (∀ i, R (f i)) ∧
        Sieve.generate (Presieve.ofArrows V f) ∈ smallEtaleTopology Y U := by
  classical
  have hits := cover_pointwise hR U (𝟙 U)
  simp only [Category.comp_id] at hits
  choose V f he hf y hy using hits
  refine ⟨U.left.left, V, f, hf, ?_⟩
  apply smallEtaleTopology.mem_of_pointwise
  intro x
  exact ⟨V x, f x, he x, Sieve.le_generate _ _ _ (Presieve.ofArrows.mk x), y x, hy x⟩

set_option backward.isDefEq.respectTransparency false in
/-- Small section carriers on a covering sieve imply small sections on its target.
Restriction to a small subcover is injective by sheaf separatedness. -/
theorem small_sections_of_cover (M : Upper Y) {U : smallEtaleSite Y}
    {R : Sieve U} (hR : R ∈ smallEtaleTopology Y U)
    (hsmall : ∀ (V : smallEtaleSite Y) (f : V ⟶ U), R f → Small.{u} (M.val.obj (op V))) :
    Small.{u} (M.val.obj (op U)) := by
  obtain ⟨I, V, f, hf, hcover⟩ := exists_small_cover hR
  letI : ∀ i, Small.{u} (M.val.obj (op (V i))) := fun i ↦ hsmall (V i) (f i) (hf i)
  let restrict : M.val.obj (op U) → ((i : I) → M.val.obj (op (V i))) :=
    fun x i ↦ M.val.map (f i).op x
  apply small_of_injective.{u} (f := restrict)
  intro x y hxy
  let P := M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have hM : Presieve.IsSheaf (smallEtaleTopology Y) P :=
    (isSheaf_iff_isSheaf_of_type _ P).mp
      (Presheaf.isSheaf_comp_of_isSheaf _ _ _ M.isSheaf)
  apply (hM.isSheafFor (Presieve.ofArrows V f) hcover).isSeparatedFor.ext
  rintro W g ⟨i⟩
  exact congrFun hxy i

set_option backward.isDefEq.respectTransparency false in
/-- A supplied tensor inverse gives small sections on every chart, using actual local tensor
expressions and their restrictions. -/
theorem small_sections_of_tensor_inverse (M N : Upper Y)
    (e : tensorObj M N ≅ unitModule (smallEtaleTopology Y) (commStructureSheafLift Y)) :
    ∀ U : (smallEtaleSite Y)ᵒᵖ, Small.{u} (M.val.obj U) := by
  intro U
  apply small_sections_of_cover M
    (FiniteFreeRetract.tensorInverseExpressions_cover.{u + 1, u, u + 1} M N e U.unop)
  rintro V f ⟨d, ⟨g⟩⟩
  have hunit :
      (∑ j, tensorSection (commStructureSheafLift Y) (op V)
        (M.val.map g.op (d.x j)) (N.val.map g.op (d.y j))) =
        e.inv.val.app (op V) (1 : (commStructureSheafLift Y).obj.obj (op V)) := by
    calc
      _ = (tensorObj M N).val.map g.op
          (∑ j, tensorSection (commStructureSheafLift Y) (op d.U) (d.x j) (d.y j)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        exact (tensorSection_map (commStructureSheafLift Y) g.op (d.x j) (d.y j)).symm
      _ = (tensorObj M N).val.map g.op
          (e.inv.val.app (op d.U) (1 : (commStructureSheafLift Y).obj.obj (op d.U))) :=
        congrArg (fun s ↦ (tensorObj M N).val.map g.op s) d.unit_eq
      _ = e.inv.val.app (op V)
          ((unitModule (smallEtaleTopology Y) (commStructureSheafLift Y)).val.map g.op
            (1 : (commStructureSheafLift Y).obj.obj (op d.U))) :=
        (PresheafOfModules.naturality_apply e.inv.val g.op _).symm
      _ = _ := congrArg (e.inv.val.app (op V))
        (((commStructureSheafLift Y).obj.map g.op).hom.map_one)
  exact small_sections_of_tensor_expression M N e (op V) d.n _ _ hunit

/-- Sections of a tensor-invertible lifted module are small in the original universe.
The tensor inverse is used only within this proof; no small carrier is selected until
this theorem has established its existence. -/
theorem small_sections_of_isInvertible
    (M : Upper Y) [isInvertibleObject M] :
    ∀ U : (smallEtaleSite Y)ᵒᵖ, Small.{u} (M.val.obj U) := by
  obtain ⟨N, ⟨right⟩⟩ :=
    (isInvertibleObject.iff_exists_rightTensorInverse M).mp inferInstance
  exact small_sections_of_tensor_inverse M N
    (right ≪≫ (unitIsoTensorUnit (J := smallEtaleTopology Y)
      (𝒪 := commStructureSheafLift Y)).symm)

section Small

variable (M : Upper Y) [∀ U, Small.{u} (M.val.obj U)]

/-- The small commutative presentation, using the proved fixed-coefficient shrink. -/
def loweredComm : commModules Y :=
  SheafOfModules.UniverseLift.FixedCoefficients.shrinkObj.{u, u, u + 1}
    (ringSheaf.{u + 1, u, u} (smallEtaleTopology Y) (commStructureSheaf Y)) (restrictObj M)

/-- The descended object in the original category of modules of `Y`. -/
def lowered : Y.Modules := (ofCommModules Y).obj (loweredComm M)

/-- Small commutative sections are the actual shrink of the supplied sections. -/
theorem loweredComm_carrier (U : (smallEtaleSite Y)ᵒᵖ) :
    ((loweredComm M).val.obj U : Type u) = Shrink.{u} (M.val.obj U) := rfl

/-- The fixed-coefficient comparison used before restoring lifted scalars. -/
def fixedComparison :=
  SheafOfModules.UniverseLift.FixedCoefficients.liftShrinkIso.{u, u, u + 1}
    (ringSheaf.{u + 1, u, u} (smallEtaleTopology Y) (commStructureSheaf Y)) (restrictObj M)

set_option backward.isDefEq.respectTransparency false in
/-- Restore lifted scalars on the specified section comparison. -/
def commComparison : liftCommModule (loweredComm M) ≅ M where
  hom :=
    { val :=
        { app U := ModuleCat.ofHom
            (X := liftedSection (loweredComm M) U) (Y := M.val.obj U)
            { toFun x := (equivShrink (M.val.obj U)).symm x.down
              map_add' := by
                intro x y
                exact (Shrink.linearEquiv ((commStructureSheaf Y).obj.obj U)
                  ((restrictObj M).val.obj U)).map_add x.down y.down
              map_smul' := by
                intro r x
                obtain ⟨r⟩ := r
                exact (Shrink.linearEquiv ((commStructureSheaf Y).obj.obj U)
                  ((restrictObj M).val.obj U)).map_smul r x.down }
          naturality := by
            intro U V f
            ext x
            exact ConcreteCategory.congr_hom ((fixedComparison M).hom.val.naturality f) x } }
  inv :=
    { val :=
        { app U := ModuleCat.ofHom
            (X := M.val.obj U) (Y := liftedSection (loweredComm M) U)
            { toFun x := ULift.up (equivShrink (M.val.obj U) x)
              map_add' := by
                intro x y
                exact congrArg ULift.up
                  ((Shrink.linearEquiv ((commStructureSheaf Y).obj.obj U)
                    ((restrictObj M).val.obj U)).symm.map_add x y)
              map_smul' := by
                intro r x
                obtain ⟨r⟩ := r
                exact congrArg ULift.up
                  ((Shrink.linearEquiv ((commStructureSheaf Y).obj.obj U)
                    ((restrictObj M).val.obj U)).symm.map_smul r x) }
          naturality := by
            intro U V f
            ext x
            exact ConcreteCategory.congr_hom ((fixedComparison M).inv.val.naturality f) x } }
  hom_inv_id := by
    ext U x
    exact congrArg ULift.up ((equivShrink (M.val.obj U)).apply_symm_apply x.down)
  inv_hom_id := by
    ext U x
    exact (equivShrink (M.val.obj U)).symm_apply_apply x

@[simp]
theorem commComparison_hom_app (U : (smallEtaleSite Y)ᵒᵖ)
    (x : (liftCommModule (loweredComm M)).val.obj U) :
    (commComparison M).hom.val.app U x =
      (equivShrink (M.val.obj U)).symm x.down := rfl

@[simp]
theorem commComparison_inv_app (U : (smallEtaleSite Y)ᵒᵖ) (x : M.val.obj U) :
    (commComparison M).inv.val.app U x = ULift.up (equivShrink (M.val.obj U) x) := rfl

/-- The explicit comparison commutes with restriction on the original site. -/
theorem commComparison_restrict {U V : (smallEtaleSite Y)ᵒᵖ} (f : U ⟶ V)
    (x : (liftCommModule (loweredComm M)).val.obj U) :
    (commComparison M).hom.val.app V
        ((liftCommModule (loweredComm M)).val.map f x) =
      M.val.map f ((commComparison M).hom.val.app U x) :=
  PresheafOfModules.naturality_apply (commComparison M).hom.val f x

end Small

/-- The existing explicit lift on morphisms forms a functor. -/
def commLiftFunctor : commModules Y ⥤ Upper Y where
  obj := liftCommModule
  map := liftCommModuleMap
  map_id F := by ext U x; rfl
  map_comp f g := by ext U x; rfl

/-- Lifting the descended original module recovers the supplied module. The
only extra comparison is the unit of the existing coefficient equivalence. -/
def comparison (M : Upper Y) [∀ U, Small.{u} (M.val.obj U)] :
    liftModule (lowered M) ≅ M :=
  commLiftFunctor.mapIso ((commModulesEquivalence Y).unitIso.app (loweredComm M)).symm ≪≫
    commComparison M

/-- Formula for the comparison in the original module category, including the
specified coefficient-equivalence unit. -/
theorem comparison_hom_app (M : Upper Y) [∀ U, Small.{u} (M.val.obj U)]
    (U : (smallEtaleSite Y)ᵒᵖ) (x : (liftModule (lowered M)).val.obj U) :
    (comparison M).hom.val.app U x = (equivShrink (M.val.obj U)).symm
      (((commModulesEquivalence Y).unitIso.app (loweredComm M)).inv.val.app U x.down) := rfl

/-- The comparison in the original module category respects restrictions. -/
theorem comparison_restrict (M : Upper Y) [∀ U, Small.{u} (M.val.obj U)]
    {U V : (smallEtaleSite Y)ᵒᵖ} (f : U ⟶ V)
    (x : (liftModule (lowered M)).val.obj U) :
    (comparison M).hom.val.app V ((liftModule (lowered M)).val.map f x) =
      M.val.map f ((comparison M).hom.val.app U x) :=
  PresheafOfModules.naturality_apply (comparison M).hom.val f x

section Invertible

/-- Descend a tensor-invertible lifted module using its proved sectionwise smallness. -/
def loweredInvertible (M : Upper Y) [isInvertibleObject M] : Y.Modules :=
  letI : ∀ U : (smallEtaleSite Y)ᵒᵖ, Small.{u} (M.val.obj U) :=
    small_sections_of_isInvertible M
  lowered M

/-- The explicit lifted comparison for the descended invertible module. -/
def comparisonInvertible (M : Upper Y) [isInvertibleObject M] :
    liftModule (loweredInvertible M) ≅ M := by
  letI : ∀ U : (smallEtaleSite Y)ᵒᵖ, Small.{u} (M.val.obj U) :=
    small_sections_of_isInvertible M
  exact comparison M

open AlgebraicGeometry.AlgebraicSpace.RelativeProj

/-- The morphism obtained by lowering the supplied right tensor inverse. -/
noncomputable def loweredRightTensorHom
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (right : M ⊗ N ≅ 𝟙_ (Upper Y)) :
    loweredInvertible M ⊗ loweredInvertible N ⟶ 𝟙_ Y.Modules :=
  unliftModuleHom
    ((liftModuleTensorIso (loweredInvertible M) (loweredInvertible N)).inv ≫
      tensorHom (comparisonInvertible M).hom (comparisonInvertible N).hom ≫
      right.hom ≫
      (unitIsoTensorUnit (J := smallEtaleTopology Y)
        (𝒪 := commStructureSheafLift Y)).inv ≫
      (liftModuleUnitIso Y).inv)

/-- The morphism obtained by lowering the inverse of the supplied right tensor inverse. -/
noncomputable def loweredRightTensorInv
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (right : M ⊗ N ≅ 𝟙_ (Upper Y)) :
    𝟙_ Y.Modules ⟶ loweredInvertible M ⊗ loweredInvertible N :=
  unliftModuleHom
    ((liftModuleUnitIso Y).hom ≫
      (unitIsoTensorUnit (J := smallEtaleTopology Y)
        (𝒪 := commStructureSheafLift Y)).hom ≫ right.inv ≫
      tensorHom (comparisonInvertible M).inv (comparisonInvertible N).inv ≫
      (liftModuleTensorIso (loweredInvertible M) (loweredInvertible N)).hom)

/-- The right inverse law for the explicitly lowered tensor inverse. -/
theorem loweredRightTensorHom_inv_id
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (right : M ⊗ N ≅ 𝟙_ (Upper Y)) :
    loweredRightTensorHom M N right ≫ loweredRightTensorInv M N right = 𝟙 _ := by
  apply Modules.liftModuleMap_injective
  rw [Modules.liftModuleMap_comp, Modules.liftModuleMap_id]
  simp only [loweredRightTensorHom, loweredRightTensorInv,
    Modules.liftModuleMap_unliftModuleHom]
  change
    ((liftModuleTensorIso (loweredInvertible M) (loweredInvertible N)).inv ≫
        tensorHom (comparisonInvertible M).hom (comparisonInvertible N).hom ≫ right.hom ≫
        (unitIsoTensorUnit (J := smallEtaleTopology Y)
          (𝒪 := commStructureSheafLift Y)).inv ≫ (liftModuleUnitIso Y).inv) ≫
      ((liftModuleUnitIso Y).hom ≫
        (unitIsoTensorUnit (J := smallEtaleTopology Y)
          (𝒪 := commStructureSheafLift Y)).hom ≫ right.inv ≫
        tensorHom (comparisonInvertible M).inv (comparisonInvertible N).inv ≫
        (liftModuleTensorIso (loweredInvertible M) (loweredInvertible N)).hom) = _
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  rw [Iso.inv_hom_id_assoc]
  rw [Iso.hom_inv_id_assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  rw [Iso.hom_inv_id, Iso.hom_inv_id]
  rw [MonoidalCategory.id_tensorHom_id]
  simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
    (liftModuleTensorIso (loweredInvertible M) (loweredInvertible N)).inv_hom_id

/-- The left inverse law for the explicitly lowered tensor inverse. -/
theorem loweredRightTensorInv_hom_id
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (right : M ⊗ N ≅ 𝟙_ (Upper Y)) :
    loweredRightTensorInv M N right ≫ loweredRightTensorHom M N right = 𝟙 _ := by
  apply Modules.liftModuleMap_injective
  rw [Modules.liftModuleMap_comp, Modules.liftModuleMap_id]
  let e := (liftModuleTensorIso (loweredInvertible M) (loweredInvertible N)).symm ≪≫
    (comparisonInvertible M ⊗ᵢ comparisonInvertible N) ≪≫ right ≪≫
    (unitIsoTensorUnit (J := smallEtaleTopology Y)
      (𝒪 := commStructureSheafLift Y)).symm ≪≫ (liftModuleUnitIso Y).symm
  simpa only [loweredRightTensorInv, loweredRightTensorHom,
    Modules.liftModuleMap_unliftModuleHom, e, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, tensorIso_hom, tensorIso_inv, Category.assoc]
    using e.inv_hom_id

/-- The actual descended right tensor inverse isomorphism. -/
noncomputable def loweredRightTensorIso
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (right : M ⊗ N ≅ 𝟙_ (Upper Y)) :
    loweredInvertible M ⊗ loweredInvertible N ≅ 𝟙_ Y.Modules :=
  { hom := loweredRightTensorHom M N right
    inv := loweredRightTensorInv M N right
    hom_inv_id := loweredRightTensorHom_inv_id M N right
    inv_hom_id := loweredRightTensorInv_hom_id M N right }

/-- The morphism obtained by lowering the supplied left tensor inverse. -/
noncomputable def loweredLeftTensorHom
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (left : N ⊗ M ≅ 𝟙_ (Upper Y)) :
    loweredInvertible N ⊗ loweredInvertible M ⟶ 𝟙_ Y.Modules :=
  loweredRightTensorHom N M left

/-- The morphism obtained by lowering the inverse of the supplied left tensor inverse. -/
noncomputable def loweredLeftTensorInv
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (left : N ⊗ M ≅ 𝟙_ (Upper Y)) :
    𝟙_ Y.Modules ⟶ loweredInvertible N ⊗ loweredInvertible M :=
  loweredRightTensorInv N M left

/-- The actual descended left tensor inverse isomorphism. -/
noncomputable def loweredLeftTensorIso
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (left : N ⊗ M ≅ 𝟙_ (Upper Y)) :
    loweredInvertible N ⊗ loweredInvertible M ≅ 𝟙_ Y.Modules :=
  loweredRightTensorIso N M left

/-- Lifting the descended right inverse recovers the supplied right inverse after the tensor
and unit comparisons. -/
theorem loweredRightTensorIso_lift_hom
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (right : M ⊗ N ≅ 𝟙_ (Upper Y)) :
    liftModuleMap (loweredRightTensorIso M N right).hom ≫ (liftModuleUnitIso Y).hom =
      (liftModuleTensorIso (loweredInvertible M) (loweredInvertible N)).inv ≫
        tensorHom (comparisonInvertible M).hom (comparisonInvertible N).hom ≫ right.hom ≫
        (unitIsoTensorUnit (J := smallEtaleTopology Y)
          (𝒪 := commStructureSheafLift Y)).inv := by
  change liftModuleMap (loweredRightTensorHom M N right) ≫ (liftModuleUnitIso Y).hom = _
  simp only [loweredRightTensorHom, Modules.liftModuleMap_unliftModuleHom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Lifting the descended left inverse recovers the supplied left inverse after the tensor and
unit comparisons. -/
theorem loweredLeftTensorIso_lift_hom
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (left : N ⊗ M ≅ 𝟙_ (Upper Y)) :
    liftModuleMap (loweredLeftTensorIso M N left).hom ≫ (liftModuleUnitIso Y).hom =
      (liftModuleTensorIso (loweredInvertible N) (loweredInvertible M)).inv ≫
        tensorHom (comparisonInvertible N).hom (comparisonInvertible M).hom ≫ left.hom ≫
        (unitIsoTensorUnit (J := smallEtaleTopology Y)
          (𝒪 := commStructureSheafLift Y)).inv := by
  change liftModuleMap (loweredLeftTensorHom M N left) ≫ (liftModuleUnitIso Y).hom = _
  simp only [loweredLeftTensorHom, loweredRightTensorHom,
    Modules.liftModuleMap_unliftModuleHom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- A product law between the specified upper objects descends to their explicit lowerings.
The isomorphism is eliminated only inside this proposition; no inverse object is selected. -/
theorem loweredInvertible_mul (M N : Upper Y)
    [isInvertibleObject M] [isInvertibleObject N]
    (h : toSkeleton M * toSkeleton N = 1) :
    toSkeleton (loweredInvertible M) * toSkeleton (loweredInvertible N) = 1 := by
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq] at h ⊢
  obtain ⟨right⟩ := toSkeleton_eq_toSkeleton_iff.mp h
  exact congr_toSkeleton_of_iso (loweredRightTensorIso M N right)

/-- Simultaneous descent of a specified pair of tensor inverses.  The two returned isomorphisms
are the explicit lowerings above, and the final conjunct records their lifted compatibility with
the supplied `right` and `left` isomorphisms. -/
theorem lowered_tensor_inverse_pair
    (M N : Upper Y) [isInvertibleObject M] [isInvertibleObject N]
    (right : M ⊗ N ≅ 𝟙_ (Upper Y))
    (left : N ⊗ M ≅ 𝟙_ (Upper Y)) :
    ∃ e : loweredInvertible M ⊗ loweredInvertible N ≅ 𝟙_ Y.Modules,
      ∃ f : loweredInvertible N ⊗ loweredInvertible M ≅ 𝟙_ Y.Modules,
        (liftModuleMap e.hom ≫ (liftModuleUnitIso Y).hom =
          (liftModuleTensorIso (loweredInvertible M) (loweredInvertible N)).inv ≫
            tensorHom (comparisonInvertible M).hom (comparisonInvertible N).hom ≫ right.hom ≫
            (unitIsoTensorUnit (J := smallEtaleTopology Y)
              (𝒪 := commStructureSheafLift Y)).inv) ∧
        (liftModuleMap f.hom ≫ (liftModuleUnitIso Y).hom =
          (liftModuleTensorIso (loweredInvertible N) (loweredInvertible M)).inv ≫
            tensorHom (comparisonInvertible N).hom (comparisonInvertible M).hom ≫ left.hom ≫
            (unitIsoTensorUnit (J := smallEtaleTopology Y)
              (𝒪 := commStructureSheafLift Y)).inv) := by
  exact ⟨loweredRightTensorIso M N right, loweredLeftTensorIso M N left,
    loweredRightTensorIso_lift_hom M N right, loweredLeftTensorIso_lift_hom M N left⟩

end Invertible


end AlgebraicGeometry.AlgebraicSpace.Modules.UniverseDescent
