module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Restriction.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.MayerVietoris
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.MayerVietoris.Hom
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! # Gluing derived modules along an elementary distinguished square -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits
open CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {U V X : AlgebraicSpace S}
variable (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]

/-- The canonical isomorphism between the two successive restrictions of a global
derived module object to the overlap `U ×_X V`. -/
def restrictFunctorDerivedOverlapIso (F : ModuleDerived X) :
    (restrictFunctorDerived (Limits.pullback.fst j f)).obj
        ((restrictFunctorDerived j).obj F) ≅
      (restrictFunctorDerived (Limits.pullback.snd j f)).obj
        ((restrictFunctorDerived f).obj F) :=
  (restrictFunctorDerivedCompIso j (Limits.pullback.fst j f)).app F ≪≫
    (restrictFunctorDerived_eqToIso (fiberHom_eq j f)).app F ≪≫
    (restrictFunctorDerivedCompIso f (Limits.pullback.snd j f)).symm.app F

/-- Restriction of a morphism `A ⟶ E|_U` to `W = U ×_X V`, as a morphism
`A|_W ⟶ E|_W`. -/
def moduleDerivedGlueRestrictU {A : ModuleDerived U} {E : ModuleDerived X}
    (a : A ⟶ (restrictFunctorDerived j).obj E) :
    (restrictFunctorDerived (Limits.pullback.fst j f)).obj A ⟶
      (restrictFunctorDerived (fiberHom j f)).obj E :=
  (restrictFunctorDerived (Limits.pullback.fst j f)).map a ≫
    (restrictFunctorDerivedCompIso j (Limits.pullback.fst j f)).hom.app E

/-- Restriction of a morphism `B ⟶ E|_V` to `W = U ×_X V`, as a morphism
`B|_W ⟶ E|_W`. -/
def moduleDerivedGlueRestrictV {B : ModuleDerived V} {E : ModuleDerived X}
    (b : B ⟶ (restrictFunctorDerived f).obj E) :
    (restrictFunctorDerived (Limits.pullback.snd j f)).obj B ⟶
      (restrictFunctorDerived (fiberHom j f)).obj E :=
  (restrictFunctorDerived (Limits.pullback.snd j f)).map b ≫
    (restrictFunctorDerivedCompIso f (Limits.pullback.snd j f)).hom.app E ≫
    (restrictFunctorDerived_eqToIso (fiberHom_eq j f).symm).hom.app E

/-- Compatibility of a pair of morphisms `A ⟶ E|_U` and `B ⟶ E|_V` with an overlap
isomorphism `c` on `W = U ×_X V`. -/
def moduleDerivedGlueHomCompatible (A : ModuleDerived U) (B : ModuleDerived V)
    (c : (restrictFunctorDerived (Limits.pullback.fst j f)).obj A ≅
      (restrictFunctorDerived (Limits.pullback.snd j f)).obj B)
    (E : ModuleDerived X) (a : A ⟶ (restrictFunctorDerived j).obj E)
    (b : B ⟶ (restrictFunctorDerived f).obj E) : Prop :=
  moduleDerivedGlueRestrictU j f a = c.hom ≫ moduleDerivedGlueRestrictV j f b

/-- The cochain complex stored in the standard localization model. This is the
inverse of the explicit object bijection, not an essential-surjectivity choice. -/
def moduleDerivedGlueComplex {Y : AlgebraicSpace S} (E : ModuleDerived Y) :
    CochainComplex Y.Modules ℤ :=
  (Localization.Construction.objEquiv
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))).symm E

/-- The standard localization retains the stored complex on objects. -/
def moduleDerivedGlueComplexIso {Y : AlgebraicSpace S} (E : ModuleDerived Y) :
    DerivedCategory.Q.obj (moduleDerivedGlueComplex E) ≅ E :=
  eqToIso ((Localization.Construction.objEquiv
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))).apply_symm_apply E)

/-- A specified K-injective target model for a derived module. -/
def moduleDerivedGlueTarget (E : ModuleDerived X) : CochainComplex X.Modules ℤ :=
  (CochainComplex.KInjectiveResolution.Construction.replacement.{u} X.Modules).obj
    (moduleDerivedGlueComplex E)

/-- The comparison with the target model uses the specified augmentation. -/
def moduleDerivedGlueTargetIso (E : ModuleDerived X) :
    E ≅ DerivedCategory.Q.obj (moduleDerivedGlueTarget E) :=
  (moduleDerivedGlueComplexIso E).symm ≪≫
    CategoryTheory.Functor.KInjectiveModel.inputAugmentationIso
      (moduleDerivedGlueComplex E)

/-- A cochain representative of a specified derived arrow. The inverse bijection
selects its unique homotopy class into the specified K-injective target;
`Quot.out` only represents that class by a cochain map. No object or overlap
isomorphism is selected from an existence assertion. -/
def moduleDerivedGlueCochain {P Q : ModuleDerived X} (d : P ⟶ Q) :
    moduleDerivedGlueComplex P ⟶ moduleDerivedGlueTarget Q := by
  letI : (moduleDerivedGlueTarget Q).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
      X.Modules (moduleDerivedGlueComplex Q)
  exact ((Equiv.ofBijective DerivedCategory.Qh.map
    (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj
        (moduleDerivedGlueComplex P)) (moduleDerivedGlueTarget Q))).symm
      ((DerivedCategory.quotientCompQhIso X.Modules).hom.app
          (moduleDerivedGlueComplex P) ≫
        (moduleDerivedGlueComplexIso P).hom ≫ d ≫ (moduleDerivedGlueTargetIso Q).hom ≫
        (DerivedCategory.quotientCompQhIso X.Modules).inv.app
          (moduleDerivedGlueTarget Q))).out

set_option backward.isDefEq.respectTransparency false in
/-- The chosen cochain map represents the prescribed derived arrow, after the
specified source and target comparisons. -/
theorem moduleDerivedGlueCochain_map {P Q : ModuleDerived X} (d : P ⟶ Q) :
    DerivedCategory.Q.map (moduleDerivedGlueCochain d) =
      (moduleDerivedGlueComplexIso P).hom ≫ d ≫ (moduleDerivedGlueTargetIso Q).hom := by
  letI : (moduleDerivedGlueTarget Q).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
      X.Modules (moduleDerivedGlueComplex Q)
  have h := (Equiv.ofBijective DerivedCategory.Qh.map
    (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj
        (moduleDerivedGlueComplex P)) (moduleDerivedGlueTarget Q))).apply_symm_apply
      ((DerivedCategory.quotientCompQhIso X.Modules).hom.app
          (moduleDerivedGlueComplex P) ≫
        (moduleDerivedGlueComplexIso P).hom ≫ d ≫ (moduleDerivedGlueTargetIso Q).hom ≫
        (DerivedCategory.quotientCompQhIso X.Modules).inv.app
          (moduleDerivedGlueTarget Q))
  change DerivedCategory.Qh.map _ = _ at h
  rw [← HomotopyCategory.quotient_map_out
    ((Equiv.ofBijective DerivedCategory.Qh.map
      (CochainComplex.IsKInjective.Qh_map_bijective
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj
          (moduleDerivedGlueComplex P)) (moduleDerivedGlueTarget Q))).symm
        ((DerivedCategory.quotientCompQhIso X.Modules).hom.app
            (moduleDerivedGlueComplex P) ≫
          (moduleDerivedGlueComplexIso P).hom ≫ d ≫ (moduleDerivedGlueTargetIso Q).hom ≫
          (DerivedCategory.quotientCompQhIso X.Modules).inv.app
            (moduleDerivedGlueTarget Q)))] at h
  have hn := (DerivedCategory.quotientCompQhIso X.Modules).hom.naturality
    (moduleDerivedGlueCochain d)
  dsimp only [Functor.comp_map] at hn
  change DerivedCategory.Qh.map
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).map
        (moduleDerivedGlueCochain d)) = _ at h
  rw [h] at hn
  apply (cancel_epi ((DerivedCategory.quotientCompQhIso X.Modules).hom.app
    (moduleDerivedGlueComplex P))).mp
  simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using hn.symm

variable (A : ModuleDerived U) (B : ModuleDerived V)
variable (c : (restrictFunctorDerived (Limits.pullback.fst j f)).obj A ≅
  (restrictFunctorDerived (Limits.pullback.snd j f)).obj B)

/-- The middle term in the pushforward triangle of Stacks, lemma-glue. -/
def moduleDerivedGlueMiddle : ModuleDerived X :=
  biprod ((moduleDerivedPushforward j).obj A) ((moduleDerivedPushforward f).obj B)

/-- The overlap term in the pushforward triangle, using the `B` restriction. -/
def moduleDerivedGlueOverlap : ModuleDerived X :=
  (moduleDerivedPushforward (fiberHom j f)).obj
    ((restrictFunctorDerived (Limits.pullback.snd j f)).obj B)

/-- The `U` pushforward comparison is adjunct to the restricted counit followed
by the given overlap isomorphism. -/
def moduleDerivedGlueDifferenceU :
    (moduleDerivedPushforward j).obj A ⟶ moduleDerivedGlueOverlap j f B :=
  ((restrictPushforwardDerivedAdjunction (fiberHom j f)).homEquiv _ _)
    ((restrictFunctorDerivedCompIso j (Limits.pullback.fst j f)).inv.app _ ≫
      (restrictFunctorDerived (Limits.pullback.fst j f)).map
        ((restrictPushforwardDerivedAdjunction j).counit.app A) ≫ c.hom)

/-- The `V` comparison is adjunct to the restricted `V` counit. -/
def moduleDerivedGlueDifferenceV :
    (moduleDerivedPushforward f).obj B ⟶ moduleDerivedGlueOverlap j f B :=
  ((restrictPushforwardDerivedAdjunction (fiberHom j f)).homEquiv _ _)
    ((restrictFunctorDerived_eqToIso (fiberHom_eq j f)).hom.app _ ≫
      (restrictFunctorDerivedCompIso f (Limits.pullback.snd j f)).inv.app _ ≫
      (restrictFunctorDerived (Limits.pullback.snd j f)).map
        ((restrictPushforwardDerivedAdjunction f).counit.app B))

/-- The signed pushforward difference; its homotopy fiber imposes agreement
via `c`, rather than the negative of `c`. -/
def moduleDerivedGlueDifference :
    moduleDerivedGlueMiddle j f A B ⟶ moduleDerivedGlueOverlap j f B :=
  biprod.desc (moduleDerivedGlueDifferenceU j f A B c)
    (-moduleDerivedGlueDifferenceV j f B)

/-- The actual glued object: the localization of the mapping cocone of the
specified pushforward difference, represented in its K-injective target model. -/
def moduleDerivedGlue : ModuleDerived X :=
  DerivedCategory.Q.obj
    (CochainComplex.mappingCocone
      (moduleDerivedGlueCochain (moduleDerivedGlueDifference j f A B c)))

/-- The first arrow of the gluing triangle. -/
def moduleDerivedGlueι : moduleDerivedGlue j f A B c ⟶ moduleDerivedGlueMiddle j f A B :=
  DerivedCategory.Q.map (CochainComplex.mappingCocone.fst
    (moduleDerivedGlueCochain (moduleDerivedGlueDifference j f A B c))) ≫
      (moduleDerivedGlueComplexIso (moduleDerivedGlueMiddle j f A B)).hom

/-- The gluing triangle is the explicit mapping-cocone triangle with its middle
and last vertices transported by the stored-complex and augmentation comparisons. -/
def moduleDerivedGlueTriangle : Triangle (ModuleDerived X) :=
  Triangle.mk (moduleDerivedGlueι j f A B c) (moduleDerivedGlueDifference j f A B c)
    ((moduleDerivedGlueTargetIso (moduleDerivedGlueOverlap j f B)).hom ≫
      (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle
        (moduleDerivedGlueCochain (moduleDerivedGlueDifference j f A B c)))).mor₃)

set_option backward.isDefEq.respectTransparency false in
/-- The displayed gluing triangle is distinguished, by transport of the actual
mapping-cocone triangle. -/
theorem moduleDerivedGlueTriangle_distinguished :
    moduleDerivedGlueTriangle j f A B c ∈
      distTriang (ModuleDerived X) := by
  refine CategoryTheory.Pretriangulated.isomorphic_distinguished _
    (DerivedCategory.mappingCocone_triangle_distinguished
      (moduleDerivedGlueCochain (moduleDerivedGlueDifference j f A B c))) _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _)
    (moduleDerivedGlueComplexIso (moduleDerivedGlueMiddle j f A B)).symm
    (moduleDerivedGlueTargetIso (moduleDerivedGlueOverlap j f B)) ?_ ?_ ?_
  · change (DerivedCategory.Q.map (CochainComplex.mappingCocone.fst
        (moduleDerivedGlueCochain (moduleDerivedGlueDifference j f A B c))) ≫
          (moduleDerivedGlueComplexIso (moduleDerivedGlueMiddle j f A B)).hom) ≫
            (moduleDerivedGlueComplexIso (moduleDerivedGlueMiddle j f A B)).inv =
        𝟙 _ ≫ DerivedCategory.Q.map (CochainComplex.mappingCocone.fst
          (moduleDerivedGlueCochain (moduleDerivedGlueDifference j f A B c)))
    simp
  · change moduleDerivedGlueDifference j f A B c ≫
        (moduleDerivedGlueTargetIso (moduleDerivedGlueOverlap j f B)).hom =
      (moduleDerivedGlueComplexIso (moduleDerivedGlueMiddle j f A B)).inv ≫
        DerivedCategory.Q.map
          (moduleDerivedGlueCochain (moduleDerivedGlueDifference j f A B c))
    rw [moduleDerivedGlueCochain_map]
    simp
  · simp [moduleDerivedGlueTriangle]

/-- The `U` restriction map is adjunct to the first pushforward projection. -/
def moduleDerivedGlueHomU : (restrictFunctorDerived j).obj (moduleDerivedGlue j f A B c) ⟶ A :=
  ((restrictPushforwardDerivedAdjunction j).homEquiv _ _).symm
    (moduleDerivedGlueι j f A B c ≫ biprod.fst)

/-- The `V` restriction map is adjunct to the second pushforward projection. -/
def moduleDerivedGlueHomV : (restrictFunctorDerived f).obj (moduleDerivedGlue j f A B c) ⟶ B :=
  ((restrictPushforwardDerivedAdjunction f).homEquiv _ _).symm
    (moduleDerivedGlueι j f A B c ≫ biprod.snd)

set_option backward.isDefEq.respectTransparency false in
/-- The two actual restriction projections agree on the overlap via `c`.
This is the zero-composite relation of the signed pushforward triangle and does
not require the elementary distinguished square hypothesis. -/
theorem moduleDerivedGlue_overlap_projections :
    (restrictFunctorDerived (Limits.pullback.fst j f)).map
        (moduleDerivedGlueHomU j f A B c) ≫ c.hom =
      (restrictFunctorDerivedOverlapIso j f (moduleDerivedGlue j f A B c)).hom ≫
        (restrictFunctorDerived (Limits.pullback.snd j f)).map
          (moduleDerivedGlueHomV j f A B c) := by
  have hzero : moduleDerivedGlueι j f A B c ≫
      moduleDerivedGlueDifference j f A B c = 0 :=
    comp_distTriang_mor_zero₁₂ _ (moduleDerivedGlueTriangle_distinguished j f A B c)
  have hd : (moduleDerivedGlueι j f A B c ≫ biprod.fst) ≫
      moduleDerivedGlueDifferenceU j f A B c =
        (moduleDerivedGlueι j f A B c ≫ biprod.snd) ≫
          moduleDerivedGlueDifferenceV j f B := by
    apply sub_eq_zero.mp
    simpa only [moduleDerivedGlueDifference, biprod.desc_eq, Preadditive.comp_add,
      Preadditive.comp_neg, sub_eq_add_neg, Category.assoc] using hzero
  have hadj := congrArg
    ((restrictPushforwardDerivedAdjunction (fiberHom j f)).homEquiv _ _).symm hd
  simp only [moduleDerivedGlueDifferenceU, moduleDerivedGlueDifferenceV,
    Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    Category.assoc] at hadj
  rw [(restrictFunctorDerivedCompIso j (Limits.pullback.fst j f)).inv.naturality_assoc,
    (restrictFunctorDerived_eqToIso (fiberHom_eq j f)).hom.naturality_assoc,
    (restrictFunctorDerivedCompIso f (Limits.pullback.snd j f)).inv.naturality_assoc] at hadj
  apply (cancel_epi ((restrictFunctorDerivedCompIso j
    (Limits.pullback.fst j f)).inv.app (moduleDerivedGlue j f A B c))).mp
  simpa [moduleDerivedGlueHomU, moduleDerivedGlueHomV, Adjunction.homEquiv_counit,
    restrictFunctorDerivedOverlapIso, Functor.map_comp, Category.assoc] using hadj

/-- Over the open leg the mapping-cocone projection is an isomorphism. -/
theorem moduleDerivedGlueHomU_isIso [IsElementaryDistinguishedSquare j f] :
    IsIso (moduleDerivedGlueHomU j f A B c) := by
  sorry

/-- Over the étale leg the mapping-cocone projection is an isomorphism. -/
theorem moduleDerivedGlueHomV_isIso [IsElementaryDistinguishedSquare j f] :
    IsIso (moduleDerivedGlueHomV j f A B c) := by
  sorry

/-- Invert only the specified `U` restriction morphism. -/
def moduleDerivedGlueIsoU [IsElementaryDistinguishedSquare j f] :
    (restrictFunctorDerived j).obj (moduleDerivedGlue j f A B c) ≅ A := by
  letI := moduleDerivedGlueHomU_isIso j f A B c
  exact asIso (moduleDerivedGlueHomU j f A B c)

/-- Invert only the specified `V` restriction morphism. -/
def moduleDerivedGlueIsoV [IsElementaryDistinguishedSquare j f] :
    (restrictFunctorDerived f).obj (moduleDerivedGlue j f A B c) ≅ B := by
  letI := moduleDerivedGlueHomV_isIso j f A B c
  exact asIso (moduleDerivedGlueHomV j f A B c)

/-- The restriction projections recover the prescribed overlap identification. -/
theorem moduleDerivedGlue_overlap_hom [IsElementaryDistinguishedSquare j f] :
    c.hom =
      (restrictFunctorDerived (Limits.pullback.fst j f)).map
          (moduleDerivedGlueIsoU j f A B c).inv ≫
        (restrictFunctorDerivedOverlapIso j f (moduleDerivedGlue j f A B c)).hom ≫
        (restrictFunctorDerived (Limits.pullback.snd j f)).map
          (moduleDerivedGlueIsoV j f A B c).hom := by
  have h := moduleDerivedGlue_overlap_projections j f A B c
  change c.hom =
    (restrictFunctorDerived (Limits.pullback.fst j f)).map
        (moduleDerivedGlueIsoU j f A B c).inv ≫
      (restrictFunctorDerivedOverlapIso j f (moduleDerivedGlue j f A B c)).hom ≫
      (restrictFunctorDerived (Limits.pullback.snd j f)).map
        (moduleDerivedGlueHomV j f A B c)
  rw [← h]
  change c.hom =
    (restrictFunctorDerived (Limits.pullback.fst j f)).map
        (moduleDerivedGlueIsoU j f A B c).inv ≫
      (restrictFunctorDerived (Limits.pullback.fst j f)).map
        (moduleDerivedGlueIsoU j f A B c).hom ≫ c.hom
  rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    (restrictFunctorDerived (Limits.pullback.fst j f)).map_id, Category.id_comp]

/-- The inverse overlap identification follows from the forward identification,
so it introduces no independent compatibility assumption. -/
theorem moduleDerivedGlue_overlap_inv [IsElementaryDistinguishedSquare j f] :
    c.inv =
      (restrictFunctorDerived (Limits.pullback.snd j f)).map
          (moduleDerivedGlueIsoV j f A B c).inv ≫
        (restrictFunctorDerivedOverlapIso j f (moduleDerivedGlue j f A B c)).inv ≫
        (restrictFunctorDerived (Limits.pullback.fst j f)).map
          (moduleDerivedGlueIsoU j f A B c).hom := by
  have h : c =
      (restrictFunctorDerived (Limits.pullback.fst j f)).mapIso
          (moduleDerivedGlueIsoU j f A B c).symm ≪≫
        restrictFunctorDerivedOverlapIso j f (moduleDerivedGlue j f A B c) ≪≫
        (restrictFunctorDerived (Limits.pullback.snd j f)).mapIso
          (moduleDerivedGlueIsoV j f A B c) := by
    apply Iso.ext
    exact moduleDerivedGlue_overlap_hom j f A B c
  simpa only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc] using
    congrArg Iso.inv h

set_option backward.isDefEq.respectTransparency false in
/-- Compatible morphisms extend from the explicitly constructed glued object. -/
theorem moduleDerivedGlue_hom_exists [IsElementaryDistinguishedSquare j f]
    (E : ModuleDerived X) (a : A ⟶ (restrictFunctorDerived j).obj E)
    (b : B ⟶ (restrictFunctorDerived f).obj E)
    (h : moduleDerivedGlueHomCompatible j f A B c E a b) :
    ∃ φ : moduleDerivedGlue j f A B c ⟶ E,
      (restrictFunctorDerived j).map φ = (moduleDerivedGlueIsoU j f A B c).hom ≫ a ∧
        (restrictFunctorDerived f).map φ = (moduleDerivedGlueIsoV j f A B c).hom ≫ b := by
  let F := moduleDerivedGlue j f A B c
  let a' := moduleDerivedGlueHomU j f A B c ≫ a
  let b' := moduleDerivedGlueHomV j f A B c ≫ b
  have hpair : moduleDerivedGlueRestrictU j f a' =
      (restrictFunctorDerivedOverlapIso j f F).hom ≫
        moduleDerivedGlueRestrictV j f b' := by
    dsimp [moduleDerivedGlueHomCompatible] at h
    dsimp [a', b', moduleDerivedGlueRestrictU, moduleDerivedGlueRestrictV]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc _ ((restrictFunctorDerived (Limits.pullback.snd j f)).map
      (moduleDerivedGlueHomV j f A B c)),
      ← moduleDerivedGlue_overlap_projections j f A B c]
    simpa only [moduleDerivedGlueRestrictU, moduleDerivedGlueRestrictV, Category.assoc] using congrArg
      (fun k => (restrictFunctorDerived (Limits.pullback.fst j f)).map
        (moduleDerivedGlueHomU j f A B c) ≫ k) h
  have hlegs : mayerVietorisHomRestrictLeg j (Limits.pullback.fst j f) F E a' =
      (mayerVietorisHomRestrictLeg f (Limits.pullback.snd j f) F E ≫
        mayerVietorisHomCongr (fiberHom_eq j f).symm F E) b' := by
    have hh := congrArg
      (fun k => (restrictFunctorDerivedCompIso j (Limits.pullback.fst j f)).inv.app F ≫ k)
      hpair
    have he {p q : Limits.pullback j f ⟶ X} [Etale p] [Etale q] (e : p = q) :
        restrictFunctorDerived_eqToIso e.symm = (restrictFunctorDerived_eqToIso e).symm := by
      cases e
      rfl
    change (restrictFunctorDerivedCompIso j (Limits.pullback.fst j f)).inv.app F ≫
        ((restrictFunctorDerived (Limits.pullback.fst j f)).map a' ≫
          (restrictFunctorDerivedCompIso j (Limits.pullback.fst j f)).hom.app E) =
      (restrictFunctorDerived_eqToIso (fiberHom_eq j f).symm).inv.app F ≫
        (((restrictFunctorDerivedCompIso f (Limits.pullback.snd j f)).inv.app F ≫
          ((restrictFunctorDerived (Limits.pullback.snd j f)).map b' ≫
            (restrictFunctorDerivedCompIso f (Limits.pullback.snd j f)).hom.app E)) ≫
              (restrictFunctorDerived_eqToIso (fiberHom_eq j f).symm).hom.app E)
    rw [he (fiberHom_eq j f)]
    simpa [moduleDerivedGlueRestrictU, moduleDerivedGlueRestrictV,
      restrictFunctorDerivedOverlapIso, Category.assoc, he (fiberHom_eq j f)] using hh
  let H₁ := AddCommGrpCat.of
    ((restrictFunctorDerived j).obj F ⟶ (restrictFunctorDerived j).obj E)
  let H₂ := AddCommGrpCat.of
    ((restrictFunctorDerived f).obj F ⟶ (restrictFunctorDerived f).obj E)
  let x : ↥(biprod H₁ H₂) :=
    (biprod.inl : H₁ ⟶ biprod H₁ H₂) a' + (biprod.inr : H₂ ⟶ biprod H₁ H₂) b'
  have hx : mayerVietorisHomDiff j f F E x = 0 := by
    dsimp [x]
    rw [map_add]
    change (biprod.inl ≫ mayerVietorisHomDiff j f F E) a' +
      (biprod.inr ≫ mayerVietorisHomDiff j f F E) b' = 0
    rw [mayerVietorisHomDiff_inl, mayerVietorisHomDiff_inr]
    have hn {P Q : AddCommGrpCat.{u + 1}} (g : P ⟶ Q) (t : P) :
        (-g) t = -(g t) := rfl
    simp only [hn]
    simpa only [AddCommGrpCat.comp_apply, sub_eq_add_neg] using sub_eq_zero.mpr hlegs
  obtain ⟨φ, hφ⟩ := ((mayerVietorisHomSequence_exact j f F E).sc 1).ab_exact_iff.mp
    ((mayerVietorisHomSequence_exact j f F E).exact 1) x hx
  refine ⟨φ, ?_, ?_⟩
  · have hh := congrArg
      (fun k : ↥(biprod H₁ H₂) => (biprod.fst : biprod H₁ H₂ ⟶ H₁) k) hφ
    change (mayerVietorisHomRestrict j f F E ≫ biprod.fst) φ = (biprod.fst : biprod H₁ H₂ ⟶ H₁) x at hh
    rw [mayerVietorisHomRestrict_fst] at hh
    simpa [x, a', moduleDerivedGlueIsoU, ← AddCommGrpCat.comp_apply] using hh
  · have hh := congrArg
      (fun k : ↥(biprod H₁ H₂) => (biprod.snd : biprod H₁ H₂ ⟶ H₂) k) hφ
    change (mayerVietorisHomRestrict j f F E ≫ biprod.snd) φ = (biprod.snd : biprod H₁ H₂ ⟶ H₂) x at hh
    rw [mayerVietorisHomRestrict_snd] at hh
    simpa [x, b', moduleDerivedGlueIsoV, ← AddCommGrpCat.comp_apply] using hh

/-- Derived module objects on an elementary distinguished square with an overlap
isomorphism admit a global object and compatible restriction isomorphisms. Every
compatible pair of morphisms into restrictions of a global object extends to a
morphism from this glued object with the prescribed restrictions. -/
theorem exists_moduleDerivedGlue [IsElementaryDistinguishedSquare j f]
    (A : ModuleDerived U) (B : ModuleDerived V)
    (c : (restrictFunctorDerived (Limits.pullback.fst j f)).obj A ≅
      (restrictFunctorDerived (Limits.pullback.snd j f)).obj B) :
    ∃ (F : ModuleDerived X)
      (eU : (restrictFunctorDerived j).obj F ≅ A)
      (eV : (restrictFunctorDerived f).obj F ≅ B),
      (c.hom =
        (restrictFunctorDerived (Limits.pullback.fst j f)).map eU.inv ≫
          (restrictFunctorDerivedOverlapIso j f F).hom ≫
          (restrictFunctorDerived (Limits.pullback.snd j f)).map eV.hom) ∧
      ∀ (E : ModuleDerived X) (a : A ⟶ (restrictFunctorDerived j).obj E)
        (b : B ⟶ (restrictFunctorDerived f).obj E),
        moduleDerivedGlueHomCompatible j f A B c E a b →
        ∃ φ : F ⟶ E,
          (restrictFunctorDerived j).map φ = eU.hom ≫ a ∧
            (restrictFunctorDerived f).map φ = eV.hom ≫ b :=
by
  exact ⟨moduleDerivedGlue j f A B c, moduleDerivedGlueIsoU j f A B c,
    moduleDerivedGlueIsoV j f A B c, moduleDerivedGlue_overlap_hom j f A B c,
    fun E a b h ↦ moduleDerivedGlue_hom_exists j f A B c E a b h⟩

end AlgebraicGeometry.AlgebraicSpace.Modules
