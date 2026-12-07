module

public import ReasLib.Algebra.Homology.DerivedCategory.Resolution.Hom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.RHom.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Restriction
public import Mathlib.Topology.Sheaves.Module
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

-- Local instance justification (proof-local temporary data): homologyAddEquivOfIso uses restrictedComplexOnOpen X U Ic as its injective representative; the named restriction theorem supplies exactly this K-injective proof.
attribute [local instance] AlgebraicGeometry.RingedSpace.moduleRestrictionToOpen_isKInjective


/-!
# Derived Hom on open subspaces

This leaf combines the category-independent K-injective Hom-complex comparison with derived
restriction to an open subspace.  The root API is stated for arbitrary derived objects together
with chosen complex representatives; the chosen-preimage presentation is only a companion view.
-/

open AlgebraicGeometry CategoryTheory ComplexShape TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.Restriction

/-- The complex-level composition comparison, with the same underlying pullback
comparison as `derivedCompIso`. -/
noncomputable def complexCompIso
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    moduleRestrictionComplexToOpen X U ⋙
        (moduleRestrictionBetweenOpens X h).mapHomologicalComplex (up ℤ) ≅
      moduleRestrictionComplexToOpen X W := by
  letI := additive X U
  letI := betweenAdditive X h
  letI := additive X W
  exact Functor.mapHomologicalComplexCompIso (compIso X h) (up ℤ)

/-- The degreewise action of an additive functor on the actual Hom complex. -/
noncomputable def homComplexMapOfAdditive
    {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    (F : A ⥤ B) [F.Additive] (K I : CochainComplex A ℤ) :
    CochainComplex.HomComplex K I ⟶
      CochainComplex.HomComplex ((F.mapHomologicalComplex (up ℤ)).obj K)
        ((F.mapHomologicalComplex (up ℤ)).obj I) where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z ↦ z.map F
      map_zero' := CochainComplex.HomComplex.Cochain.map_zero (K := K) (L := I) (n := n) (Φ := F)
      map_add' := fun z z' ↦ CochainComplex.HomComplex.Cochain.map_add (z := z) (z' := z') (Φ := F) }
  comm' n m _ := by
    ext z
    exact CochainComplex.HomComplex.δ_map (z := z) (Φ := F) (n := n) (m := m)

/-- Precompose and postcompose actual Hom cochains with two complex maps. -/
noncomputable def homComplexConjugate
    {A : Type*} [Category A] [Preadditive A]
    {K K' I I' : CochainComplex A ℤ} (a : K' ⟶ K) (b : I ⟶ I') :
    CochainComplex.HomComplex K I ⟶ CochainComplex.HomComplex K' I' where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z ↦ ((CochainComplex.HomComplex.Cochain.ofHom a).comp z
        (zero_add n)).comp (CochainComplex.HomComplex.Cochain.ofHom b) (add_zero n)
      map_zero' := by
        simp only [CochainComplex.HomComplex.Cochain.comp_zero,
          CochainComplex.HomComplex.Cochain.zero_comp]
      map_add' := by
        intro z z'
        simp only [CochainComplex.HomComplex.Cochain.comp_add,
          CochainComplex.HomComplex.Cochain.add_comp] }
  comm' n m _ := by
    ext z
    change CochainComplex.HomComplex.δ n m
      (((CochainComplex.HomComplex.Cochain.ofHom a).comp z (zero_add n)).comp
        (CochainComplex.HomComplex.Cochain.ofHom b) (add_zero n)) =
      ((CochainComplex.HomComplex.Cochain.ofHom a).comp
        (CochainComplex.HomComplex.δ n m z) (zero_add m)).comp
          (CochainComplex.HomComplex.Cochain.ofHom b) (add_zero m)
    simp only [CochainComplex.HomComplex.δ_comp_ofHom,
      CochainComplex.HomComplex.δ_ofHom_comp]

/-- Component formula for precomposition and postcomposition on cochains. -/
theorem homComplexConjugate_f_v
    {A : Type*} [Category A] [Preadditive A]
    {K K' I I' : CochainComplex A ℤ} (a : K' ⟶ K) (b : I ⟶ I') (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain K I n) (p q : ℤ) (hpq : p + n = q) :
    ((homComplexConjugate a b).f n z).v p q hpq = a.f p ≫ z.v p q hpq ≫ b.f q := by
  change (((CochainComplex.HomComplex.Cochain.ofHom a).comp z (zero_add n)).comp
    (CochainComplex.HomComplex.Cochain.ofHom b) (add_zero n)).v p q hpq = _
  simp only [CochainComplex.HomComplex.Cochain.comp_zero_cochain_v,
    CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
    CochainComplex.HomComplex.Cochain.ofHom_v, Category.assoc]

/-- Conjugation by specified complex isomorphisms is an isomorphism of Hom complexes. -/
theorem homComplexConjugate_isIso
    {A : Type*} [Category A] [Preadditive A]
    {K K' I I' : CochainComplex A ℤ} (a : K' ≅ K) (b : I ≅ I') :
    IsIso (homComplexConjugate a.hom b.hom) := by
  refine ⟨⟨homComplexConjugate a.inv b.inv, ?_, ?_⟩⟩
  · ext n z
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    change ((homComplexConjugate a.inv b.inv).f n
      ((homComplexConjugate a.hom b.hom).f n z)).v p q hpq = z.v p q hpq
    rw [homComplexConjugate_f_v, homComplexConjugate_f_v]
    have ha : a.inv.f p ≫ a.hom.f p = 𝟙 _ :=
      congrArg (fun f : K ⟶ K ↦ f.f p) a.inv_hom_id
    have hb : b.hom.f q ≫ b.inv.f q = 𝟙 _ :=
      congrArg (fun f : I ⟶ I ↦ f.f q) b.hom_inv_id
    simp only [← Category.assoc, ha, Category.id_comp]
    rw [Category.assoc, hb, Category.comp_id]
  · ext n z
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    change ((homComplexConjugate a.hom b.hom).f n
      ((homComplexConjugate a.inv b.inv).f n z)).v p q hpq = z.v p q hpq
    rw [homComplexConjugate_f_v, homComplexConjugate_f_v]
    have ha : a.hom.f p ≫ a.inv.f p = 𝟙 _ :=
      congrArg (fun f : K' ⟶ K' ↦ f.f p) a.hom_inv_id
    have hb : b.inv.f q ≫ b.hom.f q = 𝟙 _ :=
      congrArg (fun f : I' ⟶ I' ↦ f.f q) b.inv_hom_id
    simp only [← Category.assoc, ha, Category.id_comp]
    rw [Category.assoc, hb, Category.comp_id]

/-- A fully faithful additive functor gives an isomorphism of actual Hom complexes. -/
theorem homComplexMapOfAdditive_isIso
    {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    (F : A ⥤ B) [F.Additive] [F.Full] [F.Faithful] (K I : CochainComplex A ℤ) :
    IsIso (homComplexMapOfAdditive F K I) := by
  letI (n : ℤ) : IsIso ((homComplexMapOfAdditive F K I).f n) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    constructor
    · intro z z' h
      apply CochainComplex.HomComplex.Cochain.ext
      intro p q hpq
      apply F.map_injective
      exact CochainComplex.HomComplex.Cochain.congr_v h p q hpq
    · intro z
      refine ⟨CochainComplex.HomComplex.Cochain.mk
        (fun p q hpq ↦ F.preimage (z.v p q hpq)), ?_⟩
      apply CochainComplex.HomComplex.Cochain.ext
      intro p q hpq
      exact F.map_preimage _
  exact HomologicalComplex.Hom.isIso_of_components _

section SheafSections

set_option backward.isDefEq.respectTransparency false

local instance sliceToOpen_additive (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.Additive where
  map_add := by intros; rfl

/-- The concrete slice/open equivalence followed by the specified opens-adjunction
restriction comparison. Its naturality is the naturality of that actual comparison. -/
def sliceToOpenRestrictionIso (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    SheafOfModules.overFunctor.{u} X.ringCatSheaf U ⋙
        (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor ≅
      moduleRestrictionToOpen X U :=
  NatIso.ofComponents (fun M ↦ (BaseChange.restrictionBridge X U).app M)
    (fun {M N} f ↦ by
      change (BaseChange.literalRestriction X U).map f ≫
        (BaseChange.restrictionBridge X U).hom.app N =
        (BaseChange.restrictionBridge X U).hom.app M ≫
          (moduleRestrictionToOpen X U).map f
      exact (BaseChange.restrictionBridge X U).hom.naturality f)

/-- Naturality of the inverse of the specified module restriction comparison. -/
theorem sliceToOpenRestrictionIso_inv_naturality (X : RingedSpace.{u, u})
    (U : Opens X.carrier) {F G : X.Modules} (f : F ⟶ G) :
    (BaseChange.restrictionBridge X U).inv.app F ≫
        (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.map (f.over U) =
      (moduleRestrictionToOpen X U).map f ≫
        (BaseChange.restrictionBridge X U).inv.app G :=
  ((sliceToOpenRestrictionIso X U).inv.naturality f).symm

/-- The same concrete restriction comparison on complexes. -/
def sliceRestrictionComplexIso (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (F : CochainComplex X.Modules ℤ) :
    (((U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.mapHomologicalComplex
      (up ℤ)).obj (_root_.RingedSite.Hom.ModuleDerived.InternalHom.overComplex U F)) ≅
        restrictedComplexOnOpen X U F := by
  letI := additive X U
  exact (Functor.mapHomologicalComplexCompIso (sliceToOpenRestrictionIso X U) (up ℤ)).app F

/-- Sections on `U` of the actual sheaf internal-Hom complex. -/
abbrev sheafHomSectionsComplex (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (F I : CochainComplex X.Modules ℤ) : CochainComplex AddCommGrpCat.{u} ℤ :=
  _root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsComplex.{u, u} (J := Opens.grothendieckTopology X) (O := X.sheaf) U F I

/-- Restriction of sections is the presheaf action of the actual sheaf-Hom model,
independent of the comparison with the intrinsic-open Hom complex. -/
def sheafHomSectionsRestriction (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U) (F I : CochainComplex X.Modules ℤ) :
    sheafHomSectionsComplex X U F I ⟶ sheafHomSectionsComplex X W F I where
  f n := AddCommGrpCat.ofHom
    (((_root_.RingedSite.Hom.ModuleDerived.InternalHom.modelComplex
      (J := Opens.grothendieckTopology X) (O := X.sheaf) F I).X n).val.map
        (homOfLE h).op).hom.toAddMonoidHom
  comm' n m _ := by
    ext z
    exact (PresheafOfModules.naturality_apply
      ((_root_.RingedSite.Hom.ModuleDerived.InternalHom.modelComplex
        (J := Opens.grothendieckTopology X) (O := X.sheaf) F I).d n m).val
      (homOfLE h).op z)

/-- The homogeneous local morphisms of a restricted product section are the
restrictions of its homogeneous local morphisms. -/
theorem sectionsCochain_restriction_v (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U) (F I : CochainComplex X.Modules ℤ)
    (n : ℤ) (z : (sheafHomSectionsComplex X U F I).X n)
    (p q : ℤ) (hpq : p + n = q) :
    (_root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsCochain W F I n
      ((sheafHomSectionsRestriction X h F I).f n z)).v p q hpq =
    SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf (F.X p) (I.X q)
      (homOfLE h).op
      ((_root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsCochain U F I n z).v
        p q hpq) := by
  subst q
  simp only [_root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsCochain_v,
    eqToHom_refl, Category.comp_id]
  exact PresheafOfModules.naturality_apply
    (CategoryTheory.Limits.Pi.π (CochainComplex.InternalHom.family F I n) p).val
    (homOfLE h).op z


/-- Its components are the restrictions of the actual product sheaf. -/
@[simp]
theorem sheafHomSectionsRestriction_f (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U) (F I : CochainComplex X.Modules ℤ) (n : ℤ) :
    (sheafHomSectionsRestriction X h F I).f n =
      AddCommGrpCat.ofHom
        ((((_root_.RingedSite.Hom.ModuleDerived.InternalHom.modelComplex F I).X n).val.map
          (homOfLE h).op).hom.toAddMonoidHom) := rfl

/-- The actual section comparison on the intrinsic open subspace. First evaluate the
product sheaf on the slice, then use the concrete slice/open equivalence and restriction bridge. -/
def sheafHomSectionsComparison (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (F I : CochainComplex X.Modules ℤ) :
    sheafHomSectionsComplex X U F I ⟶
      CochainComplex.HomComplex (restrictedComplexOnOpen X U F)
        (restrictedComplexOnOpen X U I) :=
  _root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsComparison.{u, u} (J := Opens.grothendieckTopology X) (O := X.sheaf) U F I ≫
    homComplexMapOfAdditive (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor
      (_root_.RingedSite.Hom.ModuleDerived.InternalHom.overComplex U F)
      (_root_.RingedSite.Hom.ModuleDerived.InternalHom.overComplex U I) ≫
    homComplexConjugate (sliceRestrictionComplexIso X U F).inv
      (sliceRestrictionComplexIso X U I).hom

/-- The degree-`n` formula, including the necessary degree transport `p+n=q`. -/
theorem sheafHomSectionsComparison_f_v (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (F I : CochainComplex X.Modules ℤ) (n : ℤ)
    (z : (sheafHomSectionsComplex X U F I).X n) (p q : ℤ) (hpq : p + n = q) :
    ((sheafHomSectionsComparison X U F I).f n z).v p q hpq =
      (BaseChange.restrictionBridge X U).inv.app (F.X p) ≫
        (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.map
          ((_root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsCochain U F I n z).v
            p q hpq) ≫
        (BaseChange.restrictionBridge X U).hom.app (I.X q) := by
  change ((homComplexConjugate _ _).f n
    ((_root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsCochain U F I n z).map
      (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor)).v p q hpq = _
  rw [homComplexConjugate_f_v]
  rfl

/-- The comparison on a genuinely restricted section is obtained from its
restricted local homogeneous morphisms, in every integer degree. -/
theorem sheafHomSectionsComparison_restricted_f_v (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U) (F I : CochainComplex X.Modules ℤ)
    (n : ℤ) (z : (sheafHomSectionsComplex X U F I).X n)
    (p q : ℤ) (hpq : p + n = q) :
    ((sheafHomSectionsComparison X W F I).f n
      ((sheafHomSectionsRestriction X h F I).f n z)).v p q hpq =
      (BaseChange.restrictionBridge X W).inv.app (F.X p) ≫
        (W.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.map
          (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf (F.X p) (I.X q)
            (homOfLE h).op
            ((_root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsCochain U F I n z).v
              p q hpq)) ≫
        (BaseChange.restrictionBridge X W).hom.app (I.X q) := by
  rw [sheafHomSectionsComparison_f_v, sectionsCochain_restriction_v]


/-- The slice/open equivalence acts by `LocalHom.evalRight` after restriction to
an image open. This makes the evaluation in the preceding component formula explicit. -/
theorem sliceToOpen_map_app_evalRight (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (F G : X.Modules) (f : F.over U ⟶ G.over U)
    (W : Opens (X.restrict U.isOpenEmbedding).carrier)
    (x : F.val.obj (Opposite.op (U.isOpenEmbedding.functor.obj W))) :
    (((U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.map f).val.app
        (Opposite.op W)).hom x =
      SheafOfModules.RingedSite.InternalHom.LocalHom.evalRight X.sheaf F G
        (Opposite.op (U.isOpenEmbedding.functor.obj W))
        (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G
          (homOfLE (show U.isOpenEmbedding.functor.obj W ≤ U from by
            rintro _ ⟨y, _, rfl⟩
            exact y.2)).op f) x := by
  change (f.val.app (Opposite.op (U.overEquivalence.inverse.obj W))).hom x =
    SheafOfModules.RingedSite.InternalHom.LocalHom.evalFun X.sheaf F G _ _ x
  exact (SheafOfModules.RingedSite.InternalHom.LocalHom.evalFun_restrict_eq_app
    (C := Opens X.carrier) (J := Opens.grothendieckTopology X.carrier)
    X.sheaf F G (homOfLE (show U.isOpenEmbedding.functor.obj W ≤ U from by
      rintro _ ⟨y, _, rfl⟩
      exact y.2)).op f x).symm

/-- On an intrinsic open of `W`, restricting a slice morphism from `U`
evaluates the original morphism on the same ambient image open. -/
theorem sliceToOpen_restrict_map_app_evalRight (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U) (F G : X.Modules)
    (f : F.over U ⟶ G.over U)
    (V : Opens (X.restrict W.isOpenEmbedding).carrier)
    (x : F.val.obj (Opposite.op (W.isOpenEmbedding.functor.obj V))) :
    (((W.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.map
      (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G
        (homOfLE h).op f)).val.app (Opposite.op V)).hom x =
      SheafOfModules.RingedSite.InternalHom.LocalHom.evalRight X.sheaf F G
        (Opposite.op (W.isOpenEmbedding.functor.obj V))
        (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G
          (homOfLE (show W.isOpenEmbedding.functor.obj V ≤ U from by
            rintro _ ⟨y, _, rfl⟩
            exact h y.2)).op f) x := by
  refine (sliceToOpen_map_app_evalRight X W F G
    (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G (homOfLE h).op f)
    V x).trans ?_
  rfl


/-- The slice/open action on a local morphism, with the literal endpoints
specified so that subsequent composition does not re-infer the slice equivalence. -/
def sliceToOpenLocalHom (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (F G : X.Modules) (f : F.over U ⟶ G.over U) :
    (BaseChange.literalRestriction X U).obj F ⟶
      (BaseChange.literalRestriction X U).obj G :=
  (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.map f

/-- A local morphism commutes with the literal restriction unit, including
after evaluation on a smaller open. -/
theorem literalRestriction_map_unit_localHom_naturality (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U) (F G : X.Modules)
    (f : F.over U ⟶ G.over U) :
    (BaseChange.literalRestriction X W).map ((BaseChange.literalAdjunction X U).unit.app F) ≫
      (BaseChange.literalRestriction X W).map
        ((RingedSpace.Hom.pushforward (X.ofRestrict U.isOpenEmbedding)).map
          (sliceToOpenLocalHom X U F G f)) =
    sliceToOpenLocalHom X W F G
      (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G (homOfLE h).op f) ≫
        (BaseChange.literalRestriction X W).map
          ((BaseChange.literalAdjunction X U).unit.app G) := by
  ext V x
  let B := W.isOpenEmbedding.functor.obj V.unop
  have hB : B ≤ U := by
    rintro _ ⟨y, _, rfl⟩
    exact h y.2
  let A := U.overEquivalence.inverse.obj ((Opens.map U.inclusion').obj B)
  let a : A ⟶ Over.mk (homOfLE hB) :=
    Over.homMk (U.isOpenEmbedding.isOpenMap.adjunction.counit.app B) (by subsingleton)
  have hv : (((sliceToOpenLocalHom X W F G
      (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G
        (homOfLE h).op f)).val.app V).hom x) =
      (f.val.app (Opposite.op (Over.mk (homOfLE hB)))).hom x := by
    change (((W.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.map
      (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G
        (homOfLE h).op f)).val.app V).hom x = _
    exact (sliceToOpen_restrict_map_app_evalRight X h F G f V.unop x).trans
      (SheafOfModules.RingedSite.InternalHom.LocalHom.evalFun_restrict_eq_app
        X.sheaf F G (homOfLE hB).op f x)
  have hn := PresheafOfModules.naturality_apply f.val a.op x
  erw [← hv] at hn
  exact hn

/-- On an ambient open contained in `U`, the literal restriction unit is
injective: its underlying restriction is along an equality of opens. -/
theorem literalRestriction_unit_app_injective (X : RingedSpace.{u, u})
    (U : Opens X.carrier) (F : X.Modules) (V : Opens X.carrier) (hV : V ≤ U) :
    Function.Injective (((BaseChange.literalAdjunction X U).unit.app F).val.app
      (Opposite.op V)).hom := by
  let c := U.isOpenEmbedding.isOpenMap.adjunction.counit.app V
  have he : U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V) = V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hV hx⟩, hx, rfl⟩
  haveI : IsIso c := by
    have hc : c = eqToHom he := Subsingleton.elim _ _
    rw [hc]
    infer_instance
  change Function.Injective (F.val.presheaf.map c.op)
  exact (ConcreteCategory.bijective_of_isIso (F.val.presheaf.map c.op)).injective

/-- Restricting the literal unit to an open contained in `U` is a monomorphism. -/
theorem literalRestriction_map_unit_mono (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U) (F : X.Modules) :
    Mono ((BaseChange.literalRestriction X W).map
      ((BaseChange.literalAdjunction X U).unit.app F)) := by
  constructor
  intro A a b hab
  ext V x
  apply literalRestriction_unit_app_injective X U F
    (W.isOpenEmbedding.functor.obj V.unop) (by
      rintro _ ⟨y, _, rfl⟩
      exact h y.2)
  exact congrArg (fun k : A ⟶ _ ↦ (k.val.app V).hom x) hab

private theorem localHom_transport
    {A B C : Type*} [Category A] [Category B] [Category C]
    (L : A ⥤ B) (T : B ⥤ C) (H : A ⥤ C) (R : B ⥤ A)
    (η : 𝟭 A ⟶ L ⋙ R) (e : L ⋙ T ≅ H) {F G : A}
    (f : L.obj F ⟶ L.obj G) (g : H.obj F ⟶ H.obj G)
    (hu : L.map (η.app F) ≫ L.map (R.map f) = f ≫ L.map (η.app G))
    (hw : H.map (η.app F) ≫ H.map (R.map f) = g ≫ H.map (η.app G))
    [Mono (H.map (η.app G))] : T.map f ≫ e.hom.app G = e.hom.app F ≫ g := by
  have hnF : T.map (L.map (η.app F)) ≫ e.hom.app (R.obj (L.obj F)) =
      e.hom.app F ≫ H.map (η.app F) := e.hom.naturality (η.app F)
  have hnG : T.map (L.map (η.app G)) ≫ e.hom.app (R.obj (L.obj G)) =
      e.hom.app G ≫ H.map (η.app G) := e.hom.naturality (η.app G)
  have hnf : T.map (L.map (R.map f)) ≫ e.hom.app (R.obj (L.obj G)) =
      e.hom.app (R.obj (L.obj F)) ≫ H.map (R.map f) := e.hom.naturality (R.map f)
  apply (cancel_mono (H.map (η.app G))).mp
  calc
    _ = T.map f ≫ T.map (L.map (η.app G)) ≫ e.hom.app (R.obj (L.obj G)) := by
      rw [Category.assoc, ← hnG]
    _ = T.map (L.map (η.app F)) ≫ T.map (L.map (R.map f)) ≫
        e.hom.app (R.obj (L.obj G)) := by
      rw [← Category.assoc, ← T.map_comp, ← hu, T.map_comp, Category.assoc]
    _ = e.hom.app F ≫ H.map (η.app F) ≫ H.map (R.map f) := by
      rw [hnf, ← Category.assoc, hnF, Category.assoc]
    _ = _ := by rw [hw, Category.assoc]

private theorem localHom_conjugate
    {A B C : Type*} [Category A] [Category B] [Category C]
    {L P : A ⥤ B} {H Q : A ⥤ C} (T : B ⥤ C)
    (a : L ≅ P) (b : H ≅ Q) (c : P ⋙ T ≅ Q) {F G : A}
    (f : L.obj F ⟶ L.obj G) (g : H.obj F ⟶ H.obj G)
    (h : T.map f ≫ (Functor.isoWhiskerRight a T ≪≫ c ≪≫ b.symm).hom.app G =
      (Functor.isoWhiskerRight a T ≪≫ c ≪≫ b.symm).hom.app F ≫ g) :
    c.inv.app F ≫ T.map (a.inv.app F ≫ f ≫ a.hom.app G) ≫ c.hom.app G =
      b.inv.app F ≫ g ≫ b.hom.app G := by
  let e := Functor.isoWhiskerRight a T ≪≫ c ≪≫ b.symm
  have h' : T.map f ≫ e.hom.app G = e.hom.app F ≫ g := h
  have he : e.inv.app F ≫ T.map f ≫ e.hom.app G = g := by
    rw [h']
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun v ↦ v ≫ g) (e.inv_hom_id_app F)).trans (Category.id_comp g))
  have ht := congrArg (fun v ↦ b.inv.app F ≫ v ≫ b.hom.app G) he
  simpa [e, Functor.map_comp, Category.assoc] using ht

/-- The fixed bridge/compositor transports restriction of an arbitrary local
morphism. The proof uses locality of the literal unit and ambient naturality. -/
theorem literalRestrictionCompIso_localHom (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U) (F G : X.Modules)
    (f : F.over U ⟶ G.over U) :
    (moduleRestrictionBetweenOpens X h).map
        (sliceToOpenLocalHom X U F G f) ≫
      (BaseChange.literalRestrictionCompIso X h).hom.app G =
    (BaseChange.literalRestrictionCompIso X h).hom.app F ≫
      sliceToOpenLocalHom X W F G
        (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G (homOfLE h).op f) := by
  haveI := literalRestriction_map_unit_mono X h G
  exact localHom_transport (BaseChange.literalRestriction X U)
    (moduleRestrictionBetweenOpens X h) (BaseChange.literalRestriction X W)
    (RingedSpace.Hom.pushforward (X.ofRestrict U.isOpenEmbedding))
    (BaseChange.literalAdjunction X U).unit (BaseChange.literalRestrictionCompIso X h)
    (sliceToOpenLocalHom X U F G f)
    (sliceToOpenLocalHom X W F G
      (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G (homOfLE h).op f))
    (literalRestriction_map_unit_localHom_naturality X le_rfl F G f)
    (literalRestriction_map_unit_localHom_naturality X h F G f)

/-- Conjugation by the fixed restriction bridges commutes with the existing
pullback compositor for an arbitrary local morphism. -/
theorem sliceToOpenRestriction_restriction (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U) (F G : X.Modules)
    (f : F.over U ⟶ G.over U) :
    (compIso X h).inv.app F ≫
      (moduleRestrictionBetweenOpens X h).map
        ((BaseChange.restrictionBridge X U).inv.app F ≫
          sliceToOpenLocalHom X U F G f ≫
            (BaseChange.restrictionBridge X U).hom.app G) ≫
      (compIso X h).hom.app G =
    (BaseChange.restrictionBridge X W).inv.app F ≫
      sliceToOpenLocalHom X W F G
        (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G (homOfLE h).op f) ≫
      (BaseChange.restrictionBridge X W).hom.app G := by
  have ht := localHom_conjugate
    (L := BaseChange.literalRestriction X U) (P := moduleRestrictionToOpen X U)
    (H := BaseChange.literalRestriction X W) (Q := moduleRestrictionToOpen X W)
    (F := F) (G := G) (moduleRestrictionBetweenOpens X h)
    (BaseChange.restrictionBridge X U) (BaseChange.restrictionBridge X W) (compIso X h)
    (sliceToOpenLocalHom X U F G f)
    (sliceToOpenLocalHom X W F G
      (SheafOfModules.RingedSite.InternalHom.restrictFun X.sheaf F G (homOfLE h).op f))
    (literalRestrictionCompIso_localHom X h F G f)
  exact ht


/-- The actual section comparison is an isomorphism of complexes, without any
replacement or injectivity hypotheses. -/
theorem sheafHomSectionsComparison_isIso (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (F I : CochainComplex X.Modules ℤ) :
    IsIso (sheafHomSectionsComparison X U F I) := by
  letI := _root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsComparison_isIso.{u, u}
    (J := Opens.grothendieckTopology X) (O := X.sheaf) U F I
  letI := homComplexMapOfAdditive_isIso
    (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor
    (_root_.RingedSite.Hom.ModuleDerived.InternalHom.overComplex U F)
    (_root_.RingedSite.Hom.ModuleDerived.InternalHom.overComplex U I)
  letI : IsIso (homComplexConjugate (sliceRestrictionComplexIso X U F).inv
      (sliceRestrictionComplexIso X U I).hom) :=
    homComplexConjugate_isIso (sliceRestrictionComplexIso X U F).symm
      (sliceRestrictionComplexIso X U I)
  unfold sheafHomSectionsComparison
  infer_instance

/-- Differential square for the section comparison, in every pair of degrees. -/
theorem sheafHomSectionsComparison_comm (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (F I : CochainComplex X.Modules ℤ) (n m : ℤ) :
    (sheafHomSectionsComparison X U F I).f n ≫
        (CochainComplex.HomComplex (restrictedComplexOnOpen X U F)
          (restrictedComplexOnOpen X U I)).d n m =
      (sheafHomSectionsComplex X U F I).d n m ≫
        (sheafHomSectionsComparison X U F I).f m :=
  (sheafHomSectionsComparison X U F I).comm n m

/-- The augmentation-induced comparison to the Hom complex of the specified replacement.
The source complex remains the sections of the actual sheaf Hom for `F` and `I`. -/
def sheafHomReplacementComparison (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    {P F : CochainComplex X.Modules ℤ} (a : P ⟶ F) (I : CochainComplex X.Modules ℤ) :
    sheafHomSectionsComplex X U F I ⟶
      CochainComplex.HomComplex (restrictedComplexOnOpen X U P)
        (restrictedComplexOnOpen X U I) :=
  _root_.RingedSite.Hom.ModuleDerived.InternalHom.replacementComparison U a I ≫
    homComplexMapOfAdditive (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor
      (_root_.RingedSite.Hom.ModuleDerived.InternalHom.overComplex U P)
      (_root_.RingedSite.Hom.ModuleDerived.InternalHom.overComplex U I) ≫
    homComplexConjugate (sliceRestrictionComplexIso X U P).inv
      (sliceRestrictionComplexIso X U I).hom

/-- The replacement map is literally the section functor applied to Hom of the augmentation,
followed by the actual section comparison. -/
theorem sheafHomReplacementComparison_eq (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    {P F : CochainComplex X.Modules ℤ} (a : P ⟶ F) (I : CochainComplex X.Modules ℤ) :
    sheafHomReplacementComparison X U a I =
      _root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsPre U a I ≫
        sheafHomSectionsComparison X U P I := by
  simp only [sheafHomReplacementComparison, sheafHomSectionsComparison,
    _root_.RingedSite.Hom.ModuleDerived.InternalHom.replacementComparison, Category.assoc]

/-- The actual homogeneous component before simplifying the augmentation action. -/
theorem sheafHomReplacementComparison_f_v_raw (X : RingedSpace.{u, u})
    (U : Opens X.carrier) {P F : CochainComplex X.Modules ℤ}
    (a : P ⟶ F) (I : CochainComplex X.Modules ℤ) (n : ℤ)
    (z : (sheafHomSectionsComplex X U F I).X n) (p q : ℤ) (hpq : p + n = q) :
    ((sheafHomReplacementComparison X U a I).f n z).v p q hpq =
      (BaseChange.restrictionBridge X U).inv.app (P.X p) ≫
        (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.map
          (((_root_.RingedSite.Hom.ModuleDerived.InternalHom.replacementComparison.{u, u}
            (J := Opens.grothendieckTopology X) (O := X.sheaf) U a I).f n z).v p q hpq) ≫
        (BaseChange.restrictionBridge X U).hom.app (I.X q) := by
  change ((homComplexConjugate _ _).f n
    (((_root_.RingedSite.Hom.ModuleDerived.InternalHom.replacementComparison.{u, u}
      (J := Opens.grothendieckTopology X) (O := X.sheaf) U a I).f n z).map
        (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor)).v p q hpq = _
  rw [homComplexConjugate_f_v]
  rfl

/-- Augmentation formula in all homogeneous degrees. The local source map is
precomposed inside the actual slice/open functor, with the specified restriction
comparisons on its two sides. -/
theorem sheafHomReplacementComparison_f_v (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    {P F : CochainComplex X.Modules ℤ} (a : P ⟶ F) (I : CochainComplex X.Modules ℤ)
    (n : ℤ) (z : (sheafHomSectionsComplex X U F I).X n)
    (p q : ℤ) (hpq : p + n = q) :
    ((sheafHomReplacementComparison X U a I).f n z).v p q hpq =
      (BaseChange.restrictionBridge X U).inv.app (P.X p) ≫
        (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.map
          ((a.f p).over U ≫
            (_root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsCochain.{u, u}
              (J := Opens.grothendieckTopology X) (O := X.sheaf) U F I n z).v p q hpq) ≫
        (BaseChange.restrictionBridge X U).hom.app (I.X q) := by
  have hπ := _root_.RingedSite.Hom.ModuleDerived.InternalHom.replacementComparison_f_v.{u, u}
    (C := Opens X.carrier) (J := Opens.grothendieckTopology X) (O := X.sheaf)
    U a I n z p q hpq
  exact (sheafHomReplacementComparison_f_v_raw X U a I n z p q hpq).trans
    (congrArg (fun (f : (P.X p).over U ⟶ (I.X q).over U) ↦
      (BaseChange.restrictionBridge X U).inv.app (P.X p) ≫
      (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor.map f ≫
        (BaseChange.restrictionBridge X U).hom.app (I.X q)) hπ)

/-- A quasi-isomorphism of specified source models induces a quasi-isomorphism on
sections when the target is K-injective. No exactness of the section functor is assumed. -/
theorem sheafHomReplacementComparison_quasiIso (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    {P F : CochainComplex X.Modules ℤ} (a : P ⟶ F) [QuasiIso a]
    (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    QuasiIso (sheafHomReplacementComparison X U a I) := by
  letI := _root_.RingedSite.Hom.ModuleDerived.InternalHom.Cohomology.overComplex_isKInjective
    X.sheaf U I
  letI := _root_.RingedSite.Hom.ModuleDerived.InternalHom.replacementComparison_quasiIso U a I
  letI := homComplexMapOfAdditive_isIso
    (U.sheafOfModulesEquivOver.{u, u, u} X.ringCatSheaf).functor
    (_root_.RingedSite.Hom.ModuleDerived.InternalHom.overComplex U P)
    (_root_.RingedSite.Hom.ModuleDerived.InternalHom.overComplex U I)
  letI : IsIso (homComplexConjugate (sliceRestrictionComplexIso X U P).inv
      (sliceRestrictionComplexIso X U I).hom) :=
    homComplexConjugate_isIso (sliceRestrictionComplexIso X U P).symm
      (sliceRestrictionComplexIso X U I)
  unfold sheafHomReplacementComparison
  infer_instance

/-- The K-flat/K-injective hypotheses ensure both that the actual replacement sheaf Hom
computes derived sections and that the augmentation-induced section comparison is a quasi-isomorphism. -/
theorem kFlatSheafHomReplacementComparison (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    {P F : CochainComplex X.Modules ℤ} (a : P ⟶ F) [QuasiIso a]
    (hP : P.IsKFlat) (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    (_root_.RingedSite.Hom.ModuleDerived.InternalHom.modelComplex P I).IsKInjective ∧
      QuasiIso (sheafHomReplacementComparison X U a I) :=
  ⟨_root_.RingedSite.Hom.ModuleDerived.InternalHom.Cohomology.kFlatModel_isKInjective
      X.sheaf P I hP,
    sheafHomReplacementComparison_quasiIso X U a I⟩

end SheafSections

/-- Zero cochains attached to complex morphisms respect the two endpoint maps. -/
theorem homComplexConjugate_ofHom
    {A : Type*} [Category A] [Preadditive A]
    {K K' I I' : CochainComplex A ℤ} (a : K' ⟶ K) (b : I ⟶ I') (f : K ⟶ I) :
    (homComplexConjugate a b).f 0 (CochainComplex.HomComplex.Cochain.ofHom f) =
      CochainComplex.HomComplex.Cochain.ofHom (a ≫ f ≫ b) := by
  change ((CochainComplex.HomComplex.Cochain.ofHom a).comp
    (CochainComplex.HomComplex.Cochain.ofHom f) (zero_add 0)).comp
      (CochainComplex.HomComplex.Cochain.ofHom b) (add_zero 0) = _
  rw [← CochainComplex.HomComplex.Cochain.ofHom_comp,
    ← CochainComplex.HomComplex.Cochain.ofHom_comp]
  exact congrArg CochainComplex.HomComplex.Cochain.ofHom (Category.assoc a f b)

/-- Restrict actual Hom cochains along `W ≤ U`, then identify the iterated
restrictions with the direct restrictions. This construction uses the specified
complexes and does not select a pointwise derived-Hom comparison. -/
noncomputable def homComplexRestriction
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex (RingedSpace.Modules X) ℤ) :
    CochainComplex.HomComplex (restrictedComplexOnOpen X U K)
        (restrictedComplexOnOpen X U I) ⟶
      CochainComplex.HomComplex (restrictedComplexOnOpen X W K)
        (restrictedComplexOnOpen X W I) := by
  letI := betweenAdditive X h
  exact homComplexMapOfAdditive (moduleRestrictionBetweenOpens X h)
      (restrictedComplexOnOpen X U K) (restrictedComplexOnOpen X U I) ≫
    homComplexConjugate ((complexCompIso X h).inv.app K) ((complexCompIso X h).hom.app I)

/-- Component formula for restriction of a degree-`n` Hom cochain. -/
@[simp]
theorem homComplexRestriction_f_v
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex (RingedSpace.Modules X) ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cochain
      (restrictedComplexOnOpen X U K) (restrictedComplexOnOpen X U I) n)
    (p q : ℤ) (hpq : p + n = q) :
    ((homComplexRestriction X h K I).f n z).v p q hpq =
      (compIso X h).inv.app (K.X p) ≫
        (moduleRestrictionBetweenOpens X h).map (z.v p q hpq) ≫
          (compIso X h).hom.app (I.X q) := by
  change ((homComplexConjugate ((complexCompIso X h).inv.app K)
    ((complexCompIso X h).hom.app I)).f n (z.map (moduleRestrictionBetweenOpens X h))).v p q hpq = _
  erw [homComplexConjugate_f_v]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual sheaf-Hom section comparison commutes with restriction to a
smaller open as a chain map, hence in every integer degree. The source restriction
is the presheaf action of the actual model complex. -/
theorem sheafHomSectionsComparison_restriction (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U) (F I : CochainComplex X.Modules ℤ) :
    sheafHomSectionsComparison X U F I ≫ homComplexRestriction X h F I =
      sheafHomSectionsRestriction X h F I ≫ sheafHomSectionsComparison X W F I := by
  ext n z
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  change ((homComplexRestriction X h F I).f n
      ((sheafHomSectionsComparison X U F I).f n z)).v p q hpq =
    ((sheafHomSectionsComparison X W F I).f n
      ((sheafHomSectionsRestriction X h F I).f n z)).v p q hpq
  rw [homComplexRestriction_f_v, sheafHomSectionsComparison_f_v,
    sheafHomSectionsComparison_restricted_f_v]
  exact sliceToOpenRestriction_restriction X h (F.X p) (I.X q)
    ((_root_.RingedSite.Hom.ModuleDerived.InternalHom.sectionsCochain U F I n z).v p q hpq)


/-- The complex morphism corresponding to restriction of a degree-zero
cocycle. Both endpoint transports are complex-level composition comparisons. -/
noncomputable def complexHomRestriction
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    {K I : CochainComplex (RingedSpace.Modules X) ℤ}
    (f : restrictedComplexOnOpen X U K ⟶ restrictedComplexOnOpen X U I) :
    restrictedComplexOnOpen X W K ⟶ restrictedComplexOnOpen X W I := by
  letI := betweenAdditive X h
  exact (complexCompIso X h).inv.app K ≫
    ((moduleRestrictionBetweenOpens X h).mapHomologicalComplex (up ℤ)).map f ≫
      (complexCompIso X h).hom.app I

/-- Restriction on cochains agrees with restriction of actual complex morphisms. -/
theorem homComplexRestriction_ofHom
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    {K I : CochainComplex (RingedSpace.Modules X) ℤ}
    (f : restrictedComplexOnOpen X U K ⟶ restrictedComplexOnOpen X U I) :
    (homComplexRestriction X h K I).f 0
        (CochainComplex.HomComplex.Cochain.ofHom f) =
      CochainComplex.HomComplex.Cochain.ofHom (complexHomRestriction X h f) := by
  change (homComplexConjugate ((complexCompIso X h).inv.app K)
    ((complexCompIso X h).hom.app I)).f 0
      ((CochainComplex.HomComplex.Cochain.ofHom f).map
        (moduleRestrictionBetweenOpens X h)) = _
  erw [CochainComplex.HomComplex.Cochain.map_ofHom,
    homComplexConjugate_ofHom]
  rfl

/-- A chain map of Hom complexes induces an additive map on their cocycles. -/
noncomputable def homCocycleMap
    {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    {K I : CochainComplex A ℤ} {L J : CochainComplex B ℤ}
    (c : CochainComplex.HomComplex K I ⟶ CochainComplex.HomComplex L J) (n : ℤ) :
    CochainComplex.HomComplex.Cocycle K I n →+
      CochainComplex.HomComplex.Cocycle L J n where
  toFun z := ⟨c.f n z.1, by
    change CochainComplex.HomComplex.δ n (n + 1)
      (c.f n z.1) = 0
    have hz : CochainComplex.HomComplex.δ n (n + 1) z.1 = 0 := z.2
    have hc := ConcreteCategory.congr_hom
      (c.comm n (n + 1)) z.1
    change CochainComplex.HomComplex.δ n (n + 1)
      (c.f n z.1) =
        c.f (n + 1)
          (CochainComplex.HomComplex.δ n (n + 1) z.1) at hc
    rw [hz] at hc
    exact hc.trans (c.f (n + 1)).hom.map_zero⟩
  map_zero' := by apply Subtype.ext; exact (c.f n).hom.map_zero
  map_add' z z' := by apply Subtype.ext; exact (c.f n).hom.map_add z.1 z'.1


/-- Restriction on Hom cocycles, induced by the actual chain map. -/
noncomputable def homCocycleRestriction
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex (RingedSpace.Modules X) ℤ) (n : ℤ) :
    CochainComplex.HomComplex.Cocycle (restrictedComplexOnOpen X U K)
        (restrictedComplexOnOpen X U I) n →+
      CochainComplex.HomComplex.Cocycle (restrictedComplexOnOpen X W K)
        (restrictedComplexOnOpen X W I) n :=
  homCocycleMap (homComplexRestriction X h K I) n

/-- The actual all-degree cohomology restriction induced by restriction of Hom
complexes. No K-injectivity is needed to construct this map. -/
noncomputable def homologyRestriction
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex (RingedSpace.Modules X) ℤ) (n : ℤ) :
    (CochainComplex.HomComplex (restrictedComplexOnOpen X U K)
        (restrictedComplexOnOpen X U I)).homology n →+
      (CochainComplex.HomComplex (restrictedComplexOnOpen X W K)
        (restrictedComplexOnOpen X W I)).homology n :=
  (HomologicalComplex.homologyMap (homComplexRestriction X h K I) n).hom

private theorem homologyClass_map
    {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    (K I : CochainComplex A ℤ) (L J : CochainComplex B ℤ)
    (c : CochainComplex.HomComplex K I ⟶ CochainComplex.HomComplex L J) (n : ℤ)
    (z : CochainComplex.HomComplex.Cocycle K I n) :
    HomologicalComplex.homologyMap c n
        ((CochainComplex.HomComplex.homologyAddEquiv K I n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk z)) =
      (CochainComplex.HomComplex.homologyAddEquiv L J n).symm
        (CochainComplex.HomComplex.CohomologyClass.mk (homCocycleMap c n z)) := by
  let hU := CochainComplex.HomComplex.leftHomologyData K I n
  let hW := CochainComplex.HomComplex.leftHomologyData L J n
  let φ := (HomologicalComplex.shortComplexFunctor _ _ n).map
    c
  let d : hU.K ⟶ hW.K := AddCommGrpCat.ofHom (homCocycleMap c n)
  have hc : hU.cyclesIso.inv ≫ ShortComplex.cyclesMap φ = d ≫ hW.cyclesIso.inv := by
    apply (cancel_mono ((CochainComplex.HomComplex L J).sc n).iCycles).mp
    rw [Category.assoc, ShortComplex.cyclesMap_i,
      hU.cyclesIso_inv_comp_iCycles_assoc, Category.assoc,
      hW.cyclesIso_inv_comp_iCycles]
    ext z
    rfl
  have hh : hU.π ≫ hU.homologyIso.inv ≫ ShortComplex.homologyMap φ =
      d ≫ hW.π ≫ hW.homologyIso.inv := by
    rw [← Category.assoc, hU.π_comp_homologyIso_inv]
    rw [Category.assoc, ShortComplex.homologyπ_naturality, ← Category.assoc, hc]
    rw [Category.assoc, ← hW.π_comp_homologyIso_inv]
  exact ConcreteCategory.congr_hom hh z

/-- Passing from a Hom cocycle to a map into a shifted complex commutes
with the degreewise action of an additive functor. The final arrow is the
specified shift comparison of the functor on complexes. -/
theorem homCocycleMap_equivHomShift
    {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    (F : A ⥤ B) [F.Additive] (K I : CochainComplex A ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cocycle K I n) :
    CochainComplex.HomComplex.Cocycle.equivHomShift.symm
        (homCocycleMap (homComplexMapOfAdditive F K I) n z) =
      (F.mapHomologicalComplex (up ℤ)).map
          (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z) ≫
        ((F.mapHomologicalComplex (up ℤ)).commShiftIso n).hom.app I := by
  ext p
  simp [CochainComplex.HomComplex.Cocycle.equivHomShift_symm_apply,
    CochainComplex.HomComplex.Cocycle.homOf,
    CochainComplex.HomComplex.Cochain.rightShift_v,
    homCocycleMap, homComplexMapOfAdditive]
  change F.map (z.1.v p (p + n) rfl) ≫ 𝟙 _ =
    F.map (z.1.v p (p + n) rfl ≫ 𝟙 _) ≫ 𝟙 _
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The all-degree K-injective comparison on a cocycle class is localization
of its actual map into the shifted target, followed by the localization shift
comparison. -/
theorem injectiveHomologyAddEquiv_class
    {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    (K I : CochainComplex A ℤ) [I.IsKInjective] (n : ℤ)
    (z : CochainComplex.HomComplex.Cocycle K I n) :
    CochainComplex.Resolution.injectiveHomologyAddEquiv K I n
        ((CochainComplex.HomComplex.homologyAddEquiv K I n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk z)) =
      DerivedCategory.Q.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app I := by
  simp [CochainComplex.Resolution.injectiveHomologyAddEquiv,
    CochainComplex.HomComplex.homologyHomAddEquiv,
    CochainComplex.HomComplex.CohomologyClass.toHom_mk,
    Iso.homCongrAddEquiv, Iso.homCongr, Equiv.trans_apply, Category.assoc]

/-- The cocycle map induced by conjugation is precomposition followed by
postcomposition in every degree. -/
theorem homCocycleMap_conjugate
    {A : Type*} [Category A] [Preadditive A]
    {K K' I I' : CochainComplex A ℤ} (a : K' ⟶ K) (b : I ⟶ I') (n : ℤ)
    (z : CochainComplex.HomComplex.Cocycle K I n) :
    homCocycleMap (homComplexConjugate a b) n z = (z.precomp a).postcomp b := by
  apply Subtype.ext
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The all-degree K-injective comparison respects actual endpoint maps.
This statement uses localization and the ordinary shift functor, without
choosing comparisons between pointwise isomorphic objects. -/
theorem injectiveHomologyAddEquiv_conjugate
    {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    {K K' I I' : CochainComplex A ℤ} [I.IsKInjective] [I'.IsKInjective]
    (a : K' ⟶ K) (b : I ⟶ I') (n : ℤ)
    (x : (CochainComplex.HomComplex K I).homology n) :
    CochainComplex.Resolution.injectiveHomologyAddEquiv K' I' n
        (HomologicalComplex.homologyMap (homComplexConjugate a b) n x) =
      DerivedCategory.Q.map a ≫
        CochainComplex.Resolution.injectiveHomologyAddEquiv K I n x ≫
        (DerivedCategory.Q.map b)⟦n⟧' := by
  obtain ⟨c, rfl⟩ := (CochainComplex.HomComplex.homologyAddEquiv K I n).symm.surjective x
  obtain ⟨z, rfl⟩ := CochainComplex.HomComplex.CohomologyClass.mk_surjective c
  rw [homologyClass_map, injectiveHomologyAddEquiv_class,
    injectiveHomologyAddEquiv_class, homCocycleMap_conjugate,
    CochainComplex.HomComplex.Cocycle.equivHomShift_symm_postcomp,
    CochainComplex.HomComplex.Cocycle.equivHomShift_symm_precomp]
  simp only [Functor.map_comp, Category.assoc]
  erw [DerivedCategory.Q.commShiftIso_hom_naturality b n]

set_option backward.isDefEq.respectTransparency false in
/-- The localization factors for an exact functor commute with all shifts.
This is the square needed to compare restriction of Hom cochains with the
shifted action of derived restriction. -/
theorem exactFactors_shift
    {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ₑ B) (I : CochainComplex A ℤ) (n : ℤ) :
    F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).hom.app I) ≫
        (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj I) ≫
        (F.obj.mapDerivedCategoryFactors.hom.app I)⟦n⟧' =
      F.obj.mapDerivedCategoryFactors.hom.app (I⟦n⟧) ≫
        DerivedCategory.Q.map
          (((F.obj.mapHomologicalComplex (up ℤ)).commShiftIso n).hom.app I) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app
          ((F.obj.mapHomologicalComplex (up ℤ)).obj I) := by
  simpa only [Functor.commShiftIso_comp_hom_app, Category.assoc] using
    (NatTrans.shift_app_comm F.obj.mapDerivedCategoryFactors.hom n I)

set_option backward.isDefEq.respectTransparency false in
/-- All-degree naturality of the K-injective comparison under an exact
functor, with the two localization factors and the specified derived shift
comparison displayed. Both target complexes are assumed K-injective. -/
theorem injectiveHomologyAddEquiv_mapOfExact
    {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ₑ B) (K I : CochainComplex A ℤ) [I.IsKInjective]
    [CochainComplex.IsKInjective ((F.obj.mapHomologicalComplex (up ℤ)).obj I)]
    (n : ℤ) (x : (CochainComplex.HomComplex K I).homology n) :
    CochainComplex.Resolution.injectiveHomologyAddEquiv
        ((F.obj.mapHomologicalComplex (up ℤ)).obj K)
        ((F.obj.mapHomologicalComplex (up ℤ)).obj I) n
        (HomologicalComplex.homologyMap (homComplexMapOfAdditive F.obj K I) n x) =
      F.obj.mapDerivedCategoryFactors.inv.app K ≫
        F.mapDerivedCategory.map
          (CochainComplex.Resolution.injectiveHomologyAddEquiv K I n x) ≫
        (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj I) ≫
        (F.obj.mapDerivedCategoryFactors.hom.app I)⟦n⟧' := by
  obtain ⟨a, rfl⟩ := (CochainComplex.HomComplex.homologyAddEquiv K I n).symm.surjective x
  obtain ⟨z, rfl⟩ := CochainComplex.HomComplex.CohomologyClass.mk_surjective a
  rw [homologyClass_map, injectiveHomologyAddEquiv_class,
    injectiveHomologyAddEquiv_class, homCocycleMap_equivHomShift]
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [exactFactors_shift]
  erw [F.obj.mapDerivedCategoryFactors_hom_naturality_assoc
    (CochainComplex.HomComplex.Cocycle.equivHomShift.symm z)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

/-- All-degree computation of the induced cohomology restriction on cocycle
classes. This is a statement about the specified chain map, not about an
abstract pointwise isomorphism. -/
theorem homologyRestriction_class
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex (RingedSpace.Modules X) ℤ) (n : ℤ)
    (z : CochainComplex.HomComplex.Cocycle (restrictedComplexOnOpen X U K)
      (restrictedComplexOnOpen X U I) n) :
    homologyRestriction X h K I n
        ((CochainComplex.HomComplex.homologyAddEquiv _ _ n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk z)) =
      (CochainComplex.HomComplex.homologyAddEquiv _ _ n).symm
        (CochainComplex.HomComplex.CohomologyClass.mk
          (homCocycleRestriction X h K I n z)) :=
  homologyClass_map _ _ _ _ (homComplexRestriction X h K I) n z

/-- Restriction of a local derived morphism. The endpoint transports are
`derivedCompIso.inv`, followed by restriction of the morphism, followed by
`derivedCompIso.hom`. -/
noncomputable def derivedHomRestriction
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    {L M : DerivedCategory (RingedSpace.Modules X)}
    (f : (moduleRestrictionToOpenDerived X U).obj L ⟶
      (moduleRestrictionToOpenDerived X U).obj M) :
    (moduleRestrictionToOpenDerived X W).obj L ⟶
      (moduleRestrictionToOpenDerived X W).obj M :=
  (derivedCompIso X h).inv.app L ≫ (derivedBetween X h).map f ≫
    (derivedCompIso X h).hom.app M

/-- The localization of a restricted representative identifies with the canonical derived
restriction of the represented object. -/
@[stacks 08DP "localization commutes with restriction to an open"]
noncomputable def qObjRestrictionIsoOfIso
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (K : CochainComplex (RingedSpace.Modules X) ℤ)
    {E : DerivedCategory (RingedSpace.Modules X)}
    (e : DerivedCategory.Q.obj K ≅ E) :
    DerivedCategory.Q.obj (restrictedComplexOnOpen X U K) ≅
      (moduleRestrictionToOpenDerived X U).obj E :=
  (moduleRestrictionToOpenDerivedFactors X U K).symm ≪≫
    (moduleRestrictionToOpenDerived X U).mapIso e

/-- The representative-level specialization of `qObjRestrictionIsoOfIso` for `Q.obj K`. -/
@[stacks 08DP "restricted complex representative"]
noncomputable def qObjRestrictionIso
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (K : CochainComplex (RingedSpace.Modules X) ℤ) :
    DerivedCategory.Q.obj (restrictedComplexOnOpen X U K) ≅
      (moduleRestrictionToOpenDerived X U).obj (DerivedCategory.Q.obj K) :=
  qObjRestrictionIsoOfIso U K (Iso.refl _)

/-- With identity representative isomorphism, the endpoint comparison is
exactly the inverse localization factor. -/
@[simp]
theorem qObjRestrictionIsoOfIso_refl
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (K : CochainComplex X.Modules ℤ) :
    qObjRestrictionIsoOfIso U K (Iso.refl (DerivedCategory.Q.obj K)) =
      (moduleRestrictionToOpenDerivedFactors X U K).symm := by
  apply Iso.ext
  change (moduleRestrictionToOpenDerivedFactors X U K).inv ≫
      (moduleRestrictionToOpenDerived X U).map (𝟙 (DerivedCategory.Q.obj K)) =
        (moduleRestrictionToOpenDerivedFactors X U K).inv
  erw [(moduleRestrictionToOpenDerived X U).map_id] <;> exact Category.comp_id _

private theorem conjugate_pasting
    {A B : Type*} [Category A] [Category B] (G : A ⥤ B)
    {x₁ x₂ y₁ y₂ : A} {z₁ z₂ w₁ w₂ v₁ v₂ : B}
    (a₁ : x₁ ≅ y₁) (a₂ : x₂ ≅ y₂)
    (b₁ : G.obj y₁ ≅ z₁) (b₂ : G.obj y₂ ≅ z₂)
    (e₁ : z₁ ≅ w₁) (e₂ : z₂ ≅ w₂)
    (c₁ : G.obj x₁ ≅ v₁) (c₂ : G.obj x₂ ≅ v₂)
    (d₁ : v₁ ≅ w₁) (d₂ : v₂ ≅ w₂)
    (h₁ : c₁.hom ≫ d₁.hom = G.map a₁.hom ≫ b₁.hom ≫ e₁.hom)
    (h₂ : c₂.hom ≫ d₂.hom = G.map a₂.hom ≫ b₂.hom ≫ e₂.hom)
    (f : y₁ ⟶ y₂) (g : z₁ ⟶ z₂) (hn : G.map f ≫ b₂.hom = b₁.hom ≫ g) :
    d₁.hom ≫ e₁.inv ≫ g ≫ e₂.hom ≫ d₂.inv =
      c₁.inv ≫ G.map (a₁.hom ≫ f ≫ a₂.inv) ≫ c₂.hom := by
  have ht : b₂.hom ≫ e₂.hom ≫ d₂.inv = G.map a₂.inv ≫ c₂.hom := by
    apply (cancel_epi (G.map a₂.hom)).mp
    calc
      _ = (c₂.hom ≫ d₂.hom) ≫ d₂.inv := by rw [h₂]; simp [Category.assoc]
      _ = c₂.hom := by simp
      _ = _ := by simp [← G.map_comp, ← Category.assoc]
  apply (cancel_epi c₁.hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc c₁.hom d₁.hom, h₁]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc b₁.hom g, ← hn]
  simp only [Category.assoc]
  rw [ht]
  simp only [G.map_comp, Category.assoc]

private theorem map_iso_conjugate
    {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {K K' I I' : A} (a : K ≅ K') (b : I ≅ I') (f : K ⟶ I) :
    F.map (a.inv ≫ f ≫ b.hom) =
      (F.mapIso a).inv ≫ F.map f ≫ (F.mapIso b).hom := by
  simp only [Functor.map_comp, Functor.mapIso_inv, Functor.mapIso_hom]

private theorem middle_assoc
    {A : Type*} [Category A] {x₀ x₁ x₂ x₃ x₄ x₅ : A}
    (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₃) (d : x₃ ⟶ x₄) (e : x₄ ⟶ x₅) :
    a ≫ (b ≫ c ≫ d) ≫ e = a ≫ b ≫ c ≫ d ≫ e := by
  simp only [Category.assoc]

/-- On representatives, localization of the actual complex restriction is
conjugation by the canonical derived composition comparison. -/
theorem complexHomRestriction_localization
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex (RingedSpace.Modules X) ℤ)
    (f : restrictedComplexOnOpen X U K ⟶ restrictedComplexOnOpen X U I) :
    (moduleRestrictionToOpenDerivedFactors X W K).hom ≫
        DerivedCategory.Q.map (complexHomRestriction X h f) ≫
        (moduleRestrictionToOpenDerivedFactors X W I).inv =
      derivedHomRestriction X h
        ((moduleRestrictionToOpenDerivedFactors X U K).hom ≫
          DerivedCategory.Q.map f ≫ (moduleRestrictionToOpenDerivedFactors X U I).inv) := by
  dsimp only [complexHomRestriction, derivedHomRestriction]
  erw [map_iso_conjugate DerivedCategory.Q ((complexCompIso X h).app K)
    ((complexCompIso X h).app I)]
  refine (middle_assoc (moduleRestrictionToOpenDerivedFactors X W K).hom
    (DerivedCategory.Q.mapIso ((complexCompIso X h).app K)).inv
    (DerivedCategory.Q.map (((moduleRestrictionBetweenOpens X h).mapHomologicalComplex (up ℤ)).map f))
    (DerivedCategory.Q.mapIso ((complexCompIso X h).app I)).hom
    (moduleRestrictionToOpenDerivedFactors X W I).inv).trans ?_
  exact
    conjugate_pasting (derivedBetween X h)
      (moduleRestrictionToOpenDerivedFactors X U K) (moduleRestrictionToOpenDerivedFactors X U I)
      ((betweenExact X h).obj.mapDerivedCategoryFactors.app (restrictedComplexOnOpen X U K))
      ((betweenExact X h).obj.mapDerivedCategoryFactors.app (restrictedComplexOnOpen X U I))
      (DerivedCategory.Q.mapIso ((complexCompIso X h).app K))
      (DerivedCategory.Q.mapIso ((complexCompIso X h).app I))
      ((derivedCompIso X h).app (DerivedCategory.Q.obj K))
      ((derivedCompIso X h).app (DerivedCategory.Q.obj I))
      (moduleRestrictionToOpenDerivedFactors X W K) (moduleRestrictionToOpenDerivedFactors X W I)
      (derivedCompIso_hom_app_Q X h K) (derivedCompIso_hom_app_Q X h I)
      (DerivedCategory.Q.map f)
      (DerivedCategory.Q.map (((moduleRestrictionBetweenOpens X h).mapHomologicalComplex (up ℤ)).map f))
      ((betweenExact X h).obj.mapDerivedCategoryFactors.hom.naturality f)

/-- Degree-`n` cohomology of a restricted Hom complex computes morphisms between arbitrary
canonical derived restrictions, after choosing representatives for both arguments. -/
@[stacks 0A8R "restricted Hom-complex cohomology as local shifted derived Hom"]
noncomputable def homologyAddEquivOfIso
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (Lc Ic : CochainComplex (RingedSpace.Modules X) ℤ) [Ic.IsKInjective]
    {L M : DerivedCategory (RingedSpace.Modules X)}
    (eL : DerivedCategory.Q.obj Lc ≅ L)
    (eI : DerivedCategory.Q.obj Ic ≅ M) (n : ℤ) :
    (CochainComplex.HomComplex
        (restrictedComplexOnOpen X U Lc)
        (restrictedComplexOnOpen X U Ic)).homology n ≃+
      ShiftedHom ((moduleRestrictionToOpenDerived X U).obj L)
        ((moduleRestrictionToOpenDerived X U).obj M) n :=
  CochainComplex.Resolution.injectiveHomologyAddEquivOfIso
    (restrictedComplexOnOpen X U Lc)
    (restrictedComplexOnOpen X U Ic)
    (qObjRestrictionIsoOfIso U Lc eL)
    (qObjRestrictionIsoOfIso U Ic eI) n

/-- Restriction of a degree-`n` local derived morphism. The shift comparison
belongs to `derivedBetween`; the endpoint transports are the fixed derived
composition comparisons. -/
noncomputable def shiftedDerivedHomRestriction
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    {L M : DerivedCategory X.Modules} (n : ℤ)
    (f : ShiftedHom ((moduleRestrictionToOpenDerived X U).obj L)
      ((moduleRestrictionToOpenDerived X U).obj M) n) :
    ShiftedHom ((moduleRestrictionToOpenDerived X W).obj L)
      ((moduleRestrictionToOpenDerived X W).obj M) n :=
  (derivedCompIso X h).inv.app L ≫ (derivedBetween X h).map f ≫
    ((derivedBetween X h).commShiftIso n).hom.app
      ((moduleRestrictionToOpenDerived X U).obj M) ≫
    ((derivedCompIso X h).hom.app M)⟦n⟧'

set_option backward.isDefEq.respectTransparency false in
/-- Zero-shift normalization recovers the original unshifted restriction:
`derivedCompIso.inv`, then `derivedBetween.map`, then `derivedCompIso.hom`. -/
theorem shiftedDerivedHomRestriction_mk₀
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    {L M : DerivedCategory X.Modules}
    (f : (moduleRestrictionToOpenDerived X U).obj L ⟶
      (moduleRestrictionToOpenDerived X U).obj M) :
    shiftedDerivedHomRestriction X h 0 (ShiftedHom.mk₀ 0 rfl f) =
      ShiftedHom.mk₀ 0 rfl (derivedHomRestriction X h f) := by
  dsimp only [shiftedDerivedHomRestriction]
  rw [← Category.assoc ((derivedBetween X h).map (ShiftedHom.mk₀ 0 rfl f))]
  change (derivedCompIso X h).inv.app L ≫
    ((ShiftedHom.mk₀ 0 rfl f).map (derivedBetween X h)) ≫
      ((derivedCompIso X h).hom.app M)⟦(0 : ℤ)⟧' = _
  rw [ShiftedHom.map_mk₀]
  simp only [ShiftedHom.mk₀, shiftFunctorZero', eqToIso_refl, Iso.refl_trans,
    derivedHomRestriction, Category.assoc]
  erw [← (shiftFunctorZero (moduleDerivedOnOpen X W) ℤ).inv.naturality
    ((derivedCompIso X h).hom.app M)]
  rfl

/-- In all degrees, changing the derived endpoint representatives only
conjugates the fixed K-injective Hom-complex comparison. -/
theorem homologyAddEquivOfIso_apply
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (K I : CochainComplex X.Modules ℤ) [I.IsKInjective]
    {L M : DerivedCategory X.Modules}
    (eK : DerivedCategory.Q.obj K ≅ L) (eI : DerivedCategory.Q.obj I ≅ M)
    (n : ℤ)
    (x : (CochainComplex.HomComplex (restrictedComplexOnOpen X U K)
      (restrictedComplexOnOpen X U I)).homology n) :
    homologyAddEquivOfIso U K I eK eI n x =
      (qObjRestrictionIsoOfIso U K eK).inv ≫
        CochainComplex.Resolution.injectiveHomologyAddEquiv
          (restrictedComplexOnOpen X U K) (restrictedComplexOnOpen X U I) n x ≫
        ((qObjRestrictionIsoOfIso U I eI).hom)⟦n⟧' := by
  simp only [homologyAddEquivOfIso,
    CochainComplex.Resolution.injectiveHomologyAddEquivOfIso,
    AddEquiv.trans_apply, Iso.homCongrAddEquiv_apply,
    Iso.homCongrAddEquiv_eq_old]
  change (qObjRestrictionIsoOfIso U K eK).homCongr
      (asIso ((shiftFunctor (DerivedCategory (openSubspaceModuleCategory X U)) n).map
        (qObjRestrictionIsoOfIso U I eI).hom))
      (CochainComplex.Resolution.injectiveHomologyAddEquiv
        (restrictedComplexOnOpen X U K) (restrictedComplexOnOpen X U I) n x) = _
  simp [Iso.homCongr, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem shifted_conjugate_pasting
    {A B : Type*} [Category A] [Category B] [HasShift A ℤ] [HasShift B ℤ]
    (G : A ⥤ B) [G.CommShift ℤ]
    {x₁ x₂ y₁ y₂ : A} {z₁ z₂ w₁ w₂ v₁ v₂ : B}
    (a₁ : x₁ ≅ y₁) (a₂ : x₂ ≅ y₂)
    (b₁ : G.obj y₁ ≅ z₁) (b₂ : G.obj y₂ ≅ z₂)
    (e₁ : z₁ ≅ w₁) (e₂ : z₂ ≅ w₂)
    (c₁ : G.obj x₁ ≅ v₁) (c₂ : G.obj x₂ ≅ v₂)
    (d₁ : v₁ ≅ w₁) (d₂ : v₂ ≅ w₂)
    (h₁ : c₁.hom ≫ d₁.hom = G.map a₁.hom ≫ b₁.hom ≫ e₁.hom)
    (h₂ : c₂.hom ≫ d₂.hom = G.map a₂.hom ≫ b₂.hom ≫ e₂.hom)
    (n : ℤ) (f : y₁ ⟶ y₂⟦n⟧) :
    d₁.hom ≫ e₁.inv ≫ b₁.inv ≫ G.map f ≫
        (G.commShiftIso n).hom.app y₂ ≫
        (b₂.hom ≫ e₂.hom ≫ d₂.inv)⟦n⟧' =
      c₁.inv ≫ G.map (a₁.hom ≫ f ≫ a₂.inv⟦n⟧') ≫
        (G.commShiftIso n).hom.app x₂ ≫ c₂.hom⟦n⟧' := by
  have hs : (d₁.hom ≫ e₁.inv) ≫ b₁.inv = c₁.inv ≫ G.map a₁.hom := by
    apply (cancel_epi c₁.hom).mp
    simp only [Category.assoc]
    rw [← Category.assoc c₁.hom d₁.hom, h₁]
    simp [Category.assoc]
  have ht : b₂.hom ≫ e₂.hom ≫ d₂.inv = G.map a₂.inv ≫ c₂.hom := by
    apply (cancel_epi (G.map a₂.hom)).mp
    calc
      _ = (c₂.hom ≫ d₂.hom) ≫ d₂.inv := by rw [h₂]; simp [Category.assoc]
      _ = c₂.hom := by simp
      _ = _ := by simp [← G.map_comp, ← Category.assoc]
  rw [ht]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc d₁.hom e₁.inv, ← Category.assoc (d₁.hom ≫ e₁.inv) b₁.inv, hs]
  simp only [Category.assoc]
  rw [← G.commShiftIso_hom_naturality_assoc a₂.inv n]

/-- Degree-zero specialization of `homologyAddEquivOfIso`. -/
@[stacks 0A8R "restricted Hom-complex degree-zero derived Hom"]
noncomputable def homologyZeroAddEquivOfIso
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (Lc Ic : CochainComplex (RingedSpace.Modules X) ℤ) [Ic.IsKInjective]
    {L M : DerivedCategory (RingedSpace.Modules X)}
    (eL : DerivedCategory.Q.obj Lc ≅ L)
    (eI : DerivedCategory.Q.obj Ic ≅ M) :
    (CochainComplex.HomComplex
        (restrictedComplexOnOpen X U Lc)
        (restrictedComplexOnOpen X U Ic)).homology (0 : ℤ) ≃+
      ((moduleRestrictionToOpenDerived X U).obj L ⟶
        (moduleRestrictionToOpenDerived X U).obj M) :=
  CochainComplex.Resolution.injectiveHomologyZeroAddEquivOfIso
    (restrictedComplexOnOpen X U Lc)
    (restrictedComplexOnOpen X U Ic)
    (qObjRestrictionIsoOfIso U Lc eL)
    (qObjRestrictionIsoOfIso U Ic eI)

/-- On the class of an actual complex morphism, the zero-degree comparison
is localization conjugated by the two fixed representative isomorphisms. -/
theorem homologyZeroAddEquivOfIso_ofHom
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (Lc Ic : CochainComplex (RingedSpace.Modules X) ℤ) [Ic.IsKInjective]
    {L M : DerivedCategory (RingedSpace.Modules X)}
    (eL : DerivedCategory.Q.obj Lc ≅ L)
    (eI : DerivedCategory.Q.obj Ic ≅ M)
    (f : restrictedComplexOnOpen X U Lc ⟶ restrictedComplexOnOpen X U Ic) :
    homologyZeroAddEquivOfIso U Lc Ic eL eI
        ((CochainComplex.HomComplex.homologyAddEquiv _ _ 0).symm
          (CochainComplex.HomComplex.CohomologyClass.mk
            (CochainComplex.HomComplex.Cocycle.ofHom f))) =
      (qObjRestrictionIsoOfIso U Lc eL).inv ≫ DerivedCategory.Q.map f ≫
        (qObjRestrictionIsoOfIso U Ic eI).hom := by
  simp [homologyZeroAddEquivOfIso,
    CochainComplex.Resolution.injectiveHomologyZeroAddEquivOfIso,
    CochainComplex.Resolution.injectiveHomologyZeroAddEquiv_ofHom,
    Iso.homCongrAddEquiv, Iso.homCongr]

/-- The source-facing degree-zero comparison as an isomorphism in `AddCommGrpCat`. -/
@[stacks 0A8R "restricted Hom-complex degree-zero derived Hom group"]
noncomputable def homologyZeroIsoOfIso
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (Lc Ic : CochainComplex (RingedSpace.Modules X) ℤ) [Ic.IsKInjective]
    {L M : DerivedCategory (RingedSpace.Modules X)}
    (eL : DerivedCategory.Q.obj Lc ≅ L)
    (eI : DerivedCategory.Q.obj Ic ≅ M) :
    (AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        (AddCommGrpCat.of
          ((CochainComplex.HomComplex
            (restrictedComplexOnOpen X U Lc)
            (restrictedComplexOnOpen X U Ic)).homology (0 : ℤ))) ≅
      AddCommGrpCat.of
        (((moduleRestrictionToOpenDerived X U).obj L ⟶
          (moduleRestrictionToOpenDerived X U).obj M)) :=
  (AddEquiv.ulift.trans (homologyZeroAddEquivOfIso U Lc Ic eL eI)).toAddCommGrpIso

/- The intrinsic `K↾[U]` view is the source-facing target used throughout the chapter.  Keep this
companion next to the functorial form so clients do not rebuild the two endpoint transports. -/
/-- Degree-zero restricted Hom-complex cohomology, with both endpoints expressed in the intrinsic
chosen-complex view of derived restriction. -/
@[stacks 0A8R "intrinsic restricted Hom-complex additive equivalence"]
noncomputable def homologyZeroAddEquivOfIso_restricted
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (Lc Ic : CochainComplex (RingedSpace.Modules X) ℤ) [Ic.IsKInjective]
    {L M : DerivedCategory (RingedSpace.Modules X)}
    (eL : DerivedCategory.Q.obj Lc ≅ L)
    (eI : DerivedCategory.Q.obj Ic ≅ M) :
    (AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        (AddCommGrpCat.of
          ((CochainComplex.HomComplex
            (restrictedComplexOnOpen X U Lc)
            (restrictedComplexOnOpen X U Ic)).homology (0 : ℤ))) ≃+
      (restrictedModuleDerivedOnOpen X U L ⟶ restrictedModuleDerivedOnOpen X U M) :=
  (AddEquiv.ulift.trans (homologyZeroAddEquivOfIso U Lc Ic eL eI)).trans
    (Iso.homCongrAddEquiv
      (OpenSubspace.Restriction.derivedObjIsoRestricted X U L)
      (OpenSubspace.Restriction.derivedObjIsoRestricted X U M))

/-- Lemma 20.41.6 (0A8R): restricted Hom-complex degree-zero cohomology computes morphisms
between the intrinsic derived restrictions of represented objects. -/
@[stacks 0A8R "intrinsic restricted derived-Hom comparison"]
theorem homologyZeroIsoOfIso_restricted
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (Lc Ic : CochainComplex (RingedSpace.Modules X) ℤ) [Ic.IsKInjective]
    {L M : DerivedCategory (RingedSpace.Modules X)}
    (eL : DerivedCategory.Q.obj Lc ≅ L)
    (eI : DerivedCategory.Q.obj Ic ≅ M) :
    IsIsomorphic
      ((AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        (AddCommGrpCat.of
          ((CochainComplex.HomComplex
            (restrictedComplexOnOpen X U Lc)
            (restrictedComplexOnOpen X U Ic)).homology (0 : ℤ))))
      (AddCommGrpCat.of
        (restrictedModuleDerivedOnOpen X U L ⟶ restrictedModuleDerivedOnOpen X U M)) := by
  exact ⟨(homologyZeroAddEquivOfIso_restricted U Lc Ic eL eI).toAddCommGrpIso⟩

/-- The representative-level degree-`n` comparison, with both derived objects presented by `Q`. -/
@[stacks 0A8R "restricted representative Hom-complex comparison"]
noncomputable def homologyAddEquiv
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (Lc Ic : CochainComplex (RingedSpace.Modules X) ℤ) [Ic.IsKInjective] (n : ℤ) :
    (CochainComplex.HomComplex
        (restrictedComplexOnOpen X U Lc)
        (restrictedComplexOnOpen X U Ic)).homology n ≃+
      ShiftedHom ((moduleRestrictionToOpenDerived X U).obj (DerivedCategory.Q.obj Lc))
        ((moduleRestrictionToOpenDerived X U).obj (DerivedCategory.Q.obj Ic)) n :=
  homologyAddEquivOfIso U Lc Ic (Iso.refl _) (Iso.refl _) n

set_option backward.isDefEq.respectTransparency false in
/-- In every degree, the fixed representative comparison commutes with
restriction to a smaller open. The lower map is the actual shifted action of
`derivedBetween`, conjugated by `derivedCompIso`. -/
theorem homologyAddEquiv_restriction
    {X : RingedSpace.{u}} {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex X.Modules ℤ) [I.IsKInjective] (n : ℤ)
    (x : (CochainComplex.HomComplex (restrictedComplexOnOpen X U K)
      (restrictedComplexOnOpen X U I)).homology n) :
    homologyAddEquiv W K I n (homologyRestriction X h K I n x) =
      shiftedDerivedHomRestriction X h n (homologyAddEquiv U K I n x) := by
  let F := betweenExact X h
  letI : CochainComplex.IsKInjective ((F.obj.mapHomologicalComplex (up ℤ)).obj
      (restrictedComplexOnOpen X U I)) :=
    CochainComplex.isKInjective_of_iso ((complexCompIso X h).app I).symm
  have hr :
      CochainComplex.Resolution.injectiveHomologyAddEquiv
          (restrictedComplexOnOpen X W K) (restrictedComplexOnOpen X W I) n
          (homologyRestriction X h K I n x) =
        DerivedCategory.Q.map ((complexCompIso X h).inv.app K) ≫
          F.obj.mapDerivedCategoryFactors.inv.app (restrictedComplexOnOpen X U K) ≫
          F.mapDerivedCategory.map
            (CochainComplex.Resolution.injectiveHomologyAddEquiv
              (restrictedComplexOnOpen X U K) (restrictedComplexOnOpen X U I) n x) ≫
          (F.mapDerivedCategory.commShiftIso n).hom.app
            (DerivedCategory.Q.obj (restrictedComplexOnOpen X U I)) ≫
          (F.obj.mapDerivedCategoryFactors.hom.app (restrictedComplexOnOpen X U I) ≫
            DerivedCategory.Q.map ((complexCompIso X h).hom.app I))⟦n⟧' := by
    change CochainComplex.Resolution.injectiveHomologyAddEquiv _ _ n
      (HomologicalComplex.homologyMap
        (homComplexMapOfAdditive F.obj _ _ ≫ homComplexConjugate
          ((complexCompIso X h).inv.app K) ((complexCompIso X h).hom.app I)) n x) = _
    rw [HomologicalComplex.homologyMap_comp]
    change CochainComplex.Resolution.injectiveHomologyAddEquiv _ _ n
      (HomologicalComplex.homologyMap (homComplexConjugate _ _) n
        (HomologicalComplex.homologyMap (homComplexMapOfAdditive F.obj _ _) n x)) = _
    rw [injectiveHomologyAddEquiv_conjugate, injectiveHomologyAddEquiv_mapOfExact F]
    simp only [Functor.map_comp, Category.assoc]
  simp only [homologyAddEquiv, homologyAddEquivOfIso_apply,
    qObjRestrictionIsoOfIso_refl, Iso.symm_inv, Iso.symm_hom]
  rw [hr]
  simp only [shiftedDerivedHomRestriction]
  have hp := shifted_conjugate_pasting (derivedBetween X h)
    (moduleRestrictionToOpenDerivedFactors X U K) (moduleRestrictionToOpenDerivedFactors X U I)
    (F.obj.mapDerivedCategoryFactors.app (restrictedComplexOnOpen X U K))
    (F.obj.mapDerivedCategoryFactors.app (restrictedComplexOnOpen X U I))
    (DerivedCategory.Q.mapIso ((complexCompIso X h).app K))
    (DerivedCategory.Q.mapIso ((complexCompIso X h).app I))
    ((derivedCompIso X h).app (DerivedCategory.Q.obj K))
    ((derivedCompIso X h).app (DerivedCategory.Q.obj I))
    (moduleRestrictionToOpenDerivedFactors X W K) (moduleRestrictionToOpenDerivedFactors X W I)
    (derivedCompIso_hom_app_Q X h K) (derivedCompIso_hom_app_Q X h I) n
    (CochainComplex.Resolution.injectiveHomologyAddEquiv
      (restrictedComplexOnOpen X U K) (restrictedComplexOnOpen X U I) n x)
  simpa only [Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
    Functor.map_comp, Category.assoc, F, derivedBetween] using hp

set_option backward.isDefEq.respectTransparency false in
/-- All-degree transport from the representative-level comparison to fixed
derived endpoints. -/
theorem homologyAddEquivOfIso_transport
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (K I : CochainComplex X.Modules ℤ) [I.IsKInjective]
    {L M : DerivedCategory X.Modules}
    (eK : DerivedCategory.Q.obj K ≅ L) (eI : DerivedCategory.Q.obj I ≅ M)
    (n : ℤ)
    (x : (CochainComplex.HomComplex (restrictedComplexOnOpen X U K)
      (restrictedComplexOnOpen X U I)).homology n) :
    homologyAddEquivOfIso U K I eK eI n x =
      (moduleRestrictionToOpenDerived X U).map eK.inv ≫
        homologyAddEquiv U K I n x ≫
        ((moduleRestrictionToOpenDerived X U).map eI.hom)⟦n⟧' := by
  simp only [homologyAddEquivOfIso_apply, homologyAddEquiv,
    qObjRestrictionIsoOfIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
    Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  erw [(moduleRestrictionToOpenDerived X U).map_id,
    (moduleRestrictionToOpenDerived X U).map_id]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem shifted_conjugate_natural
    {A B C : Type*} [Category A] [Category B] [Category C]
    [HasShift B ℤ] [HasShift C ℤ]
    (F : A ⥤ B) (G : B ⥤ C) [G.CommShift ℤ] (H : A ⥤ C) (e : F ⋙ G ≅ H)
    {K L I M : A} (i : L ⟶ K) (j : I ⟶ M) (n : ℤ) (f : F.obj K ⟶ (F.obj I)⟦n⟧) :
    H.map i ≫ (e.inv.app K ≫ G.map f ≫ (G.commShiftIso n).hom.app (F.obj I) ≫
        (e.hom.app I)⟦n⟧') ≫ (H.map j)⟦n⟧' =
      e.inv.app L ≫ G.map (F.map i ≫ f ≫ (F.map j)⟦n⟧') ≫
        (G.commShiftIso n).hom.app (F.obj M) ≫ (e.hom.app M)⟦n⟧' := by
  have ht := congrArg (fun t ↦ t⟦n⟧') (e.hom.naturality j)
  simp only [Functor.comp_map, Functor.map_comp] at ht
  simp only [Functor.map_comp, Category.assoc]
  erw [e.inv.naturality_assoc i]
  simp only [Functor.comp_map, Category.assoc]
  rw [← ht]
  rw [← G.commShiftIso_hom_naturality_assoc (F.map j) n]

/-- The all-degree comparison for arbitrary specified representatives is
natural in the open subset, using the fixed compositor and the existing shift
comparison of derived restriction between opens. -/
theorem homologyAddEquivOfIso_restriction
    {X : RingedSpace.{u}} {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex X.Modules ℤ) [I.IsKInjective]
    {L M : DerivedCategory X.Modules}
    (eK : DerivedCategory.Q.obj K ≅ L) (eI : DerivedCategory.Q.obj I ≅ M)
    (n : ℤ)
    (x : (CochainComplex.HomComplex (restrictedComplexOnOpen X U K)
      (restrictedComplexOnOpen X U I)).homology n) :
    homologyAddEquivOfIso W K I eK eI n (homologyRestriction X h K I n x) =
      shiftedDerivedHomRestriction X h n (homologyAddEquivOfIso U K I eK eI n x) := by
  rw [homologyAddEquivOfIso_transport, homologyAddEquivOfIso_transport,
    homologyAddEquiv_restriction]
  exact shifted_conjugate_natural (moduleRestrictionToOpenDerived X U)
    (derivedBetween X h) (moduleRestrictionToOpenDerived X W) (derivedCompIso X h)
    eK.inv eI.hom n (homologyAddEquiv U K I n x)

/-- All-degree comparison from sections of the actual sheaf Hom to local shifted
morphisms. The inverse is the unique inverse of the specified chain comparison. -/
def sheafHomSectionsAddEquiv (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (K I : CochainComplex X.Modules ℤ) [I.IsKInjective] (n : ℤ) :
    (sheafHomSectionsComplex X U K I).homology n ≃+
      ShiftedHom ((moduleRestrictionToOpenDerived X U).obj (DerivedCategory.Q.obj K))
        ((moduleRestrictionToOpenDerived X U).obj (DerivedCategory.Q.obj I)) n :=
  (AddEquiv.ofBijective
    (HomologicalComplex.homologyMap (sheafHomSectionsComparison X U K I) n).hom
    (by
      letI := sheafHomSectionsComparison_isIso X U K I
      exact ConcreteCategory.bijective_of_isIso _)).trans (homologyAddEquiv U K I n)

/-- Forward computation retains the actual sheaf-Hom chain map. -/
@[simp]
theorem sheafHomSectionsAddEquiv_apply (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (K I : CochainComplex X.Modules ℤ) [I.IsKInjective] (n : ℤ)
    (x : (sheafHomSectionsComplex X U K I).homology n) :
    sheafHomSectionsAddEquiv X U K I n x =
      homologyAddEquiv U K I n
        (HomologicalComplex.homologyMap (sheafHomSectionsComparison X U K I) n x) := rfl

/-- Restricting the actual section comparison in the Hom complex agrees in every
degree with the specified shifted derived restriction. -/
theorem sheafHomSectionsAddEquiv_restriction (X : RingedSpace.{u, u})
    {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex X.Modules ℤ) [I.IsKInjective] (n : ℤ)
    (x : (sheafHomSectionsComplex X U K I).homology n) :
    homologyAddEquiv W K I n
      (homologyRestriction X h K I n
        (HomologicalComplex.homologyMap (sheafHomSectionsComparison X U K I) n x)) =
      shiftedDerivedHomRestriction X h n (sheafHomSectionsAddEquiv X U K I n x) :=
  homologyAddEquiv_restriction h K I n _

/-- Representative-level degree-zero specialization of `homologyAddEquiv`. -/
@[stacks 0A8R "restricted representative degree-zero comparison"]
noncomputable def homologyZeroAddEquiv
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (Lc Ic : CochainComplex (RingedSpace.Modules X) ℤ) [Ic.IsKInjective] :
    (CochainComplex.HomComplex
        (restrictedComplexOnOpen X U Lc)
        (restrictedComplexOnOpen X U Ic)).homology (0 : ℤ) ≃+
      ((moduleRestrictionToOpenDerived X U).obj (DerivedCategory.Q.obj Lc) ⟶
        (moduleRestrictionToOpenDerived X U).obj (DerivedCategory.Q.obj Ic)) :=
  homologyZeroAddEquivOfIso U Lc Ic (Iso.refl _) (Iso.refl _)

/-- The representative zero-degree comparison commutes with restriction to a
smaller open. In particular, its lower arrow uses the inverse composition
comparison at the source and the forward comparison at the target. -/
theorem homologyZeroAddEquiv_restriction
    {X : RingedSpace.{u}} {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex (RingedSpace.Modules X) ℤ) [I.IsKInjective]
    (x : (CochainComplex.HomComplex (restrictedComplexOnOpen X U K)
      (restrictedComplexOnOpen X U I)).homology 0) :
    homologyZeroAddEquiv W K I (homologyRestriction X h K I 0 x) =
      derivedHomRestriction X h (homologyZeroAddEquiv U K I x) := by
  obtain ⟨a, rfl⟩ := (CochainComplex.HomComplex.homologyAddEquiv
    (restrictedComplexOnOpen X U K) (restrictedComplexOnOpen X U I) 0).symm.surjective x
  obtain ⟨z, rfl⟩ := CochainComplex.HomComplex.CohomologyClass.mk_surjective a
  obtain ⟨f, rfl⟩ := (CochainComplex.HomComplex.Cocycle.equivHom _ _).surjective z
  simp only [CochainComplex.HomComplex.Cocycle.equivHom_apply]
  rw [homologyRestriction_class]
  have hf : homCocycleRestriction X h K I 0
      (CochainComplex.HomComplex.Cocycle.ofHom f) =
      CochainComplex.HomComplex.Cocycle.ofHom (complexHomRestriction X h f) := by
    apply Subtype.ext
    exact homComplexRestriction_ofHom X h f
  rw [hf]
  simp only [homologyZeroAddEquiv]
  rw [homologyZeroAddEquivOfIso_ofHom, homologyZeroAddEquivOfIso_ofHom]
  simpa only [qObjRestrictionIsoOfIso_refl, Iso.symm_inv, Iso.symm_hom] using
    complexHomRestriction_localization X h K I f

/-- Changing the represented derived endpoints only conjugates the fixed
representative comparison. -/
theorem homologyZeroAddEquivOfIso_transport
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (K I : CochainComplex X.Modules ℤ) [I.IsKInjective]
    {L M : DerivedCategory X.Modules}
    (eK : DerivedCategory.Q.obj K ≅ L) (eI : DerivedCategory.Q.obj I ≅ M)
    (x : (CochainComplex.HomComplex (restrictedComplexOnOpen X U K)
      (restrictedComplexOnOpen X U I)).homology 0) :
    homologyZeroAddEquivOfIso U K I eK eI x =
      (moduleRestrictionToOpenDerived X U).map eK.inv ≫
        homologyZeroAddEquiv U K I x ≫ (moduleRestrictionToOpenDerived X U).map eI.hom := by
  simp [homologyZeroAddEquivOfIso, homologyZeroAddEquiv,
    CochainComplex.Resolution.injectiveHomologyZeroAddEquivOfIso,
    qObjRestrictionIsoOfIso, Iso.homCongrAddEquiv, Iso.homCongr, Category.assoc]

private theorem conjugate_natural
    {A B C : Type*} [Category A] [Category B] [Category C]
    (F : A ⥤ B) (G : B ⥤ C) (H : A ⥤ C) (e : F ⋙ G ≅ H)
    {K L I M : A} (i : L ⟶ K) (j : I ⟶ M) (f : F.obj K ⟶ F.obj I) :
    H.map i ≫ (e.inv.app K ≫ G.map f ≫ e.hom.app I) ≫ H.map j =
      e.inv.app L ≫ G.map (F.map i ≫ f ≫ F.map j) ≫ e.hom.app M := by
  simp only [Functor.map_comp, Category.assoc]
  erw [e.inv.naturality_assoc i, ← e.hom.naturality j]
  simp only [Functor.comp_map]
  repeat' erw [Category.assoc]
  all_goals rfl

/-- The zero-degree comparison for arbitrary specified representatives is
natural in the open subset. -/
theorem homologyZeroAddEquivOfIso_restriction
    {X : RingedSpace.{u}} {W U : Opens X.carrier} (h : W ≤ U)
    (K I : CochainComplex X.Modules ℤ) [I.IsKInjective]
    {L M : DerivedCategory X.Modules}
    (eK : DerivedCategory.Q.obj K ≅ L) (eI : DerivedCategory.Q.obj I ≅ M)
    (x : (CochainComplex.HomComplex (restrictedComplexOnOpen X U K)
      (restrictedComplexOnOpen X U I)).homology 0) :
    homologyZeroAddEquivOfIso W K I eK eI (homologyRestriction X h K I 0 x) =
      derivedHomRestriction X h (homologyZeroAddEquivOfIso U K I eK eI x) := by
  rw [homologyZeroAddEquivOfIso_transport, homologyZeroAddEquivOfIso_transport,
    homologyZeroAddEquiv_restriction]
  exact conjugate_natural (moduleRestrictionToOpenDerived X U) (derivedBetween X h)
    (moduleRestrictionToOpenDerived X W) (derivedCompIso X h) eK.inv eI.hom
      (homologyZeroAddEquiv U K I x)

/-- The actual restriction from global Hom cochains to Hom cochains on the
top open. -/
noncomputable def globalHomComplexToTop
    (X : RingedSpace.{u}) (K I : CochainComplex X.Modules ℤ) :
    CochainComplex.HomComplex K I ⟶
      CochainComplex.HomComplex (restrictedComplexOnOpen X ⊤ K)
        (restrictedComplexOnOpen X ⊤ I) := by
  letI := additive X ⊤
  exact homComplexMapOfAdditive (moduleRestrictionToOpen X ⊤) K I

/-- Cohomology restriction to the top open, induced by the actual chain map. -/
noncomputable def globalHomologyToTop
    (X : RingedSpace.{u}) (K I : CochainComplex X.Modules ℤ) (n : ℤ) :
    (CochainComplex.HomComplex K I).homology n →+
      (CochainComplex.HomComplex (restrictedComplexOnOpen X ⊤ K)
        (restrictedComplexOnOpen X ⊤ I)).homology n :=
  (HomologicalComplex.homologyMap (globalHomComplexToTop X K I) n).hom

/-- All-degree top-open comparison, normalized by the original shifted derived
restriction functor. -/
def homologyTopGlobalAddEquiv
    (X : RingedSpace.{u}) (K I : CochainComplex X.Modules ℤ) [I.IsKInjective] (n : ℤ) :
    (CochainComplex.HomComplex (restrictedComplexOnOpen X ⊤ K)
        (restrictedComplexOnOpen X ⊤ I)).homology n ≃+
      (DerivedCategory.Q.obj K ⟶ (DerivedCategory.Q.obj I)⟦n⟧) :=
  (homologyAddEquiv ⊤ K I n).trans
    (derivedTopShiftedHomAddEquiv X (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I) n).symm

set_option backward.isDefEq.respectTransparency false in
theorem derivedTopHomAddEquiv_map
    (X : RingedSpace.{u}) {K L : DerivedCategory X.Modules}
    (f : K ⟶ L) :
    derivedTopHomAddEquiv X K L f =
      (moduleRestrictionToOpenDerived X ⊤).map f := by
  rfl

private theorem exactTop_map_eq_restriction
    (X : RingedSpace.{u}) {K L : DerivedCategory X.Modules}
    (f : K ⟶ L) :
    (exact X ⊤).mapDerivedCategory.map f =
      (moduleRestrictionToOpenDerived X ⊤).map f := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Top-open normalization recovers the original global shifted K-injective
comparison for every integer degree. -/
theorem homologyTopGlobalAddEquiv_normalization
    (X : RingedSpace.{u}) (K I : CochainComplex X.Modules ℤ) [I.IsKInjective] (n : ℤ)
    (x : (CochainComplex.HomComplex K I).homology n) :
    homologyTopGlobalAddEquiv X K I n (globalHomologyToTop X K I n x) =
      CochainComplex.Resolution.injectiveHomologyAddEquiv K I n x := by
  change (derivedTopShiftedHomAddEquiv X (DerivedCategory.Q.obj K)
    (DerivedCategory.Q.obj I) n).symm
      (homologyAddEquiv ⊤ K I n (globalHomologyToTop X K I n x)) = _
  rw [AddEquiv.symm_apply_eq]
  simp only [homologyAddEquiv, homologyAddEquivOfIso_apply,
    qObjRestrictionIsoOfIso_refl, Iso.symm_inv, Iso.symm_hom]
  letI : CochainComplex.IsKInjective
      (((exact X ⊤).obj.mapHomologicalComplex (up ℤ)).obj I) :=
    moduleRestrictionToOpen_isKInjective ⊤ I
  have hr := injectiveHomologyAddEquiv_mapOfExact (exact X ⊤) K I n x
  change CochainComplex.Resolution.injectiveHomologyAddEquiv
    (restrictedComplexOnOpen X ⊤ K) (restrictedComplexOnOpen X ⊤ I) n
    (globalHomologyToTop X K I n x) = _ at hr
  erw [hr]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  simp only [moduleRestrictionToOpenDerivedFactors, Iso.app_hom, Iso.app_inv,
    Category.id_comp, Category.assoc, Iso.hom_inv_id_app_assoc,
    ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id, Category.comp_id]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [derivedTopShiftedHomAddEquiv, AddEquiv.trans_apply,
    Iso.homCongrAddEquiv_apply, Iso.homCongr]
  rw [derivedTopHomAddEquiv_map]
  simp [Category.assoc]

/-- Top-open degree-zero Hom cohomology, normalized to the original global
Hom group by the specified derived restriction equivalence. -/
noncomputable def homologyZeroTopGlobalAddEquiv
    (X : RingedSpace.{u}) (K I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    (CochainComplex.HomComplex (restrictedComplexOnOpen X ⊤ K)
        (restrictedComplexOnOpen X ⊤ I)).homology 0 ≃+
      (DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj I) :=
  (homologyZeroAddEquiv ⊤ K I).trans
    (derivedTopHomAddEquiv X (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I)).symm

private theorem iso_conjugate_naturality
    {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} (e : F ≅ G)
    {K I : A} (f : K ⟶ I) :
    e.hom.app K ≫ G.map f ≫ e.inv.app I = F.map f := by
  rw [← e.hom.naturality_assoc f]
  simp

/-- Restriction to the top open followed by the normalized local comparison
is exactly the original global K-injective Hom comparison. -/
theorem homologyZeroTopGlobalAddEquiv_normalization
    (X : RingedSpace.{u}) (K I : CochainComplex X.Modules ℤ) [I.IsKInjective]
    (x : (CochainComplex.HomComplex K I).homology 0) :
    homologyZeroTopGlobalAddEquiv X K I (globalHomologyToTop X K I 0 x) =
      CochainComplex.Resolution.injectiveHomologyZeroAddEquiv K I x := by
  obtain ⟨a, rfl⟩ := (CochainComplex.HomComplex.homologyAddEquiv K I 0).symm.surjective x
  obtain ⟨z, rfl⟩ := CochainComplex.HomComplex.CohomologyClass.mk_surjective a
  obtain ⟨f, rfl⟩ := (CochainComplex.HomComplex.Cocycle.equivHom K I).surjective z
  simp only [CochainComplex.HomComplex.Cocycle.equivHom_apply]
  change (derivedTopHomAddEquiv X _ _).symm
    (homologyZeroAddEquiv ⊤ K I
      (HomologicalComplex.homologyMap (globalHomComplexToTop X K I) 0 _)) = _
  rw [homologyClass_map]
  have hf : homCocycleMap (globalHomComplexToTop X K I) 0
      (CochainComplex.HomComplex.Cocycle.ofHom f) =
      CochainComplex.HomComplex.Cocycle.ofHom ((moduleRestrictionComplexToOpen X ⊤).map f) := by
    apply Subtype.ext
    exact CochainComplex.HomComplex.Cochain.map_ofHom (K := K) (L := I)
      (f := f) (Φ := moduleRestrictionToOpen X ⊤)
  rw [hf, CochainComplex.Resolution.injectiveHomologyZeroAddEquiv_ofHom,
    AddEquiv.symm_apply_eq]
  simp only [homologyZeroAddEquiv]
  rw [homologyZeroAddEquivOfIso_ofHom]
  simp only [qObjRestrictionIsoOfIso_refl, Iso.symm_inv, Iso.symm_hom]
  change (moduleRestrictionToOpenDerivedFactors X ⊤ K).hom ≫
    DerivedCategory.Q.map ((moduleRestrictionComplexToOpen X ⊤).map f) ≫
      (moduleRestrictionToOpenDerivedFactors X ⊤ I).inv =
        (moduleRestrictionToOpenDerived X ⊤).map (DerivedCategory.Q.map f)
  exact iso_conjugate_naturality (exact X ⊤).obj.mapDerivedCategoryFactors f

end AlgebraicGeometry.RingedSpace.OpenSubspace.Restriction

end
