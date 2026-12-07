module

public import ReasLib.CategoryTheory.Abelian.Injective.Resolution.ExactMap
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

@[expose] public section

noncomputable section

open CategoryTheory.Limits

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

namespace CategoryTheory.Functor.RightDerived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasInjectiveResolutions A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasInjectiveResolutions A']
variable {B' : Type u₄} [Category.{v₄} B'] [Abelian B']
variable (F : A ⥤ B) (G : A' ⥤ B') [F.Additive] [G.Additive]
variable (L : A ⥤ A') (T : B ⥤ B') [L.Additive] [T.Additive]
variable [PreservesFiniteLimits L] [PreservesFiniteColimits L]
variable [PreservesFiniteLimits T] [PreservesFiniteColimits T]
variable (α : F ⋙ T ⟶ L ⋙ G) (degree : ℕ)

/-- An additive functor square with exact horizontal functors induces a comparison
on ordinary right derived objects in every degree. -/
def exactSquareApp (X : A) :
    T.obj ((F.rightDerived degree).obj X) ⟶ (G.rightDerived degree).obj (L.obj X) := by
  let sourceResolution := injectiveResolution X
  let targetResolution := injectiveResolution (L.obj X)
  let sourceComplex := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
    sourceResolution.cocomplex
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    Functor.mapHomotopyCategory HomotopyCategory.homologyFunctor
  change T.obj ((HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) degree).obj
      sourceComplex) ⟶
    (HomologicalComplex.homologyFunctor B' (ComplexShape.up ℕ) degree).obj
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj targetResolution.cocomplex)
  let targetComplex := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj
    targetResolution.cocomplex
  let comparison :=
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
        sourceResolution.cocomplex ≫
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (InjectiveResolution.ExactMap.map L sourceResolution targetResolution)
  let hS := (sourceComplex.sc degree).homologyData.left
  let hU := (targetComplex.sc degree).homologyData.left
  let φ : (sourceComplex.sc degree).map T ⟶ targetComplex.sc degree :=
    (HomologicalComplex.shortComplexFunctor B' (ComplexShape.up ℕ) degree).map comparison
  dsimp only [ShortComplex.map] at φ
  have cycle : (T.map hS.i ≫ φ.τ₂) ≫ (targetComplex.sc degree).g = 0 := by
    rw [Category.assoc, φ.comm₂₃, ← Category.assoc, ← T.map_comp,
      hS.wi, T.map_zero, zero_comp]
  let k := hU.liftK (T.map hS.i ≫ φ.τ₂) cycle
  have boundary : T.map hS.f' ≫ k = φ.τ₁ ≫ hU.f' := by
    apply (cancel_mono hU.i).1
    dsimp only [k]
    rw [Category.assoc, hU.liftK_i, ← Category.assoc, ← T.map_comp,
      hS.f'_i, Category.assoc, hU.f'_i]
    exact φ.comm₁₂.symm
  have vanishes : T.map hS.f' ≫ (k ≫ hU.π) = 0 := by
    rw [← Category.assoc, boundary, Category.assoc, hU.f'_π, comp_zero]
  exact (CokernelCofork.mapIsColimit _ hS.hπ' T).desc
    (CokernelCofork.ofπ (k ≫ hU.π) vanishes)

set_option backward.isDefEq.respectTransparency false in
lemma exactSquareApp_eq_leftHomologyMap (X : A) :
    exactSquareApp F G L T α degree X = (by
      unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
        Functor.mapHomotopyCategory HomotopyCategory.homologyFunctor
      let I := injectiveResolution X
      let J := injectiveResolution (L.obj X)
      let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
      let c := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex ≫
        (G.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (InjectiveResolution.ExactMap.map L I J)
      exact ShortComplex.leftHomologyMap'
        ((HomologicalComplex.shortComplexFunctor B' (ComplexShape.up ℕ) degree).map c)
        ((K.sc degree).homologyData.left.map T)
        (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).sc degree).homologyData.left) := by
  unfold exactSquareApp Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    Functor.mapHomotopyCategory HomotopyCategory.homologyFunctor
  let I := injectiveResolution X
  let J := injectiveResolution (L.obj X)
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let U := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  let hS := (K.sc degree).homologyData.left
  let hU := (U.sc degree).homologyData.left
  apply (Cofork.IsColimit.hom_ext (CokernelCofork.mapIsColimit _ hS.hπ' T))
  dsimp only [id_eq]
  change T.map hS.π ≫ _ = T.map hS.π ≫ _
  erw [show T.map hS.π = (hS.map T).π from rfl,
    ShortComplex.leftHomologyπ_naturality']
  exact (CokernelCofork.mapIsColimit _ hS.hπ' T).fac _ WalkingParallelPair.one

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the actual comparison complexes, before taking homology. -/
theorem exactSquareComparison_naturality {X Y : A} (m : X ⟶ Y) :
    let I := injectiveResolution X
    let I' := injectiveResolution Y
    let J := injectiveResolution (L.obj X)
    let J' := injectiveResolution (L.obj Y)
    let a := NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)
    Nonempty (Homotopy
      (((F ⋙ T).mapHomologicalComplex (ComplexShape.up ℕ)).map
          (InjectiveResolution.desc m I' I) ≫
        (a.app I'.cocomplex ≫ (G.mapHomologicalComplex _).map
          (InjectiveResolution.ExactMap.map L I' J')))
      ((a.app I.cocomplex ≫ (G.mapHomologicalComplex _).map
          (InjectiveResolution.ExactMap.map L I J)) ≫
        (G.mapHomologicalComplex _).map (InjectiveResolution.desc (L.map m) J' J))) := by
  dsimp only
  obtain ⟨h⟩ := InjectiveResolution.ExactMap.map_naturality L
    (injectiveResolution X) (injectiveResolution (L.obj X)) m
    (injectiveResolution Y) (injectiveResolution (L.obj Y))
  have h' := ((G.mapHomotopy h).compLeft
    ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
      (injectiveResolution X).cocomplex))
  convert Nonempty.intro h' using 1 <;>
    simp only [Functor.map_comp, Category.assoc,
      NatTrans.mapHomologicalComplex_naturality_assoc]
  congr 2 <;> ext i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private lemma leftHomologyMap_eq_of_homotopy
    {K U : CochainComplex B' ℕ} {f g : K ⟶ U} (h : Homotopy f g)
    (hK : (K.sc degree).LeftHomologyData) (hU : (U.sc degree).LeftHomologyData) :
    ShortComplex.leftHomologyMap'
        ((HomologicalComplex.shortComplexFunctor B' (ComplexShape.up ℕ) degree).map f) hK hU =
      ShortComplex.leftHomologyMap'
        ((HomologicalComplex.shortComplexFunctor B' (ComplexShape.up ℕ) degree).map g) hK hU := by
  apply (cancel_epi hK.homologyIso.hom).1
  rw [ShortComplex.LeftHomologyData.leftHomologyIso_hom_naturality,
    ShortComplex.LeftHomologyData.leftHomologyIso_hom_naturality]
  exact congrArg (fun z => z ≫ hU.homologyIso.hom) (h.homologyMap_eq degree)

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary derived-square comparison commutes with maps in the source category. -/
theorem exactSquareApp_naturality {X Y : A} (morphism : X ⟶ Y) :
    T.map ((F.rightDerived degree).map morphism) ≫ exactSquareApp F G L T α degree Y =
      exactSquareApp F G L T α degree X ≫ (G.rightDerived degree).map (L.map morphism) := by
  obtain ⟨h⟩ := exactSquareComparison_naturality F G L T α morphism
  rw [exactSquareApp_eq_leftHomologyMap F G L T α degree Y,
    exactSquareApp_eq_leftHomologyMap F G L T α degree X]
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    Functor.mapHomotopyCategory HomotopyCategory.homologyFunctor
  let I := injectiveResolution X
  let I' := injectiveResolution Y
  let J := injectiveResolution (L.obj X)
  let J' := injectiveResolution (L.obj Y)
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let K' := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I'.cocomplex
  let U := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  let U' := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J'.cocomplex
  let c := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex ≫
    (G.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L I J)
  let c' := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I'.cocomplex ≫
    (G.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L I' J')
  let f := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (InjectiveResolution.desc morphism I' I)
  let g := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (InjectiveResolution.desc (L.map morphism) J' J)
  let S := HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℕ) degree
  let S' := HomologicalComplex.shortComplexFunctor B' (ComplexShape.up ℕ) degree
  change T.map (ShortComplex.leftHomologyMap' (S.map f)
      (K.sc degree).homologyData.left (K'.sc degree).homologyData.left) ≫
      ShortComplex.leftHomologyMap' (S'.map c')
        ((K'.sc degree).homologyData.left.map T) (U'.sc degree).homologyData.left =
    ShortComplex.leftHomologyMap' (S'.map c)
        ((K.sc degree).homologyData.left.map T) (U.sc degree).homologyData.left ≫
      ShortComplex.leftHomologyMap' (S'.map g)
        (U.sc degree).homologyData.left (U'.sc degree).homologyData.left
  rw [ShortComplex.LeftHomologyData.map_leftHomologyMap',
    ← ShortComplex.leftHomologyMap'_comp, ← ShortComplex.leftHomologyMap'_comp]
  exact leftHomologyMap_eq_of_homotopy degree h _ _

/-- An additive square with exact horizontal functors induces a natural transformation
between its ordinary right derived functors. -/
def exactSquare : F.rightDerived degree ⋙ T ⟶ L ⋙ G.rightDerived degree where
  app := exactSquareApp F G L T α degree
  naturality := fun _ _ morphism => exactSquareApp_naturality F G L T α degree morphism

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T] in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the exact source functor transports the specified comparison up to
homotopy. No compatibility of the chosen injective resolutions is required. -/
theorem exactSquareComparison_transport
    {L' : A ⥤ A'} [L'.Additive]
    [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
    (e : L ⟶ L') (X : A) :
    let I := injectiveResolution X
    let J := injectiveResolution (L.obj X)
    let J' := injectiveResolution (L'.obj X)
    Nonempty (Homotopy
      ((NatTrans.mapHomologicalComplex (α ≫ Functor.whiskerRight e G)
          (ComplexShape.up ℕ)).app I.cocomplex ≫
        (G.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L' I J'))
      (((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex ≫
        (G.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L I J)) ≫
        (G.mapHomologicalComplex _).map (InjectiveResolution.desc (e.app X) J' J))) := by
  dsimp only
  obtain ⟨h⟩ := InjectiveResolution.ExactMap.map_transport L
    (injectiveResolution X) (injectiveResolution (L.obj X)) L' e
    (injectiveResolution (L'.obj X))
  have h' := (G.mapHomotopy h).compLeft
    ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app
      (injectiveResolution X).cocomplex)
  convert Nonempty.intro h' using 1 <;>
    simp only [Functor.map_comp, NatTrans.mapHomologicalComplex_comp,
      NatTrans.comp_app, Category.assoc]
  congr 2 <;> ext i <;> rfl

/-- Applying an additive functor and then homology identifies homotopic
comparison maps. Exactness of the additive functor is unnecessary here. -/
theorem exactSquareComparison_homologyMap_eq_of_homotopy
    {D : Type*} [Category* D] [Abelian D] (H : B' ⥤ D) [H.Additive]
    {K U : CochainComplex B' ℕ} {f g : K ⟶ U} (h : Homotopy f g) (n : ℕ) :
    HomologicalComplex.homologyMap ((H.mapHomologicalComplex _).map f) n =
      HomologicalComplex.homologyMap ((H.mapHomologicalComplex _).map g) n :=
  (H.mapHomotopy h).homologyMap_eq n

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the derived comparison along a natural transformation of exact
source functors. The natural-isomorphism formula is a special case. -/
theorem exactSquareApp_transport
    {L' : A ⥤ A'} [L'.Additive]
    [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
    (e : L ⟶ L') (X : A) :
    exactSquareApp F G L T α degree X ≫
        (G.rightDerived degree).map (e.app X) =
      exactSquareApp F G L' T (α ≫ Functor.whiskerRight e G) degree X := by
  obtain ⟨h⟩ := exactSquareComparison_transport F G L T α e X
  rw [exactSquareApp_eq_leftHomologyMap F G L T α degree X,
    exactSquareApp_eq_leftHomologyMap F G L' T (α ≫ Functor.whiskerRight e G) degree X]
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    Functor.mapHomotopyCategory HomotopyCategory.homologyFunctor
  let I := injectiveResolution X
  let J := injectiveResolution (L.obj X)
  let J' := injectiveResolution (L'.obj X)
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let U := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  let U' := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J'.cocomplex
  let c := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex ≫
    (G.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L I J)
  let c' := (NatTrans.mapHomologicalComplex (α ≫ Functor.whiskerRight e G)
    (ComplexShape.up ℕ)).app I.cocomplex ≫
      (G.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L' I J')
  let g := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (InjectiveResolution.desc (e.app X) J' J)
  let S := HomologicalComplex.shortComplexFunctor B' (ComplexShape.up ℕ) degree
  change ShortComplex.leftHomologyMap' (S.map c)
      ((K.sc degree).homologyData.left.map T) (U.sc degree).homologyData.left ≫
      ShortComplex.leftHomologyMap' (S.map g)
        (U.sc degree).homologyData.left (U'.sc degree).homologyData.left =
    ShortComplex.leftHomologyMap' (S.map c')
      ((K.sc degree).homologyData.left.map T) (U'.sc degree).homologyData.left
  rw [← ShortComplex.leftHomologyMap'_comp]
  exact leftHomologyMap_eq_of_homotopy degree h.symm _ _

section Horizontal

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

universe u₅ v₅ u₆ v₆

variable {A₂ : Type u₅} [Category.{v₅} A₂] [Abelian A₂]
  [HasInjectiveResolutions A₂]
variable {B₂ : Type u₆} [Category.{v₆} B₂] [Abelian B₂]
variable (H : A₂ ⥤ B₂) [H.Additive]
variable (L₂ : A' ⥤ A₂) (T₂ : B' ⥤ B₂) [L₂.Additive] [T₂.Additive]
variable [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
variable [PreservesFiniteLimits T₂] [PreservesFiniteColimits T₂]

/-- Horizontal composite of two additive functor-square transformations. -/
def horizontalNatTrans
    {α : F ⋙ T ⟶ L ⋙ G} {β : G ⋙ T₂ ⟶ L₂ ⋙ H} :
    F ⋙ (T ⋙ T₂) ⟶ (L ⋙ L₂) ⋙ H :=
  (Functor.associator F T T₂).inv ≫
    Functor.whiskerRight α T₂ ≫
      (Functor.associator L G T₂).hom ≫
        Functor.whiskerLeft L β ≫
          (Functor.associator L L₂ H).inv

omit [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [PreservesFiniteLimits T₂] [PreservesFiniteColimits T₂] in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a pasted square is homotopic to the pasted comparisons. -/
theorem exactSquareComparison_horizontal_comp
    {α : F ⋙ T ⟶ L ⋙ G} {β : G ⋙ T₂ ⟶ L₂ ⋙ H} (X : A) :
    let I := injectiveResolution X
    let J := injectiveResolution (L.obj X)
    let K := injectiveResolution (L₂.obj (L.obj X))
    Nonempty (Homotopy
      ((NatTrans.mapHomologicalComplex
          (horizontalNatTrans F G L T H L₂ T₂ (α := α) (β := β))
          (ComplexShape.up ℕ)).app I.cocomplex ≫
        (H.mapHomologicalComplex _).map
          (InjectiveResolution.ExactMap.map (L ⋙ L₂) I K))
      ((T₂.mapHomologicalComplex _).map
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex ≫
            (G.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L I J)) ≫
        ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app J.cocomplex ≫
          (H.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L₂ J K)))) := by
  dsimp only
  obtain ⟨h⟩ := InjectiveResolution.ExactMap.map_comp L
    (injectiveResolution X) (injectiveResolution (L.obj X)) L₂
    (injectiveResolution (L₂.obj (L.obj X)))
  have h' := (H.mapHomotopy h).compLeft
    ((NatTrans.mapHomologicalComplex
      (horizontalNatTrans F G L T H L₂ T₂ (α := α) (β := β))
      (ComplexShape.up ℕ)).app (injectiveResolution X).cocomplex)
  convert Nonempty.intro h' using 1
  simp only [Functor.map_comp, Category.assoc]
  congr 1
  ext i
  dsimp [horizontalNatTrans, NatTrans.mapHomologicalComplex,
    Functor.mapHomologicalComplex, Functor.associator,
    Functor.whiskerLeft, Functor.whiskerRight, Functor.comp_obj, Functor.comp_map]
  simp only [Functor.map_comp, Category.id_comp, Category.comp_id, Category.assoc]
  let I := injectiveResolution X
  let J := injectiveResolution (L.obj X)
  let K := injectiveResolution (L₂.obj (L.obj X))
  let m := (InjectiveResolution.ExactMap.map L I J).f i
  let n := (InjectiveResolution.ExactMap.map L₂ J K).f i
  let a := α.app (I.cocomplex.X i)
  change T₂.map a ≫ T₂.map (G.map m) ≫ β.app (J.cocomplex.X i) ≫ H.map n =
    T₂.map a ≫ β.app (L.obj (I.cocomplex.X i)) ≫ H.map (L₂.map m) ≫ H.map n
  have w : T₂.map (G.map m) ≫ β.app (J.cocomplex.X i) =
      β.app (L.obj (I.cocomplex.X i)) ≫ H.map (L₂.map m) := by
    exact β.naturality m
  simpa only [Category.assoc] using
    congrArg (fun z => T₂.map a ≫ z ≫ H.map n) w

set_option backward.isDefEq.respectTransparency false in
theorem exactSquareApp_horizontal_comp
    {α : F ⋙ T ⟶ L ⋙ G} {β : G ⋙ T₂ ⟶ L₂ ⋙ H} (degree : ℕ) (X : A) :
    exactSquareApp F H (L ⋙ L₂) (T ⋙ T₂)
        (horizontalNatTrans F G L T H L₂ T₂ (α := α) (β := β)) degree X =
      T₂.map (exactSquareApp F G L T α degree X) ≫
        exactSquareApp G H L₂ T₂ β degree (L.obj X) := by
  obtain ⟨h⟩ := exactSquareComparison_horizontal_comp F G L T H L₂ T₂
    (α := α) (β := β) X
  rw [exactSquareApp_eq_leftHomologyMap,
    exactSquareApp_eq_leftHomologyMap, exactSquareApp_eq_leftHomologyMap]
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    Functor.mapHomotopyCategory HomotopyCategory.homologyFunctor
  let I := injectiveResolution X
  let J := injectiveResolution (L.obj X)
  let K := injectiveResolution (L₂.obj (L.obj X))
  let C := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let U := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
  let V := (H.mapHomologicalComplex (ComplexShape.up ℕ)).obj K.cocomplex
  let c := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex ≫
    (G.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L I J)
  let d := (NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app J.cocomplex ≫
    (H.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map L₂ J K)
  let cd := (NatTrans.mapHomologicalComplex
    (horizontalNatTrans F G L T H L₂ T₂ (α := α) (β := β))
    (ComplexShape.up ℕ)).app I.cocomplex ≫
      (H.mapHomologicalComplex _).map (InjectiveResolution.ExactMap.map (L ⋙ L₂) I K)
  let S := HomologicalComplex.shortComplexFunctor B' (ComplexShape.up ℕ) degree
  let S₂ := HomologicalComplex.shortComplexFunctor B₂ (ComplexShape.up ℕ) degree
  change ShortComplex.leftHomologyMap' (S₂.map cd)
      ((C.sc degree).homologyData.left.map (T ⋙ T₂)) (V.sc degree).homologyData.left =
    T₂.map (ShortComplex.leftHomologyMap' (S.map c)
      ((C.sc degree).homologyData.left.map T) (U.sc degree).homologyData.left) ≫
      ShortComplex.leftHomologyMap' (S₂.map d)
        ((U.sc degree).homologyData.left.map T₂) (V.sc degree).homologyData.left
  rw [ShortComplex.LeftHomologyData.map_leftHomologyMap',
    ← ShortComplex.leftHomologyMap'_comp]
  let hs := (C.sc degree).homologyData.left.map (T ⋙ T₂)
  let hs' := ((C.sc degree).homologyData.left.map T).map T₂
  let hv := (V.sc degree).homologyData.left
  let φ := T₂.mapShortComplex.map (S.map c) ≫ S₂.map d
  let γ : ShortComplex.LeftHomologyMapData (𝟙 ((C.sc degree).map (T ⋙ T₂))) hs hs' :=
    { φK := 𝟙 _
      φH := 𝟙 _
      commi := by
        change 𝟙 _ ≫ T₂.map (T.map (C.sc degree).homologyData.left.i) =
          T₂.map (T.map (C.sc degree).homologyData.left.i) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
      commf' := by
        dsimp only [hs, hs']
        simp only [ShortComplex.LeftHomologyData.map_f', ShortComplex.id_τ₁,
          Category.comp_id, Category.id_comp]
        rfl
      commπ := by
        change T₂.map (T.map (C.sc degree).homologyData.left.π) ≫ 𝟙 _ =
          𝟙 _ ≫ T₂.map (T.map (C.sc degree).homologyData.left.π)
        simp only [Category.id_comp, Category.comp_id] }
  change ShortComplex.leftHomologyMap' (S₂.map cd) hs hv =
    ShortComplex.leftHomologyMap' φ hs' hv
  calc
    _ = ShortComplex.leftHomologyMap' φ hs hv :=
      leftHomologyMap_eq_of_homotopy degree h _ _
    _ = ShortComplex.leftHomologyMap' (𝟙 _ ≫ φ) hs hv := by rw [Category.id_comp]
    _ = ShortComplex.leftHomologyMap' (𝟙 _) hs hs' ≫
        ShortComplex.leftHomologyMap' φ hs' hv :=
      ShortComplex.leftHomologyMap'_comp _ _ hs hs' hv
    _ = _ := by
      rw [γ.leftHomologyMap'_eq]
      exact Category.id_comp _

/-- Invariance under a natural isomorphism of the exact source functor. -/
theorem exactSquareApp_transport_iso
    {L' : A ⥤ A'} [L'.Additive]
    [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
    (e : L ≅ L') {α : F ⋙ T ⟶ L ⋙ G} (degree : ℕ) (X : A) :
    exactSquareApp F G L T α degree X ≫
        (G.rightDerived degree).map (e.hom.app X) =
      exactSquareApp F G L' T
        (α ≫ Functor.whiskerRight e.hom G) degree X := by
  exact exactSquareApp_transport F G L T α degree e.hom X

set_option backward.isDefEq.respectTransparency false in
/-- Pasting is compatible with transport of the first exact source functor.
The second comparison uses the derived functor's actual map on `e.app X`. -/
theorem exactSquareApp_horizontal_comp_transport_iso
    {L' : A ⥤ A'} [L'.Additive]
    [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
    (e : L ≅ L') {α : F ⋙ T ⟶ L ⋙ G} {β : G ⋙ T₂ ⟶ L₂ ⋙ H}
    (degree : ℕ) (X : A) :
    exactSquareApp F H (L ⋙ L₂) (T ⋙ T₂)
        (horizontalNatTrans F G L T H L₂ T₂ (α := α) (β := β)) degree X ≫
        (H.rightDerived degree).map (L₂.map (e.hom.app X)) =
      T₂.map (exactSquareApp F G L' T
        (α ≫ Functor.whiskerRight e.hom G) degree X) ≫
        exactSquareApp G H L₂ T₂ β degree (L'.obj X) := by
  rw [exactSquareApp_horizontal_comp]
  change (T₂.map (exactSquareApp F G L T α degree X) ≫
      exactSquareApp G H L₂ T₂ β degree (L.obj X)) ≫
      (H.rightDerived degree).map (L₂.map (e.hom.app X)) =
    T₂.map (exactSquareApp F G L' T
      (α ≫ Functor.whiskerRight e.hom G) degree X) ≫
      exactSquareApp G H L₂ T₂ β degree (L'.obj X)
  rw [Category.assoc,
    ← exactSquareApp_naturality G H L₂ T₂ β degree (e.hom.app X),
    ← Category.assoc, ← T₂.map_comp,
    exactSquareApp_transport_iso F G L T e]

set_option backward.isDefEq.respectTransparency false in
/-- Transporting both exact source functors commutes with horizontal pasting.
The composite transport is the specified whiskered natural isomorphism. -/
theorem exactSquareApp_horizontal_transport_iso
    {L' : A ⥤ A'} [L'.Additive]
    [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
    {L₂' : A' ⥤ A₂} [L₂'.Additive]
    [PreservesFiniteLimits L₂'] [PreservesFiniteColimits L₂']
    (e : L ≅ L') (e₂ : L₂ ≅ L₂')
    {α : F ⋙ T ⟶ L ⋙ G} {β : G ⋙ T₂ ⟶ L₂ ⋙ H}
    (degree : ℕ) (X : A) :
    exactSquareApp F H (L ⋙ L₂) (T ⋙ T₂)
        (horizontalNatTrans F G L T H L₂ T₂ (α := α) (β := β)) degree X ≫
        (H.rightDerived degree).map
          (L₂.map (e.hom.app X) ≫ e₂.hom.app (L'.obj X)) =
      exactSquareApp F H (L' ⋙ L₂') (T ⋙ T₂)
        (horizontalNatTrans F G L' T H L₂' T₂
          (α := α ≫ Functor.whiskerRight e.hom G)
          (β := β ≫ Functor.whiskerRight e₂.hom H)) degree X := by
  rw [Functor.map_comp, ← Category.assoc,
    exactSquareApp_horizontal_comp_transport_iso F G L T H L₂ T₂ e]
  change (T₂.map (exactSquareApp F G L' T
      (α ≫ Functor.whiskerRight e.hom G) degree X) ≫
      exactSquareApp G H L₂ T₂ β degree (L'.obj X)) ≫
      (H.rightDerived degree).map (e₂.hom.app (L'.obj X)) = _
  rw [Category.assoc, exactSquareApp_transport_iso G H L₂ T₂ e₂,
    exactSquareApp_horizontal_comp]

end Horizontal

end CategoryTheory.Functor.RightDerived
