module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.CategoryTheory.Abelian.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Structure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ClosedImmersion

/-! # Comparison of scheme and algebraic-space conormal sheaves

Restriction identifies the conormal sheaf of an immersion of schemes with the
scheme conormal sheaf and intertwines their canonical functorial maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (Scheme)
open CategoryTheory.Sheaf.InternalModule
open TopologicalSpace Opposite
open SheafOfModules.RingedSite

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- An immersion of schemes over `S` remains an immersion of algebraic spaces after
`ofOverMap`. -/
instance instIsImmersion_ofOverMap {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] : IsImmersion (ofOverMap i) := by
  constructor
  letI : (MorphismProperty.over (@AlgebraicGeometry.IsImmersion) (X := S)).IsStableUnderBaseChange :=
    { of_isPullback := fun sq h ↦ MorphismProperty.of_isPullback
        (P := @AlgebraicGeometry.IsImmersion) (sq.map (Over.forget S)) h }
  exact MorphismProperty.relative_map
    (P := MorphismProperty.over (@AlgebraicGeometry.IsImmersion))
    (show AlgebraicGeometry.IsImmersion i.left from inferInstance)

/-- A commutative square in `Over S` remains commutative after applying `ofOverMap`. -/
theorem ofOverCommSq {Z X Z' X' : Over S} {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'}
    {g : X ⟶ X'} (sq : CommSq f i i' g) :
    CommSq (ofOverMap f) (ofOverMap i) (ofOverMap i') (ofOverMap g) := by
  constructor
  change yoneda.map f ≫ yoneda.map i' = yoneda.map i ≫ yoneda.map g
  rw [← Functor.map_comp, ← Functor.map_comp, sq.w]

/-- The commutative square of underlying scheme morphisms of a commutative square in
`Over S`. -/
theorem ofOverSqLeft {Z X Z' X' : Over S} {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'}
    {g : X ⟶ X'} (sq : CommSq f i i' g) :
    CommSq f.left i.left i'.left g.left :=
  ⟨congrArg (fun k ↦ k.left) sq.w⟩

namespace Hom.Conormal

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary kernel coordinate of an ideal section is its actual inclusion
in the ambient section ring. This calculation precedes any scheme presentation. -/
theorem idealSectionsIso_inclusion {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (idealSectionsIso i U).hom ≫
        ModuleCat.ofHom (LinearMap.ker
          ((SheafOfModules.evaluation (structureSheaf X) U).map
            (Hom.idealSheafMap i)).hom).subtype =
      (SheafOfModules.evaluation (structureSheaf X) U).map (Hom.idealSheafι i) := by
  let F := SheafOfModules.evaluation (structureSheaf X) U
  simp only [idealSectionsIso, Iso.trans_hom, Category.assoc,
    ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]
  change F.map (Hom.idealSheaf_spec i).hom ≫
      F.map (kernel.ι (Hom.idealSheafMap i)) = F.map (Hom.idealSheafι i)
  exact (F.map_comp (Hom.idealSheaf_spec i).hom
    (kernel.ι (Hom.idealSheafMap i))).symm.trans
      (congrArg F.map (kernelSubobject_arrow (Hom.idealSheafMap i)))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the ideal-kernel inclusion formula on the same section. -/
theorem idealSectionsIso_hom_coe {Z X : AlgebraicSpace S} (i : Z ⟶ X)
    (U : (smallEtaleSite X)ᵒᵖ) (s : (Hom.idealSheaf i).val.obj U) :
    ((idealSectionsIso i U).hom s).val = (Hom.idealSheafι i).val.app U s :=
  congrArg (fun k ↦ k s) (idealSectionsIso_inclusion i U)

/-- The coborder open of an immersion of schemes over `S`, as an object of `Over S`. -/
abbrev schemeCoborder {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] : Over S :=
  { left := i.left.coborderRange.toScheme
    right := ⟨⟨⟩⟩
    hom := i.left.coborderRange.ι ≫ X.hom }

/-- Compatibility of the scheme coborder closed immersion with the structure morphisms
over `S`. -/
theorem schemeLiftCoborderOver_w {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    i.left.liftCoborder ≫ (schemeCoborder i).hom = Z.hom := by
  change i.left.liftCoborder ≫ (i.left.coborderRange.ι ≫ X.hom) = Z.hom
  rw [← Category.assoc, i.left.liftCoborder_ι, i.w]

/-- The coborder closed immersion of an immersion of schemes over `S`, as a morphism
in `Over S`. -/
abbrev schemeLiftCoborderOver {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Z ⟶ schemeCoborder i :=
  { left := i.left.liftCoborder
    right := 𝟙 _
    w := by
      change i.left.liftCoborder ≫ (schemeCoborder i).hom = Z.hom ≫ 𝟙 S
      exact (schemeLiftCoborderOver_w i).trans (Category.comp_id Z.hom).symm }

/-- The underlying scheme morphism of `schemeLiftCoborderOver i` is the coborder closed
immersion. -/
theorem instIsImmersion_schemeLiftCoborderOver_left {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    AlgebraicGeometry.IsImmersion (schemeLiftCoborderOver i).left :=
  inferInstanceAs (AlgebraicGeometry.IsImmersion i.left.liftCoborder)

/-- An immersion of schemes over `S` remains an immersion after passing to the coborder
closed immersion as an algebraic-space morphism. -/
theorem instIsImmersion_ofOverMap_schemeLiftCoborderOver {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    IsImmersion (ofOverMap (schemeLiftCoborderOver i)) :=
  instIsImmersion_ofOverMap (schemeLiftCoborderOver i)

/-- Compatibility of the coborder open immersion with the structure morphisms over `S`. -/
theorem schemeCoborderι_w {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    i.left.coborderRange.ι ≫ X.hom = (schemeCoborder i).hom :=
  rfl

/-- The coborder open immersion of an immersion of schemes over `S`, as a morphism
in `Over S`. -/
def schemeCoborderι {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    schemeCoborder i ⟶ X :=
  Over.homMk i.left.coborderRange.ι (schemeCoborderι_w i)

/-- Factoring an immersion of schemes over `S` through its coborder closed immersion. -/
theorem schemeFactorizationSq {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    CommSq (𝟙 Z) (schemeLiftCoborderOver i) i (schemeCoborderι i) := by
  constructor
  apply Over.OverMorphism.ext
  change (𝟙 Z.left) ≫ i.left = i.left.liftCoborder ≫ i.left.coborderRange.ι
  rw [Category.id_comp, i.left.liftCoborder_ι]

/-- Equal morphisms of algebraic spaces induce isomorphic module pullbacks. -/
def modulesPullbackCongr {Y W : AlgebraicSpace S} {f g : Y ⟶ W} (h : f = g) :
    Modules.pullback f ≅ Modules.pullback g :=
  eqToIso (congrArg Modules.pullback h)

/-- Forward space-level comparison of conormal sheaves along the coborder factorization of an
immersion of schemes over `S`. -/
noncomputable def factorizationMap {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Hom.conormalSheaf (ofOverMap i) ⟶
      Hom.conormalSheaf (ofOverMap (schemeLiftCoborderOver i)) :=
  (SmallEtaleModuleGlueing.modulesPullbackId (ofOver Z)).inv.app
      (Hom.conormalSheaf (ofOverMap i)) ≫
    (modulesPullbackCongr (SmallEtaleGlueing.ofOverMap_id Z).symm).hom.app
      (Hom.conormalSheaf (ofOverMap i)) ≫
    Hom.Conormal.map (ofOverCommSq (schemeFactorizationSq i))

/- Explicit kernel-section transport for the coborder factorization. -/
namespace Factorization

variable {Z X : Over S} (i : Z ⟶ X) [AlgebraicGeometry.IsImmersion i.left]

/-- The closed square on the compatible open of the factorization square. -/
abbrev sq := restrictedSq (ofOverCommSq (schemeFactorizationSq i))

/-- Its ambient open-immersion comparison. -/
abbrev ambientMap := restrictToCompatibleOpen
  (ofOverMap (schemeLiftCoborderOver i)) (ofOverMap i) (ofOverMap (schemeCoborderι i))

/-- The left closed immersion of the restricted square. -/
abbrev closedMap := liftToCompatibleOpen (ofOverCommSq (schemeFactorizationSq i))

set_option backward.isDefEq.respectTransparency false in
/-- The ambient comparison factors an open immersion through a coborder open. -/
theorem ambientMap_isOpenImmersion : IsOpenImmersion (ambientMap i) := by
  let j := ofOverMap (schemeLiftCoborderOver i)
  let k := ofOverMap i
  let g := ofOverMap (schemeCoborderι i)
  let P := MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion) (X := S)
  letI : P.IsStableUnderComposition :=
    { comp_mem f g hf hg := by
        letI : AlgebraicGeometry.IsOpenImmersion f.left := hf
        letI : AlgebraicGeometry.IsOpenImmersion g.left := hg
        exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (f.left ≫ g.left)) }
  have hcompat : P.presheaf (compatibleOpen j k g).ι :=
    (compatibleOpen j k g).isOpenImmersion.presheaf
  have hg : P.presheaf g := by
    letI : P.IsStableUnderBaseChange :=
      { of_isPullback := fun sq h ↦ MorphismProperty.of_isPullback
          (P := @AlgebraicGeometry.IsOpenImmersion) (sq.map (Over.forget S)) h }
    exact MorphismProperty.relative_map
      (show AlgebraicGeometry.IsOpenImmersion (schemeCoborderι i).left from
        inferInstanceAs (AlgebraicGeometry.IsOpenImmersion i.left.coborderRange.ι))
  have hcomp : P.presheaf (homFunctor (ambientMap i ≫ (IsImmersion.coborderRange k).ι)) :=
    Eq.mpr (congrArg (fun m : (compatibleOpen j k g).X ⟶ ofOver X ↦
        P.presheaf (homFunctor m)) (restrictToCompatibleOpen_comp j k g))
      (MorphismProperty.comp_mem P.presheaf (homFunctor (compatibleOpen j k g).ι)
        (homFunctor g) hcompat hg)
  have hc : P.presheaf (IsImmersion.coborderRange k).ι :=
    (IsImmersion.coborderRange k).isOpenImmersion.presheaf
  have hmono : P ≤ MorphismProperty.monomorphisms (Over S) := by
    intro U V f hf
    letI : AlgebraicGeometry.IsOpenImmersion f.left := hf
    exact Over.mono_of_mono_left f
  letI : Mono (homFunctor (IsImmersion.coborderRange k).ι) :=
    MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone hmono _ hc)
  exact ⟨representedProperty_of_comp_mono P (homFunctor (ambientMap i))
    (homFunctor (IsImmersion.coborderRange k).ι) hcomp⟩

/-- Restricting the coborder open inclusion gives an étale map. -/
theorem ambientMap_etale : Etale (ambientMap i) := by
  apply etale_of_representedProperty
  have hle : (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion) (X := S)) ≤
      MorphismProperty.over (@AlgebraicGeometry.Etale) := by
    intro U V f hf
    letI : AlgebraicGeometry.IsOpenImmersion f.left := hf
    exact inferInstanceAs (AlgebraicGeometry.Etale f.left)
  exact MorphismProperty.relative_monotone hle _ (ambientMap_isOpenImmersion i).presheaf

attribute [local instance] ambientMap_etale

/-- The restricted factorization square is cartesian: its top edge is the
identity, and the ambient comparison is a monomorphism. -/
theorem isPullback : IsPullback (ofOverMap (𝟙 Z)) (closedMap i)
    (IsImmersion.liftCoborder (ofOverMap i)) (ambientMap i) := by
  letI := ambientMap_isOpenImmersion i
  letI : IsIso (ofOverMap (𝟙 Z)) := by
    rw [SmallEtaleGlueing.ofOverMap_id]
    infer_instance
  exact IsPullback.of_horiz_isIso_mono (sq i)

/-- A vanishing scalar on the compatible open also vanishes in the original
coborder kernel, since the ambient comparison is an open immersion over `X`. -/
theorem kernelSection_mem (U : smallEtaleSite (compatibleOpen
    (ofOverMap (schemeLiftCoborderOver i)) (ofOverMap i)
      (ofOverMap (schemeCoborderι i))).X)
    (s : (Hom.idealSheaf (closedMap i)).val.obj (op U)) :
    ((idealSectionsIso (closedMap i) (op U)).hom s).val ∈
      LinearMap.ker
        ((SheafOfModules.evaluation (structureSheaf (Hom.coborder (ofOverMap i)))
          (op ((etaleRestriction (ambientMap i)).obj U))).map
          (Hom.idealSheafMap (IsImmersion.liftCoborder (ofOverMap i)))).hom :=
  etaleKernelSection_mem (isPullback i) U s

/-- Transport the literal scalar, retaining its kernel membership. -/
def kernelSection (U : smallEtaleSite (compatibleOpen
    (ofOverMap (schemeLiftCoborderOver i)) (ofOverMap i)
      (ofOverMap (schemeCoborderι i))).X)
    (s : (Hom.idealSheaf (closedMap i)).val.obj (op U)) :
    (Hom.idealSheaf (IsImmersion.liftCoborder (ofOverMap i))).val.obj
      (op ((etaleRestriction (ambientMap i)).obj U)) :=
  (idealSectionsIso (IsImmersion.liftCoborder (ofOverMap i))
      (op ((etaleRestriction (ambientMap i)).obj U))).inv
    ⟨((idealSectionsIso (closedMap i) (op U)).hom s).val, kernelSection_mem i U s⟩

/-- Kernel-section transport is linear and natural. -/
theorem kernelToPullback_laws :
    let F := Hom.idealSheaf (closedMap i)
    let G := (Modules.pullback (ambientMap i)).obj
      (Hom.idealSheaf (IsImmersion.liftCoborder (ofOverMap i)))
    let φ : ∀ U, F.val.obj U → G.val.obj U := fun U s ↦
      pullbackSection (ambientMap i)
        (Hom.idealSheaf (IsImmersion.liftCoborder (ofOverMap i))) U.unop
        (kernelSection i U.unop s)
    (∀ U x y, φ U (x + y) = φ U x + φ U y) ∧
    (∀ U (r : (structureSheaf (compatibleOpen
        (ofOverMap (schemeLiftCoborderOver i)) (ofOverMap i)
          (ofOverMap (schemeCoborderι i))).X).obj.obj U) x,
      φ U (r • x) = r • φ U x) ∧
    (∀ {U V} (h : U ⟶ V) (x : F.val.obj U),
      φ V (F.val.map h x) = G.val.map h (φ U x)) :=
  etaleKernelToPullback_laws (isPullback i)

set_option maxRecDepth 4096 in
/-- The inverse kernel comparison sends a section to the same vanishing scalar. -/
def kernelToPullback : Hom.idealSheaf (closedMap i) ⟶
    (Modules.pullback (ambientMap i)).obj
      (Hom.idealSheaf (IsImmersion.liftCoborder (ofOverMap i))) where
  val :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun s ↦ pullbackSection (ambientMap i)
            (Hom.idealSheaf (IsImmersion.liftCoborder (ofOverMap i))) U.unop
            (kernelSection i U.unop s)
          map_add' := by exact (kernelToPullback_laws i).1 U
          map_smul' := by exact (kernelToPullback_laws i).2.1 U }
      naturality := by
        intro U V h
        ext x
        exact (kernelToPullback_laws i).2.2 h x }

/-- Project the transported kernel section modulo the square of the ideal. -/
def quotientKernelMap : Hom.idealSheaf (closedMap i) ⟶
    (Modules.pullback (ambientMap i)).obj
      (Modules.quotientByIdeal
        (Hom.idealSheafSubobject (IsImmersion.liftCoborder (ofOverMap i)))
        (Hom.idealSheaf (IsImmersion.liftCoborder (ofOverMap i)))) :=
  kernelToPullback i ≫ (Modules.pullback (ambientMap i)).map
    (Modules.quotientByIdeal.π
      (Hom.idealSheafSubobject (IsImmersion.liftCoborder (ofOverMap i)))
      (Hom.idealSheaf (IsImmersion.liftCoborder (ofOverMap i))))

/-- Products of kernel sections vanish in the transported ideal quotient. -/
theorem quotientKernelMap_w :
    Modules.idealAction (Hom.idealSheafSubobject (closedMap i))
        (Hom.idealSheaf (closedMap i)) ≫ quotientKernelMap i = 0 :=
  etaleQuotientKernelMap_w (isPullback i)

/-- The canonical inverse on ideal quotients is cokernel descent of literal kernel
sections, rather than an inverse extracted from `IsIso (idealQuotientMap _)`. -/
def quotientMapInv :
    Modules.quotientByIdeal (Hom.idealSheafSubobject (closedMap i))
        (Hom.idealSheaf (closedMap i)) ⟶
      (Modules.pullback (ambientMap i)).obj
        (Modules.quotientByIdeal
          (Hom.idealSheafSubobject (IsImmersion.liftCoborder (ofOverMap i)))
          (Hom.idealSheaf (IsImmersion.liftCoborder (ofOverMap i)))) :=
  cokernel.desc _ (quotientKernelMap i) (quotientKernelMap_w i)

/-- On ideal generators the descended reverse map is the specified kernel transport. -/
@[reassoc (attr := simp)]
theorem π_quotientMapInv :
    Modules.quotientByIdeal.π (Hom.idealSheafSubobject (closedMap i))
        (Hom.idealSheaf (closedMap i)) ≫ quotientMapInv i = quotientKernelMap i :=
  cokernel.π_desc _ _ _

/-- The factorization quotient map and its kernel descent are mutual inverses. -/
theorem quotientMap_inverse_laws :
    idealQuotientMap (sq i) ≫ quotientMapInv i = 𝟙 _ ∧
      quotientMapInv i ≫ idealQuotientMap (sq i) = 𝟙 _ :=
  etaleQuotientIso_laws (isPullback i)

end Factorization

/-- Changing only the ambient coborder open preserves the ideal quotient.
The inverse is the specified kernel-section construction. -/
theorem instIsIso_idealQuotientMap_restrictedFactorizationSq {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    IsIso (idealQuotientMap (restrictedSq (ofOverCommSq (schemeFactorizationSq i)))) := by
  exact ⟨⟨Factorization.quotientMapInv i,
    (Factorization.quotientMap_inverse_laws i).1,
    (Factorization.quotientMap_inverse_laws i).2⟩⟩

/-- Reverse of `Hom.Conormal.map`, obtained by reversing each comparison in the coborder
compatible-open composite. -/
noncomputable def mapInv {Z X Z' X' : AlgebraicSpace S} {f : Z ⟶ Z'} {i : Z ⟶ X}
    {i' : Z' ⟶ X'} {g : X ⟶ X'} [IsImmersion i] [IsImmersion i'] (sq : CommSq f i i' g)
    [hIso : IsIso (idealQuotientMap (restrictedSq sq))] :
    Hom.conormalSheaf i ⟶ (Modules.pullback f).obj (Hom.conormalSheaf i') :=
  (eqToIso (congrArg Modules.pullback (liftToCompatibleOpen_comp_toCoborder sq))).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder i))
        (Hom.idealSheaf (IsImmersion.liftCoborder i))) ≫
    (Modules.pullbackCompIso (liftToCompatibleOpen sq)
        (compatibleOpenToCoborder i i' g)).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder i))
        (Hom.idealSheaf (IsImmersion.liftCoborder i))) ≫
    (Modules.pullback (liftToCompatibleOpen sq)).map (compatibleOpenQuotientMap sq) ≫
    (Modules.pullback (liftToCompatibleOpen sq)).map
      (inv (idealQuotientMap (restrictedSq sq))) ≫
    (Modules.pullbackCompIso (liftToCompatibleOpen sq)
        (restrictToCompatibleOpen i i' g)).hom.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder i'))
        (Hom.idealSheaf (IsImmersion.liftCoborder i'))) ≫
    (eqToIso (congrArg Modules.pullback (restrictedSq sq).w)).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder i'))
        (Hom.idealSheaf (IsImmersion.liftCoborder i'))) ≫
    (Modules.pullbackCompIso f (IsImmersion.liftCoborder i')).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder i'))
        (Hom.idealSheaf (IsImmersion.liftCoborder i')))

/-- Reverse space-level comparison of conormal sheaves along the coborder factorization. -/
noncomputable def factorizationMapInv {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Hom.conormalSheaf (ofOverMap (schemeLiftCoborderOver i)) ⟶
      Hom.conormalSheaf (ofOverMap i) :=
  let j := ofOverMap (schemeLiftCoborderOver i)
  let k := ofOverMap i
  let g := ofOverMap (schemeCoborderι i)
  let f := ofOverMap (𝟙 Z)
  let sq := ofOverCommSq (schemeFactorizationSq i)
  (eqToIso (congrArg Modules.pullback (liftToCompatibleOpen_comp_toCoborder sq))).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder j))
        (Hom.idealSheaf (IsImmersion.liftCoborder j))) ≫
    (Modules.pullbackCompIso (liftToCompatibleOpen sq)
        (compatibleOpenToCoborder j k g)).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder j))
        (Hom.idealSheaf (IsImmersion.liftCoborder j))) ≫
    (Modules.pullback (liftToCompatibleOpen sq)).map (compatibleOpenQuotientMap sq) ≫
    (Modules.pullback (liftToCompatibleOpen sq)).map
      (Factorization.quotientMapInv i) ≫
    (Modules.pullbackCompIso (liftToCompatibleOpen sq)
        (restrictToCompatibleOpen j k g)).hom.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder k))
        (Hom.idealSheaf (IsImmersion.liftCoborder k))) ≫
    (eqToIso (congrArg Modules.pullback (restrictedSq sq).w)).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder k))
        (Hom.idealSheaf (IsImmersion.liftCoborder k))) ≫
    (Modules.pullbackCompIso f (IsImmersion.liftCoborder k)).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder k))
        (Hom.idealSheaf (IsImmersion.liftCoborder k))) ≫
    (modulesPullbackCongr (SmallEtaleGlueing.ofOverMap_id Z).symm).inv.app
      (Hom.conormalSheaf k) ≫
    (SmallEtaleModuleGlueing.modulesPullbackId (ofOver Z)).hom.app
      (Hom.conormalSheaf k)

/-- The coborder ideal quotient of the closed immersion `ofOverMap (schemeLiftCoborderOver i)`. -/
noncomputable def closedIdealQuotient {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (ofOver (schemeCoborder i)).Modules :=
  Modules.quotientByIdeal
    (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
    (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))

/-- The ideal quotient of the coborder closed immersion is quasi-coherent. -/
theorem closedIdealQuotient_isQuasicoherent {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (closedIdealQuotient i).IsQuasicoherent := sorry

/-- The closed-immersion formula `j^* (I / I²)` for the coborder closed immersion of `i`. -/
noncomputable def closedConormalPullback {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (ofOver Z).Modules :=
  (Modules.pullback (ofOverMap (schemeLiftCoborderOver i))).obj (closedIdealQuotient i)

/-- The pulled coborder kernel of `ofOverMap j` vanishes after mapping to `j_* 𝒪_Z`. -/
private theorem closedPulledIdeal_vanishes {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    IdealSubobject.pullbackMap
          (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
          (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι ≫
        Hom.idealSheafMap (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))) =
      0 :=
  sorry

/-- Comparison of kernel ideals along the coborder open of the closed immersion
`ofOverMap (schemeLiftCoborderOver i)`. -/
noncomputable def closedPulledIdealToIdeal {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.pullback
          (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).obj
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i))) ⟶
      Hom.idealSheaf (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))) :=
  kernel.lift
      (Hom.idealSheafMap (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))))
      (IdealSubobject.pullbackMap
        (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
        (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι)
      (by exact closedPulledIdeal_vanishes i) ≫
    (Hom.idealSheaf_spec (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))).inv

/-- The pulled ideal-sheaf action followed by `closedPulledIdealToIdeal ≫ π` is zero. -/
private theorem closedPulledIdealAction_comp_π {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.pullback
            (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).map
          (Modules.idealAction
            (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
            (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))) ≫
        closedPulledIdealToIdeal i ≫
          Modules.quotientByIdeal.π
            (Hom.idealSheafSubobject
              (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))))
            (Hom.idealSheaf
              (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))) =
      0 :=
  sorry

/-- Restriction of `I / I²` along the coborder open of the closed immersion
`ofOverMap (schemeLiftCoborderOver i)`. -/
noncomputable def closedRestrictQuotient {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.pullback
          (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).obj
        (closedIdealQuotient i) ⟶
      Modules.quotientByIdeal
        (Hom.idealSheafSubobject
          (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))))
        (Hom.idealSheaf
          (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))) :=
  (PreservesCokernel.iso
        (Modules.pullback
          (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι)
        (Modules.idealAction
          (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
          (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i))))).hom ≫
    cokernel.desc
      ((Modules.pullback
            (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).map
        (Modules.idealAction
          (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
          (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))))
      (closedPulledIdealToIdeal i ≫
        Modules.quotientByIdeal.π
          (Hom.idealSheafSubobject
            (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))))
          (Hom.idealSheaf
            (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))))
      (by exact closedPulledIdealAction_comp_π i)

/-- The pulled inclusion of the closed-immersion kernel along the coborder open is a
monomorphism. -/
theorem instMono_closedPulledIdealι {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Mono
      ((Modules.pullback
            (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).map
        (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))) :=
  sorry

/-- The coborder kernel inclusion vanishes on the cokernel of the pulled closed-immersion
kernel inclusion. -/
private theorem closedIdealToPulledIdeal_comp_π {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Hom.idealSheafι (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))) ≫
          Modules.structureModulePullbackInv
            (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι) ≫
        cokernel.π
          ((Modules.pullback
                (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).map
            (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))) =
      0 :=
  sorry

/-- Reverse comparison of kernel ideals along the coborder open. -/
noncomputable def closedIdealToPulledIdeal {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Hom.idealSheaf (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))) ⟶
      (Modules.pullback
          (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).obj
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i))) :=
  @CategoryTheory.Abelian.monoLift _ _ _ _ _
    ((Modules.pullback
          (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).map
      (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i))))
    (instMono_closedPulledIdealι i) _
    (Hom.idealSheafι (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))) ≫
      Modules.structureModulePullbackInv
        (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι)
    (by exact closedIdealToPulledIdeal_comp_π i)

/-- The coborder ideal-sheaf action followed by the reverse kernel comparison and the
pulled quotient projection is zero. -/
private theorem closedRestrictQuotientInv_comp_π {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Modules.idealAction
          (Hom.idealSheafSubobject
            (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))))
          (Hom.idealSheaf
            (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))) ≫
        closedIdealToPulledIdeal i ≫
          (Modules.pullback
              (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).map
            (Modules.quotientByIdeal.π
              (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
              (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))) =
      0 :=
  sorry

/-- Inverse restriction of `I / I²` along the coborder open. -/
noncomputable def closedRestrictQuotientInv {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Modules.quotientByIdeal
        (Hom.idealSheafSubobject
          (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))))
        (Hom.idealSheaf
          (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))) ⟶
      (Modules.pullback
          (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).obj
        (closedIdealQuotient i) :=
  cokernel.desc
      (Modules.idealAction
        (Hom.idealSheafSubobject
          (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i))))
        (Hom.idealSheaf
          (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))))
      (closedIdealToPulledIdeal i ≫
        (Modules.pullback
            (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).map
          (Modules.quotientByIdeal.π
            (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
            (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))))
      (by exact closedRestrictQuotientInv_comp_π i)

/-- Forward unfolding of the space conormal of the coborder closed immersion to
`j^* (I / I²)`. -/
noncomputable def closedUnfold {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Hom.conormalSheaf (ofOverMap (schemeLiftCoborderOver i)) ⟶ closedConormalPullback i :=
  (Modules.pullback
        (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))).map
      (closedRestrictQuotientInv i) ≫
    (Modules.pullbackCompIso
        (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))
        (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).hom.app
      (closedIdealQuotient i) ≫
    (modulesPullbackCongr
        (IsImmersion.liftCoborder_comp (ofOverMap (schemeLiftCoborderOver i)))).hom.app
      (closedIdealQuotient i)

/-- Reverse unfolding from `j^* (I / I²)` to the space conormal of the coborder closed
immersion. -/
noncomputable def closedUnfoldInv {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    closedConormalPullback i ⟶
      Hom.conormalSheaf (ofOverMap (schemeLiftCoborderOver i)) :=
  (modulesPullbackCongr
        (IsImmersion.liftCoborder_comp (ofOverMap (schemeLiftCoborderOver i)))).inv.app
      (closedIdealQuotient i) ≫
    (Modules.pullbackCompIso
        (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))
        (IsImmersion.coborderRange (ofOverMap (schemeLiftCoborderOver i))).ι).inv.app
      (closedIdealQuotient i) ≫
    (Modules.pullback
        (IsImmersion.liftCoborder (ofOverMap (schemeLiftCoborderOver i)))).map
      (closedRestrictQuotient i)

/-- Reverse of `idealCotangentPullbackComparison`, by the scheme owner's explicit
kernel-transport and cotangent-quotient construction. -/
noncomputable def idealCotangentPullbackComparisonInv {Z U : AlgebraicGeometry.Scheme.{u}}
    (j : Z ⟶ U) [AlgebraicGeometry.IsClosedImmersion j] :
    AlgebraicGeometry.Scheme.Hom.conormalSheaf j ⟶
      (AlgebraicGeometry.Scheme.Modules.pullback j).obj
        (AlgebraicGeometry.Scheme.Hom.Conormal.idealCotangentSheaf j) :=
  AlgebraicGeometry.Scheme.Hom.Conormal.idealCotangentPullbackComparisonInv j

/-- Scheme-level coborder comparison from the kernel-cotangent pullback to the conormal
sheaf of the original immersion. -/
noncomputable def schemeCoborderConormalHom {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Scheme.Modules.pullback i.left.liftCoborder).obj
        (Scheme.Hom.Conormal.idealCotangentSheaf i.left.liftCoborder) ⟶
      Scheme.Hom.conormalSheaf i.left :=
  Scheme.Hom.Conormal.idealCotangentPullbackComparison i.left.liftCoborder ≫
    Scheme.Hom.Conormal.factorizationConormalComparisonInv i.left i.left.liftCoborder
      i.left.coborderRange.ι i.left.liftCoborder_ι

/-- Reverse scheme-level coborder comparison. -/
noncomputable def schemeCoborderConormalInv {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Scheme.Hom.conormalSheaf i.left ⟶
      (Scheme.Modules.pullback i.left.liftCoborder).obj
        (Scheme.Hom.Conormal.idealCotangentSheaf i.left.liftCoborder) :=
  Scheme.Hom.Conormal.factorizationConormalComparison i.left i.left.liftCoborder
      i.left.coborderRange.ι i.left.liftCoborder_ι ≫
    idealCotangentPullbackComparisonInv i.left.liftCoborder

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction preserves the ideal-action cokernel of a closed immersion: both
the ideal and its square are quasi-coherent. No assertion is made for arbitrary module cokernels. -/
theorem restrictToSchemeIdealCokernelComparison_isIso {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    IsIso (@cokernelComparison _ _ _ _ _
      (Modules.idealAction (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))) _ _ _
      (Modules.restrictToScheme (schemeCoborder i))
      (Modules.RestrictToScheme.preservesZeroMorphisms (schemeCoborder i)) _ _) := by
  let U := schemeCoborder i
  letI : (Modules.restrictToScheme U).PreservesZeroMorphisms :=
    Modules.RestrictToScheme.preservesZeroMorphisms U
  let j := ofOverMap (schemeLiftCoborderOver i)
  letI : IsClosedImmersion j := by
    constructor
    letI : (MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion)
        (X := S)).IsStableUnderBaseChange :=
      { of_isPullback := fun sq h ↦ MorphismProperty.of_isPullback
          (P := @AlgebraicGeometry.IsClosedImmersion) (sq.map (Over.forget S)) h }
    exact MorphismProperty.relative_map
      (P := MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion))
      (show AlgebraicGeometry.IsClosedImmersion (schemeLiftCoborderOver i).left from
        inferInstance)
  let I := Hom.idealSheafSubobject j
  let M := Hom.idealSheaf j
  let C : RingedSite.ModuleCat.{u} (commRingedSite (ofOver U)) :=
    (Modules.toCommSubobject I : RingedSite.ModuleCat.{u} (commRingedSite (ofOver U)))
  letI : (Modules.ofComm C).IsQuasicoherent := by
    apply (quasiCoherentModuleProperty (ofOver U)).prop_of_iso
      (show I.toModule ≅ Modules.ofComm C from
        { hom := (Subobject.underlyingIso (Modules.toCommArrow I)).inv
          inv := (Subobject.underlyingIso (Modules.toCommArrow I)).hom
          hom_inv_id := (Subobject.underlyingIso (Modules.toCommArrow I)).inv_hom_id
          inv_hom_id := (Subobject.underlyingIso (Modules.toCommArrow I)).hom_inv_id })
    infer_instance
  letI : C.IsQuasicoherent := ‹(Modules.ofComm C).IsQuasicoherent›
  letI : (Modules.toComm M).IsQuasicoherent := (inferInstance : M.IsQuasicoherent)
  let A := Modules.ofComm (CategoryTheory.MonoidalCategory.tensorObj C (Modules.toComm M))
  letI : A.IsQuasicoherent :=
    Modules.isQuasicoherent_tensor C (Modules.toComm M)
  let f' : (⟨A, inferInstance⟩ : QCoh (ofOver U)) ⟶ ⟨M, inferInstance⟩ :=
    ObjectProperty.homMk (Modules.idealAction I M)
  letI : PreservesColimit (parallelPair f' 0) (QCoh.inclusion (ofOver U)) :=
    ObjectProperty.preservesCokernels_ι (quasiCoherentModuleProperty (ofOver U)) f'
  letI : IsIso (cokernelComparison f' (QCoh.inclusion (ofOver U))) := inferInstance
  letI : (QCoh.restrictToScheme U).IsEquivalence :=
    (QCoh.schemeComparisonEquivalence U).isEquivalence_functor
  letI : PreservesColimit (parallelPair f' 0)
      (QCoh.inclusion (ofOver U) ⋙ Modules.restrictToScheme U) := by
    change PreservesColimit (parallelPair f' 0)
      (QCoh.restrictToScheme U ⋙ Scheme.QCoh.inclusion U.left)
    infer_instance
  have fac : cokernelComparison (Modules.idealAction I M) (Modules.restrictToScheme U) ≫
      (Modules.restrictToScheme U).map
        (cokernelComparison f' (QCoh.inclusion (ofOver U))) =
      cokernelComparison f' (QCoh.inclusion (ofOver U) ⋙ Modules.restrictToScheme U) := by
    exact cokernelComparison_map_desc (Modules.idealAction I M) (Modules.restrictToScheme U)
      (by
        change (QCoh.inclusion (ofOver U)).map f' ≫
          (QCoh.inclusion (ofOver U)).map (cokernel.π f') = 0
        rw [← Functor.map_comp, cokernel.condition, Functor.map_zero])
  letI : IsIso ((Modules.restrictToScheme U).map
      (cokernelComparison f' (QCoh.inclusion (ofOver U)))) :=
    Functor.map_isIso (Modules.restrictToScheme U) _
  exact IsIso.of_isIso_fac_right fac

/-- The canonical structure-algebra map presenting the scheme coborder kernel ideal. -/
noncomputable abbrev schemeCoborderUnitToPushforward {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :=
  SheafOfModules.RingedSite.KernelIdeal.map
    (RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom)

/-- Restriction of the space unit to the coborder scheme, inverse to its coefficient map. -/
noncomputable def restrictToSchemeUnitHom {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.restrictToScheme (schemeCoborder i)).obj
        (SheafOfModules.unit (structureSheaf (ofOver (schemeCoborder i)))) ⟶
      SheafOfModules.unit (schemeCoborder i).left.ringCatSheaf :=
  Modules.RestrictToScheme.unitMapInv (schemeCoborder i)

/-- The categorical kernel and its chosen kernel-subobject representative agree canonically. -/
noncomputable def schemeCoborderKernelIso {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    kernel (schemeCoborderUnitToPushforward i) ≅
      RingedSpace.Hom.kernelIdealSheaf i.left.liftCoborder.toShHom :=
  (kernelSubobjectIso (schemeCoborderUnitToPushforward i)).symm

/-- The restricted coborder kernel action followed by the scheme structure map vanishes. -/
private theorem restrictedClosedIdeal_comp_unit {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.restrictToScheme (schemeCoborder i)).map
          (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i))) ≫
        restrictToSchemeUnitHom i ≫ schemeCoborderUnitToPushforward i =
      0 :=
  sorry

/-- Comparison of the restricted coborder kernel ideal with the scheme kernel ideal. -/
noncomputable def restrictedClosedIdealHom {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.restrictToScheme (schemeCoborder i)).obj
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i))) ⟶
      kernel (schemeCoborderUnitToPushforward i) :=
  kernel.lift (schemeCoborderUnitToPushforward i)
    ((Modules.restrictToScheme (schemeCoborder i)).map
        (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i))) ≫
      restrictToSchemeUnitHom i)
    (by exact restrictedClosedIdeal_comp_unit i)

/-- The restricted coborder ideal action followed by the kernel-cotangent map vanishes. -/
private theorem restrictedClosedIdealAction_comp_cotangent {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.restrictToScheme (schemeCoborder i)).map
          (Modules.idealAction
            (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
            (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))) ≫
        restrictedClosedIdealHom i ≫
          (schemeCoborderKernelIso i).hom ≫
            Scheme.Hom.Conormal.idealToCotangent i.left.liftCoborder =
      0 :=
  sorry

/-- Comparison of the restricted coborder `I / I²` with the scheme kernel-cotangent sheaf,
using the `restrictToScheme` module-pushforward composite. -/
noncomputable def restrictedClosedIdealQuotientHom {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.restrictToScheme (schemeCoborder i)).obj (closedIdealQuotient i) ⟶
      Scheme.Hom.Conormal.idealCotangentSheaf i.left.liftCoborder :=
  (@asIso _ _ _ _ (@cokernelComparison _ _ _ _ _
      (Modules.idealAction
        (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))) _ _ _
      (Modules.restrictToScheme (schemeCoborder i))
      (Modules.RestrictToScheme.preservesZeroMorphisms (schemeCoborder i)) _ _)
      (by exact restrictToSchemeIdealCokernelComparison_isIso i)).inv ≫
    cokernel.desc
      ((Modules.restrictToScheme (schemeCoborder i)).map
        (Modules.idealAction
          (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
          (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))))
      (restrictedClosedIdealHom i ≫
        (schemeCoborderKernelIso i).hom ≫
          Scheme.Hom.Conormal.idealToCotangent i.left.liftCoborder)
      (by exact restrictedClosedIdealAction_comp_cotangent i)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction preserves the monomorphism defining the coborder ideal. -/
theorem restrictedClosedIdealι_mono {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Mono ((Modules.restrictToScheme (schemeCoborder i)).map
      (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))) := by
  constructor
  intro M a b hab
  ext V x
  let j := ofOverMap (schemeLiftCoborderOver i)
  have hm : Mono ((SheafOfModules.evaluation
      (structureSheaf (ofOver (schemeCoborder i)))
      (op (Modules.RestrictToScheme.siteObject (schemeCoborder i) V))).map
        (Hom.idealSheafι j)) := inferInstance
  apply (ModuleCat.mono_iff_injective _).mp hm
  exact congrArg (fun k ↦ (k.val.app (op V)).hom x) hab

/-- Transport the scheme kernel ideal into the restricted étale kernel by its inclusion. -/
theorem schemeClosedIdeal_section_mem {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (x : (RingedSpace.Hom.kernelIdealSheaf i.left.liftCoborder.toShHom).val.obj V) :
    (((RingedSpace.Hom.kernelIdealι i.left.liftCoborder.toShHom ≫
      Modules.RestrictToScheme.unitMap (schemeCoborder i)).val.app V).hom x) ∈
      LinearMap.range (((Modules.restrictToScheme (schemeCoborder i)).map
        (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))).val.app V).hom := by
  sorry

/-- The scheme kernel inclusion, transported to the restricted structure module, lands
in the restricted ideal. This is a kernel statement, not an existence choice of an inverse. -/
theorem schemeClosedIdeal_comp_cokernel {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (RingedSpace.Hom.kernelIdealι i.left.liftCoborder.toShHom ≫
        Modules.RestrictToScheme.unitMap (schemeCoborder i)) ≫
      cokernel.π ((Modules.restrictToScheme (schemeCoborder i)).map
        (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))) = 0 := by
  let m := (Modules.restrictToScheme (schemeCoborder i)).map
    (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))
  let f := RingedSpace.Hom.kernelIdealι i.left.liftCoborder.toShHom ≫
    Modules.RestrictToScheme.unitMap (schemeCoborder i)
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext x
  obtain ⟨y, hy⟩ := schemeClosedIdeal_section_mem i V x
  change (cokernel.π m).val.app V (f.val.app V x) = 0
  rw [← hy]
  exact congrArg (fun k ↦ (k.val.app V).hom y) (cokernel.condition m)

/-- Transport the scheme kernel ideal into the restricted étale kernel by its inclusion.  The
sectionwise formula is explicit; the only remaining obligation is the (Prop-valued) fact that
the displayed ambient section lies in the image of the restricted ideal inclusion. -/
noncomputable def schemeClosedIdealToRestricted {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    RingedSpace.Hom.kernelIdealSheaf i.left.liftCoborder.toShHom ⟶
      (Modules.restrictToScheme (schemeCoborder i)).obj
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i))) :=
  let m :=
    ((Modules.restrictToScheme (schemeCoborder i)).map
      (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i))))
  let f :=
    (RingedSpace.Hom.kernelIdealι i.left.liftCoborder.toShHom ≫
      Modules.RestrictToScheme.unitMap (schemeCoborder i))
  letI : Mono ((Modules.restrictToScheme (schemeCoborder i)).map
      (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))) :=
    restrictedClosedIdealι_mono i
  let G : CategoryTheory.Subobject
      ((Modules.restrictToScheme (schemeCoborder i)).obj
        (SheafOfModules.unit (ofOver (schemeCoborder i)).structureSheaf)) :=
    CategoryTheory.Subobject.mk m
  let t : ∀ V, (RingedSpace.Hom.kernelIdealSheaf i.left.liftCoborder.toShHom).val.obj V →
      (CategoryTheory.Subobject.underlying.obj G).val.obj V :=
    fun V x ↦
      ((SheafOfModules.Subobject.sectionsIso G V).inv
          ⟨(f.val.app V).hom x, by
            change (f.val.app V).hom x ∈ LinearMap.range (G.arrow.val.app V).hom
            obtain ⟨y, hy⟩ := schemeClosedIdeal_section_mem i V x
            refine ⟨((CategoryTheory.Subobject.underlyingIso m).inv.val.app V).hom y, ?_⟩
            have h := ConcreteCategory.congr_hom
              (congrArg (fun k ↦ k.val.app V)
                (CategoryTheory.Subobject.underlyingIso_arrow m)) y
            change (G.arrow.val.app V).hom
                (((CategoryTheory.Subobject.underlyingIso m).inv.val.app V).hom y) = _
            exact h.trans hy⟩)
  (SheafOfModules.Subobject.homOfSectionLifts G f t (by
    intro V x
    change (G.arrow.val.app V)
        ((SheafOfModules.Subobject.sectionsIso G V).inv _) = _
    exact SheafOfModules.Subobject.sectionsIso_inv_inclusion G V _)) ≫
    (CategoryTheory.Subobject.underlyingIso m).hom

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of a scheme kernel section recovers its ambient section under the
actual restricted ideal inclusion. -/
@[reassoc]
theorem schemeClosedIdealToRestricted_inclusion {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    schemeClosedIdealToRestricted i ≫
        (Modules.restrictToScheme (schemeCoborder i)).map
          (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i))) =
      RingedSpace.Hom.kernelIdealι i.left.liftCoborder.toShHom ≫
        Modules.RestrictToScheme.unitMap (schemeCoborder i) := by
  unfold schemeClosedIdealToRestricted
  rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  exact SheafOfModules.Subobject.homOfSectionLifts_arrow _ _ _ _

/-- The inclusion formula evaluated on a specified scheme kernel section. -/
theorem schemeClosedIdealToRestricted_inclusion_app {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (x : (RingedSpace.Hom.kernelIdealSheaf i.left.liftCoborder.toShHom).val.obj V) :
    (((Modules.restrictToScheme (schemeCoborder i)).map
      (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))).val.app V).hom
        ((schemeClosedIdealToRestricted i).val.app V x) =
      ((Modules.RestrictToScheme.unitMap (schemeCoborder i)).val.app V).hom
        ((RingedSpace.Hom.kernelIdealι i.left.liftCoborder.toShHom).val.app V x) :=
  congrArg (fun k ↦ (k.val.app V).hom x) (schemeClosedIdealToRestricted_inclusion i)

/-- Kernel transport commutes with restriction before taking the ideal quotient. -/
theorem schemeClosedIdealToRestricted_naturality {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {V W : (Opens (schemeCoborder i).left)ᵒᵖ} (a : V ⟶ W)
    (x : (RingedSpace.Hom.kernelIdealSheaf i.left.liftCoborder.toShHom).val.obj V) :
    (schemeClosedIdealToRestricted i).val.app W
        ((RingedSpace.Hom.kernelIdealSheaf i.left.liftCoborder.toShHom).val.map a x) =
      (((Modules.restrictToScheme (schemeCoborder i)).obj
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))).val.map a)
          ((schemeClosedIdealToRestricted i).val.app V x) :=
  PresheafOfModules.naturality_apply (schemeClosedIdealToRestricted i).val a x

/-- Transport a literal kernel element in scheme Γ coordinates to the actual
restricted étale ideal, before passing modulo the ideal square. -/
noncomputable def schemeKernelSectionToRestricted {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] (V : (Opens (schemeCoborder i).left)ᵒᵖ) :
    conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V →ₗ[(schemeCoborder i).left.sheaf.obj.obj V]
      ((Modules.restrictToScheme (schemeCoborder i)).obj
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))).val.obj V :=
  ((schemeClosedIdealToRestricted i).val.app V).hom.comp
    (KernelIdeal.sectionsIso
      (RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom) V).inv.hom

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Γ coordinate of a transported kernel element is the same ambient scalar,
through the fixed coefficient comparison. -/
theorem schemeKernelSectionToRestricted_inclusion {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    (((Modules.restrictToScheme (schemeCoborder i)).map
      (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))).val.app V).hom
        (schemeKernelSectionToRestricted i V x) =
      ((Modules.RestrictToScheme.unitMap (schemeCoborder i)).val.app V).hom
        (x : (schemeCoborder i).left.sheaf.obj.obj V) := by
  let π := RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom
  have hx : KernelIdeal.ιApp π V ((KernelIdeal.sectionsIso π V).inv x) = x := by
    exact (KernelIdeal.sectionsIso_hom_coe π V
      ((KernelIdeal.sectionsIso π V).inv x)).symm.trans
        (congrArg Subtype.val
          (ConcreteCategory.congr_hom (KernelIdeal.sectionsIso π V).inv_hom_id x))
  exact (schemeClosedIdealToRestricted_inclusion_app i V
    ((KernelIdeal.sectionsIso π V).inv x)).trans
      (congrArg ((Modules.RestrictToScheme.unitMap (schemeCoborder i)).val.app V) hx)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting a literal scheme Γ kernel element agrees with restricting its
transport to the étale ideal. -/
theorem schemeKernelSectionToRestricted_naturality {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {V W : (Opens (schemeCoborder i).left)ᵒᵖ} (a : V ⟶ W)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    schemeKernelSectionToRestricted i W
        ⟨((schemeCoborder i).left.sheaf.obj.map a).hom x,
          conormalIdeal_le_comap _ a x.2⟩ =
      (((Modules.restrictToScheme (schemeCoborder i)).obj
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))).val.map a)
          (schemeKernelSectionToRestricted i V x) := by
  let π := RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom
  have hι (U : (Opens (schemeCoborder i).left)ᵒᵖ)
      (y : conormalIdeal π U) :
      KernelIdeal.ιApp π U ((KernelIdeal.sectionsIso π U).inv y) = y := by
    exact (KernelIdeal.sectionsIso_hom_coe π U
      ((KernelIdeal.sectionsIso π U).inv y)).symm.trans
        (congrArg Subtype.val
          (ConcreteCategory.congr_hom (KernelIdeal.sectionsIso π U).inv_hom_id y))
  have hn :
      (KernelIdeal.sectionsIso π W).inv
          ⟨((schemeCoborder i).left.sheaf.obj.map a).hom x,
            conormalIdeal_le_comap _ a x.2⟩ =
        ((KernelIdeal.sheaf π).val.map a) ((KernelIdeal.sectionsIso π V).inv x) := by
    apply KernelIdeal.ιApp_injective π W
    rw [hι]
    exact (congrArg (fun y ↦ ((schemeCoborder i).left.sheaf.obj.map a).hom y)
      (hι V x)).symm.trans
        (ConcreteCategory.congr_hom ((KernelIdeal.ι π).val.naturality a)
          ((KernelIdeal.sectionsIso π V).inv x)).symm
  change (schemeClosedIdealToRestricted i).val.app W
      ((KernelIdeal.sectionsIso π W).inv _) = _
  rw [hn]
  exact schemeClosedIdealToRestricted_naturality i a _

/-- Multiplication by a specified scheme coefficient is computed by the fixed
linear kernel transport. The coefficient ring is the actual scheme section ring. -/
theorem schemeKernelSectionToRestricted_smul {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (r : (schemeCoborder i).left.sheaf.obj.obj V)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    schemeKernelSectionToRestricted i V (r • x) =
      r • schemeKernelSectionToRestricted i V x :=
  (schemeKernelSectionToRestricted i V).map_smul r x

/-- The inclusion of a scalar multiple of a transported Γ kernel coordinate.
This is the app of the linear transport and its inclusion formula. -/
theorem schemeKernelSectionToRestricted_inclusion_smul {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (r : (schemeCoborder i).left.sheaf.obj.obj V)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    (((Modules.restrictToScheme (schemeCoborder i)).map
      (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))).val.app V).hom
        (schemeKernelSectionToRestricted i V (r • x)) =
      ((Modules.RestrictToScheme.unitMap (schemeCoborder i)).val.app V).hom
        (r * (x : (schemeCoborder i).left.sheaf.obj.obj V)) := by
  exact schemeKernelSectionToRestricted_inclusion i V (r • x)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed comparison from the restricted ideal to the scheme kernel
commutes with the actual ideal inclusions, before evaluating on sections. -/
@[reassoc]
theorem restrictedClosedIdealHom_inclusion {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    restrictedClosedIdealHom i ≫ (schemeCoborderKernelIso i).hom ≫
        RingedSpace.Hom.kernelIdealι i.left.liftCoborder.toShHom =
      (Modules.restrictToScheme (schemeCoborder i)).map
        (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i))) ≫
      restrictToSchemeUnitHom i := by
  change restrictedClosedIdealHom i ≫
    (kernelSubobjectIso (schemeCoborderUnitToPushforward i)).inv ≫
      (kernelSubobject (schemeCoborderUnitToPushforward i)).arrow = _
  rw [kernelSubobject_arrow', restrictedClosedIdealHom, kernel.lift_ι]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Read a restricted ideal section in literal scheme Γ kernel coordinates.
This uses the fixed kernel lift and its canonical kernel-subobject comparison;
no representative or inverse is selected by an existence statement. -/
def restrictedIdealToSchemeKernelSection {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (V : (Opens (schemeCoborder i).left)ᵒᵖ) :
    ((Modules.restrictToScheme (schemeCoborder i)).obj
      (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))).val.obj V
      →ₗ[(schemeCoborder i).left.sheaf.obj.obj V]
    conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V :=
  (KernelIdeal.sectionsIso
    (RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom) V).hom.hom.comp
      ((restrictedClosedIdealHom i ≫ (schemeCoborderKernelIso i).hom).val.app V).hom

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The literal Γ coordinate of a recovered ideal section is its actual
inclusion, transported by the fixed scheme coefficient map. -/
theorem restrictedIdealToSchemeKernelSection_coe {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (s : ((Modules.restrictToScheme (schemeCoborder i)).obj
      (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))).val.obj V) :
    (restrictedIdealToSchemeKernelSection i V s :
      (schemeCoborder i).left.sheaf.obj.obj V) =
      (restrictToSchemeUnitHom i).val.app V
        (((Modules.restrictToScheme (schemeCoborder i)).map
          (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))).val.app V s) := by
  let π := RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom
  let y : (KernelIdeal.sheaf π).val.obj V :=
    (restrictedClosedIdealHom i ≫ (schemeCoborderKernelIso i).hom).val.app V s
  change ((KernelIdeal.sectionsIso π V).hom y :
    (schemeCoborder i).left.sheaf.obj.obj V) = _
  exact (KernelIdeal.sectionsIso_hom_coe π V y).trans
    (congrArg (fun k ↦ k.val.app V s) (restrictedClosedIdealHom_inclusion i))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Returning the actual scheme Γ kernel coordinate to the restricted ideal
recovers the original section. The proof uses the monic ideal inclusion. -/
theorem schemeKernelSectionToRestricted_recovered {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (s : ((Modules.restrictToScheme (schemeCoborder i)).obj
      (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))).val.obj V) :
    schemeKernelSectionToRestricted i V (restrictedIdealToSchemeKernelSection i V s) = s := by
  let m := (Modules.restrictToScheme (schemeCoborder i)).map
    (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))
  letI : Mono m := restrictedClosedIdealι_mono i
  have hm : Mono ((SheafOfModules.evaluation _ V).map m) := inferInstance
  apply (ModuleCat.mono_iff_injective _).mp hm
  change m.val.app V (schemeKernelSectionToRestricted i V _) = m.val.app V s
  rw [schemeKernelSectionToRestricted_inclusion, restrictedIdealToSchemeKernelSection_coe]
  exact congrArg (fun k ↦ k.val.app V (m.val.app V s))
    (Modules.RestrictToScheme.unitMapInv_unitMap (schemeCoborder i))

/-- Kernel sections map to their classes in the restricted étale ideal quotient. -/
noncomputable def schemeClosedIdealToQuotient {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] (V : (Opens (schemeCoborder i).left)ᵒᵖ) :
    conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V →ₗ[(schemeCoborder i).left.sheaf.obj.obj V]
      ((Modules.restrictToScheme (schemeCoborder i)).obj (closedIdealQuotient i)).val.obj V :=
  (((schemeClosedIdealToRestricted i ≫
    (Modules.restrictToScheme (schemeCoborder i)).map
      (Modules.quotientByIdeal.π
        (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i))))).val.app V).hom).comp
    (KernelIdeal.sectionsIso
      (RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom) V).inv.hom

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Products of kernel sections vanish in the restricted ideal quotient. -/
theorem schemeClosedIdealToQuotient_mul {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    ∀ V (x y : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V), schemeClosedIdealToQuotient i V (x * y) = 0 := by
  intro V x y
  let U := schemeCoborder i
  let j := ofOverMap (schemeLiftCoborderOver i)
  let I := Hom.idealSheafSubobject j
  let F := closedIdealQuotient i
  let W := op (Modules.RestrictToScheme.siteObject U V.unop)
  let π := RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom
  let s := (KernelIdeal.sectionsIso π V).inv x
  have hs : KernelIdeal.ιApp π V s = (x : U.left.sheaf.obj.obj V) := by
    exact (KernelIdeal.sectionsIso_hom_coe π V s).symm.trans
      (congrArg Subtype.val (ConcreteCategory.congr_hom
        (KernelIdeal.sectionsIso π V).inv_hom_id x))
  obtain ⟨z, hz⟩ := schemeClosedIdeal_section_mem i V s
  let r := (Modules.RestrictToScheme.unitMap U).val.app V (x : U.left.sheaf.obj.obj V)
  have hr : r ∈ IdealSheaf.sections (Modules.toCommSubobject I) W := by
    change r ∈ LinearMap.range
      (SheafOfModules.Subobject.inclusionApp (Modules.toCommSubobject I) W).hom
    refine ⟨(Subobject.underlyingIso (Modules.toCommArrow I)).inv.val.app W z, ?_⟩
    have h := congrArg (fun f ↦ (f.val.app W).hom z)
      (Subobject.underlyingIso_arrow (Modules.toCommArrow I))
    apply h.trans
    change (Modules.toCommArrow I).val.app W z =
      (Modules.RestrictToScheme.unitMap U).val.app V (KernelIdeal.ιApp π V s) at hz
    rw [hs] at hz
    exact hz
  have hF : Modules.idealAction I F = 0 :=
    Modules.idealAction_quotientByIdeal_eq_zero I (Hom.idealSheaf j)
  change schemeClosedIdealToQuotient i V ((x : U.left.sheaf.obj.obj V) • y) = 0
  rw [map_smul]
  exact Modules.idealAction_sections_smul_eq_zero I F hF W r hr
    (schemeClosedIdealToQuotient i V y)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Kernel-section transport commutes with restriction on the scheme. -/
theorem schemeClosedIdealToQuotient_naturality {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {V W : (Opens (schemeCoborder i).left)ᵒᵖ} (a : V ⟶ W)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    schemeClosedIdealToQuotient i W
        ⟨((schemeCoborder i).left.sheaf.obj.map a).hom x,
          conormalIdeal_le_comap _ a x.2⟩ =
      (((Modules.restrictToScheme (schemeCoborder i)).obj
        (closedIdealQuotient i)).val.map a) (schemeClosedIdealToQuotient i V x) := by
  let π := RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom
  have hι (U : (Opens (schemeCoborder i).left)ᵒᵖ)
      (y : conormalIdeal π U) :
      KernelIdeal.ιApp π U ((KernelIdeal.sectionsIso π U).inv y) = y := by
    exact (KernelIdeal.sectionsIso_hom_coe π U
      ((KernelIdeal.sectionsIso π U).inv y)).symm.trans
        (congrArg Subtype.val
          (ConcreteCategory.congr_hom (KernelIdeal.sectionsIso π U).inv_hom_id y))
  have hn :
      (KernelIdeal.sectionsIso π W).inv
          ⟨((schemeCoborder i).left.sheaf.obj.map a).hom x,
            conormalIdeal_le_comap _ a x.2⟩ =
        ((KernelIdeal.sheaf π).val.map a) ((KernelIdeal.sectionsIso π V).inv x) := by
    apply KernelIdeal.ιApp_injective π W
    rw [hι]
    exact (congrArg (fun y ↦ ((schemeCoborder i).left.sheaf.obj.map a).hom y)
      (hι V x)).symm.trans
        (ConcreteCategory.congr_hom ((KernelIdeal.ι π).val.naturality a)
          ((KernelIdeal.sectionsIso π V).inv x)).symm
  let f := schemeClosedIdealToRestricted i ≫
    (Modules.restrictToScheme (schemeCoborder i)).map
      (Modules.quotientByIdeal.π
        (Hom.idealSheafSubobject (ofOverMap (schemeLiftCoborderOver i)))
        (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i))))
  change (f.val.app W).hom ((KernelIdeal.sectionsIso π W).inv _) =
    (((Modules.restrictToScheme (schemeCoborder i)).obj
      (closedIdealQuotient i)).val.map a) ((f.val.app V).hom
        ((KernelIdeal.sectionsIso π V).inv x))
  rw [hn]
  exact ConcreteCategory.congr_hom (f.val.naturality a) _

/-- The kernel-section transport kills products and commutes with restriction. -/
theorem schemeClosedIdealToQuotient_laws {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (∀ V (x y : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V), schemeClosedIdealToQuotient i V (x * y) = 0) ∧
    (∀ {V W : (Opens (schemeCoborder i).left)ᵒᵖ} (a : V ⟶ W)
      (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
        i.left.liftCoborder.toShHom) V),
      schemeClosedIdealToQuotient i W
          ⟨((schemeCoborder i).left.sheaf.obj.map a).hom x,
            conormalIdeal_le_comap _ a x.2⟩ =
        (((Modules.restrictToScheme (schemeCoborder i)).obj
          (closedIdealQuotient i)).val.map a) (schemeClosedIdealToQuotient i V x)) :=
  ⟨schemeClosedIdealToQuotient_mul i, schemeClosedIdealToQuotient_naturality i⟩

noncomputable def restrictedClosedIdealQuotientInvApp {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] (V : (Opens (schemeCoborder i).left)ᵒᵖ) :
    conormalObj (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V ⟶
      ((Modules.restrictToScheme (schemeCoborder i)).obj (closedIdealQuotient i)).val.obj V :=
  ConcreteCategory.ofHom
    (Ideal.Cotangent.lift (schemeClosedIdealToQuotient i V)
      ((schemeClosedIdealToQuotient_laws i).1 V))

set_option maxHeartbeats 2000000 in
noncomputable def restrictedClosedIdealQuotientInvPresheaf {Z X : Over S}
    (i : Z ⟶ X) [AlgebraicGeometry.IsImmersion i.left] :
    conormalPresheaf (J := Opens.grothendieckTopology (schemeCoborder i).left)
      (RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom) ⟶
      ((Modules.restrictToScheme (schemeCoborder i)).obj (closedIdealQuotient i)).val where
  app := restrictedClosedIdealQuotientInvApp i
  naturality := by
    intro V W a
    ext x
    obtain ⟨x, rfl⟩ := (conormalIdeal
      (RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom) V).toCotangent_surjective x
    change restrictedClosedIdealQuotientInvApp i W (conormalRestriction _ a
      ((conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
        i.left.liftCoborder.toShHom) V).toCotangent x)) = _
    exact (congrArg (fun y ↦ restrictedClosedIdealQuotientInvApp i W y)
      (conormalRestriction_toCotangent
        (RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom) a x)).trans
      (schemeClosedIdealToQuotient_naturality i a x)

/-- Reverse comparison by transporting kernel sections, descending modulo products,
and sheafifying. Its data does not use invertibility of the forward comparison. -/
noncomputable def restrictedClosedIdealQuotientInv {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Scheme.Hom.Conormal.idealCotangentSheaf i.left.liftCoborder ⟶
      (Modules.restrictToScheme (schemeCoborder i)).obj (closedIdealQuotient i) :=
  ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (schemeCoborder i).left.ringCatSheaf.obj)).homEquiv _ _).symm
    (restrictedClosedIdealQuotientInvPresheaf i)

/-- The explicit quotient comparison is inverse to the forward comparison. -/
theorem restrictedClosedIdealQuotient_inverse_laws {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    restrictedClosedIdealQuotientHom i ≫ restrictedClosedIdealQuotientInv i = 𝟙 _ ∧
    restrictedClosedIdealQuotientInv i ≫ restrictedClosedIdealQuotientHom i = 𝟙 _ :=
  sorry

/-- The restricted coborder `I / I²` comparison is an isomorphism. -/
theorem restrictedClosedIdealQuotientHom_isIso {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    IsIso (restrictedClosedIdealQuotientHom i) := by
  exact ⟨⟨restrictedClosedIdealQuotientInv i,
    (restrictedClosedIdealQuotient_inverse_laws i).1,
    (restrictedClosedIdealQuotient_inverse_laws i).2⟩⟩

/-- Forward comparison from the restricted `j^* (I / I²)` to the scheme kernel-cotangent
pullback. -/
noncomputable def restrictedClosedConormalHom {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.restrictToScheme Z).obj (closedConormalPullback i) ⟶
      (Scheme.Modules.pullback i.left.liftCoborder).obj
        (Scheme.Hom.Conormal.idealCotangentSheaf i.left.liftCoborder) :=
  (@Modules.RestrictToScheme.restrictPullbackIso S Z (schemeCoborder i)
      (schemeLiftCoborderOver i) (closedIdealQuotient i) (closedIdealQuotient_isQuasicoherent i)).hom ≫
    (Scheme.Modules.pullback i.left.liftCoborder).map (restrictedClosedIdealQuotientHom i)

/-- Reverse comparison from the scheme kernel-cotangent pullback to the restricted
`j^* (I / I²)`. -/
noncomputable def restrictedClosedConormalInv {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Scheme.Modules.pullback i.left.liftCoborder).obj
        (Scheme.Hom.Conormal.idealCotangentSheaf i.left.liftCoborder) ⟶
      (Modules.restrictToScheme Z).obj (closedConormalPullback i) :=
  (Scheme.Modules.pullback i.left.liftCoborder).map (restrictedClosedIdealQuotientInv i) ≫
    (@Modules.RestrictToScheme.restrictPullbackIso S Z (schemeCoborder i)
      (schemeLiftCoborderOver i) (closedIdealQuotient i) (closedIdealQuotient_isQuasicoherent i)).inv

/-- Forward comparison from the restricted algebraic-space conormal sheaf to
`Scheme.Hom.conormalSheaf`, as the coborder `I / I²` composite of `factorizationMap`,
`closedUnfold`, the restrict/pullback identification, and
`factorizationConormalComparisonInv`. -/
noncomputable def restrictToSchemeIsoHom {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.restrictToScheme Z).obj (Hom.conormalSheaf (ofOverMap i)) ⟶
      Scheme.Hom.conormalSheaf i.left :=
  (Modules.restrictToScheme Z).map (factorizationMap i) ≫
    (Modules.restrictToScheme Z).map (closedUnfold i) ≫
    restrictedClosedConormalHom i ≫
    schemeCoborderConormalHom i

/-- Reverse comparison from `Scheme.Hom.conormalSheaf` to the restricted algebraic-space
conormal sheaf. -/
noncomputable def restrictToSchemeIsoInv {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    Scheme.Hom.conormalSheaf i.left ⟶
      (Modules.restrictToScheme Z).obj (Hom.conormalSheaf (ofOverMap i)) :=
  schemeCoborderConormalInv i ≫
    restrictedClosedConormalInv i ≫
    (Modules.restrictToScheme Z).map (closedUnfoldInv i) ≫
    (Modules.restrictToScheme Z).map (factorizationMapInv i)

/-- The constructed scheme comparison maps are mutual inverses. -/
theorem restrictToSchemeIso_inverse_laws {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    restrictToSchemeIsoHom i ≫ restrictToSchemeIsoInv i = 𝟙 _ ∧
      restrictToSchemeIsoInv i ≫ restrictToSchemeIsoHom i = 𝟙 _ := sorry

/-- Restriction of the algebraic-space conormal sheaf of an immersion of schemes over `S`
identifies with `Scheme.Hom.conormalSheaf`. -/
noncomputable def restrictToSchemeIso {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (Modules.restrictToScheme Z).obj (Hom.conormalSheaf (ofOverMap i)) ≅
      Scheme.Hom.conormalSheaf i.left :=
  { hom := restrictToSchemeIsoHom i
    inv := restrictToSchemeIsoInv i
    hom_inv_id := (restrictToSchemeIso_inverse_laws i).1
    inv_hom_id := (restrictToSchemeIso_inverse_laws i).2 }

/-- The forward component of `restrictToSchemeIso` is the constructed coborder comparison. -/
theorem restrictToSchemeIso_hom {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (restrictToSchemeIso i).hom = restrictToSchemeIsoHom i :=
  rfl

/-- The inverse component of `restrictToSchemeIso` is the constructed reverse coborder
comparison. -/
theorem restrictToSchemeIso_inv {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (restrictToSchemeIso i).inv = restrictToSchemeIsoInv i :=
  rfl

/-- The restriction identification is the constructed coborder composite in both directions. -/
theorem restrictToSchemeIso_spec {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    (restrictToSchemeIso i).hom = restrictToSchemeIsoHom i ∧
      (restrictToSchemeIso i).inv = restrictToSchemeIsoInv i :=
  ⟨rfl, rfl⟩

/-- Pullback of an algebraic-space conormal sheaf, then restriction to the underlying
scheme, identifies with restriction followed by scheme-level module pullback. -/
noncomputable def pullbackRestrictIso {Z Z' X' : Over S} (f : Z ⟶ Z') (i' : Z' ⟶ X')
    [AlgebraicGeometry.IsImmersion i'.left] :
    (Modules.restrictToScheme Z).obj
        ((Modules.pullback (ofOverMap f)).obj (Hom.conormalSheaf (ofOverMap i'))) ≅
      (Scheme.Modules.pullback f.left).obj (Scheme.Hom.conormalSheaf i'.left) :=
  (@Modules.RestrictToScheme.restrictPullbackIso S Z Z' f
      (Hom.conormalSheaf (ofOverMap i')) (Hom.conormalSheaf_isQuasicoherent (ofOverMap i'))) ≪≫
    (Scheme.Modules.pullback f.left).mapIso (restrictToSchemeIso i')

/-- The pullback-restriction comparison is the restrict/pullback interchange followed by
`restrictToSchemeIso`. -/
theorem pullbackRestrictIso_spec {Z Z' X' : Over S} (f : Z ⟶ Z') (i' : Z' ⟶ X')
    [AlgebraicGeometry.IsImmersion i'.left] :
    pullbackRestrictIso f i' =
      (@Modules.RestrictToScheme.restrictPullbackIso S Z Z' f
      (Hom.conormalSheaf (ofOverMap i')) (Hom.conormalSheaf_isQuasicoherent (ofOverMap i'))) ≪≫
        (Scheme.Modules.pullback f.left).mapIso (restrictToSchemeIso i') :=
  rfl

/-- On a commutative square of immersions of schemes over `S`, `Hom.Conormal.map` agrees
with `Scheme.Hom.Conormal.map` after the restriction and pullback-restriction
comparisons. -/
theorem map_restrictToScheme {Z X Z' X' : Over S} {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'}
    {g : X ⟶ X'} [AlgebraicGeometry.IsImmersion i.left]
    [AlgebraicGeometry.IsImmersion i'.left] (sq : CommSq f i i' g) :
    (pullbackRestrictIso f i').hom ≫ Scheme.Hom.Conormal.map (ofOverSqLeft sq) =
      (Modules.restrictToScheme Z).map (Hom.Conormal.map (ofOverCommSq sq)) ≫
        (restrictToSchemeIso i).hom :=
  sorry

/-! The specified scheme fibre of a closed immersion.  The only representing
object used here is the pullback already supplied by relative representability. -/
namespace SchemeFibre

set_option backward.isDefEq.respectTransparency false

variable {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
  {U : Over S} (a : ofOver U ⟶ X)

/-- The existing relative-representability pullback, with no new choice of a scheme. -/
def scheme : Over S := (IsClosedImmersion.presheaf (f := i)).rep.pullback a

/-- The specified closed immersion into the ambient scheme. -/
def ι : scheme i a ⟶ U := (IsClosedImmersion.presheaf (f := i)).rep.snd a

/-- The other projection of the specified representing pullback. -/
def toClosed : ofOver (scheme i a) ⟶ Z :=
  (IsClosedImmersion.presheaf (f := i)).rep.fst a

theorem square : toClosed i a ≫ i = ofOverMap (ι i a) ≫ a :=
  (IsClosedImmersion.presheaf (f := i)).rep.w a

theorem ι_isClosedImmersion : AlgebraicGeometry.IsClosedImmersion (ι i a).left :=
  (IsClosedImmersion.presheaf (f := i)).property_snd a

/-- The represented square is cartesian also in algebraic spaces. -/
theorem isPullback : IsPullback (toClosed i a) (ofOverMap (ι i a)) i a :=
  IsPullback.of_map (forgetToPresheaf (S := S)) (square i a)
    ((IsClosedImmersion.presheaf (f := i)).rep.isPullback a)

/-- The fixed comparison with the algebraic-space pullback, from its universal property. -/
def presentation : ofOver (scheme i a) ≅ pullback a i :=
  (isPullback i a).flip.isoPullback

@[simp, reassoc]
theorem presentation_fst :
    (presentation i a).hom ≫ pullback.fst a i = ofOverMap (ι i a) :=
  (isPullback i a).flip.isoPullback_hom_fst

@[simp, reassoc]
theorem presentation_snd :
    (presentation i a).hom ≫ pullback.snd a i = toClosed i a :=
  (isPullback i a).flip.isoPullback_hom_snd

/-- Lift a specified cone to the specified scheme fibre. -/
def lift {W : Over S} (c : ofOver W ⟶ Z) (b : W ⟶ U)
    (w : c ≫ i = ofOverMap b ≫ a) : W ⟶ scheme i a :=
  (IsClosedImmersion.presheaf (f := i)).rep.lift c b w

@[simp, reassoc]
theorem lift_toClosed {W : Over S} (c : ofOver W ⟶ Z) (b : W ⟶ U)
    (w : c ≫ i = ofOverMap b ≫ a) :
    ofOverMap (lift i a c b w) ≫ toClosed i a = c :=
  (IsClosedImmersion.presheaf (f := i)).rep.lift_fst c b w

@[simp, reassoc]
theorem lift_ι {W : Over S} (c : ofOver W ⟶ Z) (b : W ⟶ U)
    (w : c ≫ i = ofOverMap b ≫ a) : lift i a c b w ≫ ι i a = b :=
  (IsClosedImmersion.presheaf (f := i)).rep.lift_snd c b w

/-- Extensionality by the two fixed projections. -/
theorem hom_ext {W : Over S} {b c : W ⟶ scheme i a}
    (hZ : ofOverMap b ≫ toClosed i a = ofOverMap c ≫ toClosed i a)
    (hU : b ≫ ι i a = c ≫ ι i a) : b = c :=
  (IsClosedImmersion.presheaf (f := i)).rep.hom_ext hZ hU

/-- A square of closed immersions and specified ambient scheme arrows induces
a fixed scheme-fibre arrow. All four edges remain explicit. -/
def map {Z' X' : AlgebraicSpace S} (i' : Z' ⟶ X') [IsClosedImmersion i']
    (c : Z ⟶ Z') (g : X ⟶ X') (w : c ≫ i' = i ≫ g)
    {V : Over S} (a' : ofOver V ⟶ X') (b : U ⟶ V)
    (v : ofOverMap b ≫ a' = a ≫ g) : scheme i a ⟶ scheme i' a' :=
  lift i' a' (toClosed i a ≫ c) (ι i a ≫ b) (by
    calc
      (toClosed i a ≫ c) ≫ i' = toClosed i a ≫ (c ≫ i') := Category.assoc _ _ _
      _ = toClosed i a ≫ (i ≫ g) := by rw [w]
      _ = (ofOverMap (ι i a) ≫ a) ≫ g := by rw [← Category.assoc, square]
      _ = ofOverMap (ι i a) ≫ (ofOverMap b ≫ a') := by rw [Category.assoc, v]
      _ = ofOverMap (ι i a ≫ b) ≫ a' := by
        rw [SmallEtaleGlueing.ofOverMap_comp, Category.assoc])

@[simp, reassoc]
theorem map_toClosed {Z' X' : AlgebraicSpace S} (i' : Z' ⟶ X')
    [IsClosedImmersion i'] (c : Z ⟶ Z') (g : X ⟶ X') (w : c ≫ i' = i ≫ g)
    {V : Over S} (a' : ofOver V ⟶ X') (b : U ⟶ V)
    (v : ofOverMap b ≫ a' = a ≫ g) :
    ofOverMap (map i a i' c g w a' b v) ≫ toClosed i' a' = toClosed i a ≫ c :=
  lift_toClosed _ _ _ _ _

@[simp, reassoc]
theorem map_ι {Z' X' : AlgebraicSpace S} (i' : Z' ⟶ X')
    [IsClosedImmersion i'] (c : Z ⟶ Z') (g : X ⟶ X') (w : c ≫ i' = i ≫ g)
    {V : Over S} (a' : ofOver V ⟶ X') (b : U ⟶ V)
    (v : ofOverMap b ≫ a' = a ≫ g) :
    map i a i' c g w a' b v ≫ ι i' a' = ι i a ≫ b :=
  lift_ι _ _ _ _ _

set_option maxRecDepth 4096 in
/-- The actual scheme fibre kills the inclusion of every section of the
space ideal. The proof evaluates the direct-image structure map on this
specified scheme chart; it does not identify the two kernels by definition. -/
theorem idealSection_appTop_zero (B : smallEtaleSite X)
    (s : (Hom.idealSheaf i).val.obj (op B)) :
    (ι i B.hom).left.appTop ((Hom.idealSheafι i).val.app (op B) s) = 0 := by
  letI : Etale B.hom := B.prop
  let hC : Etale (toClosed i B.hom) :=
    MorphismProperty.of_isPullback (P := @Etale S)
      (isPullback i B.hom).flip inferInstance
  let C := smallEtaleSite.mk (toClosed i B.hom) hC
  let a : (smallEtaleToSpaces Z).obj C ⟶ (etaleBaseChange i).obj B :=
    MorphismProperty.Over.homMk
      ((etaleBaseChange_isPullback i B).lift (toClosed i B.hom)
        (ofOverMap (ι i B.hom)) (square i B.hom))
      ((etaleBaseChange_isPullback i B).lift_fst _ _ _)
  have ha : yonedaEquiv (a.left ≫ etaleBaseChangeSnd i B) = ι i B.hom := by
    have hs : a.left ≫ etaleBaseChangeSnd i B = ofOverMap (ι i B.hom) :=
      (etaleBaseChange_isPullback i B).lift_snd _ _ _
    exact (congrArg (fun k : ofOver (scheme i B.hom) ⟶ ofOver B.left ↦
      yonedaEquiv k) hs).trans (yonedaEquiv_yoneda_map _)
  let r := (Hom.idealSheafι i).val.app (op B) s
  have hz : (structureSheafMap i).hom.app (op B) r = 0 := by
    have hm := ((Hom.Conormal.idealSectionsIso i (op B)).hom s).property
    change (Hom.idealSheafMap i).val.app (op B)
      ((Hom.Conormal.idealSectionsIso i (op B)).hom s).val = 0 at hm
    rw [Hom.Conormal.idealSectionsIso_hom_coe] at hm
    exact hm
  have he : (structureSheafMap i).hom.app (op B) r =
      (structureSheafMap i).hom.app (op B) 0 := hz.trans (map_zero _).symm
  change ((EtaleRingedTopos.structureUnderlying i ≫
    (EtaleRingedTopos.forgetIso i).inv.app (structureSheaf Z)).hom.app (op B)) r =
      ((EtaleRingedTopos.structureUnderlying i ≫
    (EtaleRingedTopos.forgetIso i).inv.app (structureSheaf Z)).hom.app (op B)) (0 : (structureSheaf X).obj.obj (op B)) at he
  rw [EtaleRingedTopos.forgetIso_eq_refl] at he
  change (EtaleRingedTopos.structureUnderlying i).hom.app (op B) r =
    (EtaleRingedTopos.structureUnderlying i).hom.app (op B) (0 : (structureSheaf X).obj.obj (op B)) at he
  have hev := congrArg (EtaleTopos.extensionEvaluation Z
    (EtaleRingedTopos.structureTypes Z) a) he
  rw [EtaleRingedTopos.structureUnderlying_schemeEvaluation,
    EtaleRingedTopos.structureUnderlying_schemeEvaluation, ha] at hev
  change (ι i B.hom).left.appTop r = (ι i B.hom).left.appTop 0 at hev
  exact hev.trans (ι i B.hom).left.appTop.hom.map_zero

/-- Before choosing a section, the scheme structure map composed with the
space ideal inclusion is the zero additive map. -/
theorem idealSection_appTop_comp_zero (B : smallEtaleSite X) :
    (ι i B.hom).left.appTop.hom.toAddMonoidHom.comp
      ((Hom.idealSheafι i).val.app (op B)).hom.toAddMonoidHom = 0 := by
  ext s
  exact idealSection_appTop_zero i B s

end SchemeFibre

/-- The existing inclusion formula as an equality of linear maps. -/
theorem schemeKernelSectionToRestricted_inclusion_linear {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] (V : (Opens (schemeCoborder i).left)ᵒᵖ) :
    (((Modules.restrictToScheme (schemeCoborder i)).map
      (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))).val.app V).hom.comp
        (schemeKernelSectionToRestricted i V) =
      ((Modules.RestrictToScheme.unitMap (schemeCoborder i)).val.app V).hom.comp
        (conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
          i.left.liftCoborder.toShHom) V).subtype := by
  ext x
  exact schemeKernelSectionToRestricted_inclusion i V x

/-- The fixed readback also commutes with inclusion as a linear map. -/
theorem restrictedIdealToSchemeKernelSection_inclusion_readback {Z X : Over S}
    (i : Z ⟶ X) [AlgebraicGeometry.IsImmersion i.left]
    (V : (Opens (schemeCoborder i).left)ᵒᵖ) :
    (conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V).subtype.comp
        (restrictedIdealToSchemeKernelSection i V) =
      ((restrictToSchemeUnitHom i).val.app V).hom.comp
        (((Modules.restrictToScheme (schemeCoborder i)).map
          (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))).val.app V).hom := by
  ext x
  exact restrictedIdealToSchemeKernelSection_coe i V x

/-- Restrict the original scheme kernel to the specified coborder open.
This uses the actual open-immersion ring map, without choosing an ideal lift. -/
def schemeKernelTopToCoborder {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.toShHom) (op ⊤)) :
    conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) (op ⊤) :=
  ⟨(schemeCoborderι i).left.appTop x.val, by
    change i.left.liftCoborder.appTop ((schemeCoborderι i).left.appTop x.val) = 0
    have h := congrArg (fun k ↦ k.appTop (x : X.left.sheaf.obj.obj (op ⊤)))
      i.left.liftCoborder_ι
    exact h.trans x.2⟩

@[simp]
theorem schemeKernelTopToCoborder_coe {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.toShHom) (op ⊤)) :
    (schemeKernelTopToCoborder i x).val = (schemeCoborderι i).left.appTop x.val := rfl

/-- The restricted inclusion of the original kernel reads back to its actual
coborder restriction, before applying any closed-fibre structure map. -/
theorem schemeKernelTopToCoborder_inclusion {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.toShHom) (op ⊤)) :
    (((Modules.restrictToScheme (schemeCoborder i)).map
      (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))).val.app (op ⊤)).hom
      (schemeKernelSectionToRestricted i (op ⊤) (schemeKernelTopToCoborder i x)) =
    ((Modules.RestrictToScheme.unitMap (schemeCoborder i)).val.app (op ⊤)).hom
      ((schemeCoborderι i).left.appTop x.val) :=
  schemeKernelSectionToRestricted_inclusion i (op ⊤) (schemeKernelTopToCoborder i x)

set_option backward.isDefEq.respectTransparency false in
/-- Reading the actual restricted inclusion recovers the coborder scalar. -/
theorem schemeKernelTopToCoborder_inclusion_readback {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.toShHom) (op ⊤)) :
    (restrictToSchemeUnitHom i).val.app (op ⊤)
      ((((Modules.restrictToScheme (schemeCoborder i)).map
        (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))).val.app (op ⊤)).hom
          (schemeKernelSectionToRestricted i (op ⊤) (schemeKernelTopToCoborder i x))) =
      (schemeCoborderι i).left.appTop x.val := by
  rw [schemeKernelTopToCoborder_inclusion]
  exact congrArg (fun k ↦ k.val.app (op ⊤) ((schemeCoborderι i).left.appTop x.val))
    (Modules.RestrictToScheme.unitMap_unitMapInv (schemeCoborder i))

namespace UnreducedComparison

open Hom.Deformation

/-- The fixed ideal inclusion, transported along the actual inverse-image unit.
The target is the direct image of the unreduced ring `closedStructureSheaf j`. -/
def idealToClosedRing {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {T T' : AlgebraicSpace S} (j : T ⟶ T')
    (g : T' ⟶ ofOver (schemeCoborder i)) (s : T ⟶ ofOver (schemeCoborder i))
    (w : j ≫ g = s) :=
  moduleToClosedRingUnit j g s w
    (Hom.idealSheaf (ofOverMap (schemeLiftCoborderOver i)))
    (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i)))

/-- Mapping-level comparison with the two-step inverse image of the inclusion.
No commutation square is supplied as a hypothesis. -/
theorem idealToClosedRing_factor {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {T T' : AlgebraicSpace S} (j : T ⟶ T')
    (g : T' ⟶ ofOver (schemeCoborder i)) (s : T ⟶ ofOver (schemeCoborder i))
    (w : j ≫ g = s) :
    idealToClosedRing i j g s w =
      moduleToStructureType _ (Hom.idealSheafι (ofOverMap (schemeLiftCoborderOver i))) ≫
      (morphismOfTopoi s).adjunction.unit.app _ ≫
      (morphismOfTopoi s).pushforward.map
        (inverseImageToRestrictedRingType s ≫
          (EtaleAdditive.ForgetComparison.forgetAdd T).map
            (closedAlgebraMapAdd j s g w)) :=
  moduleToClosedRingUnit_factor j g s w _ _

/-- A literal scheme kernel section enters the unreduced inverse-image ring
through its fixed restricted ideal section. Evaluation is on the actual open
chart of the direct image, so no lift of sections is chosen. -/
def schemeKernelSectionToClosedRing {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {T T' : AlgebraicSpace S} (j : T ⟶ T')
    (g : T' ⟶ ofOver (schemeCoborder i)) (s : T ⟶ ofOver (schemeCoborder i))
    (w : j ≫ g = s) (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :=
  (idealToClosedRing i j g s w).hom.app
    (op (Modules.RestrictToScheme.siteObject (schemeCoborder i) V.unop))
    (Modules.RestrictToScheme.sectionEquiv (schemeCoborder i) _ V.unop
      (schemeKernelSectionToRestricted i V x))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The unreduced app formula retains the original kernel scalar, through
`unitMap`, the geometric unit and the actual inverse-image ring comparison. -/
theorem schemeKernelSectionToClosedRing_app {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {T T' : AlgebraicSpace S} (j : T ⟶ T')
    (g : T' ⟶ ofOver (schemeCoborder i)) (s : T ⟶ ofOver (schemeCoborder i))
    (w : j ≫ g = s) (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    schemeKernelSectionToClosedRing i j g s w V x =
      ((morphismOfTopoi s).adjunction.unit.app _ ≫
        (morphismOfTopoi s).pushforward.map
          (inverseImageToRestrictedRingType s ≫
            (EtaleAdditive.ForgetComparison.forgetAdd T).map
              (closedAlgebraMapAdd j s g w))).hom.app
        (op (Modules.RestrictToScheme.siteObject (schemeCoborder i) V.unop))
        (Modules.RestrictToScheme.sectionEquiv (schemeCoborder i)
          (SheafOfModules.unit (structureSheaf (ofOver (schemeCoborder i)))) V.unop
          ((Modules.RestrictToScheme.unitMap (schemeCoborder i)).val.app V
            (x : (schemeCoborder i).left.sheaf.obj.obj V))) := by
  unfold schemeKernelSectionToClosedRing
  rw [idealToClosedRing_factor]
  have h := schemeKernelSectionToRestricted_inclusion i V x
  exact congrArg (fun y ↦ ((morphismOfTopoi s).adjunction.unit.app _ ≫
    (morphismOfTopoi s).pushforward.map
      (inverseImageToRestrictedRingType s ≫
        (EtaleAdditive.ForgetComparison.forgetAdd T).map
          (closedAlgebraMapAdd j s g w))).hom.app
            (op (Modules.RestrictToScheme.siteObject (schemeCoborder i) V.unop))
            (Modules.RestrictToScheme.sectionEquiv (schemeCoborder i)
              (SheafOfModules.unit (structureSheaf (ofOver (schemeCoborder i)))) V.unop y)) h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Restriction naturality on scheme opens, using the actual chart functor. -/
theorem schemeKernelSectionToClosedRing_restrict {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {T T' : AlgebraicSpace S} (j : T ⟶ T')
    (g : T' ⟶ ofOver (schemeCoborder i)) (s : T ⟶ ofOver (schemeCoborder i))
    (w : j ≫ g = s) {V W : (Opens (schemeCoborder i).left)ᵒᵖ} (a : V ⟶ W)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    let F := (smallEtaleToOpensRingedHom
        (schemeCoborder i).left).base ⋙
      (schemeEtaleRingedHom (schemeCoborder i)).base ⋙
      Modules.restrictPostcompose (𝟙 (ofOver (schemeCoborder i)))
    schemeKernelSectionToClosedRing i j g s w W
      ⟨((schemeCoborder i).left.sheaf.obj.map a).hom x,
        conormalIdeal_le_comap _ a x.2⟩ =
      ((morphismOfTopoi s).pushforward.obj
        ((EtaleAdditive.ForgetComparison.forgetAdd T).obj
          ((EtaleAdditive.restriction T).obj ((forgetSpacesRing T).obj
            (Thickening.closedStructureSheaf j))))).obj.map (F.map a.unop).op
              (schemeKernelSectionToClosedRing i j g s w V x) := by
  dsimp only
  unfold schemeKernelSectionToClosedRing
  rw [schemeKernelSectionToRestricted_naturality]
  exact moduleToClosedRingUnit_restrict j g s w _ _ _ _

/-- The specified scheme coborder closed immersion remains closed in spaces.
This supplies the geometric property required by the existing kernel lift. -/
theorem schemeLiftCoborderOver_isClosedImmersion {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    IsClosedImmersion (ofOverMap (schemeLiftCoborderOver i)) := by
  constructor
  letI : (MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion)
      (X := S)).IsStableUnderBaseChange :=
    { of_isPullback := fun sq h ↦ MorphismProperty.of_isPullback
        (P := @AlgebraicGeometry.IsClosedImmersion) (sq.map (Over.forget S)) h }
  exact MorphismProperty.relative_map
    (P := MorphismProperty.over (@AlgebraicGeometry.IsClosedImmersion))
    (inferInstanceAs (AlgebraicGeometry.IsClosedImmersion i.left.liftCoborder))

attribute [local instance] schemeLiftCoborderOver_isClosedImmersion

set_option backward.isDefEq.respectTransparency false in
/-- The actual kernel lift attached to a geometric square commutes with the
ideal inclusions. This is a map of ambient ideals, before scheme readback. -/
theorem pulledIdealToIdeal_inclusion {A B A' B' : AlgebraicSpace S}
    {f : A ⟶ A'} {k : A ⟶ B} {k' : A' ⟶ B'} {g : B ⟶ B'}
    [IsClosedImmersion k] [IsClosedImmersion k'] (sq : CommSq f k k' g) :
    pulledIdealToIdeal sq ≫ Hom.idealSheafι k =
      IdealSubobject.pullbackMap (idealSheafSubobject k') g := by
  have hι : (Hom.idealSheaf_spec k).hom ≫ kernel.ι (Hom.idealSheafMap k) =
      Hom.idealSheafι k := kernelSubobject_arrow (Hom.idealSheafMap k)
  unfold pulledIdealToIdeal
  rw [Category.assoc, ← hι, Iso.inv_hom_id_assoc, kernel.lift_ι]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality for the actual ambient-to-coborder ideal lift. The input square
is purely geometric. The source is the pulled ambient ideal, rather than the
scheme kernel readback `schemeKernelSectionToRestricted`. -/
theorem idealToClosedRing_pulledIdeal {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {A' B' : AlgebraicSpace S} {k' : A' ⟶ B'} [IsClosedImmersion k']
    {f : ofOver Z ⟶ A'} {a : ofOver (schemeCoborder i) ⟶ B'}
    (sq : CommSq f (ofOverMap (schemeLiftCoborderOver i)) k' a)
    {T T' : AlgebraicSpace S} (j : T ⟶ T')
    (g : T' ⟶ ofOver (schemeCoborder i)) (s : T ⟶ ofOver (schemeCoborder i))
    (w : j ≫ g = s) :
    (ToInternal.underlying (structureSheaf (ofOver (schemeCoborder i)))).map
        (pulledIdealToIdeal sq) ≫ idealToClosedRing i j g s w =
      moduleToClosedRingUnit j g s w
        ((Modules.pullback a).obj (Hom.idealSheaf k'))
        (IdealSubobject.pullbackMap (idealSheafSubobject k') a) := by
  unfold idealToClosedRing
  rw [← moduleToClosedRingUnit_comp, pulledIdealToIdeal_inclusion]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- A section of the pulled ambient ideal is first transported by the actual
kernel lift. Reading its scheme kernel coordinate and using the canonical
representative entrance gives the same unreduced coefficient. -/
theorem idealToClosedRing_pulledIdeal_app {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {A' B' : AlgebraicSpace S} {k' : A' ⟶ B'} [IsClosedImmersion k']
    {f : ofOver Z ⟶ A'} {a : ofOver (schemeCoborder i) ⟶ B'}
    (sq : CommSq f (ofOverMap (schemeLiftCoborderOver i)) k' a)
    {T T' : AlgebraicSpace S} (j : T ⟶ T')
    (g : T' ⟶ ofOver (schemeCoborder i)) (s : T ⟶ ofOver (schemeCoborder i))
    (w : j ≫ g = s) (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (y : ((Modules.restrictToScheme (schemeCoborder i)).obj
      ((Modules.pullback a).obj (Hom.idealSheaf k'))).val.obj V) :
    schemeKernelSectionToClosedRing i j g s w V
        (restrictedIdealToSchemeKernelSection i V
          (((Modules.restrictToScheme (schemeCoborder i)).map
            (pulledIdealToIdeal sq)).val.app V y)) =
      (moduleToClosedRingUnit j g s w
        ((Modules.pullback a).obj (Hom.idealSheaf k'))
        (IdealSubobject.pullbackMap (idealSheafSubobject k') a)).hom.app
          (op (Modules.RestrictToScheme.siteObject (schemeCoborder i) V.unop))
          (Modules.RestrictToScheme.sectionEquiv (schemeCoborder i) _ V.unop y) := by
  unfold schemeKernelSectionToClosedRing
  rw [schemeKernelSectionToRestricted_recovered,
    Modules.RestrictToScheme.sectionEquiv_map]
  exact congrArg (fun q ↦ q.hom.app
    (op (Modules.RestrictToScheme.siteObject (schemeCoborder i) V.unop))
    (Modules.RestrictToScheme.sectionEquiv (schemeCoborder i) _ V.unop y))
    (idealToClosedRing_pulledIdeal i sq j g s w)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The square naturality formula with all geometric factors and the canonical
scheme representative visible. The unreduced target is retained throughout. -/
theorem idealToClosedRing_pulledIdeal_factor {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left]
    {A' B' : AlgebraicSpace S} {k' : A' ⟶ B'} [IsClosedImmersion k']
    {f : ofOver Z ⟶ A'} {a : ofOver (schemeCoborder i) ⟶ B'}
    (sq : CommSq f (ofOverMap (schemeLiftCoborderOver i)) k' a)
    {T T' : AlgebraicSpace S} (j : T ⟶ T')
    (g : T' ⟶ ofOver (schemeCoborder i)) (s : T ⟶ ofOver (schemeCoborder i))
    (w : j ≫ g = s) (V : (Opens (schemeCoborder i).left)ᵒᵖ)
    (y : ((Modules.restrictToScheme (schemeCoborder i)).obj
      ((Modules.pullback a).obj (Hom.idealSheaf k'))).val.obj V) :
    (moduleToClosedRingUnit j g s w
        ((Modules.pullback a).obj (Hom.idealSheaf k'))
        (IdealSubobject.pullbackMap (idealSheafSubobject k') a)).hom.app
          (op (Modules.RestrictToScheme.siteObject (schemeCoborder i) V.unop))
          (Modules.RestrictToScheme.sectionEquiv (schemeCoborder i) _ V.unop y) =
      ((morphismOfTopoi s).adjunction.unit.app _ ≫
        (morphismOfTopoi s).pushforward.map
          (inverseImageToRestrictedRingType s ≫
            (EtaleAdditive.ForgetComparison.forgetAdd T).map
              (closedAlgebraMapAdd j s g w))).hom.app
        (op (Modules.RestrictToScheme.siteObject (schemeCoborder i) V.unop))
        (Modules.RestrictToScheme.sectionEquiv (schemeCoborder i)
          (SheafOfModules.unit (structureSheaf (ofOver (schemeCoborder i)))) V.unop
          ((Modules.RestrictToScheme.unitMap (schemeCoborder i)).val.app V
            ((restrictedIdealToSchemeKernelSection i V
              (((Modules.restrictToScheme (schemeCoborder i)).map
                (pulledIdealToIdeal sq)).val.app V y)).val))) := by
  rw [← idealToClosedRing_pulledIdeal_app i sq j g s w V y]
  exact schemeKernelSectionToClosedRing_app i j g s w V _

end UnreducedComparison

end Hom.Conormal

end AlgebraicGeometry.AlgebraicSpace
