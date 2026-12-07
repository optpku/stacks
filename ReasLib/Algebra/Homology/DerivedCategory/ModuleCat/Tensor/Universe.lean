module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import ReasLib.Algebra.Category.ModuleCat.CellReplacement
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Localization.Prod
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.Ulift.Colimits
public import ReasLib.CategoryTheory.Homology.DoubleComplex.MapTotal.PreservesColimits
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Binary tensor with independent ring and carrier universes

No tensor unit is required. The bicomplex and its direct-sum total complex are
Mathlib's `mapBifunctorHomologicalComplex` and `map₂CochainComplex`.
The derived interface exposes its native existence hypothesis explicitly.
For a small coefficient ring, the displayed cell replacements prove existence.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe w v r

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace ModuleCat.UniverseTensor

variable (R : Type r) [CommRing R]

/-- Binary tensor of modules whose carriers lie in `Type v`. -/
def tensor : ModuleCat.{v} R × ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj X := ModuleCat.of R (TensorProduct R X.1 X.2)
  map f := ModuleCat.ofHom (TensorProduct.map f.1.hom f.2.hom)
  map_id X := by
    apply ModuleCat.hom_ext
    exact TensorProduct.map_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact (TensorProduct.map_comp g.1.hom g.2.hom f.1.hom f.2.hom)

/-- Tensor on pure tensors is the usual pair of linear maps. -/
@[simp]
theorem tensor_map_tmul {X Y : ModuleCat.{v} R × ModuleCat.{v} R}
    (f : X ⟶ Y) (x : X.1) (y : X.2) :
    (tensor.{v} R).map f (TensorProduct.tmul R x y) =
      TensorProduct.tmul R (f.1 x) (f.2 y) := rfl

/-- Curried form, used by the native bicomplex construction. -/
def curried : ModuleCat.{v} R ⥤ ModuleCat.{v} R ⥤ ModuleCat.{v} R :=
  Functor.curry.obj (tensor.{v} R)

instance (M : ModuleCat.{v} R) : ((curried.{v} R).obj M).Additive where
  map_add {X Y} {f g} := by
    apply ModuleCat.hom_ext
    exact TensorProduct.map_add_right _ _ _

instance : (curried.{v} R).Additive where
  map_add {X Y} {f g} := by
    ext M X : 2
    apply ModuleCat.hom_ext
    exact TensorProduct.map_add_left _ _ _

/-! A concrete small-universe resolution certificate.  Its data fields are
the displayed cell construction; the remaining fields are propositions. -/
structure ResolutionCertificate (K : CochainComplex (ModuleCat.{v} R) ℤ) where
  object : CochainComplex (ModuleCat.{v} R) ℤ
  augmentation : object ⟶ K
  augmentation_quasiIso : QuasiIso augmentation
  object_isKProjective : object.IsKProjective

section SmallResolution

variable [Small.{v} R]

def cellResolutionCertificate (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    ResolutionCertificate R K :=
  { object := ModuleCat.CellReplacement.replacement K
    augmentation := ModuleCat.CellReplacement.augmentation K
    augmentation_quasiIso := ModuleCat.CellReplacement.augmentation_quasiIso K
    object_isKProjective := ModuleCat.CellReplacement.replacement_isKProjective K }

@[simp]
theorem cellResolutionCertificate_object (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (cellResolutionCertificate R K).object = ModuleCat.CellReplacement.replacement K := rfl

theorem cellResolutionCertificate_augmentation_quasiIso
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    QuasiIso (cellResolutionCertificate R K).augmentation :=
  (cellResolutionCertificate R K).augmentation_quasiIso

theorem cellResolutionCertificate_isKProjective
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    (cellResolutionCertificate R K).object.IsKProjective :=
  (cellResolutionCertificate R K).object_isKProjective

end SmallResolution

/-- Termwise tensor as a bicomplex; no totalization assumptions are needed. -/
abbrev bicomplex :
    CochainComplex (ModuleCat.{v} R) ℤ ⥤ CochainComplex (ModuleCat.{v} R) ℤ ⥤
      HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ) :=
  (curried.{v} R).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)

/-- The standard direct-sum total tensor of cochain complexes. -/
abbrev cochain :
    CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ ⥤
      CochainComplex (ModuleCat.{v} R) ℤ :=
  Functor.uncurry.obj (curried.{v} R).map₂CochainComplex

/-- The degree `(i,j)` term is the ordinary binary tensor. -/
@[simp]
theorem bicomplex_X (K L : CochainComplex (ModuleCat.{v} R) ℤ) (i j : ℤ) :
    ((((bicomplex.{v} R).obj K).obj L).X i).X j =
      ModuleCat.of R (TensorProduct R (K.X i) (L.X j)) := rfl

/-- Inclusion of a term into the direct-sum total complex. -/
abbrev cochainι (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    (i j n : ℤ) (h : i + j = n) :
    ModuleCat.of R (TensorProduct R (K.X i) (L.X j)) ⟶
      ((cochain.{v} R).obj (K, L)).X n :=
  HomologicalComplex.ιMapBifunctor K L (curried.{v} R) (up ℤ) i j n h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The map on total tensors is determined by the maps on the actual summands. -/
@[reassoc]
theorem ι_cochain_map {K K' L L' : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') (i j n : ℤ) (h : i + j = n) :
    cochainι R K L i j n h ≫
        ((cochain R).map ((f, g) : (K, L) ⟶ (K', L'))).f n =
      (tensor R).map ((f.f i, g.f j) : (K.X i, L.X j) ⟶ (K'.X i, L'.X j)) ≫
        cochainι R K' L' i j n h := by
  change _ ≫ ((HomologicalComplex.mapBifunctorMap f (𝟙 L) (curried R) (up ℤ) ≫
    HomologicalComplex.mapBifunctorMap (𝟙 K') g (curried R) (up ℤ)).f n) = _
  simp only [HomologicalComplex.comp_f]
  rw [HomologicalComplex.ι_mapBifunctorMap_assoc, HomologicalComplex.ι_mapBifunctorMap]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  rfl

/-- Componentwise quasi-isomorphisms, before homotopy localization. -/
abbrev qis : MorphismProperty
    (CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ) :=
  (HomologicalComplex.quasiIso (ModuleCat.{v} R) (up ℤ)).prod
    (HomologicalComplex.quasiIso (ModuleCat.{v} R) (up ℤ))

/-- Total tensor respects homotopies in both inputs. -/
def cochainHomotopy
    {K K' L L' : CochainComplex (ModuleCat.{v} R) ℤ}
    {f f' : K ⟶ K'} {g g' : L ⟶ L'}
    (hf : Homotopy f f') (hg : Homotopy g g') :
    Homotopy ((cochain R).map (X := (K, L)) (Y := (K', L')) (f, g))
      ((cochain R).map (X := (K, L)) (Y := (K', L')) (f', g')) := by
  let F := (curried.{v} R).map₂CochainComplex
  have h₁ := HomologicalComplex.mapBifunctorMapHomotopy₁ hf (𝟙 L) (curried R) (up ℤ)
  have h₂ := HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K') hg (curried R) (up ℤ)
  exact (h₁.compRight ((F.obj K').map g)).trans
    (h₂.compLeft ((F.map f').app L))

/-- The homotopy equivalence induced by two specified homotopy equivalences. -/
def cochainHomotopyEquiv
    {K K' L L' : CochainComplex (ModuleCat.{v} R) ℤ}
    (e : HomotopyEquiv K K') (e' : HomotopyEquiv L L') :
    HomotopyEquiv ((cochain R).obj (K, L)) ((cochain R).obj (K', L')) where
  hom := (cochain R).map (e.hom, e'.hom)
  inv := (cochain R).map (e.inv, e'.inv)
  homotopyHomInvId := by
    rw [← Functor.map_comp, ← (cochain R).map_id (K, L)]
    simpa only [prod_comp, prod_id'] using
      cochainHomotopy R e.homotopyHomInvId e'.homotopyHomInvId
  homotopyInvHomId := by
    rw [← Functor.map_comp, ← (cochain R).map_id (K', L')]
    simpa only [prod_comp, prod_id'] using
      cochainHomotopy R e.homotopyInvHomId e'.homotopyInvHomId

/-- Quotient both cochain inputs by chain homotopy. -/
abbrev quotient :=
  (HomotopyCategory.quotient (ModuleCat.{v} R) (up ℤ)).prod
    (HomotopyCategory.quotient (ModuleCat.{v} R) (up ℤ))

/-- Componentwise homotopy equivalences. -/
abbrev homotopyEquivalences :=
  (HomologicalComplex.homotopyEquivalences (ModuleCat.{v} R) (up ℤ)).prod
    (HomologicalComplex.homotopyEquivalences (ModuleCat.{v} R) (up ℤ))

instance homotopyEquivalences_factor_containsIdentities :
    (HomologicalComplex.homotopyEquivalences (ModuleCat.{v} R) (up ℤ)).ContainsIdentities where
  id_mem X := ⟨HomotopyEquiv.refl X, rfl⟩

/-- Tensor followed by the homotopy quotient inverts homotopy equivalences. -/
theorem cochain_inverts_homotopyEquivalences :
    (homotopyEquivalences R).IsInvertedBy
      (cochain R ⋙ HomotopyCategory.quotient (ModuleCat.{v} R) (up ℤ)) := by
  rintro X Y f ⟨⟨e, he⟩, ⟨e', he'⟩⟩
  exact HomotopyCategory.quotient_inverts_homotopyEquivalences _ _ _
    ⟨cochainHomotopyEquiv R e e', by dsimp only [cochainHomotopyEquiv]; rw [he, he']; rfl⟩

/-- Ordinary binary homotopy tensor, without a tensor unit. -/
def homotopy :
    HomotopyCategory (ModuleCat.{v} R) (up ℤ) ×
        HomotopyCategory (ModuleCat.{v} R) (up ℤ) ⥤
      HomotopyCategory (ModuleCat.{v} R) (up ℤ) :=
  Localization.lift _ (cochain_inverts_homotopyEquivalences R) (quotient R)

/-- The specified comparison on cochain inputs for homotopy tensor. -/
def homotopyFac : quotient R ⋙ homotopy R ≅
    cochain R ⋙ HomotopyCategory.quotient (ModuleCat.{v} R) (up ℤ) :=
  Localization.fac _ (cochain_inverts_homotopyEquivalences R) (quotient R)

variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- Native product localization; independent of any tensor-unit structure. -/
abbrev localization :=
  (DerivedCategory.Q (C := ModuleCat.{v} R)).prod
    (DerivedCategory.Q (C := ModuleCat.{v} R))

/-- The standard total tensor source in the derived target. -/
abbrev source :
    CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ ⥤
      DerivedCategory (ModuleCat.{v} R) :=
  cochain.{v} R ⋙ DerivedCategory.Q

/-- The precise existence gate for this source and product of quasi-isomorphisms. -/
abbrev Has : Prop := (source.{w, v} R).HasLeftDerivedFunctor (qis.{v} R)

/-! The existence gate is intentionally explicit.  A pointwise
source-definedness proof is converted by Mathlib's native pointwise
left-derived theorem; no model is selected by choice here. -/
theorem has_of_everywhereDefined
    (h : ∀ X : CochainComplex (ModuleCat.{v} R) ℤ ×
        CochainComplex (ModuleCat.{v} R) ℤ,
        Functor.LeftDerived.DefinedAt (source.{w, v} R) (qis.{v} R) X) :
    Has.{w, v} R := by
  letI : Functor.LeftDerived.EverywhereDefined
      (source.{w, v} R) (qis.{v} R) :=
    ⟨h⟩
  exact Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _

theorem has_of_explicit_everywhereDefined
    [Functor.LeftDerived.EverywhereDefined
      (source.{w, v} R) (qis.{v} R)] :
    Has.{w, v} R := by
  exact Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _

/-- Standard derived binary tensor, conditional on the native existence certificate. -/
abbrev derived [Has.{w, v} R] :
    DerivedCategory (ModuleCat.{v} R) × DerivedCategory (ModuleCat.{v} R) ⥤
      DerivedCategory (ModuleCat.{v} R) :=
  (source.{w, v} R).totalLeftDerived (localization.{w, v} R) (qis.{v} R)

/-- The native counit to ordinary total tensor on cochain inputs. -/
abbrev counit [Has.{w, v} R] :
    localization.{w, v} R ⋙ derived.{w, v} R ⟶ source.{w, v} R :=
  (source.{w, v} R).totalLeftDerivedCounit (localization.{w, v} R) (qis.{v} R)

/-- The selected native Kan extension has its native left-derived certificate. -/
instance derived_isLeftDerived [Has.{w, v} R] :
    (derived.{w, v} R).IsLeftDerivedFunctor (counit.{w, v} R) (qis.{v} R) := by
  infer_instance

instance derived_isRightKanExtension [Has.{w, v} R] :
    (derived R).IsRightKanExtension (counit R) :=
  Functor.IsLeftDerivedFunctor.isRightKanExtension _ _ (qis R)

/-- The ordinary tensor source inverts componentwise homotopy equivalences. -/
theorem source_inverts_homotopyEquivalences :
    (homotopyEquivalences R).IsInvertedBy (source R) := by
  rintro X Y f ⟨⟨e, he⟩, ⟨e', he'⟩⟩
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{v} R) (up ℤ)) _
    (homotopyEquivalences_le_quasiIso _ _ _
      ⟨cochainHomotopyEquiv R e e', by dsimp only [cochainHomotopyEquiv]; rw [he, he']; rfl⟩)

/-- The standard source on the product homotopy category. -/
def homotopySource :
    HomotopyCategory (ModuleCat.{v} R) (up ℤ) ×
      HomotopyCategory (ModuleCat.{v} R) (up ℤ) ⥤ DerivedCategory (ModuleCat.{v} R) :=
  Localization.lift _ (source_inverts_homotopyEquivalences R) (quotient R)

/-- The native comparison with the cochain source. -/
def homotopySourceFac : quotient R ⋙ homotopySource R ≅ source R :=
  Localization.fac _ (source_inverts_homotopyEquivalences R) (quotient R)

/-- Expose the native factorization instance through the named source owner. -/
instance homotopySource_lifting : Localization.Lifting (quotient R) (homotopyEquivalences R)
    (source R) (homotopySource R) := ⟨homotopySourceFac R⟩

/-- Componentwise homotopy-category quasi-isomorphisms. -/
abbrev homotopyQis :=
  (HomotopyCategory.quasiIso (ModuleCat.{v} R) (up ℤ)).prod
    (HomotopyCategory.quasiIso (ModuleCat.{v} R) (up ℤ))

/-- Localize both homotopy inputs. -/
abbrev homotopyLocalization :=
  (DerivedCategory.Qh (C := ModuleCat.{v} R)).prod
    (DerivedCategory.Qh (C := ModuleCat.{v} R))

/-- The specified comparison of the two input localization functors. -/
def homotopyLocalizationIso : quotient R ⋙ homotopyLocalization R ≅ localization R :=
  NatIso.prod (DerivedCategory.quotientCompQhIso (ModuleCat.{v} R))
    (DerivedCategory.quotientCompQhIso (ModuleCat.{v} R))

/-- Precomposing with the homotopy quotient is fully faithful on functors, hence gives
an equivalence on the right-extension categories. Both source comparisons are fixed. -/
def homotopyExtensionEquivalence :
    Functor.RightExtension (homotopyLocalization R) (homotopySource R) ≌
      Functor.RightExtension (localization R) (source R) := by
  letI := Localization.full_whiskeringLeft (quotient R) (homotopyEquivalences R)
    (DerivedCategory (ModuleCat.{v} R))
  letI := Localization.faithful_whiskeringLeft (quotient R) (homotopyEquivalences R)
    (DerivedCategory (ModuleCat.{v} R))
  let P := Functor.RightExtension.precomp (homotopyLocalization R) (homotopySource R)
    (quotient R)
  letI : P.IsEquivalence := by
    apply CostructuredArrow.isEquivalenceMap₂
  exact (Functor.asEquivalence P) |>.trans
    ((Functor.rightExtensionEquivalenceOfIso₂ _ (homotopySourceFac R)).trans
      (Functor.rightExtensionEquivalenceOfIso₁ (homotopyLocalizationIso R) (source R)))

/-- Native existence gate for the homotopy-source presentation. -/
abbrev HasHomotopy : Prop :=
  (homotopySource R).HasLeftDerivedFunctor (homotopyQis R)

/-- Passing from cochain inputs to homotopy inputs does not change existence. -/
theorem hasHomotopy_iff : HasHomotopy.{w, v} R ↔ Has.{w, v} R := by
  rw [HasHomotopy, Has, Functor.hasLeftDerivedFunctor_iff _ (homotopyLocalization R),
    Functor.hasLeftDerivedFunctor_iff _ (localization R)]
  exact (homotopyExtensionEquivalence R).hasTerminal_iff

/-- Existence descends from the cochain owner to the homotopy owner. -/
instance hasHomotopy_of_has [Has.{w, v} R] : HasHomotopy.{w, v} R :=
  (hasHomotopy_iff R).mpr inferInstance

/-- The native homotopy-source derived binary tensor. -/
abbrev homotopyDerived [HasHomotopy.{w, v} R] :=
  (homotopySource R).totalLeftDerived (homotopyLocalization R) (homotopyQis R)

/-- The native homotopy-source derived tensor counit. -/
abbrev homotopyCounit [HasHomotopy.{w, v} R] :=
  (homotopySource R).totalLeftDerivedCounit (homotopyLocalization R) (homotopyQis R)

instance homotopyDerived_isRightKanExtension [HasHomotopy.{w, v} R] :
    (homotopyDerived R).IsRightKanExtension (homotopyCounit R) :=
  Functor.IsLeftDerivedFunctor.isRightKanExtension _ _ (homotopyQis R)

/-- The cochain-source extension associated to the homotopy-derived owner. -/
def homotopyDerivedExtension [HasHomotopy.{w, v} R] :
    Functor.RightExtension (localization R) (source R) :=
  (homotopyExtensionEquivalence R).functor.obj
    (Functor.RightExtension.mk (homotopyDerived R) (homotopyCounit R))

/-- The transported homotopy-derived extension is terminal. -/
def homotopyDerivedExtensionTerminal [HasHomotopy.{w, v} R] :
    IsTerminal (homotopyDerivedExtension R) :=
  (IsTerminal.isTerminalIffObj (homotopyExtensionEquivalence R).functor _)
    ((homotopyDerived R).isUniversalOfIsRightKanExtension (homotopyCounit R))

/-- The specified comparison of the cochain and homotopy derived owners. -/
def derivedHomotopyIso [Has.{w, v} R] : derived R ≅ homotopyDerived R :=
  (CostructuredArrow.proj _ _).mapIso
    (((derived R).isUniversalOfIsRightKanExtension (counit R)).uniqueUpToIso
      (homotopyDerivedExtensionTerminal R))

/-- Counit compatibility, in the cochain presentation of the homotopy extension. -/
theorem derivedHomotopyIso_counit [Has.{w, v} R] :
    Functor.whiskerLeft (localization R) (derivedHomotopyIso R).hom ≫
      (homotopyDerivedExtension R).hom = counit R := by
  simpa [derivedHomotopyIso] using CostructuredArrow.w
    ((((derived R).isUniversalOfIsRightKanExtension (counit R)).uniqueUpToIso
      (homotopyDerivedExtensionTerminal R)).hom)

namespace CellModel

variable [Small.{v} R]

/-- Apply the displayed cell replacement in each input. -/
abbrev replacement :
    CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ ⥤
      CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ :=
  (CellReplacement.functor R).prod (CellReplacement.functor R)

/-- The two displayed augmentations. -/
def augmentation : replacement R ⟶ 𝟭 _ :=
  (CellReplacement.augmentationNatTrans R).prod (CellReplacement.augmentationNatTrans R)

omit [HasDerivedCategory.{w} (ModuleCat.{v} R)] in
/-- The replacement augmentation is a componentwise quasi-isomorphism. -/
theorem augmentation_mem (X : CochainComplex (ModuleCat.{v} R) ℤ ×
    CochainComplex (ModuleCat.{v} R) ℤ) : qis R ((augmentation R).app X) :=
  ⟨CellReplacement.augmentation_quasiIso X.1,
    CellReplacement.augmentation_quasiIso X.2⟩

omit [HasDerivedCategory.{w} (ModuleCat.{v} R)] in
/-- Functorial replacement preserves quasi-isomorphisms in the carrier universe. -/
theorem replacementMap_quasiIso {K L : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K ⟶ L) (hf : QuasiIso f) : QuasiIso (CellReplacement.replacementMap f) := by
  haveI := hf
  haveI := CellReplacement.augmentation_quasiIso K
  haveI := CellReplacement.augmentation_quasiIso L
  haveI : QuasiIso (CellReplacement.replacementMap f ≫ CellReplacement.augmentation L) := by
    rw [CellReplacement.replacementMap_augmentation]
    infer_instance
  exact quasiIso_of_comp_right _ (CellReplacement.augmentation L)

/-- The tensor of replacements is homotopical, since the replacements are K-projective. -/
theorem inverts : (qis R).IsInvertedBy (replacement R ⋙ source R) := by
  intro X Y f hf
  haveI := CellReplacement.replacement_isKProjective X.1
  haveI := CellReplacement.replacement_isKProjective Y.1
  haveI := CellReplacement.replacement_isKProjective X.2
  haveI := CellReplacement.replacement_isKProjective Y.2
  obtain ⟨e, he⟩ := (CochainComplex.IsKProjective.quasiIso_iff _).mp
    (replacementMap_quasiIso R f.1 hf.1)
  obtain ⟨e', he'⟩ := (CochainComplex.IsKProjective.quasiIso_iff _).mp
    (replacementMap_quasiIso R f.2 hf.2)
  apply Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{v} R) (up ℤ))
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨cochainHomotopyEquiv R e e', by dsimp only [cochainHomotopyEquiv]; rw [he, he']; rfl⟩

/-- Descend the actual tensor of the displayed cell replacements. -/
def functor : DerivedCategory (ModuleCat.{v} R) × DerivedCategory (ModuleCat.{v} R) ⥤
    DerivedCategory (ModuleCat.{v} R) :=
  Localization.lift _ (inverts R) (localization R)

/-- The native computation comparison of the explicit cell model. -/
def fac : localization R ⋙ functor R ≅ replacement R ⋙ source R :=
  Localization.fac _ (inverts R) (localization R)

/-- Tensor the displayed augmentations, after the computation comparison. -/
def counit : localization R ⋙ functor R ⟶ source R :=
  (fac R).hom ≫ Functor.whiskerRight (augmentation R) (source R)

/-- The actual augmentation, inverted only after localization at quasi-isomorphisms. -/
def inputIso : replacement R ⋙ localization R ≅ localization R :=
  NatIso.ofComponents
    (fun X ↦ Localization.isoOfHom (localization R) (qis R)
      ((augmentation R).app X) (augmentation_mem R X))
    (by intro X Y f; exact (Functor.whiskerRight (augmentation R) (localization R)).naturality f)

/-- The two augmentations from a double replacement are homotopic. -/
def augmentationHomotopy (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    Homotopy (CellReplacement.replacementMap (CellReplacement.augmentation K))
      (CellReplacement.augmentation (CellReplacement.replacement K)) := by
  haveI := CellReplacement.replacement_isKProjective (CellReplacement.replacement K)
  haveI := CellReplacement.augmentation_quasiIso K
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKProjective.Qh_map_bijective _ _).injective
  apply (cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)).hom.app
    (CellReplacement.replacement K))).mp
  simp only [DerivedCategory.quotientCompQhIso_hom_naturality]
  congr 1
  apply (cancel_mono (DerivedCategory.Q.map (CellReplacement.augmentation K))).mp
  simp only [← Functor.map_comp, CellReplacement.replacementMap_augmentation]

/-- Coherence of the tensor source on double replacements, proved by chain homotopy. -/
theorem augmentation_coherence (X : CochainComplex (ModuleCat.{v} R) ℤ ×
    CochainComplex (ModuleCat.{v} R) ℤ) :
    (source R).map ((replacement R).map ((augmentation R).app X)) =
      (source R).map ((augmentation R).app ((replacement R).obj X)) :=
  DerivedCategory.Q_map_eq_of_homotopy (ModuleCat.{v} R)
    (cochainHomotopy R (augmentationHomotopy R X.1) (augmentationHomotopy R X.2))

/-- The extension map evaluated on cochains: reverse the localized input augmentation,
then evaluate the comparison on the specified replacement. -/
def liftOnInputs
    (G : DerivedCategory (ModuleCat.{v} R) × DerivedCategory (ModuleCat.{v} R) ⥤
      DerivedCategory (ModuleCat.{v} R))
    (β : localization R ⋙ G ⟶ source R) :
    localization R ⋙ G ⟶ localization R ⋙ functor R :=
  Functor.whiskerRight (inputIso R).inv G ≫
    Functor.whiskerLeft (replacement R) β ≫ (fac R).inv

/-- Descend the specified extension map along the product localization. -/
def lift
    (G : DerivedCategory (ModuleCat.{v} R) × DerivedCategory (ModuleCat.{v} R) ⥤
      DerivedCategory (ModuleCat.{v} R))
    (β : localization R ⋙ G ⟶ source R) : G ⟶ functor R :=
  Localization.liftNatTrans (localization R) (qis R)
    (localization R ⋙ G) (localization R ⋙ functor R) G (functor R) (liftOnInputs R G β)

/-- The descended extension evaluates to the specified augmentation formula. -/
theorem lift_app
    (G : DerivedCategory (ModuleCat.{v} R) × DerivedCategory (ModuleCat.{v} R) ⥤
      DerivedCategory (ModuleCat.{v} R))
    (β : localization R ⋙ G ⟶ source R)
    (X : CochainComplex (ModuleCat.{v} R) ℤ × CochainComplex (ModuleCat.{v} R) ℤ) :
    (lift R G β).app ((localization R).obj X) =
      G.map ((inputIso R).inv.app X) ≫ β.app ((replacement R).obj X) ≫
        (fac R).inv.app X := by
  simp only [lift, Localization.liftNatTrans_app, Localization.Lifting.compLeft_iso,
    Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id,
    liftOnInputs, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]

/-- The explicit extension formula factors the given comparison. -/
theorem lift_fac
    (G : DerivedCategory (ModuleCat.{v} R) × DerivedCategory (ModuleCat.{v} R) ⥤
      DerivedCategory (ModuleCat.{v} R))
    (β : localization R ⋙ G ⟶ source R) :
    Functor.whiskerLeft (localization R) (lift R G β) ≫ counit R = β := by
  ext X
  rw [NatTrans.comp_app, Functor.whiskerLeft_app, lift_app]
  change (G.map ((inputIso R).inv.app X) ≫ β.app ((replacement R).obj X) ≫
    (fac R).inv.app X) ≫ ((fac R).hom.app X ≫
      (source R).map ((augmentation R).app X)) = β.app X
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have h := β.naturality ((augmentation R).app X)
  change G.map ((localization R).map ((augmentation R).app X)) ≫ β.app X =
    β.app ((replacement R).obj X) ≫ (source R).map ((augmentation R).app X) at h
  erw [← h]
  rw [← G.map_comp_assoc]
  change G.map ((inputIso R).inv.app X ≫ (inputIso R).hom.app X) ≫ β.app X = β.app X
  simp only [Iso.inv_hom_id_app]
  exact (congrArg (· ≫ β.app X) (G.map_id ((localization R).obj X))).trans
    (Category.id_comp _)

/-- Every factorization is the displayed lift, by naturality at the input augmentation. -/
theorem lift_unique
    (G : DerivedCategory (ModuleCat.{v} R) × DerivedCategory (ModuleCat.{v} R) ⥤
      DerivedCategory (ModuleCat.{v} R))
    (β : localization R ⋙ G ⟶ source R) (γ : G ⟶ functor R)
    (hγ : Functor.whiskerLeft (localization R) γ ≫ counit R = β) :
    γ = lift R G β := by
  apply Localization.natTrans_ext (localization R) (qis R)
  intro X
  have hγX := NatTrans.congr_app hγ ((replacement R).obj X)
  have he := (fac R).hom.naturality ((augmentation R).app X)
  have hn := γ.naturality ((localization R).map ((augmentation R).app X))
  dsimp only [Functor.comp_map, Functor.id_obj] at he hn
  dsimp only [Functor.whiskerLeft_app, NatTrans.comp_app] at hγX
  haveI := Localization.inverts (localization R) (qis R) _ (augmentation_mem R X)
  apply (cancel_epi (G.map ((localization R).map ((augmentation R).app X)))).mp
  apply (cancel_mono ((fac R).hom.app X)).mp
  rw [hn, Category.assoc]
  simp only [Category.assoc]
  rw [show (functor R).map ((localization R).map ((augmentation R).app X)) ≫
      (fac R).hom.app X = (counit R).app ((replacement R).obj X) by
    exact he.trans (congrArg ((fac R).hom.app ((replacement R).obj X) ≫ ·)
      (augmentation_coherence R X))]
  rw [show γ.app ((localization R).obj ((replacement R).obj X)) ≫
      (counit R).app ((replacement R).obj X) = β.app ((replacement R).obj X) from hγX]
  rw [lift_app]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [← G.map_comp_assoc]
  erw [Category.comp_id]
  change β.app ((replacement R).obj X) =
    G.map ((inputIso R).hom.app X ≫ (inputIso R).inv.app X) ≫
      β.app ((replacement R).obj X)
  simp only [Iso.hom_inv_id_app]
  exact ((congrArg (· ≫ β.app ((replacement R).obj X))
    (G.map_id ((replacement R ⋙ localization R).obj X))).trans (Category.id_comp _)).symm

/-- A genuine terminal right extension, with explicit extension arrows. -/
def terminal : IsTerminal (Functor.RightExtension.mk (functor R) (counit R)) :=
  IsTerminal.ofUniqueHom
    (fun E ↦ CostructuredArrow.homMk (lift R E.left E.hom) (lift_fac R E.left E.hom))
    (fun E m ↦ CostructuredArrow.hom_ext _ _
      (lift_unique R E.left E.hom m.left (by exact m.w.trans (Category.comp_id _))))

/-- The explicit cell model satisfies the native left-derived-functor predicate. -/
instance isLeftDerived :
    (functor R).IsLeftDerivedFunctor (counit R) (qis R) where
  isRightKanExtension := ⟨⟨terminal R⟩⟩

end CellModel

/-- Small coefficients supply an actual cell-model existence certificate. -/
instance has_of_small [Small.{v} R] : Has.{w, v} R :=
  Functor.HasLeftDerivedFunctor.mk' (CellModel.functor R) (CellModel.counit R)

section Computation

variable [Small.{v} R]

omit [HasDerivedCategory.{w} (ModuleCat.{v} R)] in
/-- The actual tensor augmentation is a quasi-isomorphism on two K-projective inputs.
Here both augmentations are homotopy equivalences; no K-flat certificate is used. -/
theorem tensorAugmentation_quasiIso_of_isKProjective
    (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    [K.IsKProjective] [L.IsKProjective] :
    QuasiIso ((cochain R).map
      ((CellReplacement.augmentation K, CellReplacement.augmentation L) :
        (CellReplacement.replacement K, CellReplacement.replacement L) ⟶ (K, L))) := by
  haveI := CellReplacement.replacement_isKProjective K
  haveI := CellReplacement.replacement_isKProjective L
  obtain ⟨e, he⟩ := (CochainComplex.IsKProjective.quasiIso_iff _).mp
    (CellReplacement.augmentation_quasiIso K)
  obtain ⟨e', he'⟩ := (CochainComplex.IsKProjective.quasiIso_iff _).mp
    (CellReplacement.augmentation_quasiIso L)
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨cochainHomotopyEquiv R e e', by
      dsimp only [cochainHomotopyEquiv]
      rw [he, he']⟩

/-- The displayed cell-model counit computes the tensor of two K-projective inputs. -/
theorem cellModelCounit_isIso_of_isKProjective
    (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    [K.IsKProjective] [L.IsKProjective] :
    IsIso ((CellModel.counit R).app (K, L)) := by
  haveI : IsIso ((source R).map ((CellModel.augmentation R).app (K, L))) :=
    Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{v} R) (up ℤ)) _
      (tensorAugmentation_quasiIso_of_isKProjective R K L)
  dsimp only [CellModel.counit, NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

variable [Has.{w, v} R]

/-- Compare the selected native tensor with the displayed cell model by their proved
universal properties. The same native existence witness is used on both sides of its counit. -/
def cellModelIso : derived R ≅ CellModel.functor R :=
  Functor.leftDerivedUnique (LF := derived R) (LF' := CellModel.functor R)
    (α := counit R) (α'₂ := CellModel.counit R) (W := qis R)

@[reassoc]
theorem cellModelIso_counit :
    Functor.whiskerLeft (localization R) (cellModelIso R).hom ≫
      CellModel.counit R = counit R := by
  simpa [cellModelIso, Functor.leftDerivedUnique, Functor.leftDerivedNatIso] using
    Functor.leftDerivedNatTrans_fac (derived R) (CellModel.functor R)
      (counit R) (CellModel.counit R) (qis R) (𝟙 (source R))

/-- The native counit is invertible on two K-projective cochain inputs. -/
theorem counit_isIso_of_isKProjective
    (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    [K.IsKProjective] [L.IsKProjective] :
    IsIso ((counit R).app (K, L)) := by
  haveI := cellModelCounit_isIso_of_isKProjective R K L
  rw [← cellModelIso_counit R]
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  infer_instance

omit [HasDerivedCategory.{w} (ModuleCat.{v} R)] [Has.{w, v} R] in
/-- The total tensor of the two displayed cell replacements is K-projective.

This is the binary cell-filtration calculation: filter by total cell degree, use the
tensor products of the two free cell bases on each graded layer, and extend the
contracting homotopies successively through the resulting direct-sum filtration. -/
theorem cochain_cellReplacements_isKProjective
    (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    ((cochain.{v} R).obj
      (CellReplacement.replacement K, CellReplacement.replacement L)).IsKProjective := by
  sorry

/-- In particular the native counit computes on the two specified cell replacements. -/
theorem counit_isIso_on_cellReplacements
    (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    IsIso ((counit R).app
      (CellReplacement.replacement K, CellReplacement.replacement L)) := by
  haveI := CellReplacement.replacement_isKProjective K
  haveI := CellReplacement.replacement_isKProjective L
  exact counit_isIso_of_isKProjective R _ _

end Computation

end ModuleCat.UniverseTensor


namespace ModuleCat.UniverseTensor.ScalarExtension

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open TensorProduct

universe s

variable {R : Type r} {S : Type s} [CommRing R] [CommRing S]
variable (σ : R →+* S)

/-- The usual extension functor, with the necessary carrier-universe enlargement. -/
abbrev extension : ModuleCat.{v} R ⥤ ModuleCat.{max s v} S :=
  ModuleCat.extendScalars σ

/-- Factor extension through a universe lift, using the explicit tensor equivalence. -/
def extensionLiftIso :
    ModuleCat.uliftFunctor.{s, v} R ⋙ ModuleCat.extendScalars.{r, s, max s v} σ ≅
      ModuleCat.extendScalars.{r, s, v} σ :=
  NatIso.ofComponents
    (fun M ↦
      letI := σ.toAlgebra
      (AlgebraTensorModule.congr (LinearEquiv.refl S S)
        (ULift.moduleEquiv (R := R) (M := M))).toModuleIso)
    (by
      intro M N f
      apply ModuleCat.ExtendScalars.hom_ext
      intro m
      rfl)

/-- Scalar extension preserves small colimits even when the target ring is larger than
source module carriers. Only the lifted extension functor uses an adjunction. -/
theorem extension_preservesSmallColimits :
    PreservesColimitsOfSize.{0, 0} (ModuleCat.extendScalars.{r, s, v} σ) := by
  letI : PreservesColimitsOfSize.{v, v} (ModuleCat.uliftFunctor.{s, v} R) :=
    ModuleCat.uliftFunctor.preservesSmallColimitsOfSize R
  letI : PreservesColimitsOfSize.{0, 0} (ModuleCat.uliftFunctor.{s, v} R) :=
    preservesSmallestColimits_of_preservesColimits _
  exact preservesColimits_of_natIso (extensionLiftIso σ)

/-- The canonical binary base-change isomorphism; no tensor unit is used. -/
def moduleIso (M N : ModuleCat.{v} R) :
    (tensor S).obj ((extension σ).obj M, (extension σ).obj N) ≅
      (extension σ).obj ((tensor R).obj (M, N)) :=
  letI := σ.toAlgebra
  (AlgebraTensorModule.distribBaseChange R S M N).symm.toModuleIso

open scoped TensorProduct ChangeOfRings

@[simp]
theorem moduleIso_hom_tmul (M N : ModuleCat.{v} R) (a b : S) (m : M) (n : N) :
    (moduleIso σ M N).hom ((a ⊗ₜ[R,σ] m) ⊗ₜ[S] (b ⊗ₜ[R,σ] n)) =
      (a * b) ⊗ₜ[R,σ] (m ⊗ₜ[R] n) := by
  letI := σ.toAlgebra
  exact AlgebraTensorModule.distribBaseChange_symm_tmul R S m n a b

@[simp]
theorem moduleIso_inv_tmul (M N : ModuleCat.{v} R) (c : S) (m : M) (n : N) :
    (moduleIso σ M N).inv (c ⊗ₜ[R,σ] (m ⊗ₜ[R] n)) =
      (c ⊗ₜ[R,σ] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[R,σ] n) := rfl

@[reassoc]
theorem moduleIso_inv_natural {M M' N N' : ModuleCat.{v} R}
    (f : M ⟶ M') (g : N ⟶ N') :
    (extension σ).map ((tensor R).map (f, g)) ≫ (moduleIso σ M' N').inv =
      (moduleIso σ M N).inv ≫
        (tensor S).map ((extension σ).map f, (extension σ).map g) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [tmul_zero, map_zero]
  | tmul m n => rfl
  | add x y hx hy => simpa only [tmul_add, map_add] using congrArg₂ (· + ·) hx hy

@[reassoc]
theorem moduleIso_hom_natural {M M' N N' : ModuleCat.{v} R}
    (f : M ⟶ M') (g : N ⟶ N') :
    (tensor S).map ((extension σ).map f, (extension σ).map g) ≫
        (moduleIso σ M' N').hom =
      (moduleIso σ M N).hom ≫ (extension σ).map ((tensor R).map (f, g)) := by
  rw [← cancel_mono (moduleIso σ M' N').inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [moduleIso_inv_natural, Iso.hom_inv_id_assoc]

/-- Extension of scalars applied degree by degree. -/
abbrev map : CochainComplex (ModuleCat.{v} R) ℤ ⥤
    CochainComplex (ModuleCat.{max s v} S) ℤ :=
  (extension σ).mapHomologicalComplex (up ℤ)

abbrev mappedBicomplex (K L : CochainComplex (ModuleCat.{v} R) ℤ) :=
  ((extension σ).mapHomologicalComplex₂ (up ℤ) (up ℤ)).obj
    (((bicomplex R).obj K).obj L)

abbrev targetBicomplex (K L : CochainComplex (ModuleCat.{v} R) ℤ) :=
  ((bicomplex S).obj ((map σ).obj K)).obj ((map σ).obj L)

/-- Base change commutes with the second bicomplex differential. -/
theorem moduleIso_comm₂ (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    (i j j' : ℤ) (_h : (up ℤ).Rel j j') :
    (moduleIso σ (K.X i) (L.X j)).hom ≫ ((mappedBicomplex σ K L).X i).d j j' =
      ((targetBicomplex σ K L).X i).d j j' ≫
        (moduleIso σ (K.X i) (L.X j')).hom := by
  simpa [tensor, curried] using (moduleIso_hom_natural σ (𝟙 (K.X i)) (L.d j j')).symm

/-- Base change commutes with the first bicomplex differential. -/
theorem moduleIso_comm₁ (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    (i i' j : ℤ) (_h : (up ℤ).Rel i i') :
    (moduleIso σ (K.X i) (L.X j)).hom ≫ ((mappedBicomplex σ K L).d i i').f j =
      ((targetBicomplex σ K L).d i i').f j ≫
        (moduleIso σ (K.X i') (L.X j)).hom := by
  simpa [tensor, curried] using (moduleIso_hom_natural σ (K.d i i') (𝟙 (L.X j))).symm

/-- The standard tensor bicomplex comparison, assembled columnwise. -/
def bicomplexIso (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    targetBicomplex σ K L ≅ mappedBicomplex σ K L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ HomologicalComplex.Hom.isoOfComponents
      (fun j ↦ moduleIso σ (K.X i) (L.X j)) (moduleIso_comm₂ σ K L i))
    (by
      intro i i' h
      apply HomologicalComplex.hom_ext
      intro j
      exact moduleIso_comm₁ σ K L i i' j h)

/-- Totalize the bidegree comparison and then commute extension with direct-sum totalization. -/
def comparison (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    (cochain S).obj ((map σ).obj K, (map σ).obj L) ⟶
      (map σ).obj ((cochain R).obj (K, L)) :=
  (HomologicalComplex₂.total.mapIso (bicomplexIso σ K L) (up ℤ)).hom ≫
    HomologicalComplex₂.Total.Map.Comparison.hom (extension σ)
      (((bicomplex R).obj K).obj L) (up ℤ)

/-- Extension preserves the coproducts in every total degree, including across universes. -/
theorem comparison_isIso (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    IsIso (comparison σ K L) := by
  letI : PreservesColimitsOfSize.{0, 0} (extension σ) := extension_preservesSmallColimits σ
  letI := HomologicalComplex₂.Total.Map.Comparison.isIso_of_preservesColimits
    (extension σ) (((bicomplex R).obj K).obj L) (up ℤ)
  unfold comparison
  infer_instance

/-- The inverse of the specified total comparison. Its invertibility is proved above. -/
def comparisonIso (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    (cochain S).obj ((map σ).obj K, (map σ).obj L) ≅
      (map σ).obj ((cochain R).obj (K, L)) :=
  @asIso _ _ _ _ (comparison σ K L) (comparison_isIso σ K L)

abbrev comparisonInv (K L : CochainComplex (ModuleCat.{v} R) ℤ) :=
  (comparisonIso σ K L).inv

set_option backward.isDefEq.respectTransparency false in
/-- On each direct-sum summand, total comparison is the specified module comparison. -/
@[reassoc]
theorem ι_comparison (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    (i j n : ℤ) (h : i + j = n) :
    cochainι S ((map σ).obj K) ((map σ).obj L) i j n h ≫
        (comparison σ K L).f n =
      (moduleIso σ (K.X i) (L.X j)).hom ≫
        (extension σ).map (cochainι R K L i j n h) := by
  change (targetBicomplex σ K L).ιTotal (up ℤ) i j n h ≫
    ((HomologicalComplex₂.total.map (bicomplexIso σ K L).hom (up ℤ)).f n ≫
      (HomologicalComplex₂.Total.Map.Comparison.hom (extension σ)
        (((bicomplex R).obj K).obj L) (up ℤ)).f n) = _
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
    HomologicalComplex₂.Total.Map.Comparison.ι_hom]
  rfl

/-- Compatibility with the signed total differential, without a boundedness assumption. -/
@[reassoc]
theorem comparison_comm (K L : CochainComplex (ModuleCat.{v} R) ℤ) (n n' : ℤ) :
    (comparison σ K L).f n ≫ ((map σ).obj ((cochain R).obj (K, L))).d n n' =
      ((cochain S).obj ((map σ).obj K, (map σ).obj L)).d n n' ≫
        (comparison σ K L).f n' :=
  (comparison σ K L).comm n n'

/-- The forward map has the specified formula on pure tensors in each total summand. -/
@[simp]
theorem comparison_ι_tmul (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    (i j n : ℤ) (h : i + j = n) (a b : S) (m : K.X i) (x : L.X j) :
    (comparison σ K L).f n
        (cochainι S ((map σ).obj K) ((map σ).obj L) i j n h
          ((a ⊗ₜ[R,σ] m) ⊗ₜ[S] (b ⊗ₜ[R,σ] x))) =
      (extension σ).map (cochainι R K L i j n h)
        ((a * b) ⊗ₜ[R,σ] (m ⊗ₜ[R] x)) := by
  have hι := congrArg (fun f ↦ f ((a ⊗ₜ[R,σ] m) ⊗ₜ[S] (b ⊗ₜ[R,σ] x)))
    (ι_comparison σ K L i j n h)
  change (comparison σ K L).f n
      (cochainι S ((map σ).obj K) ((map σ).obj L) i j n h
        ((a ⊗ₜ[R,σ] m) ⊗ₜ[S] (b ⊗ₜ[R,σ] x))) =
    (extension σ).map (cochainι R K L i j n h)
      ((moduleIso σ (K.X i) (L.X j)).hom
        ((a ⊗ₜ[R,σ] m) ⊗ₜ[S] (b ⊗ₜ[R,σ] x))) at hι
  rw [moduleIso_hom_tmul] at hι
  exact hι

/-- Naturality in both cochain inputs, proved on the direct-sum summands. -/
@[reassoc]
theorem comparison_natural {K K' L L' : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    (cochain S).map ((map σ).map f, (map σ).map g) ≫ comparison σ K' L' =
      comparison σ K L ≫ (map σ).map ((cochain R).map (f, g)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  simp only [HomologicalComplex.comp_f]
  rw [ι_cochain_map_assoc, ι_comparison, ι_comparison_assoc]
  change (tensor S).map ((extension σ).map (f.f i), (extension σ).map (g.f j)) ≫
      (moduleIso σ (K'.X i) (L'.X j)).hom ≫
        (extension σ).map (cochainι R K' L' i j n h) =
    (moduleIso σ (K.X i) (L.X j)).hom ≫
      (extension σ).map (cochainι R K L i j n h) ≫
        (extension σ).map (((cochain R).map (f, g)).f n)
  rw [← Functor.map_comp, ι_cochain_map, Functor.map_comp,
    moduleIso_hom_natural_assoc]

@[reassoc (attr := simp)]
theorem comparison_comparisonInv (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    comparison σ K L ≫ comparisonInv σ K L = 𝟙 _ :=
  (comparisonIso σ K L).hom_inv_id

@[reassoc (attr := simp)]
theorem comparisonInv_comparison (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    comparisonInv σ K L ≫ comparison σ K L = 𝟙 _ :=
  (comparisonIso σ K L).inv_hom_id

/-- The reverse comparison has the inverse base-change formula on every summand. -/
@[reassoc]
theorem map_ι_comparisonInv (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    (i j n : ℤ) (h : i + j = n) :
    (extension σ).map (cochainι R K L i j n h) ≫ (comparisonInv σ K L).f n =
      (moduleIso σ (K.X i) (L.X j)).inv ≫
        cochainι S ((map σ).obj K) ((map σ).obj L) i j n h := by
  rw [← cancel_epi (moduleIso σ (K.X i) (L.X j)).hom]
  rw [← Category.assoc, ← ι_comparison, Category.assoc]
  change _ ≫ ((comparison σ K L ≫ comparisonInv σ K L).f n) = _
  rw [comparison_comparisonInv]
  simp

/-- The inverse map has the specified formula on each extended total summand. -/
@[simp]
theorem comparisonInv_map_ι_tmul (K L : CochainComplex (ModuleCat.{v} R) ℤ)
    (i j n : ℤ) (h : i + j = n) (c : S) (m : K.X i) (x : L.X j) :
    (comparisonInv σ K L).f n
        ((extension σ).map (cochainι R K L i j n h) (c ⊗ₜ[R,σ] (m ⊗ₜ[R] x))) =
      cochainι S ((map σ).obj K) ((map σ).obj L) i j n h
        ((c ⊗ₜ[R,σ] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[R,σ] x)) := by
  have hι := congrArg (fun f ↦ f (c ⊗ₜ[R,σ] (m ⊗ₜ[R] x)))
    (map_ι_comparisonInv σ K L i j n h)
  change (comparisonInv σ K L).f n
      ((extension σ).map (cochainι R K L i j n h) (c ⊗ₜ[R,σ] (m ⊗ₜ[R] x))) =
    cochainι S ((map σ).obj K) ((map σ).obj L) i j n h
      ((moduleIso σ (K.X i) (L.X j)).inv (c ⊗ₜ[R,σ] (m ⊗ₜ[R] x))) at hι
  rw [moduleIso_inv_tmul] at hι
  exact hι

/-- The binary comparison as a natural isomorphism of the two specified total-tensor functors. -/
def naturalIso :
    (map σ : CochainComplex (ModuleCat.{v} R) ℤ ⥤
      CochainComplex (ModuleCat.{max s v} S) ℤ).prod
        (map σ : CochainComplex (ModuleCat.{v} R) ℤ ⥤
          CochainComplex (ModuleCat.{max s v} S) ℤ) ⋙ cochain.{max s v} S ≅
        cochain.{v} R ⋙ (map σ : CochainComplex (ModuleCat.{v} R) ℤ ⥤
          CochainComplex (ModuleCat.{max s v} S) ℤ) :=
  NatIso.ofComponents (fun X ↦ comparisonIso σ X.1 X.2)
    (fun f ↦ comparison_natural σ f.1 f.2)

/-- Naturality of the reverse comparison in both inputs. -/
@[reassoc]
theorem comparisonInv_natural {K K' L L' : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    (map σ).map ((cochain R).map (f, g)) ≫ comparisonInv σ K' L' =
      comparisonInv σ K L ≫ (cochain S).map ((map σ).map f, (map σ).map g) := by
  letI := comparison_isIso σ K' L'
  rw [← cancel_mono (comparison σ K' L')]
  simp only [Category.assoc, comparisonInv_comparison, Category.comp_id]
  rw [comparison_natural, comparisonInv_comparison_assoc]

/-- Compatibility of the inverse with the signed total differential. -/
@[reassoc]
theorem comparisonInv_comm (K L : CochainComplex (ModuleCat.{v} R) ℤ) (n n' : ℤ) :
    (comparisonInv σ K L).f n ≫
        ((cochain S).obj ((map σ).obj K, (map σ).obj L)).d n n' =
      ((map σ).obj ((cochain R).obj (K, L))).d n n' ≫
        (comparisonInv σ K L).f n' :=
  (comparisonInv σ K L).comm n n'

end ModuleCat.UniverseTensor.ScalarExtension

namespace ModuleCat.UniverseTensor
section ScalarExtensionLinearEquiv
open scoped TensorProduct
variable {R : Type r} [CommRing R] {S : Type s} [CommRing S] [Algebra R S]
variable {M N : Type v} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

def moduleTensorComparisonLinearEquiv :
    ((S ⊗[R] M) ⊗[S] (S ⊗[R] N)) ≃ₗ[S] S ⊗[R] (M ⊗[R] N) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S M N).symm

end ScalarExtensionLinearEquiv
end ModuleCat.UniverseTensor


namespace ModuleCat.CellReplacement

open CategoryTheory CategoryTheory.Limits ComplexShape
open scoped ZeroObject

universe v' r' s'

section MappedCells

variable {R : Type r'} [Ring R] [Small.{v} R]
variable {S : Type s'} [Ring S]
variable (T : ModuleCat.{v} R ⥤ ModuleCat.{v'} S) [T.Additive]

omit [Small.{v} R] in
/-- The two images of the displayed biproduct inclusions detect equality.
Only additivity is used, so this also applies across carrier universes. -/
private theorem mappedCell_ext {A B : ModuleCat.{v} R} {N : ModuleCat.{v'} S}
    {f g : T.obj (A ⊞ B) ⟶ N}
    (h₁ : T.map biprod.inl ≫ f = T.map biprod.inl ≫ g)
    (h₂ : T.map biprod.inr ≫ f = T.map biprod.inr ≫ g) : f = g := by
  have ht : T.map (biprod.fst : A ⊞ B ⟶ A) ≫ T.map biprod.inl +
      T.map (biprod.snd : A ⊞ B ⟶ B) ≫ T.map biprod.inr = 𝟙 _ := by
    rw [← T.map_comp, ← T.map_comp, ← T.map_add, biprod.total, T.map_id]
  calc
    f = (T.map biprod.fst ≫ T.map biprod.inl +
        T.map biprod.snd ≫ T.map biprod.inr) ≫ f := by rw [ht, Category.id_comp]
    _ = (T.map biprod.fst ≫ T.map biprod.inl +
        T.map biprod.snd ≫ T.map biprod.inr) ≫ g := by
      simp only [Preadditive.add_comp, Category.assoc, h₁, h₂]
    _ = g := by rw [ht, Category.id_comp]

/-- Extend a null homotopy across the image of a displayed cell attachment.
The new cells need only have projective images. -/
private theorem exists_mappedCell_nullHomotopy_extension
    {F K : Complex.{v} R} (φ : F ⟶ K)
    (hproj : ∀ i, Projective (T.obj (freeCells φ i)))
    {L : CochainComplex (ModuleCat.{v'} S) ℤ} (hL : L.Acyclic)
    (f : (T.mapHomologicalComplex (up ℤ)).obj (nextComplex φ) ⟶ L)
    (h : ∀ i j, (up ℤ).Rel j i → (T.obj (F.X i) ⟶ L.X j))
    (hc : ∀ i, (T.map ((inclusion φ).f i)) ≫ f.f i =
      T.map (F.d i (i + 1)) ≫ h (i + 1) i (by simp) +
        h i (i - 1) (by simp) ≫ L.d (i - 1) i) :
    ∃ h' : ∀ i j, (up ℤ).Rel j i → (T.obj ((nextComplex φ).X i) ⟶ L.X j),
      (∀ i j hij, T.map biprod.inl ≫ h' i j hij = h i j hij) ∧
      (∀ i, f.f i = T.map ((nextComplex φ).d i (i + 1)) ≫
          h' (i + 1) i (by simp) + h' i (i - 1) (by simp) ≫ L.d (i - 1) i) := by
  classical
  have hb : ∀ (i j : ℤ) (_ : (up ℤ).Rel j i),
      ∃ t : T.obj (freeCells φ i) ⟶ L.X j,
        t ≫ L.d j i = T.map biprod.inr ≫ f.f i -
          T.map (evaluateY φ i) ≫ h (i + 1) i (by simp) := by
    intro i j hij
    have hy : evaluateY φ i ≫ F.d (i + 1) (i + 1 + 1) = 0 := by
      apply ModuleCat.hom_ext
      apply (cellBasis φ i).ext
      intro c
      change (F.d (i + 1) (i + 1 + 1))
        (((cellBasis φ i).constr ℕ (fun c => c.y)) (cellBasis φ i c)) = 0
      simpa only [Module.Basis.constr_basis] using c.dy
    let a : T.obj (freeCells φ i) ⟶ L.X i :=
      T.map biprod.inr ≫ f.f i - T.map (evaluateY φ i) ≫ h (i + 1) i (by simp)
    have hz : a ≫ L.d i (i + 1) = 0 := by
      have hh := congrArg (fun k => T.map (evaluateY φ i) ≫ k) (hc (i + 1))
      have hn : i + 1 - 1 = i := by omega
      simp only [Preadditive.comp_add, ← Category.assoc, ← T.map_comp,
        hy, T.map_zero, zero_comp, zero_add] at hh
      have hidx (j : ℤ) (hj : j = i) (hji : (up ℤ).Rel j (i + 1)) :
          (T.map (evaluateY φ i) ≫ h (i + 1) j hji) ≫ L.d j (i + 1) =
            (T.map (evaluateY φ i) ≫ h (i + 1) i (by simp)) ≫ L.d i (i + 1) := by
        subst j
        rfl
      have hh' := hh.trans (hidx (i + 1 - 1) hn (by simp))
      dsimp only [a]
      rw [Preadditive.sub_comp, Category.assoc, f.comm i (i + 1)]
      change T.map biprod.inr ≫
        (T.map ((nextComplex φ).d i (i + 1)) ≫ f.f (i + 1)) - _ = 0
      rw [← Category.assoc, ← T.map_comp]
      simp only [nextComplex, CochainComplex.of_d, nextDifferential, biprod.inr_desc]
      rw [T.map_comp]
      apply sub_eq_zero.mpr
      simpa only [inclusion, T.map_comp, Category.assoc] using hh'
    have he : (L.sc' j i (i + 1)).Exact :=
      (L.exactAt_iff' j i (i + 1) ((up ℤ).prev_eq' hij) (by simp)).mp (hL i)
    letI := hproj i
    exact ⟨he.liftFromProjective a hz, he.liftFromProjective_comp a hz⟩
  choose t ht using hb
  let h' (i j : ℤ) (hij : (up ℤ).Rel j i) :
      T.obj ((nextComplex φ).X i) ⟶ L.X j :=
    T.map biprod.fst ≫ h i j hij + T.map biprod.snd ≫ t i j hij
  have hleft (i j : ℤ) (hij : (up ℤ).Rel j i) :
      T.map biprod.inl ≫ h' i j hij = h i j hij := by
    simp [h', ← Category.assoc, ← T.map_comp]
  have hright (i j : ℤ) (hij : (up ℤ).Rel j i) :
      T.map biprod.inr ≫ h' i j hij = t i j hij := by
    simp [h', ← Category.assoc, ← T.map_comp]
  refine ⟨h', hleft, ?_⟩
  intro i
  apply mappedCell_ext T
  · simp only [Preadditive.comp_add, ← Category.assoc, ← T.map_comp,
      nextComplex, CochainComplex.of_d, nextDifferential, biprod.inl_desc]
    rw [T.map_comp, Category.assoc, hleft, hleft]
    exact hc i
  · simp only [Preadditive.comp_add, ← Category.assoc, ← T.map_comp,
      nextComplex, CochainComplex.of_d, nextDifferential, biprod.inr_desc]
    rw [T.map_comp, Category.assoc, hleft, hright, ht]
    abel

/-- A colimit-preserving additive functor sends the displayed replacement to a
K-projective complex whenever the displayed free cells have projective images.
The proof extends null homotopies on the actual cell stages and descends them
along their actual colimit; it uses no K-flat certificate. -/
theorem map_replacement_isKProjective
    [PreservesColimitsOfSize.{0, 0} T]
    (K : Complex.{v} R)
    (hproj : ∀ n i, Projective (T.obj (freeCells (stage K n).augmentation i))) :
    CochainComplex.IsKProjective
      ((T.mapHomologicalComplex (up ℤ)).obj (replacement K)) := by
  classical
  refine ⟨fun {L} f hL => ?_⟩
  let H (n : ℕ) :=
    { h : ∀ i j, (up ℤ).Rel j i → (T.obj ((stage K n).complex.X i) ⟶ L.X j) //
      ∀ i, T.map ((colimit.ι (diagram K) n).f i) ≫ f.f i =
        T.map ((stage K n).complex.d i (i + 1)) ≫ h (i + 1) i (by simp) +
          h i (i - 1) (by simp) ≫ L.d (i - 1) i }
  have h0 : H 0 := ⟨fun _ _ _ => 0, by
    intro i
    have hz : IsZero (((stage K 0).complex).X i) := by
      change IsZero ((HomologicalComplex.eval (ModuleCat.{v} R) (up ℤ) i).obj
        (0 : Complex.{v} R))
      exact Functor.map_isZero _ (isZero_zero _)
    exact (T.map_isZero hz).eq_of_src _ _⟩
  have he (n : ℕ) (h : H n) : ∃ h' : H (n + 1),
      ∀ i j hij, T.map ((transition K n).f i) ≫ h'.1 i j hij = h.1 i j hij := by
    have hw : inclusion (stage K n).augmentation ≫ colimit.ι (diagram K) (n + 1) =
        colimit.ι (diagram K) n := by
      have hw := colimit.w (diagram K) (homOfLE (Nat.le_succ n))
      change (Functor.ofSequence (transition K)).map (homOfLE (Nat.le_succ n)) ≫ _ = _ at hw
      rw [Functor.ofSequence_map_homOfLE_succ] at hw
      exact hw
    obtain ⟨h', hh', hc⟩ := exists_mappedCell_nullHomotopy_extension T
      (stage K n).augmentation (hproj n) hL
      (((T.mapHomologicalComplex (up ℤ)).map (colimit.ι (diagram K) (n + 1))) ≫ f) h.1
      (by
        intro i
        change T.map ((inclusion (stage K n).augmentation).f i) ≫
          (T.map ((colimit.ι (diagram K) (n + 1)).f i) ≫ f.f i) = _
        rw [← Category.assoc, ← T.map_comp]
        have hwf := congrArg (fun g => g.f i) hw
        change T.map ((inclusion (stage K n).augmentation).f i ≫
          (colimit.ι (diagram K) (n + 1)).f i) ≫ f.f i = _
        rw [show (inclusion (stage K n).augmentation).f i ≫
          (colimit.ι (diagram K) (n + 1)).f i = (colimit.ι (diagram K) n).f i from hwf]
        exact h.2 i)
    exact ⟨⟨h', hc⟩, hh'⟩
  choose extend hextend using he
  let hs : (n : ℕ) → H n := fun n =>
    Nat.rec (motive := H) h0 (fun n h => extend n h) n
  have hs_comm (n : ℕ) (i j : ℤ) (hij : (up ℤ).Rel j i) :
      T.map ((transition K n).f i) ≫ (hs (n + 1)).1 i j hij = (hs n).1 i j hij :=
    hextend n (hs n) i j hij
  let E := HomologicalComplex.eval (ModuleCat.{v} R) (up ℤ)
  let c (i j : ℤ) (hij : (up ℤ).Rel j i) : Cocone (diagram K ⋙ E i ⋙ T) :=
    { pt := L.X j
      ι := NatTrans.ofSequence (fun n => (hs n).1 i j hij) (by
        intro n
        change T.map (((Functor.ofSequence (transition K)).map
          (homOfLE (Nat.le_succ n))).f i) ≫ (hs (n + 1)).1 i j hij =
            (hs n).1 i j hij ≫ 𝟙 _
        rw [Functor.ofSequence_map_homOfLE_succ, Category.comp_id]
        exact hs_comm n i j hij) }
  let hc (i : ℤ) := isColimitOfPreserves T
    (isColimitOfPreserves (E i) (colimit.isColimit (diagram K)))
  let h (i j : ℤ) (hij : (up ℤ).Rel j i) :
      T.obj ((replacement K).X i) ⟶ L.X j := (hc i).desc (c i j hij)
  have hι (n : ℕ) (i j : ℤ) (hij : (up ℤ).Rel j i) :
      T.map ((colimit.ι (diagram K) n).f i) ≫ h i j hij = (hs n).1 i j hij :=
    (hc i).fac (c i j hij) n
  have hf : f = Homotopy.nullHomotopicMap'
      (C := (T.mapHomologicalComplex (up ℤ)).obj (replacement K)) (D := L) h := by
    ext i : 1
    rw [Homotopy.nullHomotopicMap'_f (show (up ℤ).Rel (i - 1) i by simp)
      (show (up ℤ).Rel i (i + 1) by simp)]
    apply (hc i).hom_ext
    intro n
    change T.map ((colimit.ι (diagram K) n).f i) ≫ f.f i =
      T.map ((colimit.ι (diagram K) n).f i) ≫
        (T.map ((replacement K).d i (i + 1)) ≫ h (i + 1) i (by simp) +
          h i (i - 1) (by simp) ≫ L.d (i - 1) i)
    have hj : (colimit.ι (diagram K) n).f i ≫ (replacement K).d i (i + 1) =
        (stage K n).complex.d i (i + 1) ≫ (colimit.ι (diagram K) n).f (i + 1) :=
      (colimit.ι (diagram K) n).comm i (i + 1)
    rw [Preadditive.comp_add, ← Category.assoc, ← T.map_comp,
      hj, T.map_comp, Category.assoc, hι, ← Category.assoc, hι]
    exact (hs n).2 i
  exact ⟨(Homotopy.ofEq hf).trans (Homotopy.nullHomotopy'
    (C := (T.mapHomologicalComplex (up ℤ)).obj (replacement K)) (D := L) h)⟩

end MappedCells

end ModuleCat.CellReplacement

namespace ModuleCat.UniverseTensor.ScalarExtension

universe s

variable {R : Type r} {S : Type s} [CommRing R] [CommRing S] [Small.{v} R]

/-- Extension of scalars carries the specified cell replacement to a K-projective
complex in carrier universe `max s v`. The new cells have the base-changed basis. -/
theorem map_cellReplacement_isKProjective (σ : R →+* S)
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    ((map σ).obj (CellReplacement.replacement K)).IsKProjective := by
  letI : PreservesColimitsOfSize.{0, 0} (extension σ) := extension_preservesSmallColimits σ
  apply CellReplacement.map_replacement_isKProjective (extension σ) K
  intro n i
  letI := σ.toAlgebra
  exact ModuleCat.projective_of_free
    ((CellReplacement.cellBasis (CellReplacement.stage K n).augmentation i).baseChange S)

variable [HasDerivedCategory.{w} (ModuleCat.{max s v} S)] [Has.{w, max s v} S]

/-- The native target tensor counit computes on the two actual extended cell
replacements, with the enlarged carrier universe and the given native witness. -/
theorem counit_isIso_on_extended_cellReplacements (σ : R →+* S)
    (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    IsIso ((counit S).app
      ((map σ).obj (CellReplacement.replacement K),
        (map σ).obj (CellReplacement.replacement L))) := by
  haveI := map_cellReplacement_isKProjective σ K
  haveI := map_cellReplacement_isKProjective σ L
  exact counit_isIso_of_isKProjective S _ _

end ModuleCat.UniverseTensor.ScalarExtension
