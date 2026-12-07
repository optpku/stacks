module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber.Lifts
public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisAction
public import Mathlib.CategoryTheory.Galois.Topology
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.PreGaloisCategory
open CategoryTheory.Functor
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme
variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- The finite-set fiber functor retains the actual scheme-valued lifts. -/
def finiteEtaleFiberAt [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) : FiniteEtale X ⥤ FintypeCat.{u} :=
  finiteEtaleLiftFiber s

/-- The étale fundamental group is the automorphism group of the actual
finite étale fiber functor, with its canonical profinite topology. -/
abbrev fundamentalGroup [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) := Aut (finiteEtaleFiberAt s)

/-- Base change uses the common comparison of actual lifts. -/
def finiteEtaleFiberBaseChangeIso [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    finiteEtaleBaseChange f ⋙ finiteEtaleFiberAt s ≅ finiteEtaleFiberAt (s ≫ f) :=
  finiteEtaleLiftFiberBaseChangeIso f s

/-- The separably closed facade retains the common finite-set functor. -/
theorem finiteEtaleFiberAt_eq_lifts [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    finiteEtaleFiberAt s = finiteEtaleLiftFiber s := rfl

/-- The separably closed facade retains the specified common comparison. -/
theorem finiteEtaleFiberBaseChangeIso_eq_lifts [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    finiteEtaleFiberBaseChangeIso f s = finiteEtaleLiftFiberBaseChangeIso f s := rfl

/-- Transport the lift fiber along an equality of its specified base point. -/
def finiteEtaleFiberAtCongr [IsSepClosed Ω] {s t : Spec (.of Ω) ⟶ X} (h : s = t) :
    finiteEtaleFiberAt s ≅ finiteEtaleFiberAt t :=
  eqToIso (congrArg finiteEtaleFiberAt h)

/-- Transporting the base-point equality preserves the actual scheme lift. -/
@[simp]
theorem finiteEtaleFiberAtCongr_hom_left [IsSepClosed Ω]
    {s t : Spec (.of Ω) ⟶ X} (h : s = t) (V : FiniteEtale X)
    (a : (finiteEtaleFiberAt s).obj V) :
    ((finiteEtaleFiberAtCongr h).hom.app V a).left = a.left := by
  subst t
  rfl

/-- Iterated pullback uses the same fiber comparison as pullback along the
composite, via the canonical pullback associativity isomorphism. -/
theorem finiteEtaleFiberBaseChangeIso_comp_apply [IsSepClosed Ω]
    {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : Spec (.of Ω) ⟶ X)
    (V : FiniteEtale Z)
    (b : (finiteEtaleFiberAt s).obj ((finiteEtaleBaseChange (f ≫ g)).obj V)) :
    (finiteEtaleFiberAtCongr (Category.assoc s f g)).hom.app V
        ((finiteEtaleFiberBaseChangeIso g (s ≫ f)).hom.app V
          ((finiteEtaleFiberBaseChangeIso f s).hom.app
            ((finiteEtaleBaseChange g).obj V)
            ((finiteEtaleFiberAt s).map
              ((MorphismProperty.Over.pullbackComp (P := finiteEtaleMorphism)
                (Q := ⊤) f g).hom.app V) b))) =
      (finiteEtaleFiberBaseChangeIso (f ≫ g) s).hom.app V b := by
  apply Over.OverMorphism.ext
  rw [finiteEtaleFiberAtCongr_hom_left]
  change ((b.left ≫ ((MorphismProperty.Over.pullbackComp
      (P := finiteEtaleMorphism) (Q := ⊤) f g).hom.app V).left) ≫
      pullback.fst (pullback.snd V.hom g) f) ≫
      pullback.fst V.hom g = b.left ≫ pullback.fst V.hom (f ≫ g)
  simp only [Category.assoc]
  exact congrArg (fun h ↦ b.left ≫ h)
    (MorphismProperty.Over.pullbackComp_left_fst_fst
      (P := finiteEtaleMorphism) (Q := ⊤) f g V)

namespace Hom

/-- A scheme morphism induces a fundamental-group homomorphism by
whiskering with finite étale base change and the specified fiber comparison. -/
def fundamentalGroupMap [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    ContinuousMonoidHom (Scheme.fundamentalGroup s) (Scheme.fundamentalGroup (s ≫ f)) where
  toFun a := (finiteEtaleFiberBaseChangeIso f s).conjAut
    (((whiskeringLeft (FiniteEtale Y) (FiniteEtale X) FintypeCat).obj
      (finiteEtaleBaseChange f)).mapAut (finiteEtaleFiberAt s) a)
  map_one' := ((finiteEtaleFiberBaseChangeIso f s).conjAut.toMonoidHom.comp
    (((whiskeringLeft (FiniteEtale Y) (FiniteEtale X) FintypeCat).obj
      (finiteEtaleBaseChange f)).mapAut (finiteEtaleFiberAt s))).map_one
  map_mul' := ((finiteEtaleFiberBaseChangeIso f s).conjAut.toMonoidHom.comp
    (((whiskeringLeft (FiniteEtale Y) (FiniteEtale X) FintypeCat).obj
      (finiteEtaleBaseChange f)).mapAut (finiteEtaleFiberAt s))).map_mul
  continuous_toFun := by
    rw [Topology.IsInducing.continuous_iff
      (autEmbedding_isClosedEmbedding _).isInducing, continuous_pi_iff]
    intro V
    change Continuous fun a : Scheme.fundamentalGroup s ↦
      ((finiteEtaleFiberBaseChangeIso f s).app V).conjAut
        (autEmbedding (finiteEtaleFiberAt s) a ((finiteEtaleBaseChange f).obj V))
    exact continuous_of_discreteTopology.comp
      ((continuous_apply _).comp continuous_induced_dom)

/-- The map on automorphism groups obtained from the finite étale (``packed'')
fiber presentation.  This name is kept separate from the geometric-point
facade so that both presentations can be compared without unfolding either
implementation. -/
abbrev packedMap [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    ContinuousMonoidHom (Scheme.fundamentalGroup s)
      (Scheme.fundamentalGroup (s ≫ f)) :=
  fundamentalGroupMap f s

/-- The induced homomorphism is the conjugate of the actual whiskered
automorphism under the specified geometric fiber comparison. -/
theorem fundamentalGroupMap_apply [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (a : Scheme.fundamentalGroup s) :
    fundamentalGroupMap f s a = (finiteEtaleFiberBaseChangeIso f s).conjAut
      (((whiskeringLeft (FiniteEtale Y) (FiniteEtale X) FintypeCat).obj
        (finiteEtaleBaseChange f)).mapAut (finiteEtaleFiberAt s) a) := rfl

/-- Evaluation of the induced automorphism is conjugation by the specified
base-change comparison. -/
theorem fundamentalGroupMap_hom_app [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (a : Scheme.fundamentalGroup s)
    (V : FiniteEtale Y) (t : (finiteEtaleFiberAt (s ≫ f)).obj V) :
    (fundamentalGroupMap f s a).hom.app V t =
      (finiteEtaleFiberBaseChangeIso f s).hom.app V
        (a.hom.app ((finiteEtaleBaseChange f).obj V)
          ((finiteEtaleFiberBaseChangeIso f s).inv.app V t)) := rfl

/-- The base-change comparison intertwines the source automorphism with the
induced automorphism, on every finite étale object. -/
theorem fundamentalGroupMap_hom_app_baseChange [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (a : Scheme.fundamentalGroup s)
    (V : FiniteEtale Y)
    (t : (finiteEtaleFiberAt s).obj ((finiteEtaleBaseChange f).obj V)) :
    (fundamentalGroupMap f s a).hom.app V
        ((finiteEtaleFiberBaseChangeIso f s).hom.app V t) =
      (finiteEtaleFiberBaseChangeIso f s).hom.app V
        (a.hom.app ((finiteEtaleBaseChange f).obj V) t) := by
  rw [fundamentalGroupMap_hom_app]
  change (finiteEtaleFiberBaseChangeIso f s).hom.app V
      (a.hom.app ((finiteEtaleBaseChange f).obj V)
        (((finiteEtaleFiberBaseChangeIso f s).app V).inv
          (((finiteEtaleFiberBaseChangeIso f s).app V).hom t))) = _
  rw [FintypeCat.hom_inv_id_apply]

/-- The identity scheme morphism induces the identity automorphism after
the canonical identification of `s ≫ 𝟙 X` with `s`. -/
theorem fundamentalGroupMap_id [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (a : Scheme.fundamentalGroup s) :
    (fundamentalGroupMap (𝟙 X) s a).hom ≫
        (finiteEtaleFiberAtCongr (Category.comp_id s)).hom =
      (finiteEtaleFiberAtCongr (Category.comp_id s)).hom ≫ a.hom := by
  apply NatTrans.ext
  funext V
  apply FintypeCat.hom_ext
  intro t
  let p : (finiteEtaleBaseChange (𝟙 X)).obj V ⟶ V :=
    MorphismProperty.Over.homMk (pullback.fst V.hom (𝟙 X))
      (by
        change pullback.fst V.hom (𝟙 X) ≫ V.hom = pullback.snd V.hom (𝟙 X)
        exact (pullback.condition (f := V.hom) (g := 𝟙 X)).trans
          (Category.comp_id (pullback.snd V.hom (𝟙 X))))
  let b := (finiteEtaleFiberBaseChangeIso (𝟙 X) s).inv.app V t
  have hb : (finiteEtaleFiberAt s).map p b =
      (finiteEtaleFiberAtCongr (Category.comp_id s)).hom.app V t := by
    apply Over.OverMorphism.ext
    change b.left ≫ pullback.fst V.hom (𝟙 X) = _
    rw [finiteEtaleFiberAtCongr_hom_left]
    exact congrArg (fun z ↦ z.left)
      (FintypeCat.inv_hom_id_apply
        ((finiteEtaleFiberBaseChangeIso (𝟙 X) s).app V) t)
  have hn := ConcreteCategory.congr_hom (a.hom.naturality p) b
  apply Over.OverMorphism.ext
  change ((finiteEtaleFiberAtCongr (Category.comp_id s)).hom.app V
      ((fundamentalGroupMap (𝟙 X) s a).hom.app V t)).left =
    (a.hom.app V ((finiteEtaleFiberAtCongr (Category.comp_id s)).hom.app V t)).left
  rw [finiteEtaleFiberAtCongr_hom_left, fundamentalGroupMap_hom_app]
  change (a.hom.app ((finiteEtaleBaseChange (𝟙 X)).obj V) b).left ≫
    pullback.fst V.hom (𝟙 X) = _
  rw [← hb]
  exact (congrArg (fun z ↦ z.left) hn).symm

/-- Composition of scheme morphisms induces composition of fundamental-group
maps, with only the canonical reassociation of the base point. -/
theorem fundamentalGroupMap_comp [IsSepClosed Ω] {Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (s : Spec (.of Ω) ⟶ X)
    (a : Scheme.fundamentalGroup s) :
    (fundamentalGroupMap g (s ≫ f) (fundamentalGroupMap f s a)).hom ≫
        (finiteEtaleFiberAtCongr (Category.assoc s f g)).hom =
      (finiteEtaleFiberAtCongr (Category.assoc s f g)).hom ≫
        (fundamentalGroupMap (f ≫ g) s a).hom := by
  apply NatTrans.ext
  funext V
  apply FintypeCat.hom_ext
  intro t
  let e := finiteEtaleFiberAtCongr (Category.assoc s f g)
  let p := (MorphismProperty.Over.pullbackComp (P := finiteEtaleMorphism)
    (Q := ⊤) f g).hom.app V
  let b := (finiteEtaleFiberBaseChangeIso (f ≫ g) s).inv.app V (e.hom.app V t)
  have ht : (finiteEtaleFiberBaseChangeIso g (s ≫ f)).hom.app V
      ((finiteEtaleFiberBaseChangeIso f s).hom.app ((finiteEtaleBaseChange g).obj V)
        ((finiteEtaleFiberAt s).map p b)) = t := by
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app V)).injective
    change e.hom.app V _ = e.hom.app V t
    rw [finiteEtaleFiberBaseChangeIso_comp_apply]
    exact FintypeCat.inv_hom_id_apply
      ((finiteEtaleFiberBaseChangeIso (f ≫ g) s).app V) (e.hom.app V t)
  have hn : a.hom.app ((finiteEtaleBaseChange f).obj ((finiteEtaleBaseChange g).obj V))
      ((finiteEtaleFiberAt s).map p b) =
      (finiteEtaleFiberAt s).map p
        (a.hom.app ((finiteEtaleBaseChange (f ≫ g)).obj V) b) :=
    ConcreteCategory.congr_hom (a.hom.naturality p) b
  change e.hom.app V
      ((fundamentalGroupMap g (s ≫ f) (fundamentalGroupMap f s a)).hom.app V t) =
    (fundamentalGroupMap (f ≫ g) s a).hom.app V (e.hom.app V t)
  conv_lhs => rw [← ht]
  rw [fundamentalGroupMap_hom_app_baseChange, fundamentalGroupMap_hom_app_baseChange]
  calc
    _ = e.hom.app V ((finiteEtaleFiberBaseChangeIso g (s ≫ f)).hom.app V
        ((finiteEtaleFiberBaseChangeIso f s).hom.app ((finiteEtaleBaseChange g).obj V)
          ((finiteEtaleFiberAt s).map p
            (a.hom.app ((finiteEtaleBaseChange (f ≫ g)).obj V) b)))) :=
      congrArg (fun z ↦ e.hom.app V
        ((finiteEtaleFiberBaseChangeIso g (s ≫ f)).hom.app V
          ((finiteEtaleFiberBaseChangeIso f s).hom.app
            ((finiteEtaleBaseChange g).obj V) z))) hn
    _ = (finiteEtaleFiberBaseChangeIso (f ≫ g) s).hom.app V
        (a.hom.app ((finiteEtaleBaseChange (f ≫ g)).obj V) b) :=
      finiteEtaleFiberBaseChangeIso_comp_apply f g s V _
    _ = (fundamentalGroupMap (f ≫ g) s a).hom.app V (e.hom.app V t) :=
      (fundamentalGroupMap_hom_app (f ≫ g) s a V (e.hom.app V t)).symm

theorem packedMap_apply [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (a : Scheme.fundamentalGroup s) :
    packedMap f s a = (finiteEtaleFiberBaseChangeIso f s).conjAut
      (((whiskeringLeft (FiniteEtale Y) (FiniteEtale X) FintypeCat).obj
        (finiteEtaleBaseChange f)).mapAut (finiteEtaleFiberAt s) a) := rfl

/- The packed facade is an abbreviation for the same canonical map, so its
identity law is inherited without introducing a second comparison. -/
theorem packedMap_id [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (a : Scheme.fundamentalGroup s) :
    (packedMap (𝟙 X) s a).hom ≫
        (finiteEtaleFiberAtCongr (Category.comp_id s)).hom =
      (finiteEtaleFiberAtCongr (Category.comp_id s)).hom ≫ a.hom := by
  exact fundamentalGroupMap_id s a

/- The packed facade is an abbreviation for the same canonical map, so its
composition law is inherited with the canonical reassociation of the base
point. -/
theorem packedMap_comp [IsSepClosed Ω] {Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (s : Spec (.of Ω) ⟶ X)
    (a : Scheme.fundamentalGroup s) :
    (packedMap g (s ≫ f) (packedMap f s a)).hom ≫
        (finiteEtaleFiberAtCongr (Category.assoc s f g)).hom =
      (finiteEtaleFiberAtCongr (Category.assoc s f g)).hom ≫
        (packedMap (f ≫ g) s a).hom := by
  exact fundamentalGroupMap_comp f g s a

end Hom
end AlgebraicGeometry.Scheme
