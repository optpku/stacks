module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Types
public import ReasLib.CategoryTheory.Cofibered.FiberIsoClass
public import ReasLib.AlgebraicGeometry.FormalDeformation.Lifts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Schlessinger's second condition for fibrewise isomorphism classes

The fibrewise isomorphism-class functor of a predeformation category inherits
the set-valued form of Schlessinger's second condition.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false in
private theorem exists_hom_to_residue
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsPredeformationCategory p]
    {A : ArtinianLocalAlgCat Λ k} (f : A ⟶ residue Λ k)
    (x : p.Fiber A) (x0 : p.Fiber (residue Λ k)) :
    ∃ φ : x.val ⟶ x0.val, p.IsHomLift f φ := by
  let χ := Functor.cleavageOp p
  let z := Functor.pushforwardFiberObj p χ f x
  let ι := χ.pushforwardHom f x
  letI : p.IsHomLift f ι := (χ.pushforwardHom_isStronglyCocartesian f x).toIsHomLift
  obtain ⟨⟨δ⟩, _⟩ := IsPredeformationCategory.unique_residueHom (p := p) z x0
  letI := δ.property
  exact ⟨ι ≫ δ.val, IsHomLift.comp_lift_id_right p f ι δ.val⟩

set_option backward.isDefEq.respectTransparency false in
private theorem hom_ext_to_residue
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsPredeformationCategory p]
    {A : ArtinianLocalAlgCat Λ k} (f : A ⟶ residue Λ k)
    {x : F} {x0 : p.Fiber (residue Λ k)} (φ ψ : x ⟶ x0.val)
    [p.IsHomLift f φ] [p.IsHomLift f ψ] : φ = ψ := by
  let χ := Functor.cleavageOp p
  let X : p.Fiber A := ⟨x, IsHomLift.domain_eq p f φ⟩
  let z := Functor.pushforwardFiberObj p χ f X
  let ι := χ.pushforwardHom f X
  letI : p.IsStronglyCocartesian f ι := χ.pushforwardHom_isStronglyCocartesian f X
  obtain ⟨a, ⟨ha, wa⟩, _⟩ :=
    IsStronglyCocartesian.universal_property p f ι (𝟙 _) f (Category.comp_id f).symm φ
  obtain ⟨b, ⟨hb, wb⟩, _⟩ :=
    IsStronglyCocartesian.universal_property p f ι (𝟙 _) f (Category.comp_id f).symm ψ
  have hab : (⟨a, ha⟩ : z ⟶ x0) = ⟨b, hb⟩ :=
    (IsPredeformationCategory.unique_residueHom (p := p) z x0).2.elim _ _
  exact wa.symm.trans ((congrArg (fun t : z ⟶ x0 => ι ≫ t.val) hab).trans wb)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_hom_of_class_map_eq
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsFibered.InGroupoids p.op]
    {A B : ArtinianLocalAlgCat Λ k} (f : A ⟶ B)
    (x : p.Fiber A) (y : p.Fiber B)
    (h : (fiberIsoClassFunctor p).map f (Quotient.mk'' x) = Quotient.mk'' y) :
    ∃ φ : x.val ⟶ y.val, p.IsHomLift f φ := by
  let χ := Functor.cleavageOp p
  rw [fiberIsoClassFunctor.map_mk p χ f x] at h
  obtain ⟨e⟩ := Quotient.exact h
  let ι := χ.pushforwardHom f x
  letI : p.IsHomLift f ι := (χ.pushforwardHom_isStronglyCocartesian f x).toIsHomLift
  letI := e.hom.property
  exact ⟨ι ≫ e.hom.val, IsHomLift.comp_lift_id_right p f ι e.hom.val⟩

private theorem homLift_map_of_same
    (p : F ⥤ ArtinianLocalAlgCat Λ k) {A B : ArtinianLocalAlgCat Λ k}
    {x x' y : F} {f : A ⟶ B} {a : x ⟶ y} {a' : x' ⟶ y}
    (ha : p.IsHomLift f a) (ha' : p.IsHomLift f a') : p.IsHomLift (p.map a) a' := by
  cases ha
  exact ha'

private theorem homLift_id_rebase
    (p : F ⥤ ArtinianLocalAlgCat Λ k) {A : ArtinianLocalAlgCat Λ k}
    {x y : F} (hx : p.obj x = A) (b : x ⟶ y)
    (hb : p.IsHomLift (𝟙 (p.obj x)) b) : p.IsHomLift (𝟙 A) b := by
  subst A
  exact hb

set_option backward.isDefEq.respectTransparency false in
/-- The fibrewise isomorphism-class functor of a predeformation category satisfies (H2)
under the categorical condition (S2). -/
instance instHasSchlessingerH2FiberIsoClassFunctor
    (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [IsPredeformationCategory p] [HasSchlessingerS2 p] :
    HasSchlessingerH2 (fiberIsoClassFunctor p) := by
  constructor
  intro A P f π1 π2 hP
  let χ := Functor.cleavageOp p
  constructor
  · intro q r
    change Quotient (isIsomorphicSetoid (p.Fiber P)) at q r
    refine Quotient.inductionOn₂ q r ?_
    intro y y' heq
    have heq1 := congrArg (fun z => z.val.1) heq
    have heq2 := congrArg (fun z => z.val.2) heq
    let x := Functor.pushforwardFiberObj p χ π1 y
    let xε := Functor.pushforwardFiberObj p χ π2 y
    let x0 := Functor.pushforwardFiberObj p χ f x
    let a := χ.pushforwardHom π1 y
    let c := χ.pushforwardHom π2 y
    let d := χ.pushforwardHom f x
    letI ha : p.IsHomLift π1 a := (χ.pushforwardHom_isStronglyCocartesian π1 y).toIsHomLift
    letI hc : p.IsHomLift π2 c := (χ.pushforwardHom_isStronglyCocartesian π2 y).toIsHomLift
    letI hd : p.IsHomLift f d := (χ.pushforwardHom_isStronglyCocartesian f x).toIsHomLift
    obtain ⟨e, he⟩ := exists_hom_to_residue p (dualNumberToResidue Λ k) xε x0
    letI := he
    have hx : (fiberIsoClassFunctor p).map π1 (Quotient.mk'' y') = Quotient.mk'' x :=
      heq1.symm.trans (fiberIsoClassFunctor.map_mk p χ π1 y)
    have hε : (fiberIsoClassFunctor p).map π2 (Quotient.mk'' y') = Quotient.mk'' xε :=
      heq2.symm.trans (fiberIsoClassFunctor.map_mk p χ π2 y)
    obtain ⟨a', ha'⟩ := exists_hom_of_class_map_eq p π1 y' x hx
    obtain ⟨c', hc'⟩ := exists_hom_of_class_map_eq p π2 y' xε hε
    letI := ha'
    letI := hc'
    have square (z : p.Fiber P) (a : z.val ⟶ x.val) (c : z.val ⟶ xε.val)
        [p.IsHomLift π1 a] [p.IsHomLift π2 c] : CommSq a c d e := by
      haveI : p.IsHomLift (π1 ≫ f) (a ≫ d) := IsHomLift.comp p π1 f a d
      haveI : p.IsHomLift (π1 ≫ f) (c ≫ e) :=
        hP.w.symm ▸ IsHomLift.comp p π2 (dualNumberToResidue Λ k) c e
      exact ⟨hom_ext_to_residue p (π1 ≫ f) (a ≫ d) (c ≫ e)⟩
    have hmap : IsPullback (p.map a) (p.map c) (p.map d) (p.map e) := by
      apply hP.of_iso' (eqToIso y.property) (eqToIso x.property)
        (eqToIso xε.property) (eqToIso x0.property)
      · exact (IsHomLift.commSq p π1 a).w.symm
      · exact (IsHomLift.commSq p π2 c).w.symm
      · exact (IsHomLift.commSq p f d).w.symm
      · exact (IsHomLift.commSq p (dualNumberToResidue Λ k) e).w.symm
    have haMap : p.IsHomLift (p.map a) a' := homLift_map_of_same p ha ha'
    have hcMap : p.IsHomLift (p.map c) c' := homLift_map_of_same p hc hc'
    obtain ⟨b, hb, _⟩ := HasSchlessingerS2.exists_vertical (p := p)
      d e a c a' c' he (square y a c) (square y' a' c') hmap
      (y.property.trans y'.property.symm) haMap hcMap
    have hb' : p.IsHomLift (𝟙 P) b := homLift_id_rebase p y.property b hb
    let η : y ⟶ y' := ⟨b, hb'⟩
    letI : IsIso η := @IsGroupoid.all_isIso (p.Fiber P) _
      (IsFibered.InGroupoids.fiberIsGroupoid_of_cofibered p P) _ _ η
    exact Quotient.sound ⟨asIso η⟩
  · rintro ⟨⟨qa, qε⟩, matching⟩
    change Quotient (isIsomorphicSetoid (p.Fiber A)) at qa
    change Quotient (isIsomorphicSetoid (p.Fiber (dualNumber Λ k))) at qε
    obtain ⟨x, rfl⟩ := Quotient.exists_rep qa
    obtain ⟨xε, rfl⟩ := Quotient.exists_rep qε
    let x0 := Functor.pushforwardFiberObj p χ f x
    let d := χ.pushforwardHom f x
    letI hd : p.IsHomLift f d := (χ.pushforwardHom_isStronglyCocartesian f x).toIsHomLift
    obtain ⟨e, he⟩ := exists_hom_to_residue p (dualNumberToResidue Λ k) xε x0
    letI := he
    obtain ⟨y, a, c, square, _⟩ := HasSchlessingerS2.exists_completion (p := p) d e he
    let g1 := p.map a ≫ eqToHom x.property
    let g2 := p.map c ≫ eqToHom xε.property
    have commute : g1 ≫ f = g2 ≫ dualNumberToResidue Λ k :=
      liftsPullback_lift_comp_eq (⟨Over.mk d, hd⟩ : ObjectLift p f x0)
        (⟨Over.mk e, he⟩ : ObjectLift p (dualNumberToResidue Λ k) x0) a c square.w
    let s := hP.lift g1 g2 commute
    let z := Functor.pushforwardFiberObj p χ s (Fiber.mk (rfl : p.obj y = p.obj y))
    let ι := χ.pushforwardHom s (Fiber.mk (rfl : p.obj y = p.obj y))
    letI : p.IsStronglyCocartesian s ι :=
      χ.pushforwardHom_isStronglyCocartesian s (Fiber.mk (rfl : p.obj y = p.obj y))
    haveI ha : p.IsHomLift g1 a := IsHomLift.of_fac' p g1 a rfl x.property (by simp [g1])
    haveI hc : p.IsHomLift g2 c := IsHomLift.of_fac' p g2 c rfl xε.property (by simp [g2])
    obtain ⟨a', ⟨ha', _⟩, _⟩ := IsStronglyCocartesian.universal_property p s ι π1 g1
      (hP.lift_fst g1 g2 commute).symm a
    obtain ⟨c', ⟨hc', _⟩, _⟩ := IsStronglyCocartesian.universal_property p s ι π2 g2
      (hP.lift_snd g1 g2 commute).symm c
    letI := ha'
    letI := hc'
    refine ⟨Quotient.mk'' z, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact fiberIsoClassFunctor.map_eq_of_isHomLift p π1 a'
    · exact fiberIsoClassFunctor.map_eq_of_isHomLift p π2 c'

end CategoryTheory.Functor
