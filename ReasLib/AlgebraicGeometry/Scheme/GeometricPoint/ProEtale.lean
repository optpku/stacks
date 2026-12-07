module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.WeaklyEtale.Point

/-!
# Points of the small pro-étale site

A geometric point of `S` determines a point of the small pro-étale site `S.ProEt`,
whose fibre is the coyoneda fibre of the structure morphism. Stalks of
presheaves are the corresponding presheaf fibres.
-/

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {S : Scheme.{u}}

/-- The category of pro-étale neighbourhoods of a geometric point, as the
category of elements of the coyoneda fibre of its structure morphism on
`S.ProEt`. -/
abbrev ProetaleNeighborhood (s : GeometricPoint S) :=
  (ProEt.forget S ⋙ coyoneda.obj (op (Over.mk s.hom))).Elements

namespace ProetaleNeighborhood

/-- The object of the small pro-étale site underlying a pro-étale neighbourhood. -/
abbrev toProEt {s : GeometricPoint S} (U : ProetaleNeighborhood s) : S.ProEt :=
  U.1

/-- The chosen lift of a geometric point to a pro-étale neighbourhood. -/
abbrev lift {s : GeometricPoint S} (U : ProetaleNeighborhood s) :
    Spec (.of s.K) ⟶ U.toProEt.left :=
  U.2.left

/-- The chosen lift of a geometric point commutes with the pro-étale structure morphism. -/
theorem lift_fac {s : GeometricPoint S} (U : ProetaleNeighborhood s) :
    U.lift ≫ U.toProEt.hom = s.hom :=
  Over.w U.2

/-- Construct a pro-étale neighbourhood from a weakly étale scheme over `S` and a
lift of the geometric point. -/
def of {s : GeometricPoint S} (U : S.ProEt)
    (u : Spec (.of s.K) ⟶ U.left) (hu : u ≫ U.hom = s.hom) :
    ProetaleNeighborhood s :=
  Functor.elementsMk _ U (Over.homMk u hu)

/-- The chosen lift of the neighbourhood constructed by `of` is the supplied lift. -/
theorem of_lift {s : GeometricPoint S} (U : S.ProEt)
    (u : Spec (.of s.K) ⟶ U.left) (hu : u ≫ U.hom = s.hom) :
    (of U u hu).lift = u :=
  rfl

/-- A morphism of pro-étale neighbourhoods is a morphism in the category of
elements, hence an `S`-morphism preserving the chosen lifts. -/
abbrev Hom {s : GeometricPoint S} (V U : ProetaleNeighborhood s) :=
  V ⟶ U

namespace Hom

/-- The pro-étale morphism underlying a morphism of pro-étale neighbourhoods. -/
abbrev toProEtHom {s : GeometricPoint S} {V U : ProetaleNeighborhood s}
    (f : Hom V U) : V.toProEt ⟶ U.toProEt :=
  f.val

/-- The scheme morphism underlying a morphism of pro-étale neighbourhoods. -/
abbrev schemeHom {s : GeometricPoint S} {V U : ProetaleNeighborhood s}
    (f : Hom V U) : V.toProEt.left ⟶ U.toProEt.left :=
  f.toProEtHom.left

/-- A morphism of pro-étale neighbourhoods preserves the selected lifts. -/
theorem lift_fac {s : GeometricPoint S} {V U : ProetaleNeighborhood s}
    (f : Hom V U) : V.lift ≫ f.schemeHom = U.lift := by
  exact congrArg (fun g => g.left) f.property

/-- The underlying scheme map of a morphism of pro-étale neighbourhoods is an `S`-morphism. -/
theorem over_fac {s : GeometricPoint S} {V U : ProetaleNeighborhood s}
    (f : Hom V U) : f.schemeHom ≫ U.toProEt.hom = V.toProEt.hom :=
  Over.w f.toProEtHom.hom

/-- Construct a morphism of pro-étale neighbourhoods from a pro-étale morphism
preserving the selected lifts. -/
def of {s : GeometricPoint S} {V U : ProetaleNeighborhood s}
    (f : V.toProEt ⟶ U.toProEt) (hf : V.lift ≫ f.left = U.lift) : Hom V U :=
  CategoryOfElements.homMk V U f (by
    apply Over.OverMorphism.ext
    exact hf)

/-- The underlying scheme map of the neighbourhood morphism constructed by `of`
is the supplied pro-étale morphism. -/
theorem of_schemeHom {s : GeometricPoint S} {V U : ProetaleNeighborhood s}
    (f : V.toProEt ⟶ U.toProEt) (hf : V.lift ≫ f.left = U.lift) :
    (of f hf).schemeHom = f.left :=
  rfl

end Hom

end ProetaleNeighborhood

set_option backward.isDefEq.respectTransparency false in
/-- Covering sieves on the small pro-étale site lift geometric points.
This reduces the covering-sieve condition to lifting through a weakly étale map. -/
theorem proetaleFiber_jointly_surjective (s : GeometricPoint S)
    {X : S.ProEt} (R : Sieve X) (hR : R ∈ ProEt.topology S X)
    (φ : (ProEt.forget S ⋙ coyoneda.obj (op (Over.mk s.hom))).obj X) :
    ∃ (Y : S.ProEt) (f : Y ⟶ X) (_ : R f)
      (y : (ProEt.forget S ⋙ coyoneda.obj (op (Over.mk s.hom))).obj Y),
      (ProEt.forget S ⋙ coyoneda.obj (op (Over.mk s.hom))).map f y = φ := by
  letI : (ProEt.precoverage S).IsStableUnderComposition :=
    inferInstanceAs ((Scheme.proetalePrecoverage.comap
      (ProEt.forget S ⋙ Over.forget S)).IsStableUnderComposition)
  letI : (ProEt.precoverage S).IsStableUnderBaseChange :=
    inferInstanceAs ((Scheme.proetalePrecoverage.comap
      (ProEt.forget S ⋙ Over.forget S)).IsStableUnderBaseChange)
  letI : (ProEt.precoverage S).HasIsos :=
    inferInstanceAs ((Scheme.proetalePrecoverage.comap
      (ProEt.forget S ⋙ Over.forget S)).HasIsos)
  obtain ⟨T, hT, hTR⟩ :=
    (ProEt.precoverage S).mem_toGrothendieck_iff_of_isStableUnderComposition.mp hR
  obtain ⟨E, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hT
  have hcover : Presieve.ofArrows (fun i => (E.X i).left)
      (fun i => (E.f i).left) ∈ Scheme.precoverage @WeaklyEtale X.left := by
    have h := E.mem₀
    change E.presieve₀.map (ProEt.forget S ⋙ Over.forget S) ∈
      Scheme.proetalePrecoverage X.left at h
    have h' := h.2
    rw [Presieve.map_ofArrows] at h'
    exact h'
  obtain ⟨hsurj, hweak⟩ := (Scheme.ofArrows_mem_precoverage_iff _).mp hcover
  change Over.mk s.hom ⟶ Over.mk X.hom at φ
  obtain ⟨i, y, hy⟩ := hsurj (φ.left (default : Spec (.of s.K)))
  letI := hweak i
  letI : IsSepClosed s.K :=
    @IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed
  obtain ⟨l, hl, _⟩ := exists_fac_of_weaklyEtale_of_isSepClosed
    (E.f i).left φ.left y hy
  refine ⟨E.X i, E.f i, hTR _ _ ⟨i⟩, Over.homMk l ?_, ?_⟩
  · change l ≫ (E.X i).hom = s.hom
    calc
      l ≫ (E.X i).hom = l ≫ ((E.f i).left ≫ X.hom) :=
        congrArg (fun k => l ≫ k) (Over.w (E.f i).hom).symm
      _ = (l ≫ (E.f i).left) ≫ X.hom := (Category.assoc _ _ _).symm
      _ = φ.left ≫ X.hom := congrArg (fun k => k ≫ X.hom) hl
      _ = s.hom := Over.w φ
  · apply Over.OverMorphism.ext
    exact hl

/-- A geometric point `s` of `S` determines a point of the small pro-étale site
`S.ProEt`, whose fibre functor sends a weakly étale `U` to the set of lifts of
`s` through `U`. -/
def toSmallProetalePoint (s : GeometricPoint S) : (ProEt.topology S).Point where
  fiber := ProEt.forget S ⋙ coyoneda.obj (op (Over.mk s.hom))
  isCofiltered := by
    letI : Limits.HasFiniteLimits (ProetaleNeighborhood s) :=
      ⟨fun _ _ _ => inferInstance⟩
    exact IsCofiltered.of_hasFiniteLimits _
  initiallySmall := sorry
  jointly_surjective := proetaleFiber_jointly_surjective s

/-- The fibre functor of `toSmallProetalePoint s` is the coyoneda fibre of `s.hom`
on the small pro-étale site. -/
theorem toSmallProetalePoint_fiber (s : GeometricPoint S) :
    (toSmallProetalePoint s).fiber =
      ProEt.forget S ⋙ coyoneda.obj (op (Over.mk s.hom)) :=
  rfl

end AlgebraicGeometry.Scheme.GeometricPoint

namespace AlgebraicGeometry.Scheme.ProEt

variable {S : Scheme.{u}}

/-- The stalk of a presheaf on the small pro-étale site at a geometric point is
the presheaf fibre of the associated site point, i.e. the colimit over pointed
pro-étale neighbourhoods. -/
abbrev stalk (s : GeometricPoint S) (F : S.ProEtᵒᵖ ⥤ Type u) : Type u :=
  (GeometricPoint.toSmallProetalePoint s).presheafFiber.obj F

/-- The pro-étale stalk is definitionally the presheaf fibre of the associated
small pro-étale point. -/
theorem stalk_def (s : GeometricPoint S) (F : S.ProEtᵒᵖ ⥤ Type u) :
    stalk s F = (GeometricPoint.toSmallProetalePoint s).presheafFiber.obj F :=
  rfl

end AlgebraicGeometry.Scheme.ProEt
