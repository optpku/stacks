module

public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Limit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.PairFiber.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.EtaleImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.FiniteAbove
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.BaseChange

/-!
# Points of directed affine inverse limits of algebraic spaces

The points of a directed inverse limit of decent algebraic spaces with affine
transitions are the compatible families of stagewise points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits (Cone IsLimit)
open CategoryTheory.Limits.Types (sectionOfCone)

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine

/-- The finite-set step in the point comparison: transition-stable finite
nonempty subsets admit a compatible family. The restricted transitions are
the original maps, so the family is compatible before taking any quotient. -/
theorem exists_section_mem_of_finite
    {J : Type v} [Category.{w} J] [IsCofilteredOrEmpty J]
    (F : J ⥤ Type u) (A : ∀ j, Set (F.obj j))
    (hmap : ∀ {i j} (f : i ⟶ j), Set.MapsTo (F.map f) (A i) (A j))
    (hfinite : ∀ j, (A j).Finite) (hne : ∀ j, (A j).Nonempty) :
    ∃ x : F.sections, ∀ j, x.val j ∈ A j := by
  let G : J ⥤ Type u :=
    { obj := fun j ↦ A j
      map := fun f ↦ TypeCat.ofHom fun x ↦ ⟨F.map f x.val, hmap f x.property⟩
      map_id := by
        intro j
        ext x
        exact F.map_id_apply j x.val
      map_comp := by
        intro i j k f g
        ext x
        exact F.map_comp_apply f g x.val }
  letI : ∀ j, Finite (G.obj j) := fun j ↦ (hfinite j).to_subtype
  letI : ∀ j, Nonempty (G.obj j) := fun j ↦ (hne j).to_subtype
  obtain ⟨x, hx⟩ := nonempty_sections_of_finite_cofiltered_system G
  exact ⟨⟨fun j ↦ (x j).val, fun f ↦ congrArg Subtype.val (hx f)⟩,
    fun j ↦ (x j).property⟩

/-- The atlas-fibre step of the point comparison. Finite nonempty fibres of a
natural map of point diagrams supply compatible lifts, rather than unrelated
stagewise choices. This does not assert that points commute with sheaf limits. -/
theorem exists_point_section_lift_of_finite_fibres
    {J : Type v} [Category.{w} J] [IsCofilteredOrEmpty J]
    {S : Scheme.{u}} {U D : J ⥤ AlgebraicSpace S} (p : U ⟶ D)
    (x : (D ⋙ pointsFunctor).sections)
    (hfinite : ∀ j, (Points.map (p.app j) ⁻¹' {x.val j}).Finite)
    (hne : ∀ j, ∃ y, Points.map (p.app j) y = x.val j) :
    ∃ y : (U ⋙ pointsFunctor).sections,
      ∀ j, Points.map (p.app j) (y.val j) = x.val j := by
  let q := Functor.whiskerRight p pointsFunctor
  apply exists_section_mem_of_finite (U ⋙ pointsFunctor)
    (fun j ↦ Points.map (p.app j) ⁻¹' {x.val j}) _ hfinite hne
  intro i j f y hy
  change q.app j ((U ⋙ pointsFunctor).map f y) = x.val j
  change q.app i y = x.val i at hy
  rw [NatTrans.naturality_apply q f y, hy]
  exact x.property f

/-- Finite pair-fibres of an actual kernel-pair diagram admit compatible
relation lifts. Finiteness is explicit, so this also applies after localization. -/
theorem exists_relation_point_section_of_finite_fibres
    {J : Type v} [Category.{w} J] [IsCofilteredOrEmpty J]
    {S : Scheme.{u}} {R U D : J ⥤ AlgebraicSpace S}
    (a b : R ⟶ U) (p : U ⟶ D)
    (hpb : ∀ j, CategoryTheory.IsPullback (b.app j) (a.app j)
      (p.app j) (p.app j))
    (x y : (U ⋙ pointsFunctor).sections)
    (hxy : ∀ j, Points.map (p.app j) (x.val j) =
      Points.map (p.app j) (y.val j))
    (hfinite : ∀ j, (Points.fibre (a.app j) (b.app j) (x.val j) (y.val j)).Finite) :
    ∃ r : (R ⋙ pointsFunctor).sections,
      ∀ j, Points.map (a.app j) (r.val j) = x.val j ∧
        Points.map (b.app j) (r.val j) = y.val j := by
  apply exists_section_mem_of_finite (R ⋙ pointsFunctor)
    (fun j ↦ Points.fibre (a.app j) (b.app j) (x.val j) (y.val j))
  · intro i j f r hr
    change Points.map (a.app j) ((R ⋙ pointsFunctor).map f r) = x.val j ∧
      Points.map (b.app j) ((R ⋙ pointsFunctor).map f r) = y.val j
    constructor
    · exact (NatTrans.naturality_apply (Functor.whiskerRight a pointsFunctor) f r).trans
        ((congrArg ((U ⋙ pointsFunctor).map f) hr.1).trans (x.property f))
    · exact (NatTrans.naturality_apply (Functor.whiskerRight b pointsFunctor) f r).trans
        ((congrArg ((U ⋙ pointsFunctor).map f) hr.2).trans (y.property f))
  · intro j
    exact hfinite j
  · intro j
    exact (Points.nonempty_fibre_iff (hpb j).flip (x.val j) (y.val j)).2 (hxy j)

/-- The relation-fibre step of the point comparison. Over decent stages an
étale chart has finite pair-fibres; equality of the two image families makes
them nonempty. Their restricted transitions give a compatible relation
family. No representative of a point is selected as data. -/
theorem exists_relation_point_section_of_isDecent_etale
    {J : Type v} [Category.{w} J] [IsCofilteredOrEmpty J]
    {S : Scheme.{u}} {R U D : J ⥤ AlgebraicSpace S}
    (a b : R ⟶ U) (p : U ⟶ D)
    (hpb : ∀ j, CategoryTheory.IsPullback (b.app j) (a.app j)
      (p.app j) (p.app j))
    [∀ j, IsDecent (D.obj j)] [∀ j, Etale (p.app j)]
    (x y : (U ⋙ pointsFunctor).sections)
    (hxy : ∀ j, Points.map (p.app j) (x.val j) =
      Points.map (p.app j) (y.val j)) :
    ∃ r : (R ⋙ pointsFunctor).sections,
      ∀ j, Points.map (a.app j) (r.val j) = x.val j ∧
        Points.map (b.app j) (r.val j) = y.val j := by
  exact exists_relation_point_section_of_finite_fibres a b p hpb x y hxy
    (fun j ↦ Points.fibre_finite_of_isDecent_etale (hpb j) (x.val j) (y.val j) (hxy j))

/-- The canonical comparison `sectionOfCone` of a points cone is stagewise
`Points.map` of the cone projections. -/
theorem sectionOfCone_apply {I : Type u} [Preorder I] {S : Scheme.{u}}
    (D : OrderDual I ⥤ AlgebraicSpace S) (c : Cone D) (x : Points c.pt)
    (i : OrderDual I) :
    (sectionOfCone (pointsFunctor.mapCone c) x).val i =
      Points.map (c.π.app i) x :=
  rfl

/-- The point-set descent argument for an actual atlas and relation diagram.
The comparison for the atlas is bijective, and the comparison for the relation
is surjective. Together with finite nonempty stagewise atlas fibres these imply
bijectivity for the quotient diagram. In applications the atlas and relation
comparisons must come from limits of schemes, not merely limits of sheaves. -/
theorem bijective_sectionOfCone_of_finite_relation_fibres
    {J : Type v} [Category.{w} J] [IsCofilteredOrEmpty J]
    {S : Scheme.{u}} {R U D : J ⥤ AlgebraicSpace S}
    (a b : R ⟶ U) (p : U ⟶ D)
    (cR : Cone R) (cU : Cone U) (cD : Cone D)
    (a₀ b₀ : cR.pt ⟶ cU.pt) (p₀ : cU.pt ⟶ cD.pt)
    (ha : ∀ j, a₀ ≫ cU.π.app j = cR.π.app j ≫ a.app j)
    (hb : ∀ j, b₀ ≫ cU.π.app j = cR.π.app j ≫ b.app j)
    (hp : ∀ j, p₀ ≫ cD.π.app j = cU.π.app j ≫ p.app j)
    (hab : a₀ ≫ p₀ = b₀ ≫ p₀)
    (hpb : ∀ j, CategoryTheory.IsPullback (b.app j) (a.app j)
      (p.app j) (p.app j))
    (hpair : ∀ j (x y : Points (U.obj j)),
      Points.map (p.app j) x = Points.map (p.app j) y →
      (Points.fibre (a.app j) (b.app j) x y).Finite)
    (hU : Function.Bijective (sectionOfCone (pointsFunctor.mapCone cU)))
    (hR : Function.Surjective (sectionOfCone (pointsFunctor.mapCone cR)))
    (hsurj : Function.Surjective (Points.map p₀))
    (hfinite : ∀ j (x : Points (D.obj j)), (Points.map (p.app j) ⁻¹' {x}).Finite)
    (hstage : ∀ j, Function.Surjective (Points.map (p.app j))) :
    Function.Bijective (sectionOfCone (pointsFunctor.mapCone cD)) := by
  have hp' (j : J) (u : Points cU.pt) :
      Points.map (cD.π.app j) (Points.map p₀ u) =
        Points.map (p.app j) (Points.map (cU.π.app j) u) := by
    exact (Points.map_comp p₀ (cD.π.app j) u).symm.trans
      ((congrArg (fun f ↦ Points.map f u) (hp j)).trans
        (Points.map_comp (cU.π.app j) (p.app j) u))
  constructor
  · intro x y hxy
    obtain ⟨u, rfl⟩ := hsurj x
    obtain ⟨v, rfl⟩ := hsurj y
    have huv (j : J) :
        Points.map (p.app j) (Points.map (cU.π.app j) u) =
          Points.map (p.app j) (Points.map (cU.π.app j) v) := by
      rw [← hp', ← hp']
      exact congrArg (fun s ↦ s.val j) hxy
    obtain ⟨r, hr⟩ := exists_relation_point_section_of_finite_fibres a b p hpb
      (sectionOfCone (pointsFunctor.mapCone cU) u)
      (sectionOfCone (pointsFunctor.mapCone cU) v) huv
      (fun j ↦ hpair j _ _ (huv j))
    obtain ⟨z, hz⟩ := hR r
    have haz : Points.map a₀ z = u := by
      apply hU.1
      apply Subtype.ext
      funext j
      change Points.map (cU.π.app j) (Points.map a₀ z) = _
      have hzj := congrArg (fun s ↦ s.val j) hz
      change Points.map (cR.π.app j) z = r.val j at hzj
      exact (Points.map_comp a₀ (cU.π.app j) z).symm.trans
        ((congrArg (fun f ↦ Points.map f z) (ha j)).trans
          ((Points.map_comp (cR.π.app j) (a.app j) z).trans
            ((congrArg (Points.map (a.app j)) hzj).trans (hr j).1)))
    have hbz : Points.map b₀ z = v := by
      apply hU.1
      apply Subtype.ext
      funext j
      change Points.map (cU.π.app j) (Points.map b₀ z) = _
      have hzj := congrArg (fun s ↦ s.val j) hz
      change Points.map (cR.π.app j) z = r.val j at hzj
      exact (Points.map_comp b₀ (cU.π.app j) z).symm.trans
        ((congrArg (fun f ↦ Points.map f z) (hb j)).trans
          ((Points.map_comp (cR.π.app j) (b.app j) z).trans
            ((congrArg (Points.map (b.app j)) hzj).trans (hr j).2)))
    rw [← haz, ← hbz, ← Points.map_comp, ← Points.map_comp, hab]
  · intro x
    obtain ⟨y, hy⟩ := exists_point_section_lift_of_finite_fibres p x
      (fun j ↦ hfinite j (x.val j)) (fun j ↦ hstage j (x.val j))
    obtain ⟨u, hu⟩ := hU.2 y
    refine ⟨Points.map p₀ u, ?_⟩
    apply Subtype.ext
    funext j
    change Points.map (cD.π.app j) (Points.map p₀ u) = x.val j
    rw [hp']
    have huj := congrArg (fun s ↦ s.val j) hu
    change Points.map (cU.π.app j) u = y.val j at huj
    rw [huj]
    exact hy j

/-- The point-set descent argument for an actual atlas and relation diagram.
The comparison for the atlas is bijective, and the comparison for the relation
is surjective. Together with finite nonempty stagewise atlas fibres these imply
bijectivity for the quotient diagram. In applications the atlas and relation
comparisons must come from limits of schemes, not merely limits of sheaves. -/
theorem bijective_sectionOfCone_of_point_presentation
    {J : Type v} [Category.{w} J] [IsCofilteredOrEmpty J]
    {S : Scheme.{u}} {R U D : J ⥤ AlgebraicSpace S}
    (a b : R ⟶ U) (p : U ⟶ D)
    (cR : Cone R) (cU : Cone U) (cD : Cone D)
    (a₀ b₀ : cR.pt ⟶ cU.pt) (p₀ : cU.pt ⟶ cD.pt)
    (ha : ∀ j, a₀ ≫ cU.π.app j = cR.π.app j ≫ a.app j)
    (hb : ∀ j, b₀ ≫ cU.π.app j = cR.π.app j ≫ b.app j)
    (hp : ∀ j, p₀ ≫ cD.π.app j = cU.π.app j ≫ p.app j)
    (hab : a₀ ≫ p₀ = b₀ ≫ p₀)
    (hpb : ∀ j, CategoryTheory.IsPullback (b.app j) (a.app j)
      (p.app j) (p.app j))
    [∀ j, IsDecent (D.obj j)] [∀ j, Etale (p.app j)]
    (hU : Function.Bijective (sectionOfCone (pointsFunctor.mapCone cU)))
    (hR : Function.Surjective (sectionOfCone (pointsFunctor.mapCone cR)))
    (hsurj : Function.Surjective (Points.map p₀))
    (hfinite : ∀ j (x : Points (D.obj j)), (Points.map (p.app j) ⁻¹' {x}).Finite)
    (hstage : ∀ j, Function.Surjective (Points.map (p.app j))) :
    Function.Bijective (sectionOfCone (pointsFunctor.mapCone cD)) := by
  exact bijective_sectionOfCone_of_finite_relation_fibres a b p cR cU cD a₀ b₀ p₀
    ha hb hp hab hpb
    (fun j x y hxy ↦ Points.fibre_finite_of_isDecent_etale (hpb j) x y hxy)
    hU hR hsurj hfinite hstage

/-- Reflect a pullback of the actual functors of points to algebraic spaces. -/
theorem isPullback_of_functorOfPoints {S : Scheme.{u}} {A B C D : AlgebraicSpace S}
    {a : A ⟶ B} {b : A ⟶ C} {f : B ⟶ D} {g : C ⟶ D}
    (h : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) a b f g) : IsPullback a b f g := by
  let F : AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) :=
    { obj := fun Z ↦ Z.functorOfPoints, map := fun k ↦ k }
  letI : F.Full := ⟨fun k ↦ ⟨k, rfl⟩⟩
  letI : F.Faithful := ⟨fun hk ↦ hk⟩
  exact h.of_map F h.w

/-- Local surjectivity of a scheme presentation supplies actual lifts of points. -/
theorem surjective_points_of_presentation {S : Scheme.{u}} {X : AlgebraicSpace S}
    (P : Presentation X) : Function.Surjective (Points.map (X := ofOver P.U) (Y := X) P.atlas) := by
  apply ofOver_presheaf_surjective
  refine ⟨P.atlas_etale.rep, ?_⟩
  intro T V ξ a b sq
  exact Etale.surjective_of_locallySurjective_yoneda b
    (Etale.locallySurjective_of_presheaf_isPullback _ sq P.atlas_locallySurjective)

/-- The scheme-to-space comparison of cone points agrees with the canonical
comparison to sections, component by component. -/
theorem sectionOfCone_ofOver_eq {J : Type v} [Category J] {S : Scheme.{u}}
    (U : J ⥤ Over S) (c : Cone U) :
    sectionOfCone (pointsFunctor.mapCone ((ofOverFunctor S).mapCone c)) =
      PointPresentation.spaceConePoints U c := by
  funext x
  apply Subtype.ext
  funext j
  exact (PointPresentation.spaceConePoints_apply U c x j).symm

set_option backward.isDefEq.respectTransparency false in
/-- An affine base atlas reduces the point comparison to its actual scheme
atlas and relation limits. Pair-fibre finiteness is an explicit input, allowing
application to an open-localized system without a new decency hypothesis. -/
theorem bijective_sectionOfCone_of_affine_presentation
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
    [∀ {i j : OrderDual I} (f : i ⟶ j), Affine (D.map f)]
    (i0 : I) (P : Presentation (D.obj (OrderDual.toDual i0)))
    [AlgebraicGeometry.IsAffine P.U.left]
    (c : Cone D) (hc : IsLimit c)
    (hfinite : ∀ j (x : Points (D.obj (OrderDual.toDual j.1))),
      (Points.map (X := ofOver (Atlas.AffineBase.stageScheme D i0 P j))
        (Y := D.obj (OrderDual.toDual j.1)) (Atlas.AffineBase.stageAtlas D i0 P j) ⁻¹' {x}).Finite)
    (hpair : ∀ j (x y : Points (ofOver (Atlas.AffineBase.stageScheme D i0 P j))),
      Points.map (X := ofOver (Atlas.AffineBase.stageScheme D i0 P j))
        (Y := D.obj (OrderDual.toDual j.1)) (Atlas.AffineBase.stageAtlas D i0 P j) x =
        Points.map (X := ofOver (Atlas.AffineBase.stageScheme D i0 P j))
        (Y := D.obj (OrderDual.toDual j.1)) (Atlas.AffineBase.stageAtlas D i0 P j) y →
      (Points.fibre (ofOverMap (Atlas.AffineBase.baseRelationFst D i0 P j))
        (ofOverMap (Atlas.AffineBase.baseRelationSnd D i0 P j)) x y).Finite) :
    Function.Bijective (sectionOfCone (pointsFunctor.mapCone c)) := by
  let T : OrderDual (Tail i0) ⥤ OrderDual I :=
    { obj j := OrderDual.toDual j.1
      map f := homOfLE (leOfHom f) }
  let U := Atlas.AffineBase.atlasDiagram D i0 P
  let R := Atlas.AffineBase.baseRelationDiagram D i0 P
  let cU := (ofOverFunctor S).mapCone (Atlas.AffineBase.atlasCone D i0 P)
  let cR := (ofOverFunctor S).mapCone (Atlas.AffineBase.baseRelationCone D i0 P)
  let p : U ⋙ ofOverFunctor S ⟶ T ⋙ D :=
    { app := Atlas.AffineBase.stageAtlas D i0 P
      naturality _ _ f := Atlas.AffineBase.stageHom_fst D i0 P f }
  let a := Functor.whiskerRight (Atlas.AffineBase.baseRelationDiagramFst D i0 P) (ofOverFunctor S)
  let b := Functor.whiskerRight (Atlas.AffineBase.baseRelationDiagramSnd D i0 P) (ofOverFunctor S)
  have hpb (j) : IsPullback (b.app j) (a.app j) (p.app j) (p.app j) := by
    exact isPullback_of_functorOfPoints
      (Atlas.AffineBase.baseRelation_isKernelPair D i0 P j).flip
  have hstage (j) : Function.Surjective (Points.map (p.app j)) := by
    have sq : IsPullback (p.app j) (ofOverMap (Atlas.AffineBase.stageSnd D i0 P j))
        (D.map (homOfLE j.2)) (P.atlas : ofOver P.U ⟶ D.obj (OrderDual.toDual i0)) :=
      isPullback_of_functorOfPoints (Atlas.AffineBase.stage_isPullback D i0 P j)
    intro x
    obtain ⟨u, hu⟩ := surjective_points_of_presentation P
      (Points.map (D.map (homOfLE j.2)) x)
    obtain ⟨z, hz, _⟩ := Points.exists_of_map_eq sq x u hu.symm
    exact ⟨z, hz⟩
  have hU : Function.Bijective (sectionOfCone (pointsFunctor.mapCone cU)) := by
    rw [sectionOfCone_ofOver_eq]
    exact Atlas.AffineBase.atlasSpaceConePoints_bijective D i0 P
  have hR : Function.Surjective (sectionOfCone (pointsFunctor.mapCone cR)) := by
    rw [sectionOfCone_ofOver_eq]
    exact PointPresentation.surjective_spaceConePoints_of_scheme R _
      (Atlas.AffineBase.baseRelationConePoints_surjective D i0 P)
  have htail := bijective_sectionOfCone_of_finite_relation_fibres a b p cR cU (c.whisker T)
    (ofOverMap (Atlas.AffineBase.baseRelationLimitFst D i0 P))
    (ofOverMap (Atlas.AffineBase.baseRelationLimitSnd D i0 P))
    (Atlas.AffineBase.atlasToLimit D i0 P c hc)
    (fun j ↦ by
      change ofOverMap (Atlas.AffineBase.baseRelationLimitFst D i0 P) ≫
        ofOverMap ((Atlas.AffineBase.atlasCone D i0 P).π.app j) =
          ofOverMap ((Atlas.AffineBase.baseRelationCone D i0 P).π.app j) ≫
            ofOverMap (Atlas.AffineBase.baseRelationFst D i0 P j)
      simpa only [ofOverMap_comp] using
        congrArg ofOverMap (Atlas.AffineBase.baseRelationLimitFst_π D i0 P j))
    (fun j ↦ by
      change ofOverMap (Atlas.AffineBase.baseRelationLimitSnd D i0 P) ≫
        ofOverMap ((Atlas.AffineBase.atlasCone D i0 P).π.app j) =
          ofOverMap ((Atlas.AffineBase.baseRelationCone D i0 P).π.app j) ≫
            ofOverMap (Atlas.AffineBase.baseRelationSnd D i0 P j)
      simpa only [ofOverMap_comp] using
        congrArg ofOverMap (Atlas.AffineBase.baseRelationLimitSnd_π D i0 P j))
    (fun j ↦ Atlas.AffineBase.atlasToLimit_π_tail D i0 P c hc (OrderDual.ofDual j))
    (Atlas.AffineBase.baseRelation_toLimit_eq D i0 P c hc) hpb hpair hU hR
    (surjective_points_of_presentation (Atlas.AffineBase.limitPresentation D i0 P c hc))
    hfinite hstage
  constructor
  · intro x y hxy
    apply htail.1
    apply Subtype.ext
    funext j
    exact congrArg (fun s ↦ s.val (T.obj j)) hxy
  · intro x
    let xt : ((T ⋙ D) ⋙ pointsFunctor).sections :=
      ⟨fun j ↦ x.val (T.obj j), fun f ↦ x.property (T.map f)⟩
    obtain ⟨y, hy⟩ := htail.2 xt
    refine ⟨y, ?_⟩
    apply Subtype.ext
    funext j
    let k : Tail i0 := ⟨directedBound i0 (OrderDual.ofDual j), directedBound_le_left _ _⟩
    have hk : Points.map (c.π.app (OrderDual.toDual k.1)) y =
        x.val (OrderDual.toDual k.1) := congrArg (fun s ↦ s.val (OrderDual.toDual k)) hy
    have hw := congrArg (fun f ↦ Points.map f y)
      (c.w (homOfLE (directedBound_le_right i0 (OrderDual.ofDual j)) :
        OrderDual.toDual k.1 ⟶ j))
    rw [Points.map_comp, hk] at hw
    exact hw.symm.trans (x.property _)

/-- Over a monomorphism to a decent space, an affine étale chart has finite
point fibres and finite relation pair-fibres. Both follow from the original
space's field-valued representatives, without decency of the intermediate space. -/
theorem finite_chart_fibres_over_mono
    {S : Scheme.{u}} {X Y R : AlgebraicSpace S} [IsDecent X]
    {U : Over S} [AlgebraicGeometry.IsAffine U.left]
    (p : ofOver U ⟶ Y) (q : Y ⟶ X) [Mono q] [Etale (p ≫ q)]
    (a b : R ⟶ ofOver U) (sq : IsPullback b a p p) :
    (∀ x : Points Y, (Points.map p ⁻¹' {x}).Finite) ∧
      (∀ x y : Points (ofOver U), Points.map p x = Points.map p y →
        (Points.fibre a b x y).Finite) := by
  constructor
  · intro x
    obtain ⟨η, hqc, hmono, hη⟩ := IsDecent.spec X (Points.map q x)
    letI := hqc
    letI := hmono
    have hf := finiteFibreOver_of_quasiCompact_mono_fieldValuedPoint (p ≫ q) η _ hη
    apply (hf.image (ofOver.pointsEquiv U)).subset
    intro z hz
    refine ⟨(ofOver.pointsEquiv U).symm z, ?_, Equiv.apply_symm_apply _ _⟩
    change Points.map (p ≫ q)
      (ofOver.pointsEquiv U ((ofOver.pointsEquiv U).symm z)) = Points.map q x
    rw [Equiv.apply_symm_apply, Points.map_comp]
    exact congrArg (Points.map q) hz
  · intro x y hxy
    have sq' : IsPullback b a (p ≫ q) (p ≫ q) :=
      IsPullback.of_isLimit (CategoryTheory.Limits.PullbackCone.isLimitOfCompMono
        _ _ q sq.cone sq.isLimit)
    exact Points.fibre_finite_of_isDecent_etale sq' x y
      (by simpa only [Points.map_comp] using congrArg (Points.map q) hxy)

/-- Every point has an open neighbourhood with a genuinely affine étale
presentation, obtained from an affine open in a scheme chart and its étale image. -/
theorem exists_open_affine_presentation {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) :
    ∃ W : OpenSubspace X, x ∈ W.pointsSet ∧
      ∃ P : Presentation W.X, AlgebraicGeometry.IsAffine P.U.left := by
  obtain ⟨U, a, u, ha, hu⟩ := Etale.exists_schemeChart_through X x
  obtain ⟨A, f, hf, v, hv⟩ := Scheme.exists_Spec_apply_eq ((ofOver.pointsEquiv U).symm u)
  letI := hf
  let V : Over S := Over.mk (f ≫ U.hom)
  let j : V ⟶ U := Over.homMk f rfl
  let φ : ofOver V ⟶ X := ofOverMap j ≫ a
  letI : Etale a := Etale.of_presheaf ha
  have hj : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (ofOverMap j) :=
    (representedEtale_ofOverMap_iff j).2 (by
      change AlgebraicGeometry.Etale f
      infer_instance)
  have hφ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ :=
    Etale.of_etale (ofOverMap j) hj
  obtain ⟨W, hW⟩ := OpenSubspace.exists_of_etale hφ
  obtain ⟨φ', hfac, _, _⟩ := OpenSubspace.exists_surjective_etale_lift hφ W hW
  refine ⟨W, ?_, OpenSubspace.presentation hφ W hW hfac, ?_⟩
  · rw [hW]
    refine ⟨ofOver.pointsEquiv V v, ?_⟩
    rw [Points.map_comp, ← ofOver.pointsEquiv_naturality]
    change Points.map a (ofOver.pointsEquiv U (f v)) = x
    rw [hv, Equiv.apply_symm_apply, hu]
  · change AlgebraicGeometry.IsAffine (Spec A)
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The point comparison for the actual inverse image of an open with an affine
atlas. Finiteness is computed after composing each local chart into its original
decent stage. -/
theorem bijective_sectionOfCone_openRestriction
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
    [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]
    [∀ i : OrderDual I, IsDecent (D.obj i)]
    (i : I) (W : OpenSubspace (D.obj (OrderDual.toDual i)))
    (P : Presentation W.X) [AlgebraicGeometry.IsAffine P.U.left]
    (c : Cone D) (hc : IsLimit c) :
    Function.Bijective (sectionOfCone
      (pointsFunctor.mapCone (openRestrictionCone D i W c))) := by
  let E := pullbackTail D i W.ι
  let b : Tail i := ⟨i, le_rfl⟩
  let Q := pullbackTailBasePresentation D i W.ι P
  letI : IsOpenImmersion W.ι := W.isOpenImmersion
  letI {j k : OrderDual (Tail i)} (f : j ⟶ k) : Affine (E.map f) :=
    affine_pullbackTail_morphism D i W.ι f
  have hfin (j : OrderDual (Tail b)) := by
    let p : ofOver (Atlas.AffineBase.stageScheme E b Q j) ⟶ E.obj (OrderDual.toDual j.1) :=
      Atlas.AffineBase.stageAtlas E b Q j
    let q : E.obj (OrderDual.toDual j.1) ⟶ D.obj (OrderDual.toDual j.1.1) :=
      CategoryTheory.Limits.pullback.fst (D.map (homOfLE j.1.2)) W.ι
    letI : IsOpenImmersion q := IsOpenImmersion.of_isPullback
      (CategoryTheory.IsPullback.of_hasPullback (D.map (homOfLE j.1.2)) W.ι)
    have hp : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p :=
      (MorphismProperty.relative_isStableUnderBaseChange
        (MorphismProperty.over (@AlgebraicGeometry.Etale))).of_isPullback
          (Atlas.AffineBase.stage_isPullback E b Q j).flip Q.atlas_etale
    letI : Etale (p ≫ q) := Etale.of_presheaf
      (Etale.chart_comp_openImmersion inferInstance p hp)
    have hpb : IsPullback
        (ofOverMap (Atlas.AffineBase.baseRelationSnd E b Q j))
        (ofOverMap (Atlas.AffineBase.baseRelationFst E b Q j)) p p :=
      isPullback_of_functorOfPoints (Atlas.AffineBase.baseRelation_isKernelPair E b Q j).flip
    exact finite_chart_fibres_over_mono p q _ _ hpb
  exact bijective_sectionOfCone_of_affine_presentation E b Q _
    (isLimit_openRestrictionCone D i W c hc) (fun j ↦ (hfin j).1)
    (fun j ↦ (hfin j).2)

set_option backward.isDefEq.respectTransparency false in
/-- A compatible family whose base component lifts along a monomorphism has
compatible lifts to the tail base changes. Monicity proves transition
compatibility, so the stagewise choices cannot change the resulting family. -/
theorem exists_section_pullbackTail
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
    [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]
    (i : I) {T : AlgebraicSpace S} (g : T ⟶ D.obj (OrderDual.toDual i)) [Mono g]
    (x : (D ⋙ pointsFunctor).sections) (t : Points T)
    (ht : Points.map g t = x.val (OrderDual.toDual i)) :
    ∃ y : (pullbackTail D i g ⋙ pointsFunctor).sections,
      ∀ j, Points.map (CategoryTheory.Limits.pullback.fst (D.map (homOfLE j.2)) g)
        (y.val j) = x.val (OrderDual.toDual j.1) := by
  classical
  have hl (j : OrderDual (Tail i)) : ∃ y,
      Points.map (CategoryTheory.Limits.pullback.fst (D.map (homOfLE j.2)) g) y =
        x.val (OrderDual.toDual j.1) := by
    obtain ⟨y, hy, _⟩ := Points.exists_of_map_eq
      (CategoryTheory.IsPullback.of_hasPullback (D.map (homOfLE j.2)) g)
      (x.val (OrderDual.toDual j.1)) t ((x.property (homOfLE j.2)).trans ht.symm)
    exact ⟨y, hy⟩
  choose y hy using hl
  refine ⟨⟨y, ?_⟩, hy⟩
  intro j k f
  letI := (CategoryTheory.IsPullback.of_hasPullback (D.map (homOfLE k.2)) g).mono_fst_of_mono
    (inferInstance : Mono g)
  change Points.map (pullbackTailMap D i g f) (y j) = y k
  apply Points.map_injective_of_mono
    (CategoryTheory.Limits.pullback.fst (D.map (homOfLE k.2)) g)
  exact (Points.map_comp _ _ (y j)).symm.trans
    ((congrArg (fun h ↦ Points.map h (y j)) (pullbackTailMap_fst D i g f)).trans
      ((Points.map_comp _ _ (y j)).trans
        ((congrArg (Points.map (D.map (homOfLE (leOfHom f)))) (hy j)).trans
          ((x.property (homOfLE (leOfHom f))).trans (hy k).symm))))

/-- The point projections of the restricted cone commute with the open
inclusion and the original cone projections. -/
theorem openRestrictionCone_points_fst
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
    [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]
    (i : I) (W : OpenSubspace (D.obj (OrderDual.toDual i))) (c : Cone D)
    (x : Points (openRestrictionCone D i W c).pt) (j : OrderDual (Tail i)) :
    Points.map (CategoryTheory.Limits.pullback.fst (D.map (homOfLE j.2)) W.ι)
        (Points.map ((openRestrictionCone D i W c).π.app j) x) =
      Points.map (c.π.app (OrderDual.toDual j.1))
        (Points.map (W.inverseImage (c.π.app (OrderDual.toDual i))).ι x) := by
  exact (Points.map_comp _ _ x).symm.trans
    ((congrArg (fun f ↦ Points.map f x) (openRestrictionCone_π_fst D i W c j)).trans
      (Points.map_comp _ _ x))

set_option backward.isDefEq.respectTransparency false in
/-- For a limiting cone of a directed inverse system of decent algebraic spaces
over `S` with affine transition morphisms, the canonical map from the points of
the limit to compatible families of stagewise points is bijective. -/
theorem bijective_sectionOfCone
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
    [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]
    [∀ i : OrderDual I, IsDecent (D.obj i)]
    (c : Cone D) (hc : IsLimit c) :
    Function.Bijective (sectionOfCone (pointsFunctor.mapCone c)) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  constructor
  · intro x y hxy
    obtain ⟨W, hxW, P, hP⟩ := exists_open_affine_presentation
      (D.obj (OrderDual.toDual i)) (Points.map (c.π.app (OrderDual.toDual i)) x)
    letI := hP
    letI : IsOpenImmersion W.ι := W.isOpenImmersion
    obtain ⟨w, hw⟩ := hxW
    let V := W.inverseImage (c.π.app (OrderDual.toDual i))
    have sq := openInverseImage_isPullback (c.π.app (OrderDual.toDual i)) W.ι
    obtain ⟨x', hx', _⟩ := Points.exists_of_map_eq sq x w hw.symm
    have hbase : Points.map (c.π.app (OrderDual.toDual i)) x =
        Points.map (c.π.app (OrderDual.toDual i)) y :=
      congrArg (fun s ↦ s.val (OrderDual.toDual i)) hxy
    obtain ⟨y', hy', _⟩ := Points.exists_of_map_eq sq y w (hbase.symm.trans hw.symm)
    have hlocal : x' = y' := by
      apply (bijective_sectionOfCone_openRestriction D i W P c hc).1
      apply Subtype.ext
      funext j
      letI := (CategoryTheory.IsPullback.of_hasPullback (D.map (homOfLE j.2)) W.ι).mono_fst_of_mono
      change Points.map ((openRestrictionCone D i W c).π.app j) x' =
        Points.map ((openRestrictionCone D i W c).π.app j) y'
      apply Points.map_injective_of_mono
        (CategoryTheory.Limits.pullback.fst (D.map (homOfLE j.2)) W.ι)
      exact (openRestrictionCone_points_fst D i W c x' j).trans
        ((congrArg (Points.map (c.π.app (OrderDual.toDual j.1))) hx').trans
          ((congrArg (fun s ↦ s.val (OrderDual.toDual j.1)) hxy).trans
            (((congrArg (Points.map (c.π.app (OrderDual.toDual j.1))) hy').symm).trans
              (openRestrictionCone_points_fst D i W c y' j).symm)))
    exact hx'.symm.trans ((congrArg (Points.map V.ι) hlocal).trans hy')
  · intro x
    obtain ⟨W, hxW, P, hP⟩ := exists_open_affine_presentation
      (D.obj (OrderDual.toDual i)) (x.val (OrderDual.toDual i))
    letI := hP
    letI : IsOpenImmersion W.ι := W.isOpenImmersion
    obtain ⟨w, hw⟩ := hxW
    obtain ⟨y, hy⟩ := exists_section_pullbackTail D i W.ι x w hw
    obtain ⟨z, hz⟩ := (bijective_sectionOfCone_openRestriction D i W P c hc).2 y
    let V := W.inverseImage (c.π.app (OrderDual.toDual i))
    have htail (j : Tail i) :
        Points.map (c.π.app (OrderDual.toDual j.1)) (Points.map V.ι z) =
          x.val (OrderDual.toDual j.1) := by
      have hzj := congrArg (fun s ↦ s.val (OrderDual.toDual j)) hz
      change Points.map ((openRestrictionCone D i W c).π.app (OrderDual.toDual j)) z =
        y.val (OrderDual.toDual j) at hzj
      exact (openRestrictionCone_points_fst D i W c z (OrderDual.toDual j)).symm.trans
        ((congrArg (Points.map (CategoryTheory.Limits.pullback.fst
          (D.map (homOfLE j.2)) W.ι)) hzj).trans (hy (OrderDual.toDual j)))
    refine ⟨Points.map V.ι z, ?_⟩
    apply Subtype.ext
    funext j
    let k : Tail i := ⟨directedBound i (OrderDual.ofDual j), directedBound_le_left _ _⟩
    have hw := congrArg (fun f ↦ Points.map f (Points.map V.ι z))
      (c.w (homOfLE (directedBound_le_right i (OrderDual.ofDual j)) :
        OrderDual.toDual k.1 ⟶ j))
    rw [Points.map_comp, htail k] at hw
    exact hw.symm.trans (x.property _)


/-- A limiting cone of a directed affine system of decent algebraic spaces
remains limiting on points, up to existence of an `IsLimit` structure. -/
theorem isLimit_pointsFunctor_mapCone
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
    [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]
    [∀ i : OrderDual I, IsDecent (D.obj i)]
    (c : Cone D) (hc : IsLimit c) :
    Nonempty (IsLimit (pointsFunctor.mapCone c)) := by
  exact (CategoryTheory.Limits.Types.isLimit_iff_bijective_sectionOfCone _).2
    (bijective_sectionOfCone D c hc)

/-- The chosen directed affine inverse limit of decent algebraic spaces has
points equal to the inverse limit of the stagewise points, as sets. -/
theorem bijective_sectionOfCone_limit
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
    [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]
    [∀ i : OrderDual I, IsDecent (D.obj i)] :
    Function.Bijective
      (sectionOfCone (pointsFunctor.mapCone (Limits.limit.cone D))) :=
  bijective_sectionOfCone D (Limits.limit.cone D) (Limits.limit.isLimit D)

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine
