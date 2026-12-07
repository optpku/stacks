module

public import ReasLib.CategoryTheory.Sites.SheafGroupoid.ChangeOfSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfSite
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientPresheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientPresheaf

/-!
# Quotient stacks under enlargement of chosen big fppf sites

A scheme-compatible inclusion of chosen big fppf sites preserves algebraic-space
sheaves under inverse image. The internal sheaf-groupoid comparison therefore
specializes to quotient stacks of groupoids in algebraic spaces on these sites.
-/

@[expose] public section

noncomputable section

universe u v w uC

namespace AlgebraicGeometry.ChosenBigFppfSite

open CategoryTheory Limits

/-- Inverse image preserves the algebraicity of the base, object, and arrow
sheaves of a groupoid in algebraic spaces on a chosen big fppf site. -/
theorem inverseImage_groupoid_isAlgebraicSpace
    (𝒮 𝒯 : ChosenBigFppfSite.{u, v}) (inclusion : 𝒮.carrier ⥤ 𝒯.carrier)
    (e : inclusion ⋙ 𝒯.toScheme ≅ 𝒮.toScheme) (S : 𝒮.carrier)
    [inclusion.Full] [inclusion.Faithful]
    [PreservesLimitsOfShape WalkingCospan inclusion]
    [(Over.post (X := S) inclusion).IsContinuous
      (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))]
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasWeakSheafify (𝒯.bigTopology (inclusion.obj S)) (Type (max u v))]
    [∀ P : (Over S)ᵒᵖ ⥤ Type (max u v),
      (Over.post (X := S) inclusion).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((Over.post (X := S) inclusion).sheafPullback (Type (max u v))
        (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    [HasPullbacks (Sheaf (𝒯.bigTopology (inclusion.obj S)) (Type (max u v)))]
    (B : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    [IsAlgebraicSpace B] [IsAlgebraicSpace G.U.left] [IsAlgebraicSpace G.R.left] :
    IsAlgebraicSpace
        (((Over.post (X := S) inclusion).sheafPullback (Type (max u v))
          (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))).obj B) ∧
      IsAlgebraicSpace
        ((SheafGroupoid.inverseImage (Over.post (X := S) inclusion)
          (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)) G).U.left) ∧
      IsAlgebraicSpace
        ((SheafGroupoid.inverseImage (Over.post (X := S) inclusion)
          (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)) G).R.left) :=
  ⟨inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S B,
    inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S G.U.left,
    inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S G.R.left⟩

/-- The canonical comparison from the inverse image of an algebraic-space
groupoid quotient to the quotient of its inverse-image groupoid on a larger
chosen big fppf site. -/
def quotientStackInverseImageHom
    (𝒮 𝒯 : ChosenBigFppfSite.{u, v}) (inclusion : 𝒮.carrier ⥤ 𝒯.carrier)
    (e : inclusion ⋙ 𝒯.toScheme ≅ 𝒮.toScheme) (S : 𝒮.carrier)
    [inclusion.Full] [inclusion.Faithful]
    [PreservesLimitsOfShape WalkingCospan inclusion]
    [(Over.post (X := S) inclusion).IsContinuous
      (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))]
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasWeakSheafify (𝒯.bigTopology (inclusion.obj S)) (Type (max u v))]
    [∀ P : (Over S)ᵒᵖ ⥤ Type (max u v),
      (Over.post (X := S) inclusion).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((Over.post (X := S) inclusion).sheafPullback (Type (max u v))
        (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    [HasPullbacks (Sheaf (𝒯.bigTopology (inclusion.obj S)) (Type (max u v)))]
    [HasPullbacks (Over S)] [HasEqualizers (Over S)]
    [PreservesLimitsOfShape WalkingCospan (Over.post (X := S) inclusion)]
    [PreservesLimitsOfShape WalkingParallelPair (Over.post (X := S) inclusion)]
    [Small.{w} (Over (inclusion.obj S))]
    (B : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    [IsAlgebraicSpace B] [IsAlgebraicSpace G.U.left] [IsAlgebraicSpace G.R.left] :
    CartesianBasedFunctor
      (SheafGroupoid.quotientInverseImage (Over.post (X := S) inclusion)
        (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)) G).target.p
      (SheafGroupoid.inverseImage (Over.post (X := S) inclusion)
        (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)) G).quotientStack.p :=
  SheafGroupoid.quotientStackInverseImageHom (Over.post (X := S) inclusion)
    (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)) G

/-- For a scheme-compatible fully faithful inclusion of chosen big fppf sites,
the canonical comparison between inverse image of a groupoid quotient stack
and quotient of the inverse-image algebraic-space groupoid has a quasi-inverse
over the larger slice site. -/
theorem quotientStackInverseImage_equivalence
    (𝒮 𝒯 : ChosenBigFppfSite.{u, v}) (inclusion : 𝒮.carrier ⥤ 𝒯.carrier)
    (e : inclusion ⋙ 𝒯.toScheme ≅ 𝒮.toScheme) (S : 𝒮.carrier)
    [inclusion.Full] [inclusion.Faithful]
    [PreservesLimitsOfShape WalkingCospan inclusion]
    [(Over.post (X := S) inclusion).IsContinuous
      (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))]
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasWeakSheafify (𝒯.bigTopology (inclusion.obj S)) (Type (max u v))]
    [∀ P : (Over S)ᵒᵖ ⥤ Type (max u v),
      (Over.post (X := S) inclusion).op.HasLeftKanExtension P]
    [PreservesFiniteLimits
      ((Over.post (X := S) inclusion).sheafPullback (Type (max u v))
        (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    [HasPullbacks (Sheaf (𝒯.bigTopology (inclusion.obj S)) (Type (max u v)))]
    [HasPullbacks (Over S)] [HasEqualizers (Over S)]
    [PreservesLimitsOfShape WalkingCospan (Over.post (X := S) inclusion)]
    [PreservesLimitsOfShape WalkingParallelPair (Over.post (X := S) inclusion)]
    [Small.{w} (Over (inclusion.obj S))]
    (B : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    [IsAlgebraicSpace B] [IsAlgebraicSpace G.U.left] [IsAlgebraicSpace G.R.left] :
    Nonempty (BasedFunctor.QuasiInverse
      (quotientStackInverseImageHom 𝒮 𝒯 inclusion e S B G).toBasedFunctor) :=
  SheafGroupoid.quotientStackInverseImage_equivalence (Over.post (X := S) inclusion)
    (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)) G

end AlgebraicGeometry.ChosenBigFppfSite


namespace AlgebraicGeometry.Scheme.PreRelation

open CategoryTheory Opposite

/-- A map equalizing a scheme pre-relation is constant on its point relation. -/
theorem equalizes_respects_pointRel {S : Scheme.{u}} {U : Over S}
    (P : PreRelation U) {H : (Over S)ᵒᵖ ⥤ Type u} (p : yoneda.obj U ⟶ H)
    (hp : yoneda.map P.t ≫ p = yoneda.map P.s ≫ p)
    (T : Over S) (x y : T ⟶ U) (h : P.pointRel T x y) :
    p.app (op T) x = p.app (op T) y := by
  obtain ⟨r, hx, hy⟩ := h
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app hp (op T)) r
  change p.app (op T) (r ≫ P.t) = p.app (op T) (r ≫ P.s) at he
  exact (congrArg (p.app (op T)) hx).symm.trans
    (he.trans (congrArg (p.app (op T)) hy))

/-- Descend an equalizing map by the explicit quotient of points. -/
def quotientDesc {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    {H : (Over S)ᵒᵖ ⥤ Type u} (p : yoneda.obj U ⟶ H)
    (hp : yoneda.map P.t ≫ p = yoneda.map P.s ≫ p) :
    P.quotientPresheaf ⟶ H where
  app T := TypeCat.ofHom <| Quot.lift (fun x ↦ p.app T x)
    (P.equalizes_respects_pointRel p hp T.unop)
  naturality {T T'} f := by
    ext q
    refine Quot.induction_on q ?_
    intro x
    exact NatTrans.naturality_apply p f x

@[simp]
theorem quotientMk_quotientDesc {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    {H : (Over S)ᵒᵖ ⥤ Type u} (p : yoneda.obj U ⟶ H)
    (hp : yoneda.map P.t ≫ p = yoneda.map P.s ≫ p) :
    P.quotientMk ≫ P.quotientDesc p hp = p := rfl

end AlgebraicGeometry.Scheme.PreRelation

namespace AlgebraicGeometry.GroupoidScheme

open CategoryTheory Opposite
open ChosenBigFppfSite

variable (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)
variable (G : GroupoidScheme (𝒮.toScheme.obj S))

/-- The quotient presheaf on the given chosen slice: its values are the same
quotients of points, evaluated only on the schemes of that slice. -/
abbrev chosenQuotientPresheaf : (Over S)ᵒᵖ ⥤ Type u :=
  (toFullOver 𝒮 S).op ⋙ G.toPreRelation.quotientPresheaf

/-- The chosen quotient projection, with the represented object scheme and
its actual identification specified. -/
def chosenQuotientMk (U : Over S) (eU : (toFullOver 𝒮 S).obj U ≅ G.U) :
    yoneda.obj U ⟶ G.chosenQuotientPresheaf 𝒮 S :=
  restrictRepresentableHom 𝒮 S (yoneda.map eU.hom ≫ G.toPreRelation.quotientMk)

@[simp]
theorem chosenQuotientMk_id (U : Over S) (eU : (toFullOver 𝒮 S).obj U ≅ G.U) :
    (G.chosenQuotientMk 𝒮 S U eU).app (op U) (𝟙 U) =
      Quot.mk (G.toPreRelation.pointRel ((toFullOver 𝒮 S).obj U)) eU.hom := by
  rw [chosenQuotientMk, restrictRepresentableHom_app_id]
  change Quot.mk _ (𝟙 _ ≫ eU.hom) = _
  rw [Category.id_comp]

variable [Small.{u} 𝒮.carrier]
variable [HasWeakSheafify (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u)]
variable {F : (Over S)ᵒᵖ ⥤ Type u}

/-- The transported object-scheme map to the explicit extension of `F`. -/
def chosenAtlasHom (U : Over S) (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F) :
    yoneda.obj G.U ⟶ ((toFullSheaf 𝒮 S).obj F).obj :=
  yoneda.map eU.inv ≫ toFullAtlasHom 𝒮 S (G.chosenQuotientMk 𝒮 S U eU ≫ η)

@[simp]
theorem chosenAtlasHom_app (U : Over S) (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F)
    (T : Over (𝒮.toScheme.obj S)) (f : T ⟶ G.U) :
    (G.chosenAtlasHom 𝒮 S U eU η).app (op T) f =
      ((toFullSheaf 𝒮 S).obj F).obj.map (f ≫ eU.inv).op
        ((toFullUnit 𝒮 S F).app (op U)
          (η.app (op U) (Quot.mk
            (G.toPreRelation.pointRel ((toFullOver 𝒮 S).obj U)) eU.hom))) := by
  change ((toFullSheaf 𝒮 S).obj F).obj.map (f ≫ eU.inv).op
    ((toFullUnit 𝒮 S F).app (op U)
      (η.app (op U) ((G.chosenQuotientMk 𝒮 S U eU).app (op U) (𝟙 U)))) = _
  rw [chosenQuotientMk_id]

/-- Having both the object and arrow schemes in the chosen site makes the
transported atlas equalize the original relation. The identifications are
actual input isomorphisms, not choices from representability assertions. -/
theorem chosenAtlasHom_equalizes (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F) :
    yoneda.map G.toPreRelation.t ≫ G.chosenAtlasHom 𝒮 S U eU η =
      yoneda.map G.toPreRelation.s ≫ G.chosenAtlasHom 𝒮 S U eU η := by
  letI : 𝒮.toScheme.Full := 𝒮.fullyFaithful.full
  letI : 𝒮.toScheme.Faithful := 𝒮.fullyFaithful.faithful
  let ft : R ⟶ U := (toFullOver 𝒮 S).preimage
    (eR.hom ≫ G.toPreRelation.t ≫ eU.inv)
  let fs : R ⟶ U := (toFullOver 𝒮 S).preimage
    (eR.hom ≫ G.toPreRelation.s ≫ eU.inv)
  have ht : (toFullOver 𝒮 S).map ft = eR.hom ≫ G.toPreRelation.t ≫ eU.inv :=
    (toFullOver 𝒮 S).map_preimage _
  have hs : (toFullOver 𝒮 S).map fs = eR.hom ≫ G.toPreRelation.s ≫ eU.inv :=
    (toFullOver 𝒮 S).map_preimage _
  let x := η.app (op U) (Quot.mk (G.toPreRelation.pointRel
    ((toFullOver 𝒮 S).obj U)) eU.hom)
  have h : F.map ft.op x = F.map fs.op x := by
    dsimp [x]
    rw [← NatTrans.naturality_apply η ft.op, ← NatTrans.naturality_apply η fs.op]
    apply ConcreteCategory.congr_arg (η.app (op R))
    change Quot.mk _ ((toFullOver 𝒮 S).map ft ≫ eU.hom) =
      Quot.mk _ ((toFullOver 𝒮 S).map fs ≫ eU.hom)
    apply Quot.sound
    refine ⟨eR.hom, ?_, ?_⟩
    · change eR.hom ≫ G.toPreRelation.t = (toFullOver 𝒮 S).map ft ≫ eU.hom
      rw [ht]
      simp [Category.assoc]
    · change eR.hom ≫ G.toPreRelation.s = (toFullOver 𝒮 S).map fs ≫ eU.hom
      rw [hs]
      simp [Category.assoc]
  have he := (NatTrans.naturality_apply (toFullUnit 𝒮 S F) ft.op x).symm.trans
    ((ConcreteCategory.congr_arg ((toFullUnit 𝒮 S F).app (op R)) h).trans
      (NatTrans.naturality_apply (toFullUnit 𝒮 S F) fs.op x))
  change ((toFullSheaf 𝒮 S).obj F).obj.map ((toFullOver 𝒮 S).map ft).op
      ((toFullUnit 𝒮 S F).app (op U) x) =
    ((toFullSheaf 𝒮 S).obj F).obj.map ((toFullOver 𝒮 S).map fs).op
      ((toFullUnit 𝒮 S F).app (op U) x) at he
  rw [ht, hs] at he
  apply (cancel_epi (yoneda.map eR.hom)).1
  apply yonedaEquiv.injective
  change (G.chosenAtlasHom 𝒮 S U eU η).app _ ((𝟙 _ ≫ eR.hom) ≫ G.toPreRelation.t) =
    (G.chosenAtlasHom 𝒮 S U eU η).app _ ((𝟙 _ ≫ eR.hom) ≫ G.toPreRelation.s)
  simpa only [chosenAtlasHom_app, Category.id_comp, Category.assoc] using he

/-- The transported atlas respects the generating point relation. -/
theorem chosenAtlasHom_respects_pointRel (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F)
    (T : Over (𝒮.toScheme.obj S)) (x y : T ⟶ G.U)
    (h : G.toPreRelation.pointRel T x y) :
    (G.chosenAtlasHom 𝒮 S U eU η).app (op T) x =
      (G.chosenAtlasHom 𝒮 S U eU η).app (op T) y :=
  Scheme.PreRelation.equalizes_respects_pointRel G.toPreRelation
    (G.chosenAtlasHom 𝒮 S U eU η)
    (G.chosenAtlasHom_equalizes 𝒮 S U R eU eR η) T x y h

/-- The actual full-site quotient-presheaf comparison, obtained by descending
the transported object-scheme map on quotient classes. No inverse to a
sheaf comparison is used to construct this map. -/
def chosenQuotientHom (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F) :
    G.toPreRelation.quotientPresheaf ⟶ ((toFullSheaf 𝒮 S).obj F).obj :=
  G.toPreRelation.quotientDesc (G.chosenAtlasHom 𝒮 S U eU η)
    (G.chosenAtlasHom_equalizes 𝒮 S U R eU eR η)

/-- The full comparison sends a quotient class to the transported atlas
section. This is the atlas compatibility needed by the bootstrap criterion. -/
@[simp]
theorem quotientMk_chosenQuotientHom (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F) :
    G.toPreRelation.quotientMk ≫ G.chosenQuotientHom 𝒮 S U R eU eR η =
      G.chosenAtlasHom 𝒮 S U eU η := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The full quotient comparison restricts to the original comparison
followed by the specified unit, on every quotient class. -/
theorem chosenQuotientHom_restrict (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F) :
    Functor.whiskerLeft (toFullOver 𝒮 S).op
        (G.chosenQuotientHom 𝒮 S U R eU eR η) =
      η ≫ toFullUnit 𝒮 S F := by
  letI := 𝒮.fullyFaithful.full
  letI := 𝒮.fullyFaithful.faithful
  apply NatTrans.ext
  funext T
  ext q
  refine Quot.induction_on q ?_
  intro x
  let f : T.unop ⟶ U := (toFullOver 𝒮 S).preimage (x ≫ eU.inv)
  have hf : (toFullOver 𝒮 S).map f = x ≫ eU.inv :=
    (toFullOver 𝒮 S).map_preimage _
  let z := Quot.mk (G.toPreRelation.pointRel ((toFullOver 𝒮 S).obj U)) eU.hom
  have hη : F.map f.op (η.app (op U) z) =
      η.app T (Quot.mk (G.toPreRelation.pointRel ((toFullOver 𝒮 S).obj T.unop)) x) := by
    rw [← NatTrans.naturality_apply η f.op]
    apply ConcreteCategory.congr_arg (η.app T)
    change Quot.mk _ ((toFullOver 𝒮 S).map f ≫ eU.hom) = Quot.mk _ x
    apply congrArg (Quot.mk _)
    exact (congrArg (fun a ↦ a ≫ eU.hom) hf).trans (by
      simp only [Category.assoc, eU.inv_hom_id, Category.comp_id])
  have he := (NatTrans.naturality_apply (toFullUnit 𝒮 S F) f.op
      (η.app (op U) z)).symm.trans
    (ConcreteCategory.congr_arg ((toFullUnit 𝒮 S F).app T) hη)
  change ((toFullSheaf 𝒮 S).obj F).obj.map ((toFullOver 𝒮 S).map f).op
      ((toFullUnit 𝒮 S F).app (op U) (η.app (op U) z)) = _ at he
  rw [hf] at he
  change (G.chosenAtlasHom 𝒮 S U eU η).app
    (op ((toFullOver 𝒮 S).obj T.unop)) x =
      (toFullUnit 𝒮 S F).app T
        (η.app T (Quot.mk (G.toPreRelation.pointRel ((toFullOver 𝒮 S).obj T.unop)) x))
  simpa only [chosenAtlasHom_app, z] using he

/-- The inverse recovery map recovers the original quotient comparison. -/
@[simp]
theorem chosenQuotientHom_recovery (U R : Over S)
    (eU : (toFullOver 𝒮 S).obj U ≅ G.U)
    (eR : (toFullOver 𝒮 S).obj R ≅ G.R)
    (hF : Presheaf.IsSheaf (𝒮.bigTopology S) F)
    (η : G.chosenQuotientPresheaf 𝒮 S ⟶ F) :
    Functor.whiskerLeft (toFullOver 𝒮 S).op
        (G.chosenQuotientHom 𝒮 S U R eU eR η) ≫
        (toFullRecoveryIso 𝒮 S ⟨F, hF⟩).inv = η := by
  rw [G.chosenQuotientHom_restrict, Category.assoc,
    ← toFullRecoveryIso_hom 𝒮 S ⟨F, hF⟩, Iso.hom_inv_id, Category.comp_id]

end AlgebraicGeometry.GroupoidScheme

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open CategoryTheory
open ChosenBigFppfSite

variable (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)
variable {B : AlgebraicSpace (𝒮.toScheme.obj S)} (G : GroupoidAlgebraicSpace B)

/-- Restriction of the canonical quotient presheaf of the specified shared
algebraic-space groupoid to the chosen site. -/
abbrev chosenQuotientPresheaf : (Over S)ᵒᵖ ⥤ Type u :=
  (toFullOver 𝒮 S).op ⋙ G.toPreRelation.quotientPresheaf

/-- A specified atlas of the object space induces the chosen quotient map.
This records which source-site atlas is being transported. -/
def chosenQuotientMk {U : Over S}
    (p : yoneda.obj ((toFullOver 𝒮 S).obj U) ⟶ G.U.left.functorOfPoints) :
    yoneda.obj U ⟶ G.chosenQuotientPresheaf 𝒮 S :=
  restrictRepresentableHom 𝒮 S (p ≫ G.toPreRelation.quotientMk)

end AlgebraicGeometry.GroupoidAlgebraicSpace

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Opposite
open Pseudofunctor.CoGrothendieck

/-! ## Groupoids with presentations on a contained slice site -/

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open CategoryTheory Limits Opposite AlgebraicGeometry.AlgebraicSpace
open Functor.relativelyRepresentable MorphismProperty

variable {C : Type uC} [Category.{u} C] (ι : C ⥤ Scheme.{u})
variable (J : GrothendieckTopology C) (S : C)
variable [HasPullbacks (Sheaf (J.over S) (Type u))]

/-- Algebraic-space presentation data for a specified sheaf on the contained site.
The sheaf is a parameter, so these data do not introduce a second object sheaf. -/
structure SliceSpacePresentation (F : Sheaf (J.over S) (Type u)) where
  /-- The diagonal of the sheaf is representable by schemes. -/
  representableDiagonal : yoneda.relativelyRepresentable (Limits.diag F.obj)
  /-- A scheme over `S` presenting an étale atlas. -/
  atlasScheme : Over S
  /-- The atlas morphism from the representing scheme. -/
  atlas : yoneda.obj atlasScheme ⟶ F.obj
  /-- The atlas is representable by schemes. -/
  atlas_representable : yoneda.relativelyRepresentable atlas
  /-- After inclusion into the large slice, the atlas is étale. -/
  atlas_etale : ∀ {V : Over S} (ξ : yoneda.obj V ⟶ F.obj),
    (MorphismProperty.over (@Etale)) ((slicePost ι S).map (atlas_representable.snd ξ))
  /-- After inclusion into the large slice, the atlas is étale-locally surjective. -/
  atlas_surjective : ∀ {V : Over S} (ξ : yoneda.obj V ⟶ F.obj),
    Surjective ((slicePost ι S).map (atlas_representable.snd ξ)).left


/-- Equip the specified sheaf with its algebraic-space presentation. -/
abbrev SliceSpacePresentation.toOnSlice {F : Sheaf (J.over S) (Type u)}
    (P : SliceSpacePresentation ι J S F) : AlgebraicSpace.OnSlice ι J S where
  sheaf := F
  representableDiagonal := P.representableDiagonal
  atlasScheme := P.atlasScheme
  atlas := P.atlas
  atlas_representable := P.atlas_representable
  atlas_etale := P.atlas_etale
  atlas_surjective := P.atlas_surjective

/-- Retain the presentation of an algebraic space on the contained site. -/
def SliceSpacePresentation.ofOnSlice (X : AlgebraicSpace.OnSlice ι J S) :
    SliceSpacePresentation ι J S X.sheaf where
  representableDiagonal := X.representableDiagonal
  atlasScheme := X.atlasScheme
  atlas := X.atlas
  atlas_representable := X.atlas_representable
  atlas_etale := X.atlas_etale
  atlas_surjective := X.atlas_surjective

/-- A contained-site groupoid is an internal sheaf groupoid, with the algebraic-space
presentations of its base, object sheaf, and arrow sheaf. All groupoid laws belong
to `SheafGroupoid`; no parallel list of groupoid axioms is stored here. -/
structure GroupoidOnSlice where
  /-- The base algebraic space on the contained site. -/
  B : AlgebraicSpace.OnSlice ι J S
  /-- The internal groupoid over the actual small-site base sheaf. -/
  toSheafGroupoid : SheafGroupoid (J.over S) B.sheaf
  /-- The algebraic-space presentation of the object sheaf. -/
  objectPresentation : SliceSpacePresentation ι J S toSheafGroupoid.U.left
  /-- The algebraic-space presentation of the arrow sheaf. -/
  arrowPresentation : SliceSpacePresentation ι J S toSheafGroupoid.R.left

/-- The original object sheaf with its specified presentation. -/
abbrev GroupoidOnSlice.U (G : GroupoidOnSlice ι J S) : AlgebraicSpace.OnSlice ι J S :=
  G.objectPresentation.toOnSlice

/-- The original arrow sheaf with its specified presentation. -/
abbrev GroupoidOnSlice.R (G : GroupoidOnSlice ι J S) : AlgebraicSpace.OnSlice ι J S :=
  G.arrowPresentation.toOnSlice

abbrev GroupoidOnSlice.U_hom (G : GroupoidOnSlice ι J S) := G.toSheafGroupoid.U.hom
abbrev GroupoidOnSlice.R_hom (G : GroupoidOnSlice ι J S) := G.toSheafGroupoid.R.hom
abbrev GroupoidOnSlice.s (G : GroupoidOnSlice ι J S) := G.toSheafGroupoid.s.left
abbrev GroupoidOnSlice.t (G : GroupoidOnSlice ι J S) := G.toSheafGroupoid.t.left
abbrev GroupoidOnSlice.e (G : GroupoidOnSlice ι J S) := G.toSheafGroupoid.e.left
abbrev GroupoidOnSlice.i (G : GroupoidOnSlice ι J S) := G.toSheafGroupoid.i.left

@[expose] private def reverseSliceComposition {E : Type*} [Category E] [HasPullbacks E]
    {U R : E} (s t : R ⟶ U) (c : pullback t s ⟶ R) : pullback s t ⟶ R :=
  (pullbackSymmetry s t).hom ≫ c

private theorem reverseSliceComposition_lift {E : Type*} [Category E] [HasPullbacks E]
    {U R X : E} (s t : R ⟶ U) (c : pullback t s ⟶ R)
    (a b : X ⟶ R) (h : a ≫ s = b ≫ t) :
    pullback.lift a b h ≫ reverseSliceComposition s t c =
      pullback.lift b a h.symm ≫ c := by
  unfold reverseSliceComposition
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc,
    pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
    pullback.lift_fst, pullback.lift_snd]

private theorem reverseSliceComposition_laws {E : Type*} [Category E] [HasPullbacks E]
    {U R : E} (s t : R ⟶ U) {e : U ⟶ R} {i : R ⟶ R}
    {c : pullback t s ⟶ R} (h : SheafGroupoid.Laws s t e i c) :
    SheafGroupoid.Laws t s e i (reverseSliceComposition s t c) := by
  rcases h with ⟨hes, het, his, hit, hcs, hct, hu₁, hu₂, hi₁, hi₂, ha⟩
  refine ⟨het, hes, hit, his, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [reverseSliceComposition, Category.assoc, hct,
      pullbackSymmetry_hom_comp_snd_assoc]
  · simp only [reverseSliceComposition, Category.assoc, hcs,
      pullbackSymmetry_hom_comp_fst_assoc]
  · intro X r hr
    rw [reverseSliceComposition_lift]
    exact hu₂ X r hr.symm
  · intro X r hr
    rw [reverseSliceComposition_lift]
    exact hu₁ X r hr.symm
  · intro X r hr
    rw [reverseSliceComposition_lift]
    exact hi₂ X r hr.symm
  · intro X r hr
    rw [reverseSliceComposition_lift]
    exact hi₁ X r hr.symm
  · intro X r₁ r₂ r₃ h₁₂ h₂₃ hL hR
    simp only [reverseSliceComposition_lift] at hL hR ⊢
    exact (ha X r₃ r₂ r₁ h₂₃.symm h₁₂.symm hR.symm hL.symm).symm

/-- Composition over the small-site base, ordered as later arrow then earlier arrow. -/
def GroupoidOnSlice.compositionOver (G : GroupoidOnSlice ι J S) :
    pullback G.toSheafGroupoid.s G.toSheafGroupoid.t ⟶ G.toSheafGroupoid.R :=
  (pullbackSymmetry G.toSheafGroupoid.s G.toSheafGroupoid.t).hom ≫
    G.toSheafGroupoid.c

/-- The complete groupoid laws in the algebraic-space ordering of composable arrows. -/
theorem GroupoidOnSlice.compositionOver_laws (G : GroupoidOnSlice ι J S) :
    SheafGroupoid.Laws G.toSheafGroupoid.t G.toSheafGroupoid.s
      G.toSheafGroupoid.e G.toSheafGroupoid.i G.compositionOver :=
  reverseSliceComposition_laws _ _ G.toSheafGroupoid.laws

/-- Composition of the underlying sheaves, using the canonical slice pullback comparison. -/
def GroupoidOnSlice.c (G : GroupoidOnSlice ι J S) : pullback G.s G.t ⟶ G.R.sheaf :=
  (PreservesPullback.iso (Over.forget G.B.sheaf)
      G.toSheafGroupoid.s G.toSheafGroupoid.t).inv ≫
    (Over.forget G.B.sheaf).map G.compositionOver

theorem GroupoidOnSlice.s_over (G : GroupoidOnSlice ι J S) :
    G.s ≫ G.U_hom = G.R_hom := Over.w G.toSheafGroupoid.s

theorem GroupoidOnSlice.t_over (G : GroupoidOnSlice ι J S) :
    G.t ≫ G.U_hom = G.R_hom := Over.w G.toSheafGroupoid.t

theorem GroupoidOnSlice.comp_source (G : GroupoidOnSlice ι J S) :
    G.c ≫ G.s = pullback.snd G.s G.t ≫ G.s := by
  unfold GroupoidOnSlice.c
  change (_ ≫ (Over.forget G.B.sheaf).map G.compositionOver) ≫
      (Over.forget G.B.sheaf).map G.toSheafGroupoid.s = _
  rw [Category.assoc, ← (Over.forget G.B.sheaf).map_comp,
    G.compositionOver_laws.2.2.2.2.2.1]
  rw [Functor.map_comp]
  exact PreservesPullback.iso_inv_snd_assoc _ _ _ _

theorem GroupoidOnSlice.comp_target (G : GroupoidOnSlice ι J S) :
    G.c ≫ G.t = pullback.fst G.s G.t ≫ G.t := by
  unfold GroupoidOnSlice.c
  change (_ ≫ (Over.forget G.B.sheaf).map G.compositionOver) ≫
      (Over.forget G.B.sheaf).map G.toSheafGroupoid.t = _
  rw [Category.assoc, ← (Over.forget G.B.sheaf).map_comp,
    G.compositionOver_laws.2.2.2.2.1]
  rw [Functor.map_comp]
  exact PreservesPullback.iso_inv_fst_assoc _ _ _ _

theorem GroupoidOnSlice.identity_source (G : GroupoidOnSlice ι J S) :
    G.e ≫ G.s = 𝟙 G.U.sheaf :=
  congrArg (fun k => k.left) G.toSheafGroupoid.laws.1

theorem GroupoidOnSlice.identity_target (G : GroupoidOnSlice ι J S) :
    G.e ≫ G.t = 𝟙 G.U.sheaf :=
  congrArg (fun k => k.left) G.toSheafGroupoid.laws.2.1

theorem GroupoidOnSlice.inverse_source (G : GroupoidOnSlice ι J S) :
    G.i ≫ G.s = G.t :=
  congrArg (fun k => k.left) G.toSheafGroupoid.laws.2.2.1

theorem GroupoidOnSlice.inverse_target (G : GroupoidOnSlice ι J S) :
    G.i ≫ G.t = G.s :=
  congrArg (fun k => k.left) G.toSheafGroupoid.laws.2.2.2.1

/-- The discrete groupoid retains the given small-site algebraic-space presentation. -/
def GroupoidOnSlice.discrete (X : AlgebraicSpace.OnSlice ι J S) : GroupoidOnSlice ι J S where
  B := X
  toSheafGroupoid :=
    { U := Over.mk (𝟙 X.sheaf)
      R := Over.mk (𝟙 X.sheaf)
      s := 𝟙 _
      t := 𝟙 _
      e := 𝟙 _
      i := 𝟙 _
      c := pullback.fst (𝟙 _) (𝟙 _)
      laws := by
        refine ⟨by simp, by simp, by simp, by simp, by simp,
          pullback.condition, ?_, ?_, ?_, ?_, ?_⟩ <;>
          intros <;> simp [pullback.lift_fst, Category.assoc] }
  objectPresentation := SliceSpacePresentation.ofOnSlice ι J S X
  arrowPresentation := SliceSpacePresentation.ofOnSlice ι J S X

variable [ι.Full] [ι.Faithful] [J.Subcanonical]
variable [PreservesLimitsOfShape WalkingCospan ι]
variable [(slicePost ι S).IsContinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [HasWeakSheafify (Scheme.fppfTopology.over (ι.obj S)) (Type u)]
variable [∀ P : (Over S)ᵒᵖ ⥤ Type u, (slicePost ι S).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost ι S).sheafPullback (Type u) (J.over S)
    (Scheme.fppfTopology.over (ι.obj S)))]



/-- Inverse image of a groupoid in algebraic spaces along an enlargement of big sites, obtained
by applying `ofInverseImage` to the object space, arrow space, and structure maps. The
composition field is the Over-morphism whose left component is the sheaf inverse image of
composition, after identifying fibre products via `inverseImage_pullbackIso`. -/
def GroupoidOnSlice.inverseImage (G : GroupoidOnSlice ι J S) : GroupoidAlgebraicSpace G.B.toAlgebraicSpace where
  U := inverseImageOver ι J S G.B G.U G.U_hom
  R := inverseImageOver ι J S G.B G.R G.R_hom
  s := inverseImageOverHom ι J S G.B G.R G.U G.R_hom G.U_hom G.s G.s_over
  t := inverseImageOverHom ι J S G.B G.R G.U G.R_hom G.U_hom G.t G.t_over
  c := inverseImageOverComp ι J S G.B G.U G.R G.U_hom G.R_hom G.s G.t G.c
    G.s_over G.t_over (by
      rw [← G.t_over, ← Category.assoc, G.comp_target, Category.assoc])
  e := inverseImageOverHom ι J S G.B G.U G.R G.U_hom G.R_hom G.e (by
    rw [← G.s_over, ← Category.assoc, G.identity_source, Category.id_comp])
  i := inverseImageOverHom ι J S G.B G.R G.R G.R_hom G.R_hom G.i (by
    simpa only [Category.assoc, G.s_over, G.t_over] using
      congrArg (fun k ↦ k ≫ G.U_hom) G.inverse_source)
  comp_source := sorry
  comp_target := sorry
  identity_source := sorry
  identity_target := sorry
  inverse_source := sorry
  inverse_target := sorry
  associativity := sorry
  right_identity := sorry
  left_identity := sorry
  inverse_comp := sorry
  comp_inverse := sorry

/-- The object space of the inverse-image groupoid is `ofInverseImage` of the small object
space. -/
theorem inverseImage_U (G : GroupoidOnSlice ι J S) :
    (G.inverseImage).U.left = G.U.toAlgebraicSpace := rfl

/-- The arrow space of the inverse-image groupoid is `ofInverseImage` of the small arrow
space. -/
theorem inverseImage_R (G : GroupoidOnSlice ι J S) :
    (G.inverseImage).R.left = G.R.toAlgebraicSpace := rfl

/-- Inverse image preserves the source map of a groupoid in algebraic spaces. -/
theorem inverseImage_s (G : GroupoidOnSlice ι J S) :
    (G.inverseImage).s.left = inverseImageHom ι J S G.s := rfl

/-- Inverse image preserves the target map of a groupoid in algebraic spaces. -/
theorem inverseImage_t (G : GroupoidOnSlice ι J S) :
    (G.inverseImage).t.left = inverseImageHom ι J S G.t := rfl

/-- Inverse image of composition, as a sheaf morphism, is the original composition transported
along the preserved fibre product. -/
theorem inverseImage_c (G : GroupoidOnSlice ι J S) :
    inverseImageCompHom ι J S (U := G.U) (R := G.R) G.c =
      (inverseImage_pullbackIso ι J S (U := G.U) (R := G.R) G.s G.t).inv ≫
        (ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map G.c := rfl

end AlgebraicGeometry.GroupoidAlgebraicSpace

open Functor.IsFibered.InGroupoids.Stackification
open Pseudofunctor.CoGrothendieck

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The prestack `[U/_p R]` associated to a groupoid in algebraic spaces, as the co-Grothendieck
projection of the groupoid-valued functor of points. -/
def prestack {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    FiberedCategoryOver.Groupoids (Over S) :=
  FiberedCategoryOver.Groupoids.ofFunctor (groupoidPresheafProjection G.points)

/-- The projection of `prestack G` is the co-Grothendieck projection of `G.points`. -/
theorem prestack_p {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    (prestack G).p = groupoidPresheafProjection G.points := rfl



/-- The selected comparison from `[U/_p R]` to `[U/R]` is a stackification. -/
theorem fppfQuotientStack_isStackification {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor.IsStackification (Scheme.fppfTopology.over S)
      (fppfQuotientStackPresentation G).comparison :=
  (fppfQuotientStackPresentation G).isStackification

variable {C : Type uC} [Category.{u} C] (ι : C ⥤ Scheme.{u})
variable (J : GrothendieckTopology C) (S : C)
variable [ι.Full] [ι.Faithful] [J.Subcanonical]
variable [PreservesLimitsOfShape WalkingCospan ι]
variable [(slicePost ι S).IsContinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [HasWeakSheafify (Scheme.fppfTopology.over (ι.obj S)) (Type u)]
variable [∀ P : (Over S)ᵒᵖ ⥤ Type u, (slicePost ι S).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost ι S).sheafPullback (Type u) (J.over S)
    (Scheme.fppfTopology.over (ι.obj S)))]
variable [HasPullbacks (Sheaf (J.over S) (Type u))]

variable {ι J S}

/-- The canonical internal-sheaf arrow between two sections. -/
abbrev SlicePointHom (G : GroupoidOnSlice ι J S) {T : Over S}
    (x y : G.U.sheaf.obj.obj (op T)) := SheafGroupoid.PointHom G.toSheafGroupoid x y

/-- Composition of sheaf-valued arrows is the internal-sheaf composition. -/
abbrev sliceCompArrow (G : GroupoidOnSlice ι J S) {T : Over S}
    {x y z : G.U.sheaf.obj.obj (op T)} (f : SlicePointHom G x y) (g : SlicePointHom G y z) :=
  SheafGroupoid.PointHom.compArrow f g

/-- Section groupoids are supplied by the canonical internal-sheaf owner. -/
@[reducible]
def slicePointGroupoid (G : GroupoidOnSlice ι J S) (T : Over S) :
    CategoryTheory.Groupoid.{u, u} (G.U.sheaf.obj.obj (op T)) :=
  G.toSheafGroupoid.pointGroupoid T

/-- The bundled groupoid of sections of the original small-site object sheaf. -/
abbrev sliceSpacePoints (G : GroupoidOnSlice ι J S) (T : Over S) :=
  G.toSheafGroupoid.spacePoints T

variable (ι) (J) (S)

/-- The section presheaf of the specified internal sheaf groupoid. -/
abbrev slicePoints (G : GroupoidOnSlice ι J S) := G.toSheafGroupoid.points

/-- The prestack `[U/_p R]` of a contained-site groupoid, as the co-Grothendieck projection of
its sheaf-valued points. -/
def slicePrestack (G : GroupoidOnSlice ι J S) :
    FiberedCategoryOver.Groupoids (Over S) :=
  FiberedCategoryOver.Groupoids.ofFunctor (groupoidPresheafProjection (slicePoints ι J S G))

/-- The projection of the contained-site prestack is the co-Grothendieck projection of the
sheaf-valued points functor. -/
theorem slicePrestack_p (G : GroupoidOnSlice ι J S) :
    (slicePrestack ι J S G).p = groupoidPresheafProjection (slicePoints ι J S G) := rfl

/-- The selected stackification presentation of `[U/_p R]` on the contained slice. -/
def sliceQuotientStackPresentation (G : GroupoidOnSlice ι J S) :
    Presentation (J.over S) (groupoidPresheafProjection (slicePoints ι J S G)) :=
  presentation (J.over S) (groupoidPresheafProjection (slicePoints ι J S G))

/-- The quotient stack `[U/R]` of a contained-site groupoid, as the selected stackification of
`[U/_p R]` on `J.over S`. -/
def sliceQuotientStack (G : GroupoidOnSlice ι J S) :
    StackOver.Groupoids (J.over S) :=
  (sliceQuotientStackPresentation ι J S G).target

/-- The selected comparison from the contained-site prestack to `[U/R]` is a stackification. -/
theorem sliceQuotientStack_isStackification (G : GroupoidOnSlice ι J S) :
    CartesianBasedFunctor.IsStackification (J.over S)
      (sliceQuotientStackPresentation ι J S G).comparison :=
  (sliceQuotientStackPresentation ι J S G).isStackification

variable [HasPullbacks (Over S)] [HasEqualizers (Over S)]
variable [PreservesLimitsOfShape WalkingCospan (slicePost ι S)]
variable [PreservesLimitsOfShape WalkingParallelPair (slicePost ι S)]

/-- The canonical groupoid-fibred pushforward choice for the contained-site prestack along
`slicePost ι S`. -/
theorem slicePrestackPushforwardChoice (G : GroupoidOnSlice ι J S) :
    FiberedCategoryOver.Groupoids.Pushforward.ProjectionChoice
      (slicePost ι S) (slicePrestack ι J S G) :=
  FiberedCategoryOver.Groupoids.Pushforward.ProjectionChoice.canonical
    (slicePost ι S) (slicePrestack ι J S G)

/-- The large-site prestack `u_p[U/_p R]`, as the pushforward of the contained-site prestack
along `slicePost ι S`. This is an intermediate in the change-of-site comparison; its
stackification is `f⁻¹[U/R]` by Lemma 8.12.11, whereas `[f⁻¹U/_p f⁻¹R]` is `prestack` of
the inverse-image groupoid. -/
def sliceInverseImagePrestack (G : GroupoidOnSlice ι J S) :
    FiberedCategoryOver.Groupoids (Over (ι.obj S)) :=
  FiberedCategoryOver.Groupoids.pushforward (slicePost ι S) (slicePrestack ι J S G)
    (slicePrestackPushforwardChoice ι J S G)

end AlgebraicGeometry.GroupoidAlgebraicSpace


namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {C : Type uC} [Category.{u} C] (ι : C ⥤ Scheme.{u})
variable (J : GrothendieckTopology C) (S : C)
variable [ι.Full] [ι.Faithful] [J.Subcanonical]
variable [PreservesLimitsOfShape WalkingCospan ι]
variable [(slicePost ι S).IsContinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [(slicePost ι S).IsCocontinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [HasWeakSheafify (Scheme.fppfTopology.over (ι.obj S)) (Type u)]
variable [∀ P : (Over S)ᵒᵖ ⥤ Type u, (slicePost ι S).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost ι S).sheafPullback (Type u) (J.over S)
    (Scheme.fppfTopology.over (ι.obj S)))]
variable [HasPullbacks (Sheaf (J.over S) (Type u))]
variable [HasPullbacks (Over S)] [HasEqualizers (Over S)]
variable [PreservesLimitsOfShape WalkingCospan (slicePost ι S)]
variable [PreservesLimitsOfShape WalkingParallelPair (slicePost ι S)]
variable [Small.{w} (Over (ι.obj S))]

/-- The canonical inverse-image stack of the small-site quotient `[U/R]`. -/
def smallQuotientInverseImage (G : GroupoidOnSlice ι J S) :
    StackOver.InverseImage (Scheme.fppfTopology.over (ι.obj S)) (slicePost ι S)
      (sliceQuotientStack ι J S G).toStackOver :=
  StackOver.InverseImage.canonical (slicePost ι S)

/-- The small-site stackification comparison, as a cartesian based functor. -/
def sliceQuotientStackComparison (G : GroupoidOnSlice ι J S) :
    CartesianBasedFunctor (slicePrestack ι J S G).p (sliceQuotientStack ι J S G).p :=
  (sliceQuotientStackPresentation ι J S G).comparison

/-- The small-site stackification comparison inverts pushforward fractions along
`slicePost ι S`. -/
theorem sliceQuotientStackComparison_inverts (G : GroupoidOnSlice ι J S) :
    Functor.Pushforward.sourceMap.inverts (slicePost ι S)
      (sliceQuotientStackComparison ι J S G) :=
  Functor.Pushforward.sourceMap.inverts.spec (slicePost ι S)
    (sliceQuotientStackComparison ι J S G)

/-- The raw pushforward projection choice for the contained-site prestack. -/
theorem slicePrestackRawPushforwardChoice (G : GroupoidOnSlice ι J S) :
    Functor.Pushforward.ProjectionChoice (slicePost ι S) (slicePrestack ι J S G).p :=
  Functor.Pushforward.ProjectionChoice.canonical (slicePost ι S) (slicePrestack ι J S G).p

/-- The heterogeneous 04WR comparison from `u_p[U/_p R]` to `f⁻¹[U/R]`. -/
def inverseImagePushforwardComparison (G : GroupoidOnSlice ι J S) :
    CartesianBasedFunctor (sliceInverseImagePrestack ι J S G).p
      (smallQuotientInverseImage ι J S G).target.p :=
  StackOver.InverseImage.Cartesian.pushforwardComparison
    (smallQuotientInverseImage ι J S G)
    (slicePrestackRawPushforwardChoice ι J S G)
    (sliceQuotientStackComparison ι J S G)
    (sliceQuotientStackComparison_inverts ι J S G)

/-- The 04WR comparison is a stackification of `u_p[U/_p R]`. -/
theorem inverseImagePushforwardComparison_isStackification (G : GroupoidOnSlice ι J S) :
    CartesianBasedFunctor.IsStackification (Scheme.fppfTopology.over (ι.obj S))
      (inverseImagePushforwardComparison ι J S G) :=
  StackOver.InverseImage.Cartesian.pushforwardComparison.isStackification
    (smallQuotientInverseImage ι J S G)
    (sliceQuotientStack_isStackification ι J S G)
    (slicePrestackRawPushforwardChoice ι J S G)
    (sliceQuotientStackComparison_inverts ι J S G)

/-- An object `(T', φ, x)` of `u_pp[U/_p R]`, sent to the point `x ∘ φ` of the inverse-image
prestack `[f⁻¹U/_p f⁻¹R]`. -/
def pushforwardSourceToInverseImageObj (G : GroupoidOnSlice ι J S)
    (Y : Functor.pushforwardSource (slicePost ι S) (slicePrestack ι J S G).p) :
    ∫ᶜ ((G.inverseImage.points ⋙ Grpd.forgetToCat).toPseudofunctor') where
  base := Y.fst.left
  fiber :=
    ofOverMap (Y.fst.hom : Y.fst.left ⟶ (slicePost ι S).obj Y.fst.right) ≫
      OnSlice.sectionPoint ι J S G.U Y.fst.right
        (G.U.sheaf.obj.map Y.iso.hom.op Y.snd.fiber)

/-- A morphism `(a, a', α)` of `u_pp[U/_p R]`, sent to the inverse-image arrow `α ∘ φ₁`. -/
def pushforwardSourceToInverseImageMap (G : GroupoidOnSlice ι J S)
    {Y Z : Functor.pushforwardSource (slicePost ι S) (slicePrestack ι J S G).p}
    (f : Y ⟶ Z) :
    pushforwardSourceToInverseImageObj ι J S G Y ⟶
      pushforwardSourceToInverseImageObj ι J S G Z where
  base := f.fst.left
  fiber :=
    { arrow :=
        ofOverMap (Y.fst.hom : Y.fst.left ⟶ (slicePost ι S).obj Y.fst.right) ≫
          OnSlice.sectionPoint ι J S G.R Y.fst.right
            (G.R.sheaf.obj.map Y.iso.hom.op f.snd.fiber.arrow)
      source := sorry
      target := sorry }

/-- The explicit prelocalized functor `u_pp[U/_p R] ⟶ [f⁻¹U/_p f⁻¹R]` of the proof of
Lemma 78.28.1. -/
def pushforwardSourceToInverseImageFunctor (G : GroupoidOnSlice ι J S) :
    Functor.pushforwardSource (slicePost ι S) (slicePrestack ι J S G).p ⥤
      ∫ᶜ ((G.inverseImage.points ⋙ Grpd.forgetToCat).toPseudofunctor') where
  obj := pushforwardSourceToInverseImageObj ι J S G
  map := pushforwardSourceToInverseImageMap ι J S G
  map_id := sorry
  map_comp := sorry

/-- The explicit prelocalized functor inverts the pushforward fractions, so it descends to
`u_p[U/_p R]`. -/
theorem pushforwardSourceToInverseImageFunctor_inverts (G : GroupoidOnSlice ι J S) :
    ((slicePost ι S).pushforwardFractions (slicePrestack ι J S G).p).IsInvertedBy
      (pushforwardSourceToInverseImageFunctor ι J S G) := sorry

/-- The explicit cartesian functor `u_p[U/_p R] ⟶ [f⁻¹U/_p f⁻¹R]` obtained by descending
`(T', φ, x) ↦ x ∘ φ` through the localization at pushforward fractions. -/
def pushforwardToInverseImagePrestack (G : GroupoidOnSlice ι J S) :
    CartesianBasedFunctor (sliceInverseImagePrestack ι J S G).p (prestack G.inverseImage).p :=
  CartesianBasedFunctor.ofBasedFunctor
    (BasedFunctor.ofFunctor
      (Localization.Construction.lift
        (pushforwardSourceToInverseImageFunctor ι J S G)
        (pushforwardSourceToInverseImageFunctor_inverts ι J S G))
      sorry)
    sorry

/-- The source-level comparison of Lemma 78.28.1, after stackifying the inverse-image
prestack: `u_p[U/_p R] ⟶ [f⁻¹U/f⁻¹R]`. -/
def pushforwardToInverseImageQuotient (G : GroupoidOnSlice ι J S) :
    CartesianBasedFunctor (sliceInverseImagePrestack ι J S G).p
      (fppfQuotientStack G.inverseImage).p :=
  (pushforwardToInverseImagePrestack ι J S G).comp
    (fppfQuotientStackPresentation G.inverseImage).comparison

/-- The stackification lift of `pushforwardToInverseImageQuotient` through the 04WR
comparison `u_p[U/_p R] ⟶ f⁻¹[U/R]`. -/
def quotientStackInverseImageLift (G : GroupoidOnSlice ι J S) :
    CartesianBasedFunctor.IsStackification.LiftChoice
      (i := inverseImagePushforwardComparison ι J S G)
      (pushforwardToInverseImageQuotient ι J S G) :=
  CartesianBasedFunctor.IsStackification.liftChoice
    (inverseImagePushforwardComparison_isStackification ι J S G)
    (pushforwardToInverseImageQuotient ι J S G)

/-- The displayed morphism `f⁻¹[U/R] ⟶ [f⁻¹U/f⁻¹R]` of stacks in groupoids over
`(Sch'/S)_fppf`, obtained by stackifying the explicit functor `(T', φ, x) ↦ x ∘ φ`.
The book arrow `[f⁻¹U/f⁻¹R] ⟶ f⁻¹[U/R]` is its quasi-inverse. -/
def quotientStackInverseImageHom (G : GroupoidOnSlice ι J S) :
    CartesianBasedFunctor (smallQuotientInverseImage ι J S G).target.p
      (fppfQuotientStack G.inverseImage).p :=
  (quotientStackInverseImageLift ι J S G).lift

/-- The source of the displayed comparison is the inverse-image stack `f⁻¹[U/R]`. -/
theorem quotientStackInverseImageHom_source (G : GroupoidOnSlice ι J S) :
    smallQuotientInverseImage ι J S G =
      StackOver.InverseImage.canonical (slicePost ι S) := rfl

/-- The target of the displayed comparison is the quotient stack `[f⁻¹U/f⁻¹R]` of the
inverse-image groupoid. -/
theorem quotientStackInverseImageHom_target (G : GroupoidOnSlice ι J S) :
    fppfQuotientStack G.inverseImage = (fppfQuotientStackPresentation G.inverseImage).target := rfl

/-- The canonical inverse-image stack of `[U/R]` is a stackification of `u_p[U/_p R]`. -/
theorem smallQuotientInverseImage_spec (G : GroupoidOnSlice ι J S) :
    CartesianBasedFunctor.IsStackification (Scheme.fppfTopology.over (ι.obj S))
      (smallQuotientInverseImage ι J S G).comparison :=
  StackOver.InverseImage.canonical_spec (slicePost ι S)

/-- The displayed comparison is the stackification lift of the explicit proof functor through
the 04WR comparison. -/
def quotientStackInverseImageHom_comp (G : GroupoidOnSlice ι J S) :
    (CartesianBasedFunctor.precomp (fppfQuotientStack G.inverseImage).p
          (inverseImagePushforwardComparison ι J S G)).obj
        (quotientStackInverseImageHom ι J S G) ≅
      pushforwardToInverseImageQuotient ι J S G :=
  (quotientStackInverseImageLift ι J S G).comparison

end AlgebraicGeometry.GroupoidAlgebraicSpace


set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

/-- An equalizing map descends by the actual quotient of scheme-valued
points. This construction uses neither sheaf comparison inverses nor
representability witnesses. -/
def quotientDesc {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {F : (Over S)ᵒᵖ ⥤ Type u}
    (p : U.left.functorOfPoints ⟶ F)
    (hp : NatTrans.vcomp P.t.left p = NatTrans.vcomp P.s.left p) : P.quotientPresheaf ⟶ F where
  app T := TypeCat.ofHom <| Quot.lift (fun x ↦ p.app T x) (by
    rintro x y ⟨r, hx, hy⟩
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app hp T) r
    exact (congrArg (p.app T) hx).symm.trans (he.trans (congrArg (p.app T) hy)))
  naturality {T T'} f := by
    ext q
    refine Quot.induction_on q ?_
    intro x
    exact NatTrans.naturality_apply p f x

@[simp]
theorem quotientMk_quotientDesc {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) {F : (Over S)ᵒᵖ ⥤ Type u}
    (p : U.left.functorOfPoints ⟶ F) (hp : NatTrans.vcomp P.t.left p = NatTrans.vcomp P.s.left p) :
    P.quotientMk ≫ P.quotientDesc p hp = p := rfl

end AlgebraicGeometry.AlgebraicSpace.PreRelation

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {C : Type uC} [Category.{u} C] {ι : C ⥤ Scheme.{u}}
variable {J : GrothendieckTopology C} {S : C}
variable [HasPullbacks (Sheaf (J.over S) (Type u))]

/-- The quotient presheaf on the original site, as the coequalizer of the
actual endpoint maps of the specified internal groupoid. In types this is
the quotient by the equivalence relation generated by their pairs. -/
abbrev GroupoidOnSlice.quotientPresheaf (G : GroupoidOnSlice ι J S) :
    (Over S)ᵒᵖ ⥤ Type u := coequalizer G.t.hom G.s.hom

/-- The quotient projection on the original site. -/
abbrev GroupoidOnSlice.quotientMk (G : GroupoidOnSlice ι J S) :
    G.U.sheaf.obj ⟶ G.quotientPresheaf := coequalizer.π G.t.hom G.s.hom

/-- The chosen quotient projection equalizes the original relation. -/
theorem GroupoidOnSlice.quotientMk_equalizes (G : GroupoidOnSlice ι J S) :
    G.t.hom ≫ G.quotientMk = G.s.hom ≫ G.quotientMk := coequalizer.condition _ _

/-- The chosen quotient map to a sheaf, without changing its underlying
presheaf or selecting an algebraic-space atlas. -/
def GroupoidOnSlice.quotientToSheaf (G : GroupoidOnSlice ι J S)
    {F : Sheaf (J.over S) (Type u)} (η : G.quotientPresheaf ⟶ F.obj) :
    G.U.sheaf ⟶ F := Sheaf.homEquiv.symm (G.quotientMk ≫ η)

variable [ι.Full] [ι.Faithful] [J.Subcanonical]
variable [PreservesLimitsOfShape WalkingCospan ι]
variable [(slicePost ι S).IsContinuous (J.over S) (Scheme.fppfTopology.over (ι.obj S))]
variable [HasWeakSheafify (Scheme.fppfTopology.over (ι.obj S)) (Type u)]
variable [∀ P : (Over S)ᵒᵖ ⥤ Type u, (slicePost ι S).op.HasLeftKanExtension P]
variable [PreservesFiniteLimits
  ((slicePost ι S).sheafPullback (Type u) (J.over S)
    (Scheme.fppfTopology.over (ι.obj S)))]

/-- The object-space quotient map transported by the existing inverse-image
functor. Its source is exactly the object of `G.inverseImage`. -/
def GroupoidOnSlice.inverseImageQuotientAtlasHom (G : GroupoidOnSlice ι J S)
    {F : Sheaf (J.over S) (Type u)} (η : G.quotientPresheaf ⟶ F.obj) :
    G.inverseImage.U.left.functorOfPoints ⟶
      ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).obj F).obj :=
  ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map
    (G.quotientToSheaf η)).hom

/-- The transported object-space map equalizes the transported relation. -/
theorem GroupoidOnSlice.inverseImageQuotientAtlasHom_equalizes
    (G : GroupoidOnSlice ι J S) {F : Sheaf (J.over S) (Type u)}
    (η : G.quotientPresheaf ⟶ F.obj) :
    NatTrans.vcomp G.inverseImage.toPreRelation.t.left
        (G.inverseImageQuotientAtlasHom η) =
      NatTrans.vcomp G.inverseImage.toPreRelation.s.left
        (G.inverseImageQuotientAtlasHom η) := by
  rw [toPreRelation_t, toPreRelation_s]
  have h : G.t ≫ G.quotientToSheaf η = G.s ≫ G.quotientToSheaf η := by
    apply Sheaf.homEquiv.injective
    change G.t.hom ≫ (G.quotientMk ≫ η) = G.s.hom ≫ (G.quotientMk ≫ η)
    rw [← Category.assoc, ← Category.assoc, G.quotientMk_equalizes]
  exact congrArg (fun f ↦ f.hom)
    (((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map_comp
      G.t (G.quotientToSheaf η)).symm.trans
      ((congrArg (ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map h).trans
        ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).map_comp
          G.s (G.quotientToSheaf η))))

/-- The full quotient comparison, explicitly descending the transported
object-space map. Only source-site quotient data are supplied. -/
def GroupoidOnSlice.inverseImageQuotientHom (G : GroupoidOnSlice ι J S)
    {F : Sheaf (J.over S) (Type u)} (η : G.quotientPresheaf ⟶ F.obj) :
    G.inverseImage.toPreRelation.quotientPresheaf ⟶
      ((ChangeOfSite.inverseImage ι S J Scheme.fppfTopology).obj F).obj :=
  G.inverseImage.toPreRelation.quotientDesc (G.inverseImageQuotientAtlasHom η)
    (G.inverseImageQuotientAtlasHom_equalizes η)

/-- Compatibility of the quotient comparison with its object-space map. -/
@[simp]
theorem GroupoidOnSlice.quotientMk_inverseImageQuotientHom
    (G : GroupoidOnSlice ι J S) {F : Sheaf (J.over S) (Type u)}
    (η : G.quotientPresheaf ⟶ F.obj) :
    G.inverseImage.toPreRelation.quotientMk ≫ G.inverseImageQuotientHom η =
      G.inverseImageQuotientAtlasHom η := rfl

/-- A specified source-site atlas commutes with the quotient transport. -/
theorem GroupoidOnSlice.atlas_inverseImageQuotientHom
    (G : GroupoidOnSlice ι J S) {F : Sheaf (J.over S) (Type u)}
    (η : G.quotientPresheaf ⟶ F.obj) :
    inverseImageAtlasHom ι S J Scheme.fppfTopology G.U.atlas ≫
        G.inverseImage.toPreRelation.quotientMk ≫ G.inverseImageQuotientHom η =
      inverseImageAtlasHom ι S J Scheme.fppfTopology
        (G.U.atlas ≫ G.quotientMk ≫ η) := by
  rw [G.quotientMk_inverseImageQuotientHom]
  let E := ChangeOfSite.inverseImage ι S J Scheme.fppfTopology
  let a : (J.over S).yoneda.obj G.U.atlasScheme ⟶ G.U.sheaf :=
    Sheaf.homEquiv.symm G.U.atlas
  change ((inverseImageYonedaIso ι S J Scheme.fppfTopology G.U.atlasScheme).inv ≫
      E.map a).hom ≫ (E.map (G.quotientToSheaf η)).hom =
    ((inverseImageYonedaIso ι S J Scheme.fppfTopology G.U.atlasScheme).inv ≫
      E.map (a ≫ G.quotientToSheaf η)).hom
  rw [E.map_comp]
  rfl

end AlgebraicGeometry.GroupoidAlgebraicSpace
