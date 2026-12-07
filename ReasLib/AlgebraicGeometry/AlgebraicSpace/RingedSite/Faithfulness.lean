module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.RelocalizationParameter
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.HomSmall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Functoriality
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Faithfulness of small étale ringed topoi of algebraic spaces

Two morphisms of algebraic spaces over a scheme that induce `2`-isomorphic morphisms of
small étale ringed topoi are equal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace EtaleReconstruction

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Pull back a regular function on `V` along a section of the inverse image of `h_V`
over `U`. The two uses of Yoneda turn regular functions into maps of sheaves and
then evaluate the pulled-back map on the identity of `U`. -/
def chartValue (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (r : Γ(V.left.left, ⊤)) : Γ(U.left.left, ⊤) :=
  (smallEtaleTopology X).yonedaEquiv
    (s ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yonedaEquiv.symm r) ≫
      g.underlyingMap)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a parameter on the source chart and pulling back a function commute. -/
theorem chartValue_source
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U U' : smallEtaleSite X} {V : smallEtaleSite Y} (a : U' ⟶ U)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V))
    (r : Γ(V.left.left, ⊤)) :
    chartValue g ((smallEtaleTopology X).yoneda.map a ≫ s) r =
      a.left.left.appTop (chartValue g s r) := by
  unfold chartValue
  simp only [Category.assoc, ← GrothendieckTopology.yonedaEquiv_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a section along a map of target charts before evaluation gives
the same function as changing the target of the parameter. -/
theorem chartValue_target
    (g : RingedSite.ToposHom (ringedSite X) (ringedSite Y))
    {U : smallEtaleSite X} {V V' : smallEtaleSite Y} (b : V' ⟶ V)
    (s : etaleRepresentable U ⟶ g.toTopos.inverseImage.obj (etaleRepresentable V'))
    (r : Γ(V.left.left, ⊤)) :
    chartValue g (s ≫ g.toTopos.inverseImage.map ((smallEtaleTopology Y).yoneda.map b)) r =
      chartValue g s (b.left.left.appTop r) := by
  unfold chartValue
  simp only [Category.assoc, ← Functor.map_comp_assoc,
    GrothendieckTopology.yonedaEquiv_symm_naturality_left]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transporting the chart parameter by the inverse-image mate preserves pullback of
regular functions. -/
theorem chartValue_of_twoIso
    {g h : RingedSite.ToposHom (ringedSite X) (ringedSite Y)} (e : g.TwoIso h)
    {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶ h.toTopos.inverseImage.obj (etaleRepresentable V))
    (r : Γ(V.left.left, ⊤)) :
    chartValue g (s ≫ e.inverseImageIso.hom.app (etaleRepresentable V)) r =
      chartValue h s r := by
  unfold chartValue
  congr 1
  let k : etaleRepresentable V ⟶ RingedSite.Hom.underlyingStructureSheaf (ringedSite Y) :=
    (smallEtaleTopology Y).yonedaEquiv.symm r
  change (s ≫ e.inverseImageIso.hom.app _) ≫ g.toTopos.inverseImage.map k ≫
    g.underlyingMap = s ≫ h.toTopos.inverseImage.map k ≫ h.underlyingMap
  simp only [Category.assoc, ← e.inverseImageIso.hom.naturality_assoc k,
    e.inverseImageIso_comm]

/-- Decode the parameter of a geometric inverse image as an arrow into the
actual fibre product in the spaces étale site. -/
def parameterArrowEquiv (a : X ⟶ Y) (U : smallEtaleSite X) (V : smallEtaleSite Y) :
    (etaleRepresentable U ⟶
      (ringedToposHom a).toTopos.inverseImage.obj (etaleRepresentable V)) ≃
      ((smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange a).obj V) :=
  ((smallEtaleTopology X).yonedaEquiv.trans
    (((sheafToPresheaf (smallEtaleTopology X) (Type u)) ⋙
      (evaluation _ _).obj (op U)).mapIso (etaleRepresentablePullbackIso a V)).toEquiv).trans
        shrinkYonedaObjObjEquiv

set_option backward.isDefEq.respectTransparency false in
/-- The representable comparison intertwines the two adjunction evaluations. -/
private theorem parameterPullbackIso_inv_comp (a : X ⟶ Y) (V : smallEtaleSite Y)
    (N : Sheaf (smallEtaleTopology X) (Type u))
    (h : (EtaleTopos.inverseImage a).obj (etaleRepresentable V) ⟶ N) :
    (etaleRepresentablePullbackIso a V).inv ≫ h =
      (etaleRepresentablePullbackHomEquiv a V N).symm
        (etaleInverseRepresentableHomEquiv a V N h) := by
  let T := etaleRepresentablePullback a V
  let E := (EtaleTopos.inverseImage a).obj (etaleRepresentable V)
  let d := (etaleRepresentablePullbackHomEquiv a V E).symm
    (etaleInverseRepresentableHomEquiv a V E (𝟙 E))
  have evalNaturality {A B : Sheaf (smallEtaleTopology X) (Type u)}
      (k : T ⟶ A) (l : A ⟶ B) :
      etaleRepresentablePullbackHomEquiv a V B (k ≫ l) =
        ((typePushforward a).map l).hom.app (op V)
          (etaleRepresentablePullbackHomEquiv a V A k) := by
    let adj := (EtaleTopos.siteEquivalence X).toAdjunction
    let z := adj.homEquiv (spacesEtaleRepresentable ((etaleBaseChange a).obj V)) A k
    change shrinkYonedaEquiv (adj.homEquiv _ B (k ≫ l)).hom =
      ((EtaleTopos.extension X).map l).hom.app (op ((etaleBaseChange a).obj V))
        (shrinkYonedaEquiv z.hom)
    erw [Adjunction.homEquiv_naturality_right adj k l]
    exact shrinkYonedaEquiv_comp z.hom ((EtaleTopos.extension X).map l).hom
  change d ≫ h = _
  apply (etaleRepresentablePullbackHomEquiv a V N).injective
  rw [Equiv.apply_symm_apply, evalNaturality]
  dsimp only [d]
  rw [Equiv.apply_symm_apply]
  let adj := EtaleTopos.adjunction a
  let J := smallEtaleTopology Y
  change ((EtaleTopos.directImage a).map h).hom.app (op V)
      (J.yonedaEquiv (adj.homEquiv _ E (𝟙 E))) =
    J.yonedaEquiv (adj.homEquiv _ N h)
  erw [← GrothendieckTopology.yonedaEquiv_comp, ← Adjunction.homEquiv_naturality_right adj,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- In the geometric case, the section formula is pullback along the second
projection of the fibre product composed with the arrow encoded by the parameter. -/
theorem chartValue_ringedToposHom (a : X ⟶ Y) {U : smallEtaleSite X} {V : smallEtaleSite Y}
    (s : etaleRepresentable U ⟶
      (ringedToposHom a).toTopos.inverseImage.obj (etaleRepresentable V))
    (r : Γ(V.left.left, ⊤)) :
    chartValue (ringedToposHom a) s r =
      (ofOverPreimage ((parameterArrowEquiv a U V s).left ≫ etaleBaseChangeSnd a V)).left.appTop r :=
  let W := (etaleBaseChange a).obj V
  let Q := EtaleRingedTopos.structureTypes X
  let e := etaleRepresentablePullbackIso a V
  let c := parameterArrowEquiv a U V s
  let k : etaleRepresentable V ⟶ EtaleRingedTopos.structureTypes Y :=
    (smallEtaleTopology Y).yonedaEquiv.symm r
  let h : (EtaleTopos.inverseImage a).obj (etaleRepresentable V) ⟶ Q :=
    (EtaleTopos.inverseImage a).map k ≫ (ringedToposHom a).underlyingMap
  let r' := (EtaleRingedTopos.structureUnderlying a).hom.app (op V) r
  have h' : etaleInverseRepresentableHomEquiv a V Q h = r' := by
    unfold etaleInverseRepresentableHomEquiv
    change (smallEtaleTopology Y).yonedaEquiv
      ((EtaleRingedTopos.topos a).adjunction.homEquiv _ _ h) = _
    dsimp only [h]
    erw [Adjunction.homEquiv_naturality_left, EtaleRingedTopos.underlyingMap_eq_structureUnderlying_mate,
      Equiv.apply_symm_apply, GrothendieckTopology.yonedaEquiv_comp]
    dsimp only [r', k]
    rw [Equiv.apply_symm_apply]
    rfl
  let l := (spacesEtaleRepresentableHomEquiv W ((EtaleTopos.extension X).obj Q)).symm r'
  have he : e.inv ≫ h = (EtaleTopos.restriction X).map l ≫
      (EtaleTopos.extensionRestrictionIso X).hom.app Q := by
    change e.inv ≫ h = _
    erw [parameterPullbackIso_inv_comp a V Q h, h']
    exact Adjunction.homEquiv_counit (EtaleTopos.siteEquivalence X).toAdjunction _ _ l
  have heval : (smallEtaleTopology X).yonedaEquiv (s ≫ e.hom) =
      shrinkYonedaObjObjEquiv.symm c := by
    dsimp only [c, parameterArrowEquiv, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply, GrothendieckTopology.yonedaEquiv_comp]
    rfl
  have hl : l.hom.app (op ((smallEtaleToSpaces X).obj U))
      (shrinkYonedaObjObjEquiv.symm c) = ((EtaleTopos.extension X).obj Q).obj.map c.op r' := by
    have hval : shrinkYonedaEquiv l.hom = r' :=
      (spacesEtaleRepresentableHomEquiv W ((EtaleTopos.extension X).obj Q)).apply_symm_apply _
    exact (map_shrinkYonedaEquiv l.hom c).symm.trans
      (congrArg (fun v ↦ ((EtaleTopos.extension X).obj Q).obj.map c.op v) hval)
  calc
    chartValue (ringedToposHom a) s r =
        (smallEtaleTopology X).yonedaEquiv ((s ≫ e.hom) ≫ e.inv ≫ h) := by
      rw [← Category.assoc, Category.assoc s, Iso.hom_inv_id, Category.comp_id]
      rfl
    _ = EtaleTopos.extensionEvaluation X Q c r' := by
      rw [he, GrothendieckTopology.yonedaEquiv_comp, heval]
      change ((EtaleTopos.extensionRestrictionIso X).hom.app Q).hom.app (op U)
        (l.hom.app (op ((smallEtaleToSpaces X).obj U)) (shrinkYonedaObjObjEquiv.symm c)) = _
      rw [hl]
      rfl
    _ = _ := by
      have fac : (EtaleRingedTopos.structureUnderlying a).hom.app (op V) ≫
          EtaleTopos.extensionEvaluation X Q c =
        TypeCat.ofHom (structureFMap_app (etaleSquareOfArrow a V
          (StructuredArrow.mk c.op))).hom :=
        (EtaleTopos.allChartIsLimit X Q W).fac
          ((forget RingCat.{u}).mapCone (structureSheafMapCone a V)) (StructuredArrow.mk c.op)
      exact congrArg (fun f ↦ f r) fac

end EtaleReconstruction

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to compare the two composites on étale source charts on which the
first map factors through an affine étale chart of the target. -/
private theorem hom_ext_of_affine_etale_charts {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {a b : X ⟶ Y}
    (h : ∀ (U : smallEtaleSite X) (V : smallEtaleSite Y) [IsAffine V.left.left]
      (_ : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange a).obj V),
      U.hom ≫ a = U.hom ≫ b) :
    a = b := by
  let P := SmallEtale.AtlasCharts.atlasObject X
  let Q := SmallEtale.AtlasCharts.atlasObject Y
  apply Smallness.atlas_cancel X Y
  change P.hom ≫ a = P.hom ≫ b
  let x : Y.functorOfPoints.obj (op P.left) := yonedaEquiv (P.hom ≫ a)
  let y : Y.functorOfPoints.obj (op P.left) := yonedaEquiv (P.hom ≫ b)
  apply yonedaEquiv.injective
  change x = y
  let J := Scheme.etaleTopology.over S
  let F := Y.functorOfPoints
  have hy := (isSheaf_iff_isSheaf_of_type J _).mp (Smallness.etaleSheaf Y)
  have hcover (T : Over S) (C : T.left.Cover (Scheme.precoverage @AlgebraicGeometry.Etale))
      [C.Over S] : Sieve.generate (C.toPresieveOver (S := S)) ∈ J T :=
    (Scheme.mem_overGrothendieckTopology (P := @AlgebraicGeometry.Etale) _ _).mpr
      ⟨C, inferInstance, Sieve.le_generate _⟩
  letI : Presheaf.IsLocallySurjective J (homFunctor Q.hom) :=
    SmallEtale.AtlasCharts.atlasMap_surjective Y
  obtain ⟨C, hC, hC'⟩ :=
    (Scheme.mem_overGrothendieckTopology (P := @AlgebraicGeometry.Etale) P.left _).mp
      (Presheaf.imageSieve_mem J (homFunctor Q.hom) x)
  letI := hC
  apply (hy.isSheafFor _ (hcover P.left C)).isSeparatedFor.ext
  rintro T₁ f₁ ⟨i⟩
  let f := (C.f i).asOver S
  obtain ⟨v, hv⟩ := hC' _ f ⟨i⟩
  let A := Q.left.left.affineCover
  let W (j : A.I₀) : Over S := Over.mk (A.f j ≫ Q.left.hom)
  let q (j : A.I₀) : W j ⟶ Q.left := Over.homMk (A.f j) rfl
  have hA : Sieve.ofArrows W q ∈ J Q.left := by
    change Sieve.ofArrows W q ∈ (Scheme.etaleTopology.over S) Q.left
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact Scheme.zariskiTopology_le_etaleTopology _ A.mem_grothendieckTopology
  obtain ⟨D, hD, hD'⟩ :=
    (Scheme.mem_overGrothendieckTopology (P := @AlgebraicGeometry.Etale) ((C.X i).asOver S) _).mp
      (J.pullback_stable v hA)
  letI := hD
  apply (hy.isSheafFor _ (hcover ((C.X i).asOver S) D)).isSeparatedFor.ext
  rintro T₂ f₂ ⟨j⟩
  let k := (D.f j).asOver S
  obtain ⟨l, w, hw⟩ := (Sieve.mem_ofArrows_iff W q _).mp (hD' _ k ⟨j⟩)
  letI : AlgebraicGeometry.Etale (D.f j) := D.map_prop j
  letI : AlgebraicGeometry.Etale (C.f i) := C.map_prop i
  letI : AlgebraicGeometry.Etale (k ≫ f).left :=
    inferInstanceAs (AlgebraicGeometry.Etale (D.f j ≫ C.f i))
  letI : AlgebraicGeometry.Etale (q l).left := inferInstanceAs (AlgebraicGeometry.Etale (A.f l))
  let U := smallEtaleSite.mk (ofOverMap (k ≫ f) ≫ P.hom)
    (smallEtaleSite.etale_precomp (k ≫ f) P.hom)
  let V := smallEtaleSite.mk (ofOverMap (q l) ≫ Q.hom)
    (smallEtaleSite.etale_precomp (q l) Q.hom)
  letI : IsAffine V.left.left := inferInstanceAs (IsAffine (A.X l))
  have hv' : ofOverMap v ≫ Q.hom = ofOverMap f ≫ P.hom ≫ a := by
    apply yonedaEquiv.injective
    change yonedaEquiv (yoneda.map v ≫ homFunctor Q.hom) =
      yonedaEquiv (yoneda.map f ≫ homFunctor (P.hom ≫ a))
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, ← yonedaEquiv_naturality]
    exact hv
  have hc : U.hom ≫ a = ofOverMap w ≫ V.hom := by
    change (yoneda.map (k ≫ f) ≫ P.hom) ≫ a =
      yoneda.map w ≫ yoneda.map (q l) ≫ Q.hom
    simp only [Functor.map_comp, Category.assoc]
    erw [← hv', ← Category.assoc, ← Functor.map_comp, hw, Functor.map_comp, Category.assoc]
  let c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange a).obj V :=
    MorphismProperty.Over.homMk
      (pullback.lift (homFunctor U.hom) (homFunctor (ofOverMap w)) hc)
      (by
        change pullback.lift (homFunctor U.hom) (homFunctor (ofOverMap w)) hc ≫
          pullback.fst (homFunctor a) (homFunctor V.hom) = homFunctor U.hom
        exact pullback.lift_fst _ _ _)
  have hcomp := congrArg yonedaEquiv (h U V c)
  change F.map k.op (F.map f.op x) = F.map k.op (F.map f.op y)
  erw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp]
  change F.map (k ≫ f).op (yonedaEquiv (P.hom ≫ a)) =
    F.map (k ≫ f).op (yonedaEquiv (P.hom ≫ b))
  erw [yonedaEquiv_naturality (P.hom ≫ a), yonedaEquiv_naturality (P.hom ≫ b)]
  exact hcomp

/-- Two morphisms of algebraic spaces over a scheme are equal if their canonical morphisms
of small étale ringed topoi admit a `2`-isomorphism compatible with the structure-sheaf maps. -/
theorem eq_of_smallEtaleRingedTopos_twoIso {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {a b : X ⟶ Y} (h : Nonempty (RingedSite.ToposHom.TwoIso.{u + 1, u, u + 1, u, u}
      (ringedToposHom a) (ringedToposHom b))) :
    a = b := by
  obtain ⟨e⟩ := h
  apply hom_ext_of_affine_etale_charts
  intro U V _ c
  let s := (EtaleReconstruction.parameterArrowEquiv a U V).symm c
  let t := s ≫ e.symm.inverseImageIso.hom.app (etaleRepresentable V)
  let d := EtaleReconstruction.parameterArrowEquiv b U V t
  let α := ofOverPreimage (c.left ≫ etaleBaseChangeSnd a V)
  let β := ofOverPreimage (d.left ≫ etaleBaseChangeSnd b V)
  have hΓ : α.left.appTop = β.left.appTop := by
    ext r
    have h₁ := EtaleReconstruction.chartValue_ringedToposHom a s r
    rw [Equiv.apply_symm_apply] at h₁
    exact h₁.symm.trans ((EtaleReconstruction.chartValue_of_twoIso e.symm s r).symm.trans
      (EtaleReconstruction.chartValue_ringedToposHom b t r))
  have hαβ : α = β := by
    exact Over.OverMorphism.ext (ext_of_isAffine hΓ)
  have hc : c.left ≫ etaleBaseChangeHom a V = U.hom := c.w
  have hd : d.left ≫ etaleBaseChangeHom b V = U.hom := d.w
  have eqA : U.hom ≫ a = ofOverMap α ≫ V.hom := by
    rw [ofOverMap_preimage, ← hc]
    calc
      (c.left ≫ etaleBaseChangeHom a V) ≫ a = c.left ≫ (etaleBaseChangeHom a V ≫ a) :=
        Category.assoc _ _ _
      _ = c.left ≫ (etaleBaseChangeSnd a V ≫ V.hom) :=
        congrArg (fun k ↦ c.left ≫ k)
          (pullback.condition (f := homFunctor a) (g := homFunctor V.hom))
      _ = (c.left ≫ etaleBaseChangeSnd a V) ≫ V.hom := (Category.assoc _ _ _).symm
  have eqB : U.hom ≫ b = ofOverMap β ≫ V.hom := by
    rw [ofOverMap_preimage, ← hd]
    calc
      (d.left ≫ etaleBaseChangeHom b V) ≫ b = d.left ≫ (etaleBaseChangeHom b V ≫ b) :=
        Category.assoc _ _ _
      _ = d.left ≫ (etaleBaseChangeSnd b V ≫ V.hom) :=
        congrArg (fun k ↦ d.left ≫ k)
          (pullback.condition (f := homFunctor b) (g := homFunctor V.hom))
      _ = (d.left ≫ etaleBaseChangeSnd b V) ≫ V.hom := (Category.assoc _ _ _).symm
  exact eqA.trans (hαβ ▸ eqB.symm)

end AlgebraicGeometry.AlgebraicSpace
