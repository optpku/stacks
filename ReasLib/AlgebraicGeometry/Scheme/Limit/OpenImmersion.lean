module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Limit.FinitePresentation.StageHom
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {D : OrderDual I ⥤ Scheme.{u}} {i0 : I} {X0 Y0 : Scheme.{u}}
variable [CompactSpace (D.obj i0)] [QuasiSeparatedSpace (D.obj i0)]
variable [CompactSpace X0] [QuasiSeparatedSpace X0]
variable [CompactSpace Y0] [QuasiSeparatedSpace Y0]
variable [∀ {i i' : I} (h : i ≤ i'), IsAffineHom (D.map (homOfLE h))]

/-- A property stable under base change persists when a stage is replaced by a later stage.
The comparison on targets is induced by the transition map of the original diagram. -/
theorem stageHom_property_of_le
    (s : QcqsMorphismBaseChange D i0 X0 Y0)
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    {i j : I} (hi : i0 ≤ i) (hij : i ≤ j) (hP : P (s.stageHom i hi)) :
    P (s.stageHom j (hi.trans hij)) := by
  let t : s.stageTarget j (hi.trans hij) ⟶ s.stageTarget i hi :=
    pullback.lift
      (pullback.fst s.targetMap (D.map (homOfLE (hi.trans hij))))
      (pullback.snd s.targetMap (D.map (homOfLE (hi.trans hij))) ≫
        D.map (homOfLE hij)) (by
          rw [Category.assoc, ← D.map_comp]
          exact pullback.condition)
  have ht : t ≫ pullback.fst s.targetMap (D.map (homOfLE hi)) =
      pullback.fst s.targetMap (D.map (homOfLE (hi.trans hij))) := by
    exact pullback.lift_fst _ _ _
  have outer : IsPullback
      (pullback.fst s.hom
        (pullback.fst s.targetMap (D.map (homOfLE (hi.trans hij)))))
      (s.stageHom j (hi.trans hij)) s.hom
      (t ≫ pullback.fst s.targetMap (D.map (homOfLE hi))) := by
    rw [ht]
    exact IsPullback.of_hasPullback _ _
  exact P.of_isPullback
    (outer.of_right' (IsPullback.of_hasPullback s.hom
      (pullback.fst s.targetMap (D.map (homOfLE hi))))) hP

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- If a locally finitely presented morphism becomes an open immersion after base change to the
limit of a directed inverse system, then it becomes an open immersion after base change to some
stage above the distinguished stage. -/
theorem exists_isOpenImmersion_stage_of_limitHom
    (s : QcqsMorphismBaseChange D i0 X0 Y0) (h_limit : IsOpenImmersion s.limitHom)
    (h_finitePresentation : LocallyOfFinitePresentation s.hom) :
    ∃ (i : I) (hi0i : i0 ≤ i), IsOpenImmersion (s.stageHom i hi0i) := by
  letI : LocallyOfFinitePresentation s.hom := h_finitePresentation
  haveI {j k : OrderDual I} (f : j ⟶ k) : IsAffineHom (D.map f) :=
    inferInstanceAs (IsAffineHom (D.map (homOfLE (leOfHom f))))
  let B : Over (D.obj i0) := Over.mk s.targetMap
  let O : Over Y0 := Over.mk s.hom
  let E : Over (OrderDual.toDual i0) ⥤ Over Y0 :=
    FinitePresentation.baseChangeDiagram D i0 B
  let d : Cone (E ⋙ Over.forget Y0) := (Over.forget Y0).mapCone
    (FinitePresentation.baseChangeCone D i0 B s.limitCone.cone)
  have hd : IsLimit d :=
    isLimitOfPreserves (Over.forget Y0)
      (FinitePresentation.baseChangeConeIsLimit D i0 B s.limitCone.cone s.limitCone.isLimit)
  haveI {j k : Over (show OrderDual I from i0)} (f : j ⟶ k) :
      IsAffineHom ((E ⋙ Over.forget Y0).map f) :=
    FinitePresentation.baseChangeDiagram_isAffineHom D i0 B f
  haveI (j : Over (OrderDual.toDual i0)) :
      CompactSpace ((E ⋙ Over.forget Y0).obj j) := by
    change CompactSpace ↥(pullback (C := Scheme.{u}) (D.map j.hom) s.targetMap)
    haveI : QuasiCompact (pullback.snd (D.map j.hom) s.targetMap) :=
      MorphismProperty.pullback_snd _ _ inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace
      (Y := Y0) (pullback.snd (D.map j.hom) s.targetMap)
  haveI (j : Over (OrderDual.toDual i0)) :
      QuasiSeparatedSpace ((E ⋙ Over.forget Y0).obj j) := by
    exact quasiSeparatedSpace_of_quasiSeparated
      (pullback.snd (D.map j.hom) s.targetMap)
  haveI : Scheme.Hom.FinitePresentation O.hom := by
    change Scheme.Hom.FinitePresentation s.hom
    infer_instance
  let r : Over (show OrderDual I from i0) := Over.mk (𝟙 _)
  let X := (Over.pullback (E.obj r).hom).obj O
  haveI : Scheme.Hom.FinitePresentation X.hom := by
    change Scheme.Hom.FinitePresentation (pullback.snd O.hom (E.obj r).hom)
    infer_instance
  have hopen : IsOpenImmersion
      ((Over.pullback (pullback.snd (s.limitCone.cone.π.app i0) s.targetMap)).obj O).hom := by
    have h := FinitePresentation.isOpenImmersion_pullback_comp
      (pullback.fst s.targetMap (s.limitCone.cone.π.app i0))
      (pullbackSymmetry (s.limitCone.cone.π.app i0) s.targetMap).hom O h_limit
    exact FinitePresentation.isOpenImmersion_hom_of_iso
      (FinitePresentation.pullbackCongrIso _ _
        (pullbackSymmetry_hom_comp_fst (s.limitCone.cone.π.app i0) s.targetMap) O).symm h
  have hec : d.π.app r ≫ (E.obj r).hom =
      pullback.snd (s.limitCone.cone.π.app i0) s.targetMap :=
    Over.w ((FinitePresentation.baseChangeCone D i0 B s.limitCone.cone).π.app r)
  have hlim : IsOpenImmersion ((Over.pullback (d.π.app r)).obj X).hom := by
    apply FinitePresentation.isOpenImmersion_hom_of_iso
      ((Over.pullbackComp (d.π.app r) (E.obj r).hom).symm.app O)
    exact FinitePresentation.isOpenImmersion_hom_of_iso
      (FinitePresentation.pullbackCongrIso _ _ hec O) hopen
  obtain ⟨j, f, hj⟩ := FinitePresentation.exists_isOpenImmersion_stage_of_pullback
    (E ⋙ Over.forget Y0) d hd r X inferInstance hlim
  have hstage : IsOpenImmersion
      ((Over.pullback ((E.obj j).hom)).obj O).hom := by
    have h := FinitePresentation.isOpenImmersion_hom_of_iso
      ((Over.pullbackComp ((E.map f).left) (E.obj r).hom).app O) hj
    exact FinitePresentation.isOpenImmersion_hom_of_iso
      (FinitePresentation.pullbackCongrIso _ _ (Over.w (E.map f)) O).symm h
  refine ⟨OrderDual.ofDual j.left, leOfHom j.hom, ?_⟩
  change IsOpenImmersion
    (pullback.snd s.hom (pullback.fst s.targetMap (D.map j.hom)))
  have h := FinitePresentation.isOpenImmersion_pullback_comp
    (E.obj j).hom (pullbackSymmetry (D.map j.hom) s.targetMap).inv O hstage
  exact FinitePresentation.isOpenImmersion_hom_of_iso
    (FinitePresentation.pullbackCongrIso _ _
      (pullbackSymmetry_inv_comp_snd (D.map j.hom) s.targetMap) O).symm h

end AlgebraicGeometry.Scheme.Limit.QcqsMorphismBaseChange
