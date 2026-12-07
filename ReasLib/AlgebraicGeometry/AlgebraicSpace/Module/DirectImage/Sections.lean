module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.GlobalSections

/-! # Direct images of compatible sections -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TypeCat TopCat AlgebraicGeometry
open TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace

private theorem directImageSectionCone_naturality {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (F : Sheaf (smallEtaleTopology X) (Type u)) (s : F.obj.sections)
    (V : smallEtaleSite Y) :
    ∀ ⦃a b : StructuredArrow (op ((etaleBaseChange f).obj V))
        (SpacesEtale.AtlasCharts.inclusion X).op⦄ (g : a ⟶ b),
      𝟙 (PUnit : Type u) ≫
        TypeCat.ofHom (fun _ : PUnit ↦
          s.1 (op ((SmallEtale.AtlasCharts.inclusion X).obj b.right.unop))) =
      TypeCat.ofHom (fun _ : PUnit ↦
          s.1 (op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop))) ≫
        (StructuredArrow.proj (op ((etaleBaseChange f).obj V))
      (SpacesEtale.AtlasCharts.inclusion X).op ⋙ ((EtaleTopos.smallEquivalence X).functor.obj F).obj).map g :=
  by
    intro a b g
    ext x
    exact (s.2 ((SmallEtale.AtlasCharts.inclusion X).op.map g.right)).symm

/-- A compatible section gives a constant-vertex cone over the right-Kan
diagram used by the explicit direct image on type-valued sheaves. -/
private noncomputable def directImageSectionCone {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (F : Sheaf (smallEtaleTopology X) (Type u)) (s : F.obj.sections)
    (V : smallEtaleSite Y) :
    Cone (StructuredArrow.proj (op ((etaleBaseChange f).obj V))
      (SpacesEtale.AtlasCharts.inclusion X).op ⋙ ((EtaleTopos.smallEquivalence X).functor.obj F).obj) where
  pt := PUnit
  π := { app := fun a ↦ TypeCat.ofHom
           (fun _ ↦ s.1 (op ((SmallEtale.AtlasCharts.inclusion X).obj a.right.unop)))
         naturality := directImageSectionCone_naturality f F s V }

set_option backward.isDefEq.respectTransparency false in
private theorem typeDirectImageSection_compatible {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (F : Sheaf (smallEtaleTopology X) (Type u)) (s : F.obj.sections) :
    (fun (V : (smallEtaleSite Y)ᵒᵖ) ↦
      (((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
        ((EtaleTopos.smallEquivalence X).functor.obj F).obj
      (op ((etaleBaseChange f).obj V.unop))).inv
        ((limit.lift _ (directImageSectionCone f F s V.unop)) PUnit.unit))) ∈ ((typePushforward f).obj F).obj.sections :=
  by
    intro U V g
    let L := (SpacesEtale.AtlasCharts.inclusion X).op
    let P := ((EtaleTopos.smallEquivalence X).functor.obj F).obj
    let R := L.ran.obj P
    let d := (etaleBaseChange f).op.map g
    let iU := L.ranObjObjIsoLimit P (op ((etaleBaseChange f).obj U.unop))
    let iV := L.ranObjObjIsoLimit P (op ((etaleBaseChange f).obj V.unop))
    apply (ConcreteCategory.bijective_of_isIso iV.hom).injective
    apply Types.limit_ext
    intro a
    have hmap : R.map d ≫ iV.hom ≫ limit.π _ a =
        iU.hom ≫ limit.π _ (StructuredArrow.mk (d ≫ a.hom)) := by
      dsimp only [iU, iV, R]
      rw [Functor.ranObjObjIsoLimit_hom_π,
        Functor.ranObjObjIsoLimit_hom_π, ← Functor.map_comp_assoc]
      rfl
    change (iU.inv ≫ R.map d ≫ iV.hom ≫ limit.π _ a)
        ((limit.lift _ (directImageSectionCone f F s U.unop)) PUnit.unit) =
      (iV.inv ≫ iV.hom ≫ limit.π _ a)
        ((limit.lift _ (directImageSectionCone f F s V.unop)) PUnit.unit)
    rw [hmap, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    exact (ConcreteCategory.congr_hom
      (limit.lift_π (directImageSectionCone f F s U.unop)
        (StructuredArrow.mk (d ≫ a.hom))) PUnit.unit).trans
      (ConcreteCategory.congr_hom
        (limit.lift_π (directImageSectionCone f F s V.unop) a) PUnit.unit).symm

/-- Direct image of a compatible section, formed by the explicit limit lift
in each right-Kan fiber, rather than by a chosen inverse-image adjunction. -/
@[no_expose] noncomputable def typeDirectImageSection {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (F : Sheaf (smallEtaleTopology X) (Type u)) (s : F.obj.sections) :
    ((typePushforward f).obj F).obj.sections :=
  ⟨fun V ↦
      (((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
        ((EtaleTopos.smallEquivalence X).functor.obj F).obj
      (op ((etaleBaseChange f).obj V.unop))).inv
        ((limit.lift _ (directImageSectionCone f F s V.unop)) PUnit.unit)), typeDirectImageSection_compatible f F s⟩

set_option backward.isDefEq.respectTransparency false in
/-- The explicit right-Kan lift commutes with morphisms, as checked on every projection. -/
theorem typeDirectImageSection_naturality
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {F G : Sheaf (smallEtaleTopology X) (Type u)} (h : F ⟶ G) (s : F.obj.sections) :
    typeDirectImageSection f G ((Functor.sectionsFunctor _).map h.hom s) =
      (Functor.sectionsFunctor _).map ((typePushforward f).map h).hom
        (typeDirectImageSection f F s) := by
  apply Subtype.ext
  funext V
  let L := (SpacesEtale.AtlasCharts.inclusion X).op
  let P := ((EtaleTopos.smallEquivalence X).functor.obj F).obj
  let Q := ((EtaleTopos.smallEquivalence X).functor.obj G).obj
  let k := ((EtaleTopos.smallEquivalence X).functor.map h).hom
  let W := op ((etaleBaseChange f).obj V.unop)
  let iP := L.ranObjObjIsoLimit P W
  let iQ := L.ranObjObjIsoLimit Q W
  apply (ConcreteCategory.bijective_of_isIso iQ.hom).injective
  apply Types.limit_ext
  intro a
  have hmap : (L.ran.map k).app W ≫ iQ.hom ≫ limit.π _ a =
      iP.hom ≫ limit.π _ a ≫ k.app a.right := by
    dsimp only [iP, iQ]
    rw [Functor.ranObjObjIsoLimit_hom_π, Functor.ranObjObjIsoLimit_hom_π_assoc]
    rw [← NatTrans.naturality_assoc]
    congr 1
    exact NatTrans.congr_app (L.ranCounit.naturality k) a.right
  change (iQ.inv ≫ iQ.hom ≫ limit.π _ a)
      ((limit.lift _ (directImageSectionCone f G ((Functor.sectionsFunctor _).map h.hom s)
        V.unop)) PUnit.unit) =
    (iP.inv ≫ (L.ran.map k).app W ≫ iQ.hom ≫ limit.π _ a)
      ((limit.lift _ (directImageSectionCone f F s V.unop)) PUnit.unit)
  rw [hmap, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  simp only [types_comp_apply]
  exact (ConcreteCategory.congr_hom
    (limit.lift_π (directImageSectionCone f G ((Functor.sectionsFunctor _).map h.hom s)
      V.unop) a) PUnit.unit).trans
    (congrArg (fun x ↦ k.app a.right x) (ConcreteCategory.congr_hom
      (limit.lift_π (directImageSectionCone f F s V.unop) a) PUnit.unit)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The displayed right-Kan section is the canonical adjoint transpose. -/
theorem typeDirectImageSection_eq_pushforwardSectionsEquiv_symm
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (F : Sheaf (smallEtaleTopology X) (Type u)) (s : F.obj.sections) :
    typeDirectImageSection f F s =
      ((morphismOfTopoi f).pushforwardSectionsEquiv F).symm s := by
  let T := Sheaf.terminal (smallEtaleTopology X) Types.isTerminalPUnit
  let t : T.obj.sections := ⟨fun _ ↦ PUnit.unit, fun _ ↦ rfl⟩
  let h : T ⟶ F := Sheaf.sectionsTerminalHomEquiv F s
  have ht : (morphismOfTopoi f).pushforwardSectionsEquiv T
      (typeDirectImageSection f T t) = t := by
    apply Subtype.ext
    funext U
    change (_ : PUnit) = _
    exact Subsingleton.elim _ _
  apply ((morphismOfTopoi f).pushforwardSectionsEquiv F).injective
  rw [Equiv.apply_symm_apply]
  have hn := (morphismOfTopoi f).pushforwardSectionsEquiv_naturality h
    (typeDirectImageSection f T t)
  rw [ht] at hn
  change (morphismOfTopoi f).pushforwardSectionsEquiv F
    ((Functor.sectionsFunctor _).map ((typePushforward f).map h).hom
      (typeDirectImageSection f T t)) = _ at hn
  rw [← typeDirectImageSection_naturality] at hn
  exact hn

private theorem moduleDirectImageSection_compatible
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (F : X.Modules) (s : F.sections) :
    (fun (V : (smallEtaleSite Y)ᵒᵖ) ↦
      (((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).inv.app F).hom.app V)
        ((typeDirectImageSection f
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F) s).1 V)) ∈
      (((Modules.pushforward f).obj F).val.presheaf ⋙ forget _).sections :=
  by
    exact ((Functor.sectionsFunctor _).map
      ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).inv.app F).hom
      (typeDirectImageSection f
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F) s)).property

/-- The direct image of a module section uses the specified type-valued
direct image and the actual forgetful comparison for module direct image. -/
noncomputable def moduleDirectImageSection {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (F : X.Modules) (s : F.sections) :
    ((Modules.pushforward f).obj F).sections :=
  let t := typeDirectImageSection f
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F) s
  ⟨fun V ↦
    (((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).inv.app F).hom.app V)
      (t.1 V), by exact moduleDirectImageSection_compatible f F s⟩

/-- The right-Kan limit lift of a compatible section is its canonical adjoint
transpose. This identifies the displayed construction, rather than choosing a preimage. -/
theorem moduleDirectImageSection_eq_pushforwardSectionsEquiv_symm
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (F : X.Modules) (s : F.sections) :
    moduleDirectImageSection f F s =
      ((ringedToposHom f).modulePushforwardSectionsEquiv F).symm s := by
  change _ = (Functor.sectionsFunctor _).map
    ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).inv.app F).hom
    (((morphismOfTopoi f).pushforwardSectionsEquiv
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F)).symm s)
  rw [← typeDirectImageSection_eq_pushforwardSectionsEquiv_symm]
  rfl

/-! The following evaluation lemmas expose the actual right-Kan limit lift used by
`moduleDirectImageSection`.  They are definitional equalities, so downstream
comparisons can rewrite to the specified canonical maps without unfolding the
section compatibility proofs. -/

@[simp] private theorem typeDirectImageSection_apply
    {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (F : Sheaf (smallEtaleTopology X) (Type u))
    (s : F.obj.sections) (V : smallEtaleSite Y) :
    (typeDirectImageSection f F s).1 (op V) =
      (((SpacesEtale.AtlasCharts.inclusion X).op.ranObjObjIsoLimit
        ((EtaleTopos.smallEquivalence X).functor.obj F).obj
          (op ((etaleBaseChange f).obj V))).inv
        ((limit.lift _ (directImageSectionCone f F s V)) PUnit.unit)) :=
  rfl

@[simp] theorem moduleDirectImageSection_apply
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (F : X.Modules) (s : F.sections) (V : smallEtaleSite Y) :
    (moduleDirectImageSection f F s).1 (op V) =
      (((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).inv.app F).hom.app
        (op V))
        ((typeDirectImageSection f
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F) s).1
            (op V)) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
