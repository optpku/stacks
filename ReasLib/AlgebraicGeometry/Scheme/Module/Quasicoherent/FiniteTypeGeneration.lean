module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType.Zero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckLarge
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Types.Basic

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The quasi-coherent subobjects of a scheme module that are of finite type. -/
def finiteTypeQuasiCoherentSubobjects (F : X.Modules) : Set (Subobject F) :=
  { G | ((G : X.Modules)).IsQuasicoherent ∧ ((G : X.Modules)).IsFiniteType }

/-- A subobject belongs to `finiteTypeQuasiCoherentSubobjects F` exactly when its underlying
module is quasi-coherent and of finite type. -/
@[simp] theorem mem_finiteTypeQuasiCoherentSubobjects
    (F : X.Modules) (G : Subobject F) :
    G ∈ finiteTypeQuasiCoherentSubobjects F ↔
      ((G : X.Modules)).IsQuasicoherent ∧ ((G : X.Modules)).IsFiniteType :=
  Iff.rfl

/-- The actual partially ordered indexing category of finite-type quasi-coherent
subobjects. Its morphisms are inclusions. -/
abbrev FiniteTypeQuasiCoherentIndex (F : X.Modules) :=
  { G : Subobject F // G ∈ finiteTypeQuasiCoherentSubobjects F }

/-- The diagram sends each subobject to its underlying module and each inclusion to
its canonical factorization through the larger subobject. No extensions are chosen. -/
noncomputable def finiteTypeQuasiCoherentDiagram (F : X.Modules) :
    FiniteTypeQuasiCoherentIndex F ⥤ X.Modules where
  obj G := (G.val : X.Modules)
  map {G H} f := Subobject.ofLE G.val H.val (leOfHom f)
  map_id G := Subobject.ofLE_refl G.val
  map_comp {G H K} f g :=
    (Subobject.ofLE_comp_ofLE G.val H.val K.val (leOfHom f) (leOfHom g)).symm

/-- The canonical cocone has vertex `F` and legs the subobject inclusions. -/
noncomputable def finiteTypeQuasiCoherentCocone (F : X.Modules) :
    Limits.Cocone (finiteTypeQuasiCoherentDiagram F) where
  pt := F
  ι :=
    { app := fun G => G.val.arrow
      naturality := by
        intro G H f
        change Subobject.ofLE G.val H.val (leOfHom f) ≫ H.val.arrow =
          G.val.arrow ≫ 𝟙 F
        rw [Subobject.ofLE_arrow, Category.comp_id] }

@[simp] theorem finiteTypeQuasiCoherentDiagram_obj (F : X.Modules)
    (G : FiniteTypeQuasiCoherentIndex F) :
    (finiteTypeQuasiCoherentDiagram F).obj G = (G.val : X.Modules) := rfl

@[simp] theorem finiteTypeQuasiCoherentDiagram_map (F : X.Modules)
    {G H : FiniteTypeQuasiCoherentIndex F} (f : G ⟶ H) :
    (finiteTypeQuasiCoherentDiagram F).map f =
      Subobject.ofLE G.val H.val (leOfHom f) := rfl

@[simp] theorem finiteTypeQuasiCoherentCocone_ι_app (F : X.Modules)
    (G : FiniteTypeQuasiCoherentIndex F) :
    (finiteTypeQuasiCoherentCocone F).ι.app G = G.val.arrow := rfl

/-- Every term of the concrete diagram is quasi-coherent and of finite type. -/
theorem finiteTypeQuasiCoherentDiagram_properties (F : X.Modules)
    (G : FiniteTypeQuasiCoherentIndex F) :
    ((finiteTypeQuasiCoherentDiagram F).obj G).IsQuasicoherent ∧
      ((finiteTypeQuasiCoherentDiagram F).obj G).IsFiniteType := G.property

/-- The zero subobject supplies a term even when `F` is zero or `X` is empty. -/
theorem bot_mem_finiteTypeQuasiCoherentSubobjects (F : X.Modules) :
    (⊥ : Subobject F) ∈ finiteTypeQuasiCoherentSubobjects F := by
  constructor
  · exact (Scheme.quasiCoherentModuleProperty X).prop_of_isZero
      (Limits.IsZero.of_iso (Limits.isZero_zero X.Modules) Subobject.botCoeIsoZero)
  · exact SheafOfModules.IsFiniteType.of_isZero.{u, u, u} _
      (Limits.IsZero.of_iso (Limits.isZero_zero X.Modules) Subobject.botCoeIsoZero)

/-- Finite-type quasi-coherent subobjects are directed: the image of the sum of
any two inclusions is a common upper bound. This does not require qcqs hypotheses. -/
theorem finiteTypeQuasiCoherentSubobjects_directed (F : X.Modules)
    [F.IsQuasicoherent] :
    DirectedOn (· ≤ ·) (finiteTypeQuasiCoherentSubobjects F) := by
  intro G hG H hH
  letI : (G : X.Modules).IsQuasicoherent := hG.1
  letI : (H : X.Modules).IsQuasicoherent := hH.1
  letI : (G : X.Modules).IsFiniteType := hG.2
  letI : (H : X.Modules).IsFiniteType := hH.2
  let P := (G : X.Modules) ⊞ (H : X.Modules)
  have hP : P.IsQuasicoherent :=
    (Scheme.quasiCoherentModuleProperty X).prop_biprod hG.1 hH.1
  letI : P.IsQuasicoherent := hP
  letI : P.IsFiniteType :=
    CategoryTheory.ObjectProperty.prop_biprod
      (SheafOfModules.IsFiniteType.{u, u, u} : ObjectProperty X.Modules) hG.2 hH.2
  let f : P ⟶ F := Limits.biprod.desc G.arrow H.arrow
  let K : Subobject F := Subobject.mk (Abelian.image.ι f)
  have hKq : (K : X.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso (Abelian.image.ι f)).symm
      (inferInstance : (Abelian.image f).IsQuasicoherent)
  have hKt : (K : X.Modules).IsFiniteType := by
    letI : (Abelian.image f).IsFiniteType :=
      SheafOfModules.isFiniteType_image.{u, u, u} f
    exact SheafOfModules.isFiniteType_of_iso.{u, u, u}
      (Subobject.underlyingIso (Abelian.image.ι f)).symm
  refine ⟨K, ⟨hKq, hKt⟩, ?_, ?_⟩
  · rw [← Subobject.mk_arrow G]
    exact Subobject.mk_le_mk_of_comm
      (Limits.biprod.inl ≫ Abelian.factorThruImage f) (by
        simp [Category.assoc, f])
  · rw [← Subobject.mk_arrow H]
    exact Subobject.mk_le_mk_of_comm
      (Limits.biprod.inr ≫ Abelian.factorThruImage f) (by
        simp [Category.assoc, f])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every section on an affine open lies in an actual finite-type quasicoherent
subobject, obtained by extending the cyclic submodule on that chart. -/
theorem exists_finiteTypeQuasiCoherentSubobject_section
    [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] (U : X.affineOpens)
    (s : Γ(F, U.1)) :
    ∃ H : Subobject F, H ∈ finiteTypeQuasiCoherentSubobjects F ∧
      s ∈ sectionImage H.arrow U.1 := by
  let R := Γ(X, U)
  let j := U.2.fromSpec
  let N := F.restrict j
  let M := (moduleSpecΓFunctor (R := R)).obj N
  letI : AddCommGroup M := M.isAddCommGroup
  letI : Module R M := M.isModule
  let x : M := (affineOpenSectionsIso F U).inv s
  let P : Submodule R M := Submodule.span R {x}
  let Q := ModuleCat.of R P
  let i : Q ⟶ M :=
    ConcreteCategory.ofHom (C := ModuleCat R) (X := Q) (Y := M) P.subtype
  let p : tilde Q ⟶ N := ((tilde.adjunction (R := R)).homEquiv Q N).symm i
  haveI : Mono p := by
    change Mono (((tilde.adjunction (R := R)).homEquiv Q N).symm i)
    rw [Adjunction.homEquiv_counit]
    haveI : Mono ((tilde.functor R).map i) := by
      change Mono (principalExtensionInclusion M P)
      exact principalExtensionInclusion_mono M P
    haveI : IsIso ((tilde.adjunction (R := R)).counit.app N) :=
      isIso_fromTildeΓ_of_isQuasicoherent N
    infer_instance
  letI : Module.Finite R P := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton x)
  let G : Subobject N := Subobject.mk p
  letI : (G : (Spec R).Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso p).symm inferInstance
  letI : (G : (Spec R).Modules).IsFiniteType := by
    letI : (tilde Q).IsFiniteType := tilde_isFiniteType_of_module_finite Q
    exact SheafOfModules.isFiniteType_of_iso (Subobject.underlyingIso p).symm
  obtain ⟨H, hHq, hHt, e, he⟩ :=
    exists_finiteTypeQuasiCoherentSubsheafExtension j F G
  refine ⟨H, ⟨hHq, hHt⟩, ?_⟩
  have hp : (tilde.adjunction (R := R)).unit.app Q ≫
      (moduleSpecΓFunctor (R := R)).map p = i := by
    simpa only [Adjunction.homEquiv_unit] using
      ((tilde.adjunction (R := R)).homEquiv Q N).apply_symm_apply i
  let y := ((tilde.adjunction (R := R)).unit.app Q) ⟨x, Submodule.subset_span (by simp)⟩
  have hy : ((moduleSpecΓFunctor (R := R)).map p) y = x := by
    change ((tilde.adjunction (R := R)).unit.app Q ≫
      (moduleSpecΓFunctor (R := R)).map p) ⟨x, Submodule.subset_span (by simp)⟩ = x
    rw [hp]
    rfl
  have hfactor : (Subobject.underlyingIso p).inv ≫ e.inv ≫
      (restrictFunctor j).map H.arrow = p := by
    rw [← he, Iso.inv_hom_id_assoc, Subobject.underlyingIso_arrow]
  have hx : x ∈ ((moduleSpecΓFunctor (R := R)).map
      ((restrictFunctor j).map H.arrow)).hom.range := by
    refine ⟨((moduleSpecΓFunctor (R := R)).map
      ((Subobject.underlyingIso p).inv ≫ e.inv)) y, ?_⟩
    rw [← hy]
    change (((moduleSpecΓFunctor (R := R)).map
      ((Subobject.underlyingIso p).inv ≫ e.inv)) ≫
        (moduleSpecΓFunctor (R := R)).map ((restrictFunctor j).map H.arrow)) y =
      ((moduleSpecΓFunctor (R := R)).map p) y
    rw [← Functor.map_comp, Category.assoc, hfactor]
  have hs := (affineOpenSectionsIso_mem_sectionImage H.arrow U x).mpr hx
  simpa only [x, Iso.inv_hom_id_apply] using hs

/-- Local sections are exhausted by the finite-type quasi-coherent subobjects. -/
theorem finiteTypeQuasiCoherentSubobjects_isLUB
    [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] :
    IsLUB (finiteTypeQuasiCoherentSubobjects F) (⊤ : Subobject F) := by
  refine ⟨fun _ _ => le_top, ?_⟩
  intro S hS
  haveI : Epi S.arrow := by
    constructor
    intro Z f g hfg
    apply Hom.ext_affineBasis
    intro U
    ext s
    obtain ⟨H, hH, t, ht⟩ := exists_finiteTypeQuasiCoherentSubobject_section F U s
    have hcomp : H.arrow ≫ f = H.arrow ≫ g := by
      rw [← Subobject.ofLE_arrow (hS hH), Category.assoc, Category.assoc, hfg]
    have he := congrArg (fun k => k.app U.1 t) hcomp
    change f.app U.1 (H.arrow.app U.1 t) =
      g.app U.1 (H.arrow.app U.1 t) at he
    change H.arrow.app U.1 t = s at ht
    rw [ht] at he
    exact he
  haveI : IsIso S.arrow := isIso_of_mono_of_epi S.arrow
  have htop : S = ⊤ := by
    rw [← Subobject.mk_arrow S]
    exact Subobject.mk_eq_top_of_isIso S.arrow
  exact htop.ge

/-- On a quasi-compact quasi-separated scheme, the finite-type quasi-coherent subobjects of a
quasi-coherent module are directed by inclusion and have supremum the whole module. -/
theorem finiteTypeQuasiCoherentSubobjects_isDirectedColimit
    [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] :
    DirectedOn (· ≤ ·) (finiteTypeQuasiCoherentSubobjects F) ∧
      IsLUB (finiteTypeQuasiCoherentSubobjects F) (⊤ : Subobject F) :=
  ⟨finiteTypeQuasiCoherentSubobjects_directed F,
    finiteTypeQuasiCoherentSubobjects_isLUB F⟩

/-- The concrete indexing category is filtered under the qcqs and quasi-coherence
hypotheses of the directed-union theorem. -/
instance finiteTypeQuasiCoherentIndex_isFiltered
    [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] :
    IsFiltered (FiniteTypeQuasiCoherentIndex F) where
  nonempty := ⟨⟨⊥, bot_mem_finiteTypeQuasiCoherentSubobjects F⟩⟩
  cocone_objs G H := by
    obtain ⟨K, hK, hGK, hHK⟩ :=
      finiteTypeQuasiCoherentSubobjects_directed F G.val G.property H.val H.property
    exact ⟨⟨K, hK⟩, homOfLE hGK, homOfLE hHK, trivial⟩
  cocone_maps _ _ f g := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩

/-- Restriction of a map out of `F` to all finite-type quasi-coherent subobjects.
This specified map, rather than an existence assertion about colimits, is the
comparison used to construct descent. -/
noncomputable def finiteTypeQuasiCoherentRestriction (F M : X.Modules) :
    ULift.{u+1} (F ⟶ M) ⟶
      ULift.{u+1} (finiteTypeQuasiCoherentDiagram F ⟶
        (Functor.const (FiniteTypeQuasiCoherentIndex F)).obj M) :=
  TypeCat.ofHom fun f =>
    ⟨(finiteTypeQuasiCoherentCocone F).ι ≫
      (Functor.const (FiniteTypeQuasiCoherentIndex F)).map f.down⟩

set_option backward.isDefEq.respectTransparency false in
/-- The directed-union universal property: in the module-sheaf Grothendieck category,
a filtered family of subobjects with supremum `F` admits unique descent of morphisms.
The small model is used only inside this proof; the public diagram is unchanged. -/
theorem finiteTypeQuasiCoherentRestriction_bijective_of_isLUB
    (F : X.Modules) [IsFiltered (FiniteTypeQuasiCoherentIndex F)]
    (hF : IsLUB (finiteTypeQuasiCoherentSubobjects F) (⊤ : Subobject F))
    (M : X.Modules) : Function.Bijective (finiteTypeQuasiCoherentRestriction F M) := by
  classical
  letI : IsGrothendieckAbelian.{u} X.Modules :=
    SheafOfModules.LargeSite.grothendieck _ X.ringCatSheaf
  let e := equivSmallModel.{u} (FiniteTypeQuasiCoherentIndex F)
  letI : IsFiltered (SmallModel.{u} (FiniteTypeQuasiCoherentIndex F)) :=
    IsFiltered.of_equivalence e
  let D : FiniteTypeQuasiCoherentIndex F ⥤ MonoOver F :=
    { obj G := MonoOver.mk G.val.arrow
      map {G H} f := MonoOver.homMk (Subobject.ofLE G.val H.val (leOfHom f))
      map_id G := Subsingleton.elim _ _
      map_comp f g := Subsingleton.elim _ _ }
  let c : Limits.Cocone ((e.inverse ⋙ D) ⋙ MonoOver.forget F) :=
    { pt := Over.mk (𝟙 F)
      ι :=
        { app j := Over.homMk (e.inverse.obj j).val.arrow
          naturality j k f := by
            apply Over.OverMorphism.ext
            change Subobject.ofLE _ _ (leOfHom (e.inverse.map f)) ≫
              (e.inverse.obj k).val.arrow = (e.inverse.obj j).val.arrow ≫ 𝟙 F
            rw [Subobject.ofLE_arrow, Category.comp_id] } }
  letI : Mono c.pt.hom := by change Mono (𝟙 F); infer_instance
  have hs : Subobject.mk c.pt.hom =
      ⨆ j, Subobject.mk ((e.inverse ⋙ D).obj j).obj.hom := by
    change Subobject.mk (𝟙 F) = ⨆ j, Subobject.mk (e.inverse.obj j).val.arrow
    simp only [Subobject.mk_eq_top_of_isIso, Subobject.mk_arrow]
    apply le_antisymm
    · apply hF.2
      intro G hG
      let j : FiniteTypeQuasiCoherentIndex F := ⟨G, hG⟩
      have he : e.inverse.obj (e.functor.obj j) = j :=
        (e.unitIso.app j).symm.to_eq
      have hle := le_iSup (fun k => (e.inverse.obj k).val) (e.functor.obj j)
      simpa only [he] using hle
    · exact le_top
  let hc := IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup
    (e.inverse ⋙ D) c hs
  have hc' : Limits.IsColimit ((finiteTypeQuasiCoherentCocone F).whisker e.inverse) := hc
  let h := Functor.Final.isColimitWhiskerEquiv e.inverse
    (finiteTypeQuasiCoherentCocone F) hc'
  constructor
  · intro f g he
    apply ULift.ext
    apply h.homEquiv.injective
    exact congrArg ULift.down he
  · intro s
    refine ⟨ULift.up (h.homEquiv.symm s.down), ?_⟩
    apply ULift.ext
    exact h.homEquiv.apply_symm_apply s.down

/-- A morphism is determined by its restrictions to the finite-type quasi-coherent subobjects. -/
theorem finiteTypeQuasiCoherentRestriction_injective
    [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] (M : X.Modules) :
    Function.Injective (finiteTypeQuasiCoherentRestriction F M) :=
  (finiteTypeQuasiCoherentRestriction_bijective_of_isLUB F
    (finiteTypeQuasiCoherentSubobjects_isLUB F) M).1

/-- Every compatible family on the finite-type quasi-coherent subobjects descends to `F`. -/
theorem finiteTypeQuasiCoherentRestriction_surjective
    [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] (M : X.Modules) :
    Function.Surjective (finiteTypeQuasiCoherentRestriction F M) :=
  (finiteTypeQuasiCoherentRestriction_bijective_of_isLUB F
    (finiteTypeQuasiCoherentSubobjects_isLUB F) M).2

/-- Local finite generation and finite-type extension make the specified restriction
comparison invertible; its inverse is the unique descended morphism. -/
theorem isIso_finiteTypeQuasiCoherentRestriction
    [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] (M : X.Modules) :
    IsIso (finiteTypeQuasiCoherentRestriction F M) :=
  (isIso_iff_bijective _).mpr
    ⟨finiteTypeQuasiCoherentRestriction_injective F M,
      finiteTypeQuasiCoherentRestriction_surjective F M⟩

set_option backward.isDefEq.respectTransparency false in
/-- Descent is the unique inverse of the specified restriction comparison. -/
noncomputable def finiteTypeQuasiCoherentCoconeIsColimit
    [CompactSpace X] [QuasiSeparatedSpace X]
    (F : X.Modules) [F.IsQuasicoherent] :
    Limits.IsColimit (finiteTypeQuasiCoherentCocone F) := by
  letI (M : X.Modules) : IsIso (finiteTypeQuasiCoherentRestriction F M) :=
    isIso_finiteTypeQuasiCoherentRestriction F M
  refine
    { desc := fun s => ((asIso (finiteTypeQuasiCoherentRestriction F s.pt)).inv
        (ULift.up s.ι)).down
      fac := ?_
      uniq := ?_ }
  · intro s G
    have h := types_congr_hom
      (IsIso.inv_hom_id (finiteTypeQuasiCoherentRestriction F s.pt))
      (ULift.up s.ι)
    exact congrArg (fun a => a.down.app G) h
  · intro s m hm
    change m = ((asIso (finiteTypeQuasiCoherentRestriction F s.pt)).inv
      (ULift.up s.ι)).down
    have h : finiteTypeQuasiCoherentRestriction F s.pt (ULift.up m) = ULift.up s.ι := by
      apply congrArg ULift.up
      apply NatTrans.ext
      funext G
      exact hm G
    have h' := congrArg
      (fun a => ((asIso (finiteTypeQuasiCoherentRestriction F s.pt)).inv a).down) h
    simpa [finiteTypeQuasiCoherentCocone] using h'

end AlgebraicGeometry.Scheme.Modules

end
