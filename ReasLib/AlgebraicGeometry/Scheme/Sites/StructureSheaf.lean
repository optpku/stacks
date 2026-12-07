module

public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic

/-!
# Structure sheaves on the standard scheme sites

This module constructs the global-sections presheaf for a scheme-valued realization functor
and bundles its standard big, small étale, and small Zariski specializations as ring sheaves
and ringed sites.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Site

variable {C : Type w} [Category.{v} C]

/-- The ring presheaf obtained by taking global sections of a scheme-valued functor. -/
abbrev structurePresheaf (F : C ⥤ Scheme.{u}) : Cᵒᵖ ⥤ RingCat.{u} :=
  F.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat

/-- The value of `structurePresheaf F` at `U` is the global-sections ring of `F.obj U`. -/
theorem structurePresheaf_obj (F : C ⥤ Scheme.{u}) (U : C) :
    (structurePresheaf F).obj (op U) = RingCat.of Γ(F.obj U, ⊤) := sorry

/-- Restriction in `structurePresheaf F` is the map on global sections induced by `F`. -/
theorem structurePresheaf_map (F : C ⥤ Scheme.{u}) {U V : C} (g : U ⟶ V) :
    (structurePresheaf F).map g.op = RingCat.ofHom (F.map g).appTop.hom := sorry

end AlgebraicGeometry.Scheme.Site

namespace AlgebraicGeometry.StandardTopology.Big

/-- The global-sections presheaf on the big `τ`-site of `S` satisfies the sheaf condition. -/
theorem structurePresheaf_isSheaf (τ : StandardTopology) (S : Scheme.{u}) :
    Presheaf.IsSheaf (τ.overTopology S)
      (Scheme.Site.structurePresheaf (Over.forget S)) := sorry

/-- The structure sheaf on the big `τ`-site of `S`. -/
noncomputable def structureSheaf (τ : StandardTopology) (S : Scheme.{u}) :
    Sheaf (τ.overTopology S) RingCat.{u} :=
  ⟨Scheme.Site.structurePresheaf (Over.forget S), structurePresheaf_isSheaf τ S⟩

/-- On `U ⟶ S`, the big-site structure sheaf has value `Γ(U, 𝒪_U)`. -/
theorem structureSheaf_obj (τ : StandardTopology) (S : Scheme.{u}) (U : Over S) :
    (structureSheaf τ S).obj.obj (op U) = RingCat.of Γ(U.left, ⊤) := sorry

/-- Restriction in the big-site structure sheaf is pullback of global functions. -/
theorem structureSheaf_map (τ : StandardTopology) (S : Scheme.{u})
    {U V : Over S} (g : U ⟶ V) :
    (structureSheaf τ S).obj.map g.op = RingCat.ofHom g.left.appTop.hom := sorry

/-- The big `τ`-site of `S`, equipped with its structure sheaf. -/
abbrev ringedSite (τ : StandardTopology) (S : Scheme.{u}) : RingedSite.{u + 1, u, u} :=
  RingedSite.ofRingSheaf (τ.overTopology S) (structureSheaf τ S)

/-- The structure sheaf of `ringedSite τ S` is the global-sections sheaf. -/
theorem ringedSite_structureSheaf (τ : StandardTopology) (S : Scheme.{u}) :
    (ringedSite τ S).structureSheaf = structureSheaf τ S := sorry

end AlgebraicGeometry.StandardTopology.Big

namespace AlgebraicGeometry.Scheme.Etale.Small

set_option backward.isDefEq.respectTransparency false in
/-- Global sections satisfy étale descent by the Γ–Spec adjunction. -/
private theorem gamma_isSheaf_etale : Presheaf.IsSheaf Scheme.etaleTopology.{u} Scheme.Γ := by
  have etale_le_fppf : Scheme.etaleTopology ≤ Scheme.fppfTopology :=
    Precoverage.toGrothendieck_mono (Scheme.precoverage_mono (by
      intro Y Z f hf
      letI := hf
      exact ⟨inferInstance, inferInstance⟩))
  letI : Scheme.etaleTopology.Subcanonical := .of_le etale_le_fppf
  intro R
  let e : yoneda.obj (Scheme.Spec.obj (op R)) ≅ Scheme.Γ ⋙ coyoneda.obj (op R) :=
    NatIso.ofComponents (fun V ↦
      ((ΓSpec.adjunction.homEquiv V.unop (op R)).symm.trans (opEquiv _ _)).toIso) (by
        intro V Q f
        ext h
        exact congrArg Quiver.Hom.unop
          (ΓSpec.adjunction.homEquiv_naturality_left_symm f.unop h))
  exact Presieve.isSheaf_iso Scheme.etaleTopology
    e
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

set_option backward.isDefEq.respectTransparency false in
/-- Ring homomorphisms glue pointwise, even when the site is larger than the rings. -/
private theorem ring_isSheaf_of_underlying
    {C : Type*} [Category* C] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ RingCat.{u}) (h : Presieve.IsSheaf J (P ⋙ CategoryTheory.forget RingCat.{u})) :
    Presheaf.IsSheaf J P := by
  intro R U T hT x hx
  let elements (r : R) : T.arrows.FamilyOfElements (P ⋙ CategoryTheory.forget RingCat.{u}) :=
    fun V f hf ↦ (x f hf).hom r
  have compatible (r : R) : (elements r).Compatible := by
    intro V W Z g k f l hf hl e
    exact congrArg (fun m : R ⟶ P.obj (op Z) ↦ m.hom r) (hx g k hf hl e)
  let glue (r : R) := (h T hT).amalgamate (elements r) (compatible r)
  have restrict (r : R) {V : C} (f : V ⟶ U) (hf : T f) :
      (P.map f.op).hom (glue r) = (x f hf).hom r :=
    (h T hT).valid_glue (compatible r) f hf
  let g : R ⟶ P.obj (op U) := RingCat.ofHom
    { toFun := glue
      map_zero' := by
        apply (h T hT).isSeparatedFor.ext
        intro V f hf
        change (P.map f.op).hom (glue 0) = (P.map f.op).hom 0
        rw [restrict 0 f hf, map_zero, map_zero]
      map_one' := by
        apply (h T hT).isSeparatedFor.ext
        intro V f hf
        change (P.map f.op).hom (glue 1) = (P.map f.op).hom 1
        rw [restrict 1 f hf, map_one, map_one]
      map_add' := by
        intro r s
        apply (h T hT).isSeparatedFor.ext
        intro V f hf
        change (P.map f.op).hom (glue (r + s)) =
          (P.map f.op).hom (glue r + glue s)
        rw [restrict (r + s) f hf, map_add, map_add, restrict r f hf, restrict s f hf]
      map_mul' := by
        intro r s
        apply (h T hT).isSeparatedFor.ext
        intro V f hf
        change (P.map f.op).hom (glue (r * s)) =
          (P.map f.op).hom (glue r * glue s)
        rw [restrict (r * s) f hf, map_mul, map_mul, restrict r f hf, restrict s f hf] }
  refine ⟨g, ?_, ?_⟩
  · intro V f hf
    change g ≫ P.map f.op = x f hf
    ext r
    exact restrict r f hf
  · intro k hk
    apply RingCat.hom_ext
    apply RingHom.ext
    intro r
    apply (h T hT).isSeparatedFor.ext
    intro V f hf
    change (P.map f.op).hom (k.hom r) = (P.map f.op).hom (glue r)
    rw [restrict r f hf]
    exact congrArg (fun m : R ⟶ P.obj (op V) ↦ m.hom r) (hk f hf)


/-- The global-sections presheaf on the small étale site is a sheaf. -/
theorem structurePresheaf_isSheaf (S : Scheme.{u}) :
    Presheaf.IsSheaf S.smallEtaleTopology
      (Scheme.Site.structurePresheaf (Scheme.smallEtaleToScheme S)) := by
  let F := Scheme.Etale.forget S
  letI : F.LocallyCoverDense (Scheme.etaleTopology.over S) :=
    inferInstanceAs ((MorphismProperty.Over.forget @AlgebraicGeometry.Etale ⊤ S).LocallyCoverDense
      (Scheme.etaleTopology.over S))
  letI : RepresentablyFlat F := flat_of_preservesFiniteLimits F
  letI : F.IsContinuous S.smallEtaleTopology (Scheme.etaleTopology.over S) :=
    Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ F)
      (F.coverPreserving_restrictedTopology _)
  letI : (Scheme.smallEtaleToScheme S).IsContinuous S.smallEtaleTopology Scheme.etaleTopology :=
    Functor.isContinuous_comp F (Over.forget S) _ (Scheme.etaleTopology.over S) _
  have commutativeSheaf := (Scheme.smallEtaleToScheme S).op_comp_isSheaf_of_isSheaf
    S.smallEtaleTopology Scheme.etaleTopology Scheme.Γ gamma_isSheaf_etale
  letI : Limits.PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget CommRingCat.{u}) :=
    CommRingCat.adj.rightAdjoint_preservesLimits
  have underlyingSheaf := Presheaf.isSheaf_comp_of_isSheaf
    S.smallEtaleTopology ((Scheme.smallEtaleToScheme S).op ⋙ Scheme.Γ.{u})
    (CategoryTheory.forget CommRingCat.{u}) commutativeSheaf
  apply ring_isSheaf_of_underlying
  exact (isSheaf_iff_isSheaf_of_type _ _).mp underlyingSheaf

/-- The structure sheaf on the small étale site of `S`. -/
noncomputable def structureSheaf (S : Scheme.{u}) :
    Sheaf S.smallEtaleTopology RingCat.{u} :=
  ⟨Scheme.Site.structurePresheaf (Scheme.smallEtaleToScheme S),
    structurePresheaf_isSheaf S⟩

/-- On `U ⟶ S`, the small-étale structure sheaf has value `Γ(U, 𝒪_U)`. -/
theorem structureSheaf_obj (S : Scheme.{u}) (U : S.Etale) :
    (structureSheaf S).obj.obj (op U) = RingCat.of Γ(U.left, ⊤) := sorry

/-- Restriction in the small-étale structure sheaf is pullback of global functions. -/
theorem structureSheaf_map (S : Scheme.{u}) {U V : S.Etale} (g : U ⟶ V) :
    (structureSheaf S).obj.map g.op = RingCat.ofHom g.left.appTop.hom := sorry

/-- The small étale site of `S`, equipped with its structure sheaf. -/
abbrev ringedSite (S : Scheme.{u}) : RingedSite.{u + 1, u, u} :=
  RingedSite.ofRingSheaf S.smallEtaleTopology (structureSheaf S)

/-- The structure sheaf of the small-étale ringed site is the global-sections sheaf. -/
theorem ringedSite_structureSheaf (S : Scheme.{u}) :
    (ringedSite S).structureSheaf = structureSheaf S := sorry

end AlgebraicGeometry.Scheme.Etale.Small

namespace AlgebraicGeometry.Scheme.Zariski.Small

/-- The global-sections presheaf on the small Zariski site is a sheaf. -/
theorem structurePresheaf_isSheaf (S : Scheme.{u}) :
    Presheaf.IsSheaf S.smallZariskiTopology
      (Scheme.Site.structurePresheaf (Scheme.smallZariskiToScheme S)) := sorry

/-- The structure sheaf on the small Zariski site of `S`. -/
noncomputable def structureSheaf (S : Scheme.{u}) :
    Sheaf S.smallZariskiTopology RingCat.{u} :=
  ⟨Scheme.Site.structurePresheaf (Scheme.smallZariskiToScheme S),
    structurePresheaf_isSheaf S⟩

/-- On `U ⟶ S`, the small-Zariski structure sheaf has value `Γ(U, 𝒪_U)`. -/
theorem structureSheaf_obj (S : Scheme.{u}) (U : S.smallZariskiSite) :
    (structureSheaf S).obj.obj (op U) = RingCat.of Γ(U.left, ⊤) := sorry

/-- Restriction in the small-Zariski structure sheaf is pullback of global functions. -/
theorem structureSheaf_map (S : Scheme.{u})
    {U V : S.smallZariskiSite} (g : U ⟶ V) :
    (structureSheaf S).obj.map g.op = RingCat.ofHom g.left.appTop.hom := sorry

/-- The small Zariski site of `S`, equipped with its structure sheaf. -/
abbrev ringedSite (S : Scheme.{u}) : RingedSite.{u + 1, u, u} :=
  RingedSite.ofRingSheaf S.smallZariskiTopology (structureSheaf S)

/-- The structure sheaf of the small-Zariski ringed site is the global-sections sheaf. -/
theorem ringedSite_structureSheaf (S : Scheme.{u}) :
    (ringedSite S).structureSheaf = structureSheaf S := sorry

end AlgebraicGeometry.Scheme.Zariski.Small
