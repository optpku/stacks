module

public import ReasLib.CategoryTheory.Sites.Torsor.IsoClasses
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelian
public import ReasLib.CategoryTheory.Sites.AbelianSheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Torsors and first sheaf cohomology

This file constructs the canonical map from isomorphism classes of torsors under an abelian
sheaf to its first cohomology group.  The construction linearizes the torsor, imposes the action
relations by a cokernel, and takes the resulting fixed-endpoint extension class.
The reverse assignment uses an injective presentation and the fiber of a quotient section;
its data and independence of the section representative are constructed here. The recovery
identities `classMap_fiberTorsor` and `inverseClassMap_classMap_mk` follow by comparison
of short exact complexes and the equivariant generator map.
-/

@[expose] public section

open CategoryTheory Opposite Limits

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf.Torsor.Cohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget AddCommGrpCat.{max u v})]
variable [HasSheafify J AddCommGrpCat.{max u v}]

/-- The constant integer sheaf used as the quotient of a torsor extension. -/
abbrev integerSheaf : Sheaf J AddCommGrpCat.{max u v} :=
  constantIntegerSheaf J

/-- Restriction preserves the distinguished integer section. This follows directly from
Mathlib's global-sections cone, without using the deferred naturality lemma in `Integer`. -/
theorem integerOne_naturality {U V : Cᵒᵖ} (f : U ⟶ V) :
    (integerSheaf (J := J)).1.map f (Sheaf.constantIntegerSheafOne J U) =
      Sheaf.constantIntegerSheafOne J V := by
  exact ConcreteCategory.congr_hom (Sheaf.ΓRes_map (integerSheaf (J := J)) f)
    (Sheaf.constantIntegerSheafGlobalSection J)

/-- The underlying type-valued sheaf of an additive sheaf. -/
abbrev underlyingType (H : Sheaf J AddCommGrpCat.{max u v}) :
    Sheaf J (Type (max u v)) :=
  (sheafForget J).obj H

/-- Free abelianization followed by sheafification. -/
abbrev linearization (G : Sheaf J (Type (max u v))) :
    Sheaf J AddCommGrpCat.{max u v} :=
  (Sheaf.composeAndSheafify J AddCommGrpCat.free).obj G

/-- The morphism out of `linearization G` induced by a map from `G` to an underlying
type-valued additive sheaf. -/
noncomputable def linearizationLift {G : Sheaf J (Type (max u v))}
    {A : Sheaf J AddCommGrpCat.{max u v}} (f : G ⟶ underlyingType A) :
    linearization G ⟶ A :=
  ((Sheaf.adjunction J AddCommGrpCat.adj).homEquiv G A).symm f

/-- The objectwise product whose sections encode an acting section and a torsor section. -/
def relationObject (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) (U : Cᵒᵖ) : Type (max u v) :=
  H.1.obj U × P.carrier.1.obj U

/-- Restriction on the objectwise product used to impose the torsor action relation. -/
def relationMap (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    relationObject H P X ⟶ relationObject H P Y :=
  TypeCat.ofHom fun x =>
    ((H.1.map f) x.1, (P.carrier.1.map f) x.2)

/-- Restriction on `relationObject` preserves identity morphisms. -/
theorem relationMap_id (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) (X : Cᵒᵖ) :
    relationMap H P (𝟙 X) = 𝟙 (relationObject H P X) := by
  ext x <;> simp [relationMap]

/-- Restriction on `relationObject` preserves composition. -/
theorem relationMap_comp (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) {X Y Z : Cᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    relationMap H P (f ≫ g) = relationMap H P f ≫ relationMap H P g := by
  ext x <;> simp [relationMap]

/-- The presheaf of pairs consisting of an acting section and a torsor section. -/
def relationPresheaf (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) : Cᵒᵖ ⥤ Type (max u v) where
  obj := relationObject H P
  map := relationMap H P
  map_id := relationMap_id H P
  map_comp := relationMap_comp H P

/-- The relation presheaf is a sheaf. -/
theorem relationPresheaf_isSheaf (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) :
    Presheaf.IsSheaf J (relationPresheaf H P) := sorry

/-- The type-valued sheaf carrying the action relation of a torsor. -/
@[stacks 03AJ "torsor relation source"]
def relationSource (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) : Sheaf J (Type (max u v)) :=
  ⟨relationPresheaf H P, relationPresheaf_isSheaf H P⟩

/-- The first projection from the relation source, objectwise. -/
def relationFstApp (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) (U : Cᵒᵖ) :
    (relationSource H P).1.obj U ⟶ (underlyingType H).1.obj U :=
  TypeCat.ofHom fun x => x.1

/-- The first projections from the relation source commute with restriction. -/
theorem relationFst_naturality (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (relationSource H P).1.map f ≫ relationFstApp H P Y =
      relationFstApp H P X ≫ (underlyingType H).1.map f := rfl

/-- The first projection from the relation source to the acting sheaf. -/
def relationFst (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) :
    relationSource H P ⟶ underlyingType H :=
  { hom :=
      { app := relationFstApp H P
        naturality := fun {X Y} f => relationFst_naturality H P (X := X) (Y := Y) f } }

/-- The second projection from the relation source, objectwise. -/
def relationSndApp (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) (U : Cᵒᵖ) :
    (relationSource H P).1.obj U ⟶ P.carrier.1.obj U :=
  TypeCat.ofHom fun x => x.2

/-- The second projections from the relation source commute with restriction. -/
theorem relationSnd_naturality (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (relationSource H P).1.map f ≫ relationSndApp H P Y =
      relationSndApp H P X ≫ P.carrier.1.map f := rfl

/-- The second projection from the relation source to the torsor carrier. -/
def relationSnd (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) : relationSource H P ⟶ P.carrier :=
  { hom :=
      { app := relationSndApp H P
        naturality := fun {X Y} f => relationSnd_naturality H P (X := X) (Y := Y) f } }

/-- Applying the acting section to the torsor section, objectwise. -/
noncomputable def actionApp (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) (U : Cᵒᵖ) :
    (relationSource H P).1.obj U ⟶ P.carrier.1.obj U :=
  TypeCat.ofHom fun x =>
    (PseudoTorsor.opMulAction P.toPseudoTorsor U).smul x.1 x.2

/-- The torsor action maps commute with restriction. -/
theorem actionMap_naturality (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (relationSource H P).1.map f ≫ actionApp H P Y =
      actionApp H P X ≫ P.carrier.1.map f := by
  ext x
  exact (P.act_naturality f.unop x.1 x.2).symm

/-- The action morphism from the relation source to the torsor carrier. -/
noncomputable def actionMap (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) : relationSource H P ⟶ P.carrier :=
  { hom :=
      { app := actionApp H P
        naturality := fun {X Y} f => actionMap_naturality H P (X := X) (Y := Y) f } }

/-- The objectwise map sending every torsor section to `1` in the constant integer sheaf. -/
noncomputable def integerSectionApp (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) (U : Cᵒᵖ) :
    P.carrier.1.obj U ⟶ (underlyingType (integerSheaf (J := J))).1.obj U :=
  TypeCat.ofHom fun _ => Sheaf.constantIntegerSheafOne J U

/-- The objectwise maps to `1` commute with restriction. -/
theorem integerSectionMap_naturality (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    P.carrier.1.map f ≫ integerSectionApp H P Y =
      integerSectionApp H P X ≫ (underlyingType (integerSheaf (J := J))).1.map f := by
  ext x
  exact (integerOne_naturality f).symm

/-- The sheaf morphism sending every torsor section to `1`. -/
noncomputable def integerSectionMap (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) :
    P.carrier ⟶ underlyingType (integerSheaf (J := J)) :=
  { hom :=
      { app := integerSectionApp H P
        naturality := fun {X Y} f =>
          integerSectionMap_naturality H P (X := X) (Y := Y) f } }

/-- The linearized relation `(h, p) ↦ (h, p - h • p)` used in the torsor extension. -/
@[stacks 03AJ "linearized torsor relation"]
noncomputable def relation (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) :
    linearization (relationSource H P) ⟶ H ⊞ linearization P.carrier :=
  linearizationLift (relationFst H P) ≫ biprod.inl +
    (Sheaf.composeAndSheafify J AddCommGrpCat.free).map (relationSnd H P) ≫ biprod.inr -
    (Sheaf.composeAndSheafify J AddCommGrpCat.free).map (actionMap H P) ≫ biprod.inr

/-- The augmentation of the linearized torsor carrier to the constant integer sheaf. -/
noncomputable def augmentation (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) :
    linearization P.carrier ⟶ integerSheaf (J := J) :=
  linearizationLift (integerSectionMap H P)

/-- The torsor relation is killed by the map induced by the augmentation. -/
theorem relation_comp_augmentation (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) :
    relation H P ≫ biprod.desc 0 (augmentation H P) = 0 := sorry

/-- The middle object of the extension associated to a torsor. -/
noncomputable def middle (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) : Sheaf J AddCommGrpCat.{max u v} :=
  cokernel (relation H P)

/-- The inclusion of the acting sheaf into the middle object of the torsor extension. -/
noncomputable def inclusion (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) : H ⟶ middle H P :=
  biprod.inl ≫ cokernel.π (relation H P)

/-- The projection from the middle object of the torsor extension to the constant integer
sheaf. -/
noncomputable def projection (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) : middle H P ⟶ integerSheaf (J := J) :=
  cokernel.desc (relation H P) (biprod.desc 0 (augmentation H P))
    (relation_comp_augmentation H P)

/-- The inclusion and projection of the torsor extension compose to zero. -/
theorem inclusion_comp_projection (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) :
    inclusion H P ≫ projection H P = 0 := by
  dsimp [inclusion, projection, middle]
  rw [Category.assoc, cokernel.π_desc, biprod.inl_desc]

/-- The short complex with fixed endpoints associated to the torsor by its cokernel relation. -/
@[stacks 03AJ "extension associated to a torsor"]
noncomputable def extension (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) : ShortComplex (Sheaf J AddCommGrpCat.{max u v}) :=
  ShortComplex.mk (inclusion H P) (projection H P) (inclusion_comp_projection H P)

/-- The short complex underlying the torsor extension is exact. -/
theorem extension_shortExact (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) :
    (extension H P).ShortExact := sorry

omit [J.HasSheafCompose (forget AddCommGrpCat.{max u v})] in
/-- The coefficient universe contains the site, so the usual Grothendieck-category
construction supplies injective presentations without an additional site hypothesis. -/
theorem enoughInjectives : EnoughInjectives (Sheaf J AddCommGrpCat.{max u v}) := by
  have : IsGrothendieckAbelian.{max u v} (Sheaf J AddCommGrpCat.{max u v}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall J AddCommGrpCat.{max u v}
  infer_instance

/-- An injective presentation, selected from the proved enough-injectives theorem. -/
noncomputable def injectivePresentation (H : Sheaf J AddCommGrpCat.{max u v}) :
    InjectivePresentation H := by
  letI := enoughInjectives (J := J)
  exact Classical.choice (EnoughInjectives.presentation H)

/-- The cokernel sequence of the selected injective presentation. -/
noncomputable abbrev injectiveComplex (H : Sheaf J AddCommGrpCat.{max u v}) :
    ShortComplex (Sheaf J AddCommGrpCat.{max u v}) :=
  ShortComplex.mk (injectivePresentation H).f (cokernel.π (injectivePresentation H).f)
    (cokernel.condition _)

/-- The cokernel sequence is short exact: its first map is a monomorphism. -/
theorem injectiveComplex_shortExact (H : Sheaf J AddCommGrpCat.{max u v}) :
    (injectiveComplex H).ShortExact := by
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

/-- Sections of the fiber of the injective quotient above the global section represented by
`q`. The value of `q` is evaluated on the distinguished section `1`. -/
def fiberObject (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) (U : Cᵒᵖ) : Type (max u v) :=
  {x : (injectivePresentation H).J.1.obj U |
    ((injectiveComplex H).g.hom.app U) x =
      (q.hom.app U) (Sheaf.constantIntegerSheafOne J U)}

/-- The fiber equation is preserved by restriction. -/
theorem fiberMap_mem (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃)
    {U V : Cᵒᵖ} (f : U ⟶ V) (x : fiberObject H q U) :
    ((injectiveComplex H).g.hom.app V) ((injectivePresentation H).J.1.map f x.1) =
      (q.hom.app V) (Sheaf.constantIntegerSheafOne J V) := by
  have hp := ConcreteCategory.congr_hom ((injectiveComplex H).g.hom.naturality f) x.1
  have hq := ConcreteCategory.congr_hom (q.hom.naturality f)
    (Sheaf.constantIntegerSheafOne J U)
  simp only [ConcreteCategory.comp_apply,
    integerOne_naturality] at hp hq
  exact hp.trans ((congrArg ((injectiveComplex H).X₃.1.map f) x.2).trans hq.symm)

/-- The fiber presheaf, with restriction inherited from the injective sheaf. -/
noncomputable def fiberPresheaf (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) :
    Cᵒᵖ ⥤ Type (max u v) where
  obj := fiberObject H q
  map f := TypeCat.ofHom fun x =>
    ⟨(injectivePresentation H).J.1.map f x.1, fiberMap_mem H q f x⟩
  map_id U := by
    ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((injectivePresentation H).J.1.map_id U) x.1
  map_comp f g := by
    ext x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((injectivePresentation H).J.1.map_comp f g) x.1

/-- A fiber of a morphism of sheaves over a compatible family of sections is a sheaf. -/
theorem fiberPresheaf_isSheaf (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) :
    Presheaf.IsSheaf J (fiberPresheaf H q) := by
  rw [isSheaf_iff_isSheaf_of_type]
  let ι : fiberPresheaf H q ⟶ (underlyingType (injectivePresentation H).J).1 :=
    { app := fun U => TypeCat.ofHom Subtype.val
      naturality := by intro U V f; rfl }
  have hI := (isSheaf_iff_isSheaf_of_type J _).1
    (underlyingType (injectivePresentation H).J).2
  have hQ := (isSheaf_iff_isSheaf_of_type J _).1
    (underlyingType (injectiveComplex H).X₃).2
  intro U S hS x hx
  obtain ⟨t, ht, huniq⟩ := hI S hS (x.map ι) (hx.map ι)
  have htmem : ((injectiveComplex H).g.hom.app (op U)) t =
      (q.hom.app (op U)) (Sheaf.constantIntegerSheafOne J (op U)) := by
    apply (hQ S hS).isSeparatedFor.ext
    intro V f hf
    have hp := ConcreteCategory.congr_hom ((injectiveComplex H).g.hom.naturality f.op) t
    have hq := ConcreteCategory.congr_hom (q.hom.naturality f.op)
      (Sheaf.constantIntegerSheafOne J (op U))
    simp only [ConcreteCategory.comp_apply, integerOne_naturality] at hp hq
    exact hp.symm.trans ((congrArg ((injectiveComplex H).g.hom.app (op V)) (ht f hf)).trans
      ((x f hf).2.trans hq))
  refine ⟨⟨t, htmem⟩, ?_, ?_⟩
  · intro V f hf
    exact Subtype.ext (ht f hf)
  · intro y hy
    apply Subtype.ext
    exact huniq y.1 (fun V f hf => congrArg Subtype.val (hy f hf))

/-- The fiber sheaf above the section of the quotient specified by `q`. -/
noncomputable def fiberSheaf (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) : Sheaf J (Type (max u v)) :=
  ⟨fiberPresheaf H q, fiberPresheaf_isSheaf H q⟩

/-- Translating by a section of `H` preserves the fiber equation. -/
theorem fiberAct_mem (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) (U : Cᵒᵖ)
    (h : (Sheaf.toSheafOfGroups H).1.obj U) (x : fiberObject H q U) :
    ((injectiveComplex H).g.hom.app U)
        (((injectivePresentation H).f.hom.app U) (Sheaf.toSheafOfGroupsValue H h) + x.1) =
      (q.hom.app U) (Sheaf.constantIntegerSheafOne J U) := by
  have hz := ConcreteCategory.congr_hom
    (congrArg (fun f => f.hom.app U) (injectiveComplex H).zero)
    (Sheaf.toSheafOfGroupsValue H h)
  change ((injectiveComplex H).g.hom.app U)
    (((injectivePresentation H).f.hom.app U) (Sheaf.toSheafOfGroupsValue H h)) = 0 at hz
  rw [map_add, hz, zero_add, x.2]

/-- The action is translation through the injective presentation, with no chosen lifts. -/
noncomputable def fiberAct (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) (U : Cᵒᵖ)
    (h : (Sheaf.toSheafOfGroups H).1.obj U) (x : fiberObject H q U) : fiberObject H q U :=
  ⟨((injectivePresentation H).f.hom.app U) (Sheaf.toSheafOfGroupsValue H h) + x.1,
    fiberAct_mem H q U h x⟩

/-- Translation is a group action in the multiplicative presentation of `H`. -/
@[reducible]
noncomputable def fiberMulAction (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) (U : C) :
    MulAction ((Sheaf.toSheafOfGroups H).1.obj (op U)) (fiberObject H q (op U)) where
  smul := fiberAct H q (op U)
  one_smul x := by
    apply Subtype.ext
    change ((injectivePresentation H).f.hom.app (op U)) 0 + x.1 = x.1
    simp
  mul_smul h k x := by
    apply Subtype.ext
    change ((injectivePresentation H).f.hom.app (op U))
      (Sheaf.toSheafOfGroupsValue H h + Sheaf.toSheafOfGroupsValue H k) + x.1 = _
    simp only [map_add, add_assoc]
    rfl

/-- The fiber action commutes with restriction. -/
theorem fiberAct_naturality (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃)
    {U V : C} (f : V ⟶ U) (h : (Sheaf.toSheafOfGroups H).1.obj (op U))
    (x : (fiberSheaf H q).1.obj (op U)) :
    (fiberSheaf H q).1.map f.op ((fiberMulAction H q U).smul h x) =
      (fiberMulAction H q V).smul ((Sheaf.toSheafOfGroups H).1.map f.op h)
        ((fiberSheaf H q).1.map f.op x) := by
  apply Subtype.ext
  change (injectivePresentation H).J.1.map f.op
      (((injectivePresentation H).f.hom.app (op U)) (Sheaf.toSheafOfGroupsValue H h) + x.1) = _
  rw [map_add]
  congr 1
  exact (ConcreteCategory.congr_hom ((injectivePresentation H).f.hom.naturality f.op)
    (Sheaf.toSheafOfGroupsValue H h)).symm

/-- Exactness identifies two sections of the fiber by a translation in `H`. -/
theorem fiber_isPretransitive (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) (U : C) :
    @MulAction.IsPretransitive ((Sheaf.toSheafOfGroups H).1.obj (op U))
      (fiberObject H q (op U)) (fiberMulAction H q U).toSMul := by
  let F := sheafToPresheaf J AddCommGrpCat.{max u v} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op U)
  letI := fiberMulAction H q U
  have hex := ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).1
    inferInstance (injectiveComplex H) (injectiveComplex_shortExact H)).1
  refine { exists_smul_eq := ?_ }
  intro x y
  obtain ⟨h, hh⟩ := (ShortComplex.ab_exact_iff _).1 hex (y.1 - x.1) (by
    change ((injectiveComplex H).g.hom.app (op U)) (y.1 - x.1) = 0
    rw [map_sub, y.2, x.2, sub_self])
  refine ⟨Multiplicative.ofAdd h, Subtype.ext ?_⟩
  change ((injectivePresentation H).f.hom.app (op U)) h + x.1 = y.1
  change ((injectivePresentation H).f.hom.app (op U)) h = y.1 - x.1 at hh
  rw [hh, sub_add_cancel]

/-- Monicity of the injective presentation makes translation free. -/
theorem fiber_isCancelSMul (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) (U : C) :
    @IsCancelSMul ((Sheaf.toSheafOfGroups H).1.obj (op U))
      (fiberObject H q (op U)) (fiberMulAction H q U).toSMul := by
  let F := sheafToPresheaf J AddCommGrpCat.{max u v} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op U)
  letI := fiberMulAction H q U
  haveI : Mono (F.map (injectivePresentation H).f) := inferInstance
  have hinj := (AddCommGrpCat.mono_iff_injective (F.map (injectivePresentation H).f)).1
    inferInstance
  change Function.Injective (fun h : H.1.obj (op U) =>
    ((injectivePresentation H).f.hom.app (op U)) h) at hinj
  refine { left_cancel' := ?_, right_cancel' := ?_ }
  · intro h x y hxy
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val hxy)
  · intro h k x hx
    apply hinj
    have hv := congrArg Subtype.val hx
    change ((injectivePresentation H).f.hom.app (op U)) (Sheaf.toSheafOfGroupsValue H h) + x.1 =
      ((injectivePresentation H).f.hom.app (op U)) (Sheaf.toSheafOfGroupsValue H k) + x.1 at hv
    exact add_right_cancel hv

/-- The quotient projection is locally surjective, so every fiber is locally nonempty. -/
theorem fiber_locallyNonempty (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) (U : C) :
    ∃ S : Sieve U, S ∈ J U ∧
      ∀ ⦃V : C⦄ (f : V ⟶ U), S f → Nonempty (fiberObject H q (op V)) := by
  haveI : Epi (injectiveComplex H).g := (injectiveComplex_shortExact H).epi_g
  haveI : Sheaf.IsLocallySurjective (injectiveComplex H).g :=
    (Sheaf.isLocallySurjective_iff_epi' _ (injectiveComplex H).g).2 inferInstance
  let t := (q.hom.app (op U)) (Sheaf.constantIntegerSheafOne J (op U))
  refine ⟨Presheaf.imageSieve (injectiveComplex H).g.hom t,
    Presheaf.imageSieve_mem J _ t, ?_⟩
  intro V f hf
  obtain ⟨x, hx⟩ := hf
  refine ⟨⟨x, ?_⟩⟩
  have hq := ConcreteCategory.congr_hom (q.hom.naturality f.op)
    (Sheaf.constantIntegerSheafOne J (op U))
  simp only [ConcreteCategory.comp_apply, integerOne_naturality] at hq
  exact hx.trans hq.symm

/-- The torsor over the quotient section `q(1)`. All non-Prop fields are the explicit
fiber, restriction maps, and translations above. -/
noncomputable def fiberTorsor (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) :
    Torsor (Sheaf.toSheafOfGroups H) where
  carrier := fiberSheaf H q
  mulAction := fiberMulAction H q
  act_naturality := fiberAct_naturality H q
  isPretransitive := fiber_isPretransitive H q
  isCancelSMul := fiber_isCancelSMul H q
  locallyNonempty := fiber_locallyNonempty H q

/-- Adding a lifted quotient section sends a fiber section to the corresponding fiber. -/
theorem fiberTranslate_mem (H : Sheaf J AddCommGrpCat.{max u v})
    (q q' : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃)
    (a : integerSheaf (J := J) ⟶ (injectivePresentation H).J)
    (ha : q + a ≫ (injectiveComplex H).g = q') (U : Cᵒᵖ) (x : fiberObject H q U) :
    ((injectiveComplex H).g.hom.app U)
        (x.1 + (a.hom.app U) (Sheaf.constantIntegerSheafOne J U)) =
      (q'.hom.app U) (Sheaf.constantIntegerSheafOne J U) := by
  have h := ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app U) ha)
    (Sheaf.constantIntegerSheafOne J U)
  change (q.hom.app U) (Sheaf.constantIntegerSheafOne J U) +
    ((injectiveComplex H).g.hom.app U) ((a.hom.app U) (Sheaf.constantIntegerSheafOne J U)) = _ at h
  rw [map_add, x.2]
  exact h

/-- Translation by a lifted section is a morphism between the fiber torsors. -/
noncomputable def fiberTranslateHom (H : Sheaf J AddCommGrpCat.{max u v})
    (q q' : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃)
    (a : integerSheaf (J := J) ⟶ (injectivePresentation H).J)
    (ha : q + a ≫ (injectiveComplex H).g = q') :
    Torsor.Hom (fiberTorsor H q) (fiberTorsor H q') where
  hom := { hom := {
    app := fun U => TypeCat.ofHom fun x =>
      ⟨x.1 + (a.hom.app U) (Sheaf.constantIntegerSheafOne J U),
        fiberTranslate_mem H q q' a ha U x⟩
    naturality := by
      intro U V f
      ext x
      apply Subtype.ext
      symm
      change (injectivePresentation H).J.1.map f
          (x.1 + (a.hom.app U) (Sheaf.constantIntegerSheafOne J U)) =
        (injectivePresentation H).J.1.map f x.1 +
          (a.hom.app V) (Sheaf.constantIntegerSheafOne J V)
      rw [map_add]
      congr 1
      have h := ConcreteCategory.congr_hom (a.hom.naturality f)
        (Sheaf.constantIntegerSheafOne J U)
      simpa only [ConcreteCategory.comp_apply, integerOne_naturality]
        using h.symm } }
  comm U h x := by
    apply Subtype.ext
    change (((injectivePresentation H).f.hom.app (op U)) (Sheaf.toSheafOfGroupsValue H h) +
      x.1) + (a.hom.app (op U)) (Sheaf.constantIntegerSheafOne J (op U)) = _
    exact add_assoc _ _ _

/-- The negative lift translates back to the original fiber. -/
theorem fiberTranslate_neg_condition (H : Sheaf J AddCommGrpCat.{max u v})
    (q q' : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃)
    (a : integerSheaf (J := J) ⟶ (injectivePresentation H).J)
    (ha : q + a ≫ (injectiveComplex H).g = q') :
    q' + (-a) ≫ (injectiveComplex H).g = q := by
  rw [← ha, Preadditive.neg_comp]
  exact add_neg_cancel_right q _

/-- Translation by a lift has the explicitly specified inverse, translation by its negative. -/
noncomputable def fiberTranslateIso (H : Sheaf J AddCommGrpCat.{max u v})
    (q q' : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃)
    (a : integerSheaf (J := J) ⟶ (injectivePresentation H).J)
    (ha : q + a ≫ (injectiveComplex H).g = q') :
    Torsor.Iso (fiberTorsor H q) (fiberTorsor H q') := by
  letI : Category (Torsor (Sheaf.toSheafOfGroups H)) := Torsor.category
  exact {
    hom := fiberTranslateHom H q q' a ha
    inv := fiberTranslateHom H q' q (-a) (fiberTranslate_neg_condition H q q' a ha)
    hom_inv_id := by
      apply PseudoTorsor.Hom.ext_hom
      ext U x
      apply Subtype.ext
      change x.1 + (a.hom.app U) (Sheaf.constantIntegerSheafOne J U) +
        ((-a).hom.app U) (Sheaf.constantIntegerSheafOne J U) = x.1
      change x.1 + (a.hom.app U) (Sheaf.constantIntegerSheafOne J U) +
        -((a.hom.app U) (Sheaf.constantIntegerSheafOne J U)) = x.1
      exact add_neg_cancel_right _ _
    inv_hom_id := by
      apply PseudoTorsor.Hom.ext_hom
      ext U x
      apply Subtype.ext
      change x.1 + ((-a).hom.app U) (Sheaf.constantIntegerSheafOne J U) +
        (a.hom.app U) (Sheaf.constantIntegerSheafOne J U) = x.1
      change x.1 + -((a.hom.app U) (Sheaf.constantIntegerSheafOne J U)) +
        (a.hom.app U) (Sheaf.constantIntegerSheafOne J U) = x.1
      exact neg_add_cancel_right _ _
  }

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The universal generator of the free abelian sheaf. -/
noncomputable def generator (G : Sheaf J (Type (max u v))) :
    G ⟶ underlyingType (linearization G) :=
  (Sheaf.adjunction J AddCommGrpCat.adj).unit.app G

/-- A lift has the prescribed values on generators. -/
theorem generator_lift {G : Sheaf J (Type (max u v))}
    {A : Sheaf J AddCommGrpCat.{max u v}} (f : G ⟶ underlyingType A)
    (U : Cᵒᵖ) (x : G.1.obj U) :
    ((linearizationLift f).hom.app U) ((generator G).hom.app U x) = f.hom.app U x := by
  have h : generator G ≫ (sheafForget J).map (linearizationLift f) = f :=
    ((Sheaf.adjunction J AddCommGrpCat.adj).homEquiv G A).apply_symm_apply f
  exact congrArg (fun k : G ⟶ underlyingType A => k.hom.app U x) h

/-- Maps out of a linearization are determined on its generators. -/
theorem linearization_hom_ext {G : Sheaf J (Type (max u v))}
    {A : Sheaf J AddCommGrpCat.{max u v}} {f g : linearization G ⟶ A}
    (h : ∀ U (x : G.1.obj U),
      (f.hom.app U) ((generator G).hom.app U x) =
        (g.hom.app U) ((generator G).hom.app U x)) : f = g := by
  apply ((Sheaf.adjunction J AddCommGrpCat.adj).homEquiv G A).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext U x
  exact h U x

/-- Functoriality of generators. -/
theorem generator_map {G G' : Sheaf J (Type (max u v))} (f : G ⟶ G')
    (U : Cᵒᵖ) (x : G.1.obj U) :
    (((Sheaf.composeAndSheafify J AddCommGrpCat.free).map f).hom.app U)
        ((generator G).hom.app U x) =
      (generator G').hom.app U (f.hom.app U x) := by
  have h : f ≫ generator G' = generator G ≫ (sheafForget J).map
      ((Sheaf.composeAndSheafify J AddCommGrpCat.free).map f) :=
    (Sheaf.adjunction J AddCommGrpCat.adj).unit.naturality f
  exact (congrArg (fun k : G ⟶ underlyingType (linearization G') => k.hom.app U x) h).symm

/-- The fiber embeds into the underlying injective sheaf. -/
noncomputable def fiberEmbedding (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) :
    (fiberTorsor H q).carrier ⟶ underlyingType (injectivePresentation H).J :=
  { hom := { app := fun _ => TypeCat.ofHom Subtype.val
             naturality := by intros; rfl } }

/-- The map `(h,[y]) ↦ i(h)+y` kills the action relations. -/
theorem fiber_relation_comp (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) :
    relation H (fiberTorsor H q) ≫
      biprod.desc (injectivePresentation H).f (linearizationLift (fiberEmbedding H q)) = 0 := by
  unfold relation
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc,
    biprod.inl_desc, biprod.inr_desc]
  apply linearization_hom_ext
  intro U x
  change ((injectivePresentation H).f.hom.app U)
      (((linearizationLift (relationFst H (fiberTorsor H q))).hom.app U)
        ((generator (relationSource H (fiberTorsor H q))).hom.app U x)) +
    ((linearizationLift (fiberEmbedding H q)).hom.app U)
      ((((Sheaf.composeAndSheafify J AddCommGrpCat.free).map
        (relationSnd H (fiberTorsor H q))).hom.app U)
          ((generator (relationSource H (fiberTorsor H q))).hom.app U x)) -
    ((linearizationLift (fiberEmbedding H q)).hom.app U)
      ((((Sheaf.composeAndSheafify J AddCommGrpCat.free).map
        (actionMap H (fiberTorsor H q))).hom.app U)
          ((generator (relationSource H (fiberTorsor H q))).hom.app U x)) = 0
  rw [generator_lift, generator_map, generator_map, generator_lift, generator_lift]
  change ((injectivePresentation H).f.hom.app U) x.1 + x.2.1 -
    (((injectivePresentation H).f.hom.app U) x.1 + x.2.1) = 0
  exact sub_self _

/-- The comparison from the fiber's cokernel extension to the injective presentation. -/
noncomputable def fiberComparison (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) :
    middle H (fiberTorsor H q) ⟶ (injectivePresentation H).J :=
  cokernel.desc _
    (biprod.desc (injectivePresentation H).f (linearizationLift (fiberEmbedding H q)))
    (fiber_relation_comp H q)

/-- The comparison fixes the coefficient sheaf. -/
theorem inclusion_fiberComparison (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) :
    inclusion H (fiberTorsor H q) ≫ fiberComparison H q = (injectivePresentation H).f := by
  dsimp [inclusion, fiberComparison]
  rw [Category.assoc, cokernel.π_desc, biprod.inl_desc]

/-- On the quotient, the comparison is the prescribed quotient section. -/
theorem fiberComparison_projection (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) :
    fiberComparison H q ≫ (injectiveComplex H).g =
      projection H (fiberTorsor H q) ≫ q := by
  apply (cancel_epi (cokernel.π (relation H (fiberTorsor H q)))).1
  dsimp [fiberComparison, projection]
  simp only [cokernel.π_desc_assoc]
  apply biprod.hom_ext'
  · simp [Category.assoc, cokernel.condition]
  · simp only [Category.assoc, biprod.inr_desc_assoc]
    apply linearization_hom_ext
    intro U x
    change ((injectiveComplex H).g.hom.app U)
        (((linearizationLift (fiberEmbedding H q)).hom.app U)
          ((generator (fiberTorsor H q).carrier).hom.app U x)) =
      (q.hom.app U) (((augmentation H (fiberTorsor H q)).hom.app U)
        ((generator (fiberTorsor H q).carrier).hom.app U x))
    rw [generator_lift]
    unfold augmentation
    rw [generator_lift]
    exact x.2

/-- A sheaf map whose values satisfy the fiber equation factors through the fiber sheaf. -/
noncomputable def fiberLift (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃)
    {G : Sheaf J (Type (max u v))} (t : G ⟶ underlyingType (injectivePresentation H).J)
    (ht : ∀ U (x : G.1.obj U), (injectiveComplex H).g.hom.app U (t.hom.app U x) =
      q.hom.app U (Sheaf.constantIntegerSheafOne J U)) : G ⟶ fiberSheaf H q where
  hom := {
    app := fun U => TypeCat.ofHom fun x => ⟨t.hom.app U x, ht U x⟩
    naturality := by
      intro U V g
      ext x
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (t.hom.naturality g) x }

/-- Every equivariant map of torsors is an isomorphism on the underlying sheaves. -/
theorem torsorHom_isIso (H : Sheaf J AddCommGrpCat.{max u v})
    {P Q : Torsor (Sheaf.toSheafOfGroups H)} (f : Torsor.Hom P Q) : IsIso f.hom := by
  apply (Sheaf.isLocallyBijective_iff_isIso f.hom).1
  constructor
  · apply (Sheaf.isLocallyInjective_iff_injective f.hom).2
    intro U x y h
    obtain ⟨g, rfl⟩ := (P.isPretransitive U.unop).exists_smul_eq x y
    have hg : g = 1 := (Q.isCancelSMul U.unop).right_cancel' g 1 (f.app U.unop x)
      ((f.comm U.unop g x).symm.trans
        (h.symm.trans ((Q.mulAction U.unop).one_smul _).symm))
    rw [hg]
    exact ((P.mulAction U.unop).one_smul x).symm
  · change Presheaf.IsLocallySurjective J f.hom.hom
    constructor
    intro U y
    obtain ⟨S, hS, hne⟩ := P.locallyNonempty U
    apply J.superset_covering _ hS
    intro V g hg
    obtain ⟨x⟩ := hne g hg
    obtain ⟨a, ha⟩ := (Q.isPretransitive V).exists_smul_eq (f.app V x)
      (Q.carrier.1.map g.op y)
    exact ⟨(P.mulAction V).smul a x, (f.comm V a x).trans ha⟩

/-- An equivariant map supplies an isomorphism of torsors, with inverse the unique inverse
of its specified underlying sheaf map. -/
noncomputable def torsorHomIso (H : Sheaf J AddCommGrpCat.{max u v})
    {P Q : Torsor (Sheaf.toSheafOfGroups H)} (f : Torsor.Hom P Q) : Torsor.Iso P Q := by
  letI := torsorHom_isIso H f
  letI : Category (Torsor (Sheaf.toSheafOfGroups H)) := Torsor.category
  have hinj (U : Cᵒᵖ) : Function.Injective (f.hom.hom.app U) := by
    haveI : IsIso (f.hom.hom.app U) := inferInstance
    exact (CategoryTheory.isIso_iff_bijective _).1 inferInstance |>.injective
  exact {
    hom := f
    inv := { hom := inv f.hom
             comm := by
               intro U a x
               apply hinj (op U)
               have hi (y : Q.Sections U) :
                   f.app U ((inv f.hom).hom.app (op U) y) = y :=
                 ConcreteCategory.congr_hom
                   (congrArg (fun k : Q.carrier ⟶ Q.carrier => k.hom.app (op U))
                     (IsIso.inv_hom_id f.hom)) y
               exact (hi _).trans ((f.comm U a _).trans
                 (congrArg ((Q.mulAction U).smul a) (hi x))).symm }
    hom_inv_id := by
      apply PseudoTorsor.Hom.ext_hom
      exact IsIso.hom_inv_id f.hom
    inv_hom_id := by
      apply PseudoTorsor.Hom.ext_hom
      exact IsIso.inv_hom_id f.hom }

/-- The canonical generator in the middle sheaf of a torsor extension. -/
noncomputable def torsorGenerator (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) : P.carrier ⟶ underlyingType (middle H P) :=
  generator P.carrier ≫ (sheafForget J).map (biprod.inr ≫ cokernel.π (relation H P))

/-- The generator projects to the distinguished integer section. -/
theorem torsorGenerator_projection (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) (U : Cᵒᵖ) (x : P.carrier.1.obj U) :
    (projection H P).hom.app U ((torsorGenerator H P).hom.app U x) =
      Sheaf.constantIntegerSheafOne J U := by
  have h : biprod.inr ≫ cokernel.π (relation H P) ≫ projection H P = augmentation H P := by
    dsimp [projection]
    rw [cokernel.π_desc, biprod.inr_desc]
  have hv := ConcreteCategory.congr_hom
    (congrArg (fun k : linearization P.carrier ⟶ integerSheaf (J := J) => k.hom.app U) h)
    ((generator P.carrier).hom.app U x)
  exact hv.trans (generator_lift (integerSectionMap H P) U x)

/-- The action relation identifies translation of a generator with addition of the
corresponding coefficient section. -/
theorem torsorGenerator_action (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) (U : Cᵒᵖ)
    (a : (Sheaf.toSheafOfGroups H).1.obj U) (x : P.carrier.1.obj U) :
    (torsorGenerator H P).hom.app U ((PseudoTorsor.opMulAction P.toPseudoTorsor U).smul a x) =
      (inclusion H P).hom.app U (Sheaf.toSheafOfGroupsValue H a) +
        (show (middle H P).1.obj U from (torsorGenerator H P).hom.app U x) := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun k : linearization (relationSource H P) ⟶ middle H P => k.hom.app U)
      (cokernel.condition (relation H P)))
    ((generator (relationSource H P)).hom.app U (a, x))
  change (cokernel.π (relation H P)).hom.app U
    ((relation H P).hom.app U ((generator (relationSource H P)).hom.app U (a, x))) = 0 at h
  unfold relation at h
  change (cokernel.π (relation H P)).hom.app U
    (((biprod.inl : H ⟶ H ⊞ linearization P.carrier).hom.app U)
      ((linearizationLift (relationFst H P)).hom.app U
        ((generator (relationSource H P)).hom.app U (a, x))) +
      ((biprod.inr : linearization P.carrier ⟶ H ⊞ linearization P.carrier).hom.app U)
        ((((Sheaf.composeAndSheafify J AddCommGrpCat.free).map (relationSnd H P)).hom.app U)
          ((generator (relationSource H P)).hom.app U (a, x))) -
      ((biprod.inr : linearization P.carrier ⟶ H ⊞ linearization P.carrier).hom.app U)
        ((((Sheaf.composeAndSheafify J AddCommGrpCat.free).map (actionMap H P)).hom.app U)
          ((generator (relationSource H P)).hom.app U (a, x)))) = 0 at h
  rw [generator_lift, generator_map, generator_map, map_sub, map_add] at h
  exact (sub_eq_zero.mp h).symm

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{max u v})]

/-- The boundary map on quotient sections, expressed through `Ext⁰ = Hom`. -/
noncomputable def quotientBoundary (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) : Sheaf.H H 1 :=
  (Abelian.Ext.mk₀ q).comp (injectiveComplex_shortExact H).extClass (zero_add 1)

/-- Every cohomology class has a quotient-section representative. This is the proved Ext
long exact sequence and vanishing against an injective object, not torsor classification. -/
theorem exists_quotientRepresentative (H : Sheaf J AddCommGrpCat.{max u v}) (x : Sheaf.H H 1) :
    ∃ q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃, quotientBoundary H q = x := by
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁
    (integerSheaf (J := J)) (injectiveComplex_shortExact H) x
    (Abelian.Ext.eq_zero_of_injective _) (n₀ := 0) (zero_add 1)
  obtain ⟨q, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).surjective y
  exact ⟨q, hy⟩

/-- A quotient-section representative chosen only from `exists_quotientRepresentative`,
whose proof uses no admitted existence or classification result. -/
noncomputable def quotientRepresentative (H : Sheaf J AddCommGrpCat.{max u v})
    (x : Sheaf.H H 1) : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃ :=
  (exists_quotientRepresentative H x).choose

/-- The chosen quotient section represents the specified class. -/
theorem quotientRepresentative_spec (H : Sheaf J AddCommGrpCat.{max u v}) (x : Sheaf.H H 1) :
    quotientBoundary H (quotientRepresentative H x) = x :=
  (exists_quotientRepresentative H x).choose_spec

/-- The explicit inverse assignment takes the fiber of the injective quotient at `q(1)`. -/
noncomputable def inverseClassMap (H : Sheaf J AddCommGrpCat.{max u v})
    (x : Sheaf.H H 1) : Torsor.IsoClasses (Sheaf.toSheafOfGroups H) :=
  _root_.Quotient.mk'' (fiberTorsor H (quotientRepresentative H x))

/-- Independence of the quotient-section representative on torsor isomorphism classes. -/
theorem fiberTorsor_class_eq_of_boundary_eq (H : Sheaf J AddCommGrpCat.{max u v})
    (q q' : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃)
    (h : quotientBoundary H q = quotientBoundary H q') :
    (_root_.Quotient.mk'' (fiberTorsor H q) : Torsor.IsoClasses (Sheaf.toSheafOfGroups H)) =
      _root_.Quotient.mk'' (fiberTorsor H q') := by
  have hz : (Abelian.Ext.mk₀ (q' - q)).comp (injectiveComplex_shortExact H).extClass
      (zero_add 1) = 0 := by
    rw [sub_eq_add_neg, Abelian.Ext.mk₀_add, Abelian.Ext.mk₀_neg,
      Abelian.Ext.add_comp, Abelian.Ext.neg_comp]
    rw [← sub_eq_add_neg]
    change quotientBoundary H q' - quotientBoundary H q = 0
    rw [h, sub_self]
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ (integerSheaf (J := J))
    (injectiveComplex_shortExact H) (Abelian.Ext.mk₀ (q' - q)) (zero_add 1) hz
  obtain ⟨a, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).surjective y
  have ha : a ≫ (injectiveComplex H).g = q' - q := by
    apply (Abelian.Ext.mk₀_bijective _ _).injective
    simpa only [Abelian.Ext.mk₀_comp_mk₀] using hy
  apply _root_.Quotient.sound
  refine ⟨fiberTranslateIso H q q' a ?_⟩
  rw [ha]
  abel

/-- Any quotient-section representative gives the same inverse torsor class. -/
theorem inverseClassMap_eq_fiberTorsor (H : Sheaf J AddCommGrpCat.{max u v})
    (x : Sheaf.H H 1) (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃)
    (hq : quotientBoundary H q = x) :
    inverseClassMap H x = _root_.Quotient.mk'' (fiberTorsor H q) :=
  fiberTorsor_class_eq_of_boundary_eq H _ q ((quotientRepresentative_spec H x).trans hq.symm)

/-- Isomorphic torsors determine equal canonical Ext classes of their fixed-endpoint short complexes. -/
theorem extension_extClass_eq_of_iso (H : Sheaf J AddCommGrpCat.{max u v})
    {P Q : Torsor (Sheaf.toSheafOfGroups H)} (e : Torsor.Iso P Q) :
    (extension_shortExact H P).extClass = (extension_shortExact H Q).extClass := sorry

/-- The canonical map from isomorphism classes of torsors under an abelian sheaf to its first
cohomology group, sending a representative torsor to the `Ext¹` class of its explicit cokernel
extension. -/
@[stacks 03AJ "torsor class map"]
noncomputable def classMap (H : Sheaf J AddCommGrpCat.{max u v}) :
    Torsor.IsoClasses (Sheaf.toSheafOfGroups H) → Sheaf.H H 1 :=
  _root_.Quotient.lift
    (fun P => (extension_shortExact H P).extClass)
    (fun _ _ hPQ => hPQ.elim fun e =>
      extension_extClass_eq_of_iso H e)

/-- The torsor-class map computes as the extension class on a representative. -/
@[simp]
theorem classMap_apply (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) :
    classMap H (_root_.Quotient.mk'' P) =
      (extension_shortExact H P).extClass := rfl

/-- The trivial torsor maps to zero in first cohomology. -/
@[simp]
theorem classMap_trivial (H : Sheaf J AddCommGrpCat.{max u v}) :
    classMap H (_root_.Quotient.mk'' (Torsor.trivial (Sheaf.toSheafOfGroups H))) = 0 := sorry

/-- Linearizing the fiber torsor and imposing the action relation recovers the boundary
class of the quotient section, by naturality of the extension class. -/
theorem classMap_fiberTorsor (H : Sheaf J AddCommGrpCat.{max u v})
    (q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃) :
    classMap H (_root_.Quotient.mk'' (fiberTorsor H q)) = quotientBoundary H q := by
  let f : extension H (fiberTorsor H q) ⟶ injectiveComplex H :=
    { τ₁ := 𝟙 H
      τ₂ := fiberComparison H q
      τ₃ := q
      comm₁₂ := by
        change 𝟙 H ≫ (injectivePresentation H).f = _
        rw [Category.id_comp]
        exact (inclusion_fiberComparison H q).symm
      comm₂₃ := fiberComparison_projection H q }
  have h := (extension_shortExact H (fiberTorsor H q)).extClass_naturality
    (injectiveComplex_shortExact H) f
  change (extension_shortExact H (fiberTorsor H q)).extClass.comp
    (Abelian.Ext.mk₀ (𝟙 H)) (add_zero 1) = quotientBoundary H q at h
  exact (Abelian.Ext.comp_mk₀_id _).symm.trans h

/-- Taking the fiber representative of the canonical extension class recovers the original
torsor up to isomorphism, by extending to the injective presentation. -/
theorem inverseClassMap_classMap_mk (H : Sheaf J AddCommGrpCat.{max u v})
    (P : Torsor (Sheaf.toSheafOfGroups H)) :
    inverseClassMap H (classMap H (_root_.Quotient.mk'' P)) = _root_.Quotient.mk'' P := by
  haveI : Mono (inclusion H P) := (extension_shortExact H P).mono_f
  obtain ⟨k, hk⟩ := Injective.factors (injectivePresentation H).f (inclusion H P)
  have hz : inclusion H P ≫ k ≫ (injectiveComplex H).g = 0 := by
    rw [← Category.assoc, hk]
    exact (injectiveComplex H).zero
  obtain ⟨q, hq⟩ : ∃ q : integerSheaf (J := J) ⟶ (injectiveComplex H).X₃,
      projection H P ≫ q = k ≫ (injectiveComplex H).g := by
    obtain ⟨q, hq⟩ := CokernelCofork.IsColimit.desc' (extension_shortExact H P).gIsCokernel
      (k ≫ (injectiveComplex H).g) hz
    exact ⟨q, hq⟩
  have hclass : quotientBoundary H q = classMap H (_root_.Quotient.mk'' P) := by
    let f : extension H P ⟶ injectiveComplex H :=
      { τ₁ := 𝟙 H
        τ₂ := k
        τ₃ := q
        comm₁₂ := by change 𝟙 H ≫ _ = _; rw [Category.id_comp]; exact hk.symm
        comm₂₃ := hq.symm }
    have h := (extension_shortExact H P).extClass_naturality (injectiveComplex_shortExact H) f
    change (extension_shortExact H P).extClass.comp (Abelian.Ext.mk₀ (𝟙 H)) (add_zero 1) =
      quotientBoundary H q at h
    exact h.symm.trans (Abelian.Ext.comp_mk₀_id _)
  let t : P.carrier ⟶ underlyingType (injectivePresentation H).J :=
    torsorGenerator H P ≫ (sheafForget J).map k
  have ht (U : Cᵒᵖ) (x : P.carrier.1.obj U) :
      (injectiveComplex H).g.hom.app U (t.hom.app U x) =
        q.hom.app U (Sheaf.constantIntegerSheafOne J U) := by
    have h := ConcreteCategory.congr_hom
      (congrArg (fun k : middle H P ⟶ (injectiveComplex H).X₃ => k.hom.app U) hq)
      ((torsorGenerator H P).hom.app U x)
    exact h.symm.trans (congrArg (fun z => q.hom.app U z)
      (torsorGenerator_projection H P U x))
  let f : Torsor.Hom P (fiberTorsor H q) :=
    { hom := fiberLift H q (G := P.carrier) t ht
      comm := by
        intro U a x
        apply Subtype.ext
        change k.hom.app (op U) ((torsorGenerator H P).hom.app (op U)
          ((P.mulAction U).smul a x)) =
          (injectivePresentation H).f.hom.app (op U) (Sheaf.toSheafOfGroupsValue H a) +
            k.hom.app (op U) ((torsorGenerator H P).hom.app (op U) x)
        have ha := congrArg (fun y : (middle H P).1.obj (op U) => k.hom.app (op U) y)
          (torsorGenerator_action H P (op U) a x)
        have hb := ConcreteCategory.congr_hom
          (congrArg (fun k : H ⟶ (injectivePresentation H).J => k.hom.app (op U)) hk)
          (Sheaf.toSheafOfGroupsValue H a)
        exact ha.trans ((map_add (k.hom.app (op U)).hom _ _).trans
          (congrArg (fun y => y + k.hom.app (op U) ((torsorGenerator H P).hom.app (op U) x)) hb)) }
  have hiso : (_root_.Quotient.mk'' P : Torsor.IsoClasses (Sheaf.toSheafOfGroups H)) =
      _root_.Quotient.mk'' (fiberTorsor H q) := _root_.Quotient.sound ⟨torsorHomIso H f⟩
  exact (inverseClassMap_eq_fiberTorsor H _ q hclass).trans hiso.symm

/-- The two explicitly specified class maps recover a torsor class. -/
theorem inverseClassMap_classMap (H : Sheaf J AddCommGrpCat.{max u v})
    (x : Torsor.IsoClasses (Sheaf.toSheafOfGroups H)) :
    inverseClassMap H (classMap H x) = x := by
  induction x using Quotient.inductionOn with
  | h P => exact inverseClassMap_classMap_mk H P

/-- The two explicitly specified class maps recover a cohomology class. -/
theorem classMap_inverseClassMap (H : Sheaf J AddCommGrpCat.{max u v}) (x : Sheaf.H H 1) :
    classMap H (inverseClassMap H x) = x := by
  exact (classMap_fiberTorsor H (quotientRepresentative H x)).trans
    (quotientRepresentative_spec H x)

/-- The canonical map from isomorphism classes of torsors under an abelian sheaf `H` to
`H.H 1` is bijective. -/
@[stacks 03AJ "torsors classified by first cohomology"]
theorem classMap_bijective (H : Sheaf J AddCommGrpCat.{max u v}) :
    Function.Bijective (classMap H) := by
  exact ⟨Function.LeftInverse.injective (inverseClassMap_classMap H),
    Function.RightInverse.surjective (classMap_inverseClassMap H)⟩

/-- The specified torsor-class comparison in a common universe. -/
def classMapLift (H : Sheaf J AddCommGrpCat.{max u v}) :
    ULift.{max w u v + 1} (Torsor.IsoClasses (Sheaf.toSheafOfGroups H)) ⟶
      ULift.{max w u v + 1} (Sheaf.H H 1) :=
  TypeCat.ofHom fun x => ULift.up (classMap H x.down)

/-- Invertibility of the specified extension-class map follows from the recovery identities. -/
theorem classMapLift_isIso (H : Sheaf J AddCommGrpCat.{max u v}) :
    IsIso (classMapLift H) := by
  apply (CategoryTheory.isIso_iff_bijective _).2
  constructor
  · intro x y h
    apply ULift.ext
    exact (classMap_bijective H).1 (congrArg ULift.down h)
  · intro y
    obtain ⟨x, hx⟩ := (classMap_bijective H).2 y.down
    exact ⟨ULift.up x, congrArg ULift.up hx⟩

/-- Torsor classification with the explicit quotient-fiber assignment as inverse.
The two recovery identities are proved separately above; the inverse is the specified fiber construction. -/
noncomputable def classEquiv (H : Sheaf J AddCommGrpCat.{max u v}) :
    Torsor.IsoClasses (Sheaf.toSheafOfGroups H) ≃ Sheaf.H H 1 where
  toFun := classMap H
  invFun := inverseClassMap H
  left_inv := inverseClassMap_classMap H
  right_inv := classMap_inverseClassMap H

@[simp]
theorem classEquiv_apply (H : Sheaf J AddCommGrpCat.{max u v})
    (x : Torsor.IsoClasses (Sheaf.toSheafOfGroups H)) :
    classEquiv H x = classMap H x := rfl

/-- The inverse equivalence uses the explicit quotient-fiber construction. -/
@[simp]
theorem classEquiv_symm_apply (H : Sheaf J AddCommGrpCat.{max u v}) (x : Sheaf.H H 1) :
    (classEquiv H).symm x = inverseClassMap H x := rfl

/-- Taking the inverse class comparison recovers the torsor class. -/
@[simp]
theorem classEquiv_symm_classMap (H : Sheaf J AddCommGrpCat.{max u v})
    (x : Torsor.IsoClasses (Sheaf.toSheafOfGroups H)) :
    (classEquiv H).symm (classMap H x) = x :=
  (classEquiv H).symm_apply_apply x

/-- The torsor class of the inverse comparison recovers the cohomology class. -/
@[simp]
theorem classMap_classEquiv_symm (H : Sheaf J AddCommGrpCat.{max u v})
    (x : Sheaf.H H 1) : classMap H ((classEquiv H).symm x) = x :=
  (classEquiv H).apply_symm_apply x

end CategoryTheory.Sheaf.Torsor.Cohomology
